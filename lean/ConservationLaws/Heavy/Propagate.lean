/-
Adding a neuron (§6.6): propagation of (11) and (12), reduced to the rotated coordinates.

Blueprint `polynomial-heavy`, §6.6 ("Adding a neuron: propagation of (11) and
(12)"); paper `appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

**The algebraic rotation.** `rotMat p q` is the matrix of `rho` (§6.5) from the parameters of the
new model `N` (`m + 1` neurons) to `θ_rot = (θ_old, v, Z')`; it is orthogonal for `p² + q² = 1`
(`rho_dot`, `rotMat_orth`). Over a field `k ⊇ ℝ` it gives the automorphism `Φ` of the rational
functions (`fracLin (linEquiv …)`, `Heavy/PropagateLin.lean`), and the statements become:
* `RotR11rat N k`: (11-rat) for the rotated output `g_j = Φ⁻¹ f_j` (`rotOut`) and the rotated
  forcing `Φ⁻¹ T_t` (`rotT`), with fields `∇_{θ_rot} g_j`;
* `RotR12rat N k`: the same for (12-rat).
`R11rat_of_rot`, `R12rat_of_rot`: the rotated statements give `N.R11rat k`, `N.R12rat k`.

**The remaining step** (the Laurent expansion in `v` over `k(θ_old, Z')`, equations (P)) is the
explicit hypothesis `PropagationStep11` / `PropagationStep12`; `R11rat_succ` and `R12rat_succ` are
the statements of §6.6 proved from it. Both steps are proved in `Heavy/PropagateStep11.lean`
(`propagationStep11_holds`) and `Heavy/PropagateStep12.lean` (`propagationStep12_holds`), with the
unconditional forms `R11rat_succ_of_old`, `R12rat_succ_of_old`.
-/
import ConservationLaws.Heavy.PropagateLin
import ConservationLaws.Heavy.AddNeuron

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Model

namespace ColModel

open MvPolynomial Finset Matrix

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (p q : ℝ)

/-- The rotated coordinates `θ_rot = (v, θ_old, Z')`: `none = v`, `some (inl i) = θ_old,i`,
`some (inr a) = Z'_a` (so that `v` is the Laurent variable of `optionLaurent`). -/
abbrev RotIdx (m d₂ : ℕ) (Y : Type) := Option (Idx m d₂ (Fin d₂ ⊕ Y) ⊕ Fin d₂)

instance : DecidableEq (RotIdx m d₂ Y) :=
  @Option.instDecidableEq _ fun a b => instDecidableEqSum a b

/-- `rho` as one vector indexed by `θ_rot`. -/
def rhoVec (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) : RotIdx m d₂ Y → ℝ
  | none => (rho p q x).2 none
  | some (Sum.inl i) => (rho p q x).1 i
  | some (Sum.inr a) => (rho p q x).2 (some a)

/-- **`rho` is an isometry** (`p² + q² = 1`). -/
theorem rho_dot (hpq : p ^ 2 + q ^ 2 = 1) (x y : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) :
    ∑ t, rhoVec p q x t * rhoVec p q y t = ∑ s, x s * y s := by
  simp only [rhoVec, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type, Fin.sum_univ_castSucc, rho, iv, iW, iU, iq, iy]
  have e : ∀ a : Fin d₂,
      (q * x (Sum.inr (Sum.inr (Sum.inl a))) + p * x (Sum.inr (Sum.inl (Fin.last m, a)))) *
        (q * y (Sum.inr (Sum.inr (Sum.inl a))) + p * y (Sum.inr (Sum.inl (Fin.last m, a)))) +
      (q * x (Sum.inr (Sum.inl (Fin.last m, a))) - p * x (Sum.inr (Sum.inr (Sum.inl a)))) *
        (q * y (Sum.inr (Sum.inl (Fin.last m, a))) - p * y (Sum.inr (Sum.inr (Sum.inl a)))) =
      x (Sum.inr (Sum.inr (Sum.inl a))) * y (Sum.inr (Sum.inr (Sum.inl a))) +
        x (Sum.inr (Sum.inl (Fin.last m, a))) * y (Sum.inr (Sum.inl (Fin.last m, a))) := by
    intro a
    linear_combination (x (Sum.inr (Sum.inr (Sum.inl a))) * y (Sum.inr (Sum.inr (Sum.inl a))) +
      x (Sum.inr (Sum.inl (Fin.last m, a))) * y (Sum.inr (Sum.inl (Fin.last m, a)))) * hpq
  have hs := Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (Fin d₂))) => e a)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linear_combination hs

/-- The matrix of `rho`. -/
noncomputable def rotMat : Matrix (RotIdx m d₂ Y)
    (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) ℝ :=
  fun t s => rhoVec p q (Pi.single s 1) t

/-- **`rotMat` is orthogonal.** -/
theorem rotMat_orth (hpq : p ^ 2 + q ^ 2 = 1) :
    (rotMat (m := m) (d₂ := d₂) (Y := Y) p q)ᵀ * rotMat (m := m) (d₂ := d₂) (Y := Y) p q = 1 := by
  ext s s'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, rotMat]
  rw [rho_dot p q hpq, Finset.sum_eq_single s]
  · by_cases h : s = s' <;> simp [h]
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro hs; exact absurd (Finset.mem_univ s) hs

theorem rotMat_orth' (hpq : p ^ 2 + q ^ 2 = 1) :
    rotMat (m := m) (d₂ := d₂) (Y := Y) p q * (rotMat (m := m) (d₂ := d₂) (Y := Y) p q)ᵀ = 1 := by
  have hcard : Fintype.card (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) =
      Fintype.card (RotIdx m d₂ Y) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_prod]
    ring
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 (rotMat_orth p q hpq)

variable (k : Type) [Field k] [Algebra ℝ k]

/-- The matrix of `rho` over `k`. -/
noncomputable def rotK : Matrix (RotIdx m d₂ Y)
    (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k :=
  (rotMat p q).map (algebraMap ℝ k)

theorem rotK_orth (hpq : p ^ 2 + q ^ 2 = 1) :
    (rotK (m := m) (d₂ := d₂) (Y := Y) p q k)ᵀ * rotK (m := m) (d₂ := d₂) (Y := Y) p q k = 1 := by
  rw [rotK, ← Matrix.transpose_map, ← Matrix.map_mul, rotMat_orth p q hpq, Matrix.map_one] <;>
    simp

theorem rotK_orth' (hpq : p ^ 2 + q ^ 2 = 1) :
    rotK (m := m) (d₂ := d₂) (Y := Y) p q k * (rotK (m := m) (d₂ := d₂) (Y := Y) p q k)ᵀ = 1 := by
  rw [rotK, ← Matrix.transpose_map, ← Matrix.map_mul, rotMat_orth' p q hpq, Matrix.map_one] <;>
    simp

variable (N : ColModel (m + 1) d₂ Y)

/-- The rotated output `g_j = Φ⁻¹ f_j` (coefficient of `t^j`) in `θ_rot`. -/
noncomputable def rotOut (j : ℕ) : MvPolynomial (RotIdx m d₂ Y) k :=
  linSub (rotK p q k)ᵀ (map (algebraMap ℝ k) (N.core.fCoef j))

/-- The rotated forcing `Φ⁻¹ T_t(L)` (coefficient of `t^j`). -/
noncomputable def rotT (L : Fin d₂ → MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k) (j : ℕ) :
    MvPolynomial (RotIdx m d₂ Y) k :=
  linSub (rotK p q k)ᵀ (N.core.Tcoef k L j)

local notation "𝔽r" =>
  FractionRing (MvPolynomial (RotIdx m d₂ Y) k)

/-- **`(11-rat)[k]` in the rotated coordinates** `θ_rot = (θ_old, v, Z')`. -/
def RotR11rat : Prop :=
  ∀ (ω : RotIdx m d₂ Y → 𝔽r) (l : Fin d₂ → k) (α : k),
    IsClosedForm ω →
    (∀ j, ω ⬝ᵥ fracGrad (algebraMap _ 𝔽r (N.rotOut p q k j)) =
      algebraMap _ 𝔽r (N.rotT p q k (lin k l α) j)) →
    l = 0 ∧ α = 0

/-- **`(12-rat)[k]` in the rotated coordinates.** -/
def RotR12rat : Prop :=
  ∀ (φ : 𝔽r) (e l : Fin d₂ → k),
    (∀ j, fieldDeriv (fracGrad (algebraMap _ 𝔽r (N.rotOut p q k j))) φ +
        algebraMap _ 𝔽r (N.rotT p q k (N.Mvec k e) j) * φ =
      algebraMap _ 𝔽r (N.rotT p q k (fun a => C (l a)) j)) →
    l = 0 ∧ φ = 0

section transport

variable (hpq : p ^ 2 + q ^ 2 = 1)
include hpq

/-- The push of the field `X^{(j)}` of `N` is the gradient of `g_j`. -/
theorem push_field (j : ℕ) :
    pushForm (rotK p q k) (rotK_orth p q k hpq) (rotK_orth' p q k hpq)
      (polyField (mapField k (N.core.field j))) =
      fracGrad (algebraMap _ _ (N.rotOut p q k j)) := by
  have : polyField (mapField k (N.core.field j)) =
      fracGrad (algebraMap _ (FractionRing (MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k))
        (map (algebraMap ℝ k) (N.core.fCoef j))) := by
    funext i
    simp [mapField, Core.field, pderiv_map]
  rw [this, pushForm_fracGrad, fracLin_symm, fracLin_algebraMap]
  rfl

/-- **The rotated `(11-rat)` gives `(11-rat)` of `N`.** -/
theorem R11rat_of_rot (h : N.RotR11rat p q k) : N.R11rat k := by
  intro ω l α hω heq
  refine h _ l α (isClosedForm_pushForm _ (rotK_orth p q k hpq) (rotK_orth' p q k hpq) hω)
    fun j => ?_
  rw [← N.push_field p q k hpq j, pushForm_dotProduct, heq j, fracLin_symm, fracLin_algebraMap]
  rfl

/-- **The rotated `(12-rat)` gives `(12-rat)` of `N`.** -/
theorem R12rat_of_rot (h : N.RotR12rat p q k) : N.R12rat k := by
  intro φ e l heq
  set Φ := fracLin (linEquiv (rotK (m := m) (d₂ := d₂) (Y := Y) p q k) (rotK_orth p q k hpq)
    (rotK_orth' p q k hpq))
  obtain ⟨hl, hφ⟩ := h (Φ.symm φ) e l fun j => by
    rw [← N.push_field p q k hpq j, fieldDeriv_pushForm]
    have := congrArg Φ.symm (heq j)
    rw [map_add, map_mul] at this
    simp only [Φ, fracLin_symm, fracLin_algebraMap] at this
    exact this
  exact ⟨hl, by simpa using hφ⟩

end transport

/-- The constant field `k(Z')` of §6.6. -/
abbrev kZ (d₂ : ℕ) (k : Type) [Field k] := FractionRing (MvPolynomial (Fin d₂) k)

/-- **The remaining step of §6.6 for (11)** (Laurent expansion in `v` over `k(θ_old, Z')`,
equations (P), lowest term and degree 0): from `FR` and `(11-rat)[k(Z')]` of the old model and
`FR` of the new one, the rotated `(11-rat)[k]` holds. -/
def PropagationStep11 : Prop :=
  N.old.core.FR → N.old.R11rat (kZ d₂ k) → N.core.FR →
    N.RotR11rat (N.c / N.D0) (N.d / N.D0) k

/-- **The remaining step of §6.6 for (12)** (`n = 2`): in addition `(12-rat)[k(Z')]` of the old
model and `(11-rat)[k]` of the new one. -/
def PropagationStep12 : Prop :=
  N.old.core.FR → N.old.R11rat (kZ d₂ k) → N.old.R12rat (kZ d₂ k) → N.core.FR →
    N.R11rat k → N.RotR12rat (N.c / N.D0) (N.d / N.D0) k

/-- **§6.6, (11)**: `(11-rat)[k]` for `m + 1` neurons, from the step `PropagationStep11`. -/
theorem R11rat_succ (hd : N.d ≠ 0) (hstep : N.PropagationStep11 k) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat (kZ d₂ k)) (hFR : N.core.FR) : N.R11rat k :=
  N.R11rat_of_rot _ _ k (N.D0_data hd).2.2 (hstep hFRo h11o hFR)

/-- **§6.6, (12)** (`n = 2`): `(12-rat)[k]` for `m + 1` neurons, from `PropagationStep12`. -/
theorem R12rat_succ (hd : N.d ≠ 0) (hstep : N.PropagationStep12 k) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat (kZ d₂ k)) (h12o : N.old.R12rat (kZ d₂ k)) (hFR : N.core.FR)
    (h11 : N.R11rat k) : N.R12rat k :=
  N.R12rat_of_rot _ _ k (N.D0_data hd).2.2 (hstep hFRo h11o h12o hFR h11)

end ColModel

end Model

end Heavy

end ConservationLaws
