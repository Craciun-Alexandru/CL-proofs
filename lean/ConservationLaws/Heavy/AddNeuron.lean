/-
Adding a neuron (§6.5): `FR` of the column model with `m + 1` neurons.

Blueprint `polynomial-heavy`, §6.5 ("Adding a neuron: full rank"); paper
`appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

**The new model as the old one with extra parameters.** For the column model `N` with `m + 1`
neurons (`Z = d U + Σ_{i ≤ m+1} Wᵢ (c + vᵢ^n t)`) let `D₀ = √(c² + d²)`, `p = c / D₀`,
`q = d / D₀` and let `N.old` be the column model with `m` neurons, the same `n, c, F` and column
coefficient `D₀`. The orthogonal change of coordinates `rho` (`rhoEquiv`)

  `U_old = q U + p W_{m+1}`,  `Z' = q W_{m+1} − p U`,  `v = v_{m+1}`, the rest unchanged,

identifies the parameters of `N` with those of `N.old` plus `(v, Z') ∈ ℝ^{Option (Fin d₂)}`,
and `Z_N = Z_old(U_old) + t v^n (p U_old + q Z')`. Since `rho` is orthogonal it carries the
gradient fields of `N` to the rotated system `rotSys` (`rho_grad`), so `lieDim_eq_of_equiv`
moves full rank from `rotSys` (`AddNeuronLimit`) to `N`.

Main results: `FR_succ_of_R11lift` (`n > 2`), `FR_succ_of_R12lift` (`n = 2`), and the forms
with the hypotheses of the blueprint (`FR_succ_of_R11loc`, `FR_succ_of_R12rat`).
Not covered: the new model without column (`d = 0`, `noColCore`).
-/
import ConservationLaws.Heavy.AddNeuronLimit
import ConservationLaws.Heavy.Lift12

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial Finset Module
open scoped ContDiff

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The old model of §6.5: `m` neurons, the same `n, c, F`, column coefficient `D₀`. -/
def withD (N : ColModel (m + 1) d₂ Y) (D₀ : ℝ) : ColModel m d₂ Y where
  n := N.n
  c := N.c
  d := D₀
  F := N.F

/-- `D₀ = √(c² + d²)`. -/
noncomputable def D0 (N : ColModel (m + 1) d₂ Y) : ℝ := Real.sqrt (N.c ^ 2 + N.d ^ 2)

/-- The old model `M_h(m, D₀)` of the induction step. -/
noncomputable def old (N : ColModel (m + 1) d₂ Y) : ColModel m d₂ Y := N.withD N.D0

variable (p q : ℝ)

/-- The rotation `rho`: `U_old = q U + p W_{m+1}`, `v = v_{m+1}`, `Z' = q W_{m+1} − p U`. -/
def rho (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) :=
  (fun i => match i with
    | Sum.inl i => x (iv i.castSucc)
    | Sum.inr (Sum.inl (i, a)) => x (iW i.castSucc a)
    | Sum.inr (Sum.inr (Sum.inl a)) => q * x (iU a) + p * x (iW (Fin.last m) a)
    | Sum.inr (Sum.inr (Sum.inr y)) => x (iy y),
   fun o => match o with
    | none => x (iv (Fin.last m))
    | some a => q * x (iW (Fin.last m) a) - p * x (iU a))

/-- The inverse rotation. -/
def rhoInv (P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :
    Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ
  | Sum.inl i => Fin.lastCases (P.2 none) (fun i => P.1 (iv i)) i
  | Sum.inr (Sum.inl (i, a)) =>
      Fin.lastCases (p * P.1 (iU a) + q * P.2 (some a)) (fun i => P.1 (iW i a)) i
  | Sum.inr (Sum.inr (Sum.inl a)) => q * P.1 (iU a) - p * P.2 (some a)
  | Sum.inr (Sum.inr (Sum.inr y)) => P.1 (iy y)

/-- `rho` as a continuous linear equivalence (`p² + q² = 1`). -/
noncomputable def rhoEquiv (hpq : p ^ 2 + q ^ 2 = 1) :
    (Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) ≃L[ℝ]
      ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rho p q
      invFun := rhoInv p q
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · funext i; rcases i with i | ⟨i, a⟩ | a | y <;> simp [rho]; ring
        · funext o; cases o <;> simp [rho]; ring
      map_smul' := fun c x => by
        refine Prod.ext ?_ ?_
        · funext i; rcases i with i | ⟨i, a⟩ | a | y <;> simp [rho]; ring
        · funext o; cases o <;> simp [rho]; ring
      left_inv := fun x => by
        funext i
        rcases i with i | ⟨i, a⟩ | a | y
        · induction i using Fin.lastCases <;> simp [rhoInv, rho, iv]
        · induction i using Fin.lastCases
          · simp [rhoInv, rho, iW, iU, iq]; linear_combination x (Sum.inr (Sum.inl (Fin.last m, a))) * hpq
          · simp [rhoInv, rho, iW]
        · simp [rhoInv, rho, iW, iU, iq]; linear_combination x (Sum.inr (Sum.inr (Sum.inl a))) * hpq
        · simp [rhoInv, rho, iy, iq]
      right_inv := fun P => by
        refine Prod.ext ?_ ?_
        · funext i
          rcases i with i | ⟨i, a⟩ | a | y
          · simp [rhoInv, rho, iv]
          · simp [rhoInv, rho, iW]
          · simp [rhoInv, rho, iW, iU, iq]; linear_combination P.1 (Sum.inr (Sum.inr (Sum.inl a))) * hpq
          · simp [rhoInv, rho, iy, iq]
        · funext o
          cases o with
          | none => simp [rhoInv, rho, iv]
          | some a =>
            simp [rhoInv, rho, iW, iU, iq]; linear_combination P.2 (some a) * hpq }

section rot

variable (N : ColModel (m + 1) d₂ Y) (D₀ : ℝ) (hp : D₀ * p = N.c) (hq : D₀ * q = N.d)
  (hpq : p ^ 2 + q ^ 2 = 1)
include hp hq hpq

/-- `Z_N = Z_old(U_old) + t v^n (p U_old + q Z')`. -/
theorem Zv_rho (t : ℝ) (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) (a : Fin d₂) :
    N.Zv t x a = (N.withD D₀).Zv t (rho p q x).1 a +
      (N.withD D₀).shift p q t (rho p q x).1 ((rho p q x).2 none)
        (fun a => (rho p q x).2 (some a)) a := by
  simp only [Zv, shift, Lv, rho, withD, Fin.sum_univ_castSucc, iW, iv, iU, iq]
  linear_combination (-x (Sum.inr (Sum.inr (Sum.inl a)))) * hq +
    (-x (Sum.inr (Sum.inl (Fin.last m, a)))) * hp +
    (-(t * x (Sum.inl (Fin.last m)) ^ N.n * x (Sum.inr (Sum.inl (Fin.last m, a))))) * hpq

/-- `J` of the new model is `J` of the old one at `Z_old + Λ`. -/
theorem J_rho (t : ℝ) (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) (b : Fin d₂ ⊕ Y) :
    (N.withD D₀).J t (rho p q x).1 ((N.withD D₀).shift p q t (rho p q x).1 ((rho p q x).2 none)
      (fun a => (rho p q x).2 (some a))) b = N.J t x 0 b := by
  unfold J
  congr 2
  funext b'
  cases b' with
  | inl a => simp [N.Zv_rho p q D₀ hp hq hpq t x a]
  | inr y => simp [rho, iy, iq]

/-- **The rotation carries the gradient fields of `N` to the rotated system.** -/
theorem rho_grad (t : ℝ) (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ) :
    rho p q (N.grad t x 0) = (N.withD D₀).rotSys p q t (rho p q x) := by
  have hJ := N.J_rho p q D₀ hp hq hpq t x
  refine Prod.ext ?_ ?_
  · funext i
    rcases i with i | ⟨i, a⟩ | a | y
    · simp only [rotSys, rotOld, grad, hJ]
      simp [rho, grad, iv, iW, withD]
    · simp only [rotSys, rotOld, grad, hJ]
      simp [rho, grad, iv, iW, withD]
    · simp only [rotSys, rotOld, grad, hJ]
      simp only [rho, grad, iv, iW, iU, iq, withD]
      linear_combination (-(N.J t x 0 (Sum.inl a) * q)) * hq +
        (-(N.J t x 0 (Sum.inl a) * p)) * hp + (N.J t x 0 (Sum.inl a) * D₀) * hpq
    · simp only [rotSys, rotOld, grad, hJ]
      simp [rho, grad, iy, iq]
  · funext o
    cases o with
    | none =>
      simp only [rotSys, rotVert, JL, hJ]
      simp only [rho, grad, iv, iW, iU, iq, withD, Lv]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      linear_combination (-(N.n * x (Sum.inl (Fin.last m)) ^ (N.n - 1) * t *
        N.J t x 0 (Sum.inl a) * x (Sum.inr (Sum.inl (Fin.last m, a))))) * hpq
    | some a =>
      simp only [rotSys, rotVert, hJ]
      simp only [rho, grad, iv, iW, iU, iq, withD]
      linear_combination (-(N.J t x 0 (Sum.inl a) * q)) * hp + (N.J t x 0 (Sum.inl a) * p) * hq

end rot

theorem card_succ : Fintype.card (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) =
    Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
  simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Full rank moves from the rotated system to the new model** (orthogonal `rho`). -/
theorem FR_of_rotFull (N : ColModel (m + 1) d₂ Y) (D₀ : ℝ) (hp : D₀ * p = N.c)
    (hq : D₀ * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
    (h : ∃ P, lieDim ((N.withD D₀).rotSys p q) P =
      Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1) : N.core.FR := by
  obtain ⟨P, hP⟩ := h
  refine ⟨(rhoEquiv p q hpq).symm P, ?_⟩
  have e1 : lieDim (fun j : ℕ => polyEval (N.core.field j)) ((rhoEquiv p q hpq).symm P) =
      lieDim (fun t : ℝ => polyEval (atField (N.core.subst N.core.F) t))
        ((rhoEquiv p q hpq).symm P) :=
    (lieDim_atField_eq _ _).symm
  have hrel : ∀ (t : ℝ) (x : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → ℝ),
      rhoEquiv p q hpq (polyEval (atField (N.core.subst N.core.F) t) x) =
        (N.withD D₀).rotSys p q t (rhoEquiv p q hpq x + 0) := by
    intro t x
    rw [add_zero, polyEval_atField]
    exact N.rho_grad p q D₀ hp hq hpq t x
  have e2 := lieDim_eq_of_equiv (rhoEquiv p q hpq) 0
    (B := fun t : ℝ => polyEval (atField (N.core.subst N.core.F) t))
    (B' := (N.withD D₀).rotSys p q) (fun t => contDiff_polyEval _)
    (fun t => (N.withD D₀).contDiff_rotSys p q t) hrel ((rhoEquiv p q hpq).symm P)
  rw [add_zero, ContinuousLinearEquiv.apply_symm_apply, hP] at e2
  rw [e1, ← e2, card_succ]

section succ

variable (N : ColModel (m + 1) d₂ Y)

theorem D0_pos (hd : N.d ≠ 0) : 0 < N.D0 :=
  Real.sqrt_pos.2 (by positivity)

theorem D0_data (hd : N.d ≠ 0) :
    N.D0 * (N.c / N.D0) = N.c ∧ N.D0 * (N.d / N.D0) = N.d ∧
      (N.c / N.D0) ^ 2 + (N.d / N.D0) ^ 2 = 1 := by
  have h0 := (N.D0_pos hd).ne'
  have hsq : N.D0 ^ 2 = N.c ^ 2 + N.d ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨by field_simp, by field_simp, ?_⟩
  rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 h0)]

/-- **§6.5, `n > 2`**: `FR` of the model with `m + 1` neurons from `(11-lift)` of the model
`N.old` with `m` neurons and column coefficient `D₀ = √(c² + d²)` (`c, d ≠ 0`). -/
theorem FR_succ_of_R11lift (hn : 2 < N.n) (hc : N.c ≠ 0) (hd : N.d ≠ 0) (h : N.old.R11lift) :
    N.core.FR := by
  obtain ⟨hp, hq, hpq⟩ := N.D0_data hd
  have h0 := (N.D0_pos hd).ne'
  exact FR_of_rotFull _ _ N N.D0 hp hq hpq (N.old.rotFull_of_R11lift _ _ hn
    (div_ne_zero hc h0) (div_ne_zero hd h0) h)

/-- **§6.5, `n = 2`**: `FR` of the model with `m + 1` neurons from `(12-lift)[0]` of `N.old`
(`d ≠ 0`). -/
theorem FR_succ_of_R12lift (hn : N.n = 2) (hd : N.d ≠ 0) (h : N.old.R12lift 0) :
    N.core.FR := by
  obtain ⟨hp, hq, hpq⟩ := N.D0_data hd
  have h0 := (N.D0_pos hd).ne'
  exact FR_of_rotFull _ _ N N.D0 hp hq hpq (N.old.rotFull_of_R12lift _ _ hn rfl
    (div_ne_zero hd h0) h)

/-- **§6.5, `n > 2`, with the hypotheses of the blueprint**: `FR` and `(11-loc)` of the old
model give `FR` of the new one. -/
theorem FR_succ_of_R11loc (hn : 2 < N.n) (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hFR : N.old.core.FR)
    (h11 : N.old.R11loc) : N.core.FR :=
  N.FR_succ_of_R11lift hn hc hd (N.old.R11lift_of hFR h11)

/-- **§6.5, `n = 2`, with the hypotheses of the blueprint**: `FR`, `(11-loc)` and
`(12-rat)[ℝ]` of the old model give `FR` of the new one (via Lemma (12-forms)(b)). -/
theorem FR_succ_of_R12rat (hn : N.n = 2) (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hFR : N.old.core.FR)
    (h11 : N.old.R11loc) (h12 : N.old.R12rat ℝ) : N.core.FR :=
  N.FR_succ_of_R12lift hn hd
    (N.old.R12lift_of hFR h11 h12 hc (N.D0_pos hd).ne' 0)

end succ

end ColModel

end Model

end Heavy

end ConservationLaws
