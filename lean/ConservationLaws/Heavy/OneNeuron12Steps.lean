/-
(12) at `m = 1` (`n = 2`): Steps 1–3 of the blueprint `polynomial-heavy` §6.4 (the conclusion `l = 0`),
in the coefficient form produced by the Laurent expansion in `r = 1/v`.

The data are the Laurent coefficients `Φ_j ∈ 𝕃` of `φ`; the coefficient of `r^j` of the
hypothesis of (12-rat) is

  `Y_s Φ_j = P_s((2(j − 2) B − M) Φ_{j−2}) + 1_{j=2} P_s(l)`,  `M = 4(c/δ) D + e`.

* Step 1: `Φ_j = 0` for `j < 2` (AT at degree `k₀ + 2` forces `k₀ = 2`).
* Step 2: `Φ_2 = l·E + b₀` (AT, CONST); degree 4 is `Y_sΦ_4 = P_s(G(E))`, `G = (4E − e)Φ_2`.
  - `d₂ ≥ 2`: SK and NZ give `l = 0`;
  - `d₂ = 1`: `Φ_4 = Γ(E)` with `Γ' = G`; at degree 6 Z0 gives `Γ(E₀) = 0`, so `Γ = 0`,
    `G = 0` and `l = 0`.
The odd chain of the blueprint is not needed for `l = 0`.
-/
import ConservationLaws.Heavy.OneNeuron11Steps

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset AnVar

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

theorem pForce_add_mul (F : MvPolynomial (ιZ ⊕ ιY) k) (c : k)
    (L₁ L₂ : ιZ → MvPolynomial (AnVar ιZ ιY) k) (q : MvPolynomial (AnVar ιZ ιY) k) (s : k) :
    pForce F c (fun m => L₁ m * q + L₂ m) s = pForce F c L₁ s * q + pForce F c L₂ s := by
  simp only [pForce_eq, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring

theorem eSub0_injective {c δ : k} (hc : c ≠ 0) (hδ : δ ≠ 0) :
    Function.Injective (eSub0 (ιZ := ιZ) (ιY := ιY) c δ) := by
  let g : MvPolynomial (AnVar ιZ ιY) k →ₐ[k] MvPolynomial ιZ k :=
    aeval (Sum.elim (fun _ => 0) (Sum.elim (fun m => C (-(δ / c)) * X m) (fun _ => 0)))
  have h : g.comp (eSub0 (ιZ := ιZ) (ιY := ιY) c δ) = AlgHom.id k _ := by
    refine algHom_ext fun m => ?_
    simp only [g, eSub0, AlgHom.coe_comp, Function.comp_apply, aeval_X, map_neg, map_mul,
      aeval_C, algebraMap_eq, Sum.elim_inr, Sum.elim_inl, AlgHom.coe_id, id_eq]
    rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, ← map_mul, div_mul_div_comm, mul_comm c δ,
      div_self (mul_ne_zero hδ hc), map_one, one_mul]
  intro p q hpq
  have := congrArg g hpq
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, h] at this

variable [CharZero k]

/-- The primitive of a gradient forcing: `X_s(Γ(E)) = P_s(∇Γ(E))`. -/
theorem fracGrad_eSub_dotProduct (F : MvPolynomial (ιZ ⊕ ιY) k) {c δ : k} (hδ : δ ≠ 0)
    (Γ : MvPolynomial ιZ k) (s : k) :
    fracGrad (ι₀ (eSub (ιY := ιY) c δ Γ)) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (pForce F c (fun m => eSub c δ (pderiv m Γ)) s) := by
  rw [fracGrad_dotProduct, fieldDeriv_polyField_algebraMap, polyDeriv_apply, sum_anVar,
    pForce_eq]
  congr 1
  simp only [anField, Sum.elim_inl, Sum.elim_inr, pderiv_B_eSub, pderiv_D_eSub,
    pderiv_y_eSub, mul_zero, sum_const_zero, add_zero, one_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hcδ : C δ * C (c / δ) = (C c : MvPolynomial (AnVar ιZ ιY) k) := by
    rw [← map_mul, mul_div_cancel₀ _ hδ]
  rw [map_sub, ← hcδ]
  ring


/-- In one variable (and in fact in any number) every polynomial has a primitive in a given variable. -/
theorem exists_pderiv_eq_of_subsingleton (m₀ : ιZ)
    (g : MvPolynomial ιZ k) : ∃ Γ, pderiv m₀ Γ = g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ⟨monomial (s + Finsupp.single m₀ 1) (a / ((s m₀ : k) + 1)), ?_⟩
    rw [pderiv_monomial, add_tsub_cancel_right]
    congr 1
    simp only [Finsupp.single_eq_same, add_apply, Nat.cast_add, Nat.cast_one]
    field_simp
  | add p q hp hq =>
    obtain ⟨Γp, hΓp⟩ := hp
    obtain ⟨Γq, hΓq⟩ := hq
    exact ⟨Γp + Γq, by rw [map_add, hΓp, hΓq]⟩


section Steps

variable {F : MvPolynomial (ιZ ⊕ ιY) k} {c δ : k}
  {Φ : ℤ → FractionRing (MvPolynomial (AnVar ιZ ιY) k)} {l e : ιZ → k}

/-- The coefficient equation of (12) at `n = 2`. -/
def Eq12 (F : MvPolynomial (ιZ ⊕ ιY) k) (c δ : k) (Φ : ℤ → FractionRing (MvPolynomial (AnVar ιZ ιY) k))
    (l e : ιZ → k) : Prop :=
  ∀ (j : ℤ) (s : k), fracGrad (Φ j) ⬝ᵥ polyField (anField F 1 δ s) =
    ι₀ (pForce F c (fun m => C (2 * ((j : k) - 2)) * X (B m) -
      (C (4 * (c / δ)) * X (D m) + C (e m))) s) * Φ (j - 2) +
    if j = 2 then ι₀ (pForce F c (fun m => C (l m)) s) else 0

theorem eq12_ne (hE : Eq12 F c δ Φ l e) {j : ℤ} (hj : j ≠ 2) (s : k) :
    fracGrad (Φ j) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (pForce F c (fun m => C (2 * ((j : k) - 2)) * X (B m) -
        (C (4 * (c / δ)) * X (D m) + C (e m)) * C 1) s) * Φ (j - 2) := by
  rw [hE j s, ite_eq_right_iff.mpr (fun h => absurd h hj), add_zero]
  simp only [map_one, mul_one]

/-- Step 1: `Φ_j = 0` for `j < 2`. -/
theorem step12_low (hc : c ≠ 0) (hδ : δ ≠ 0) (hfast : Fast F) (hJ : ∃ m, shiftAt k 0 (Jg F m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    (hfin : ∃ N : ℤ, ∀ j < N, Φ j = 0) (hE : Eq12 F c δ Φ l e) : ∀ j < (2 : ℤ), Φ j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨k₀, ⟨hk₀2, hk₀⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun j => j < 2 ∧ Φ j ≠ 0)
    ⟨N, fun z hz => by by_contra h; exact hz.2 (hN z (by omega))⟩ hcon
  have hprev : Φ (k₀ - 2) = 0 := by
    by_contra h
    have := hmin _ ⟨by omega, h⟩
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ : k, algebraMap k 𝕃 κ = Φ k₀ :=
    hX.exists_eq_algebraMap fun s => by
      rw [← fracGrad_dotProduct, eq12_ne hE (by omega), hprev, mul_zero]
  have hκ0 : κ ≠ 0 := by rintro rfl; exact hk₀ (by rw [← hκ, map_zero])
  set l'' : ιZ → k := fun m => (if k₀ = 0 then l m else 0) - κ * e m with hl''
  have hpoly : ∀ s : k, pForce F c (fun m => C (2 * (k₀ : k)) * X (B m) -
      (C (4 * (c / δ)) * X (D m) + C (e m))) s * C κ +
      (if k₀ + 2 = 2 then pForce F c (fun m => C (l m)) s else 0) =
      anRhs F (affL l'' (-(κ * (4 * (c / δ)))) (2 * (k₀ : k) * κ))
        (fun m => C (-c) * affL l'' (-(κ * (4 * (c / δ)))) (2 * (k₀ : k) * κ) m) s := by
    intro s
    change _ = pForce F c _ s
    by_cases h0 : k₀ = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ← pForce_add_mul]
      congr 1
      funext m
      simp only [affL, hl'', h0, ite_true, Int.cast_zero, mul_zero, zero_mul, C_0]
      simp only [map_sub, map_mul, map_neg]
      ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_zero, ← pForce_mul_right]
      congr 1
      funext m
      simp only [affL, hl'', h0, ite_false, zero_sub]
      simp only [map_mul, map_neg, map_ofNat]
      ring
  have hid : ∀ s : k, fracGrad (Φ (k₀ + 2)) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (affL l'' (-(κ * (4 * (c / δ)))) (2 * (k₀ : k) * κ))
        (fun m => C (-c) * affL l'' (-(κ * (4 * (c / δ)))) (2 * (k₀ : k) * κ) m) s) := by
    intro s
    have hc2 : 2 * (((k₀ + 2 : ℤ) : k) - 2) = 2 * (k₀ : k) := by push_cast; ring
    rw [← hpoly s, map_add, map_mul, algebraMap_C_frac, hκ, apply_ite ι₀, map_zero,
      hE (k₀ + 2) s, add_sub_cancel_right, hc2]
  have hcb := at_coeff hfast hJ l'' _ _ (isClosedForm_fracGrad _) hid
  have : (k₀ : k) = 2 := by
    have h4 : c * κ * (2 * (k₀ : k) - 4) = 0 := by
      have : c * (2 * (k₀ : k) * κ) = κ * (4 * c) := by
        rw [hcb]; field_simp
      linear_combination this
    have := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hc hκ0)
    linear_combination this / 2
  have : k₀ = 2 := by exact_mod_cast this
  omega

/-- Step 2, degree 2: `Φ_2 = Ψ₂(E)` with `∇Ψ₂ = l` (AT and CONST). -/
theorem step12_two (hδ : δ ≠ 0) (hfast : Fast F) (hJ : ∃ m, shiftAt k 0 (Jg F m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    (hE : Eq12 F c δ Φ l e) (hlow : ∀ j < (2 : ℤ), Φ j = 0) :
    ∃ Ψ₂ : MvPolynomial ιZ k, Φ 2 = ι₀ (eSub (ιY := ιY) c δ Ψ₂) ∧ ∀ m, pderiv m Ψ₂ = C (l m) := by
  have hid2 : ∀ s : k, fracGrad (Φ 2) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (affL l 0 0) (fun m => C (-c) * affL l 0 0 m) s) := by
    intro s
    rw [hE 2 s, show (2 : ℤ) - 2 = 0 by norm_num, hlow 0 (by norm_num), mul_zero, zero_add,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    change _ = ι₀ (pForce F c _ s)
    congr 2
    funext m
    simp [affL]
  have hprim2 := at_primitive hfast hJ hδ l 0 0 (isClosedForm_fracGrad _) hid2 hX
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : k, algebraMap k 𝕃 κ₀ = Φ 2 - ι₀ (eSub (ιY := ιY) c δ (atPsiE l 0)) :=
    exists_eq_algebraMap_of_fracPderiv_eq_zero fun v => by
      rw [map_sub, ← fracGrad_apply, hprim2, fracGrad_apply, sub_self]
  refine ⟨atPsiE l 0 + C κ₀, ?_, fun m => ?_⟩
  · rw [map_add, map_add, eSub, aeval_C, ← eSub, algebraMap_eq, algebraMap_C_frac, hκ₀]
    ring
  · rw [map_add, pderiv_C, add_zero, pderiv_atPsiE, map_zero, zero_mul, add_zero]

/-- Degree 4: `Y_sΦ_4 = P_s(G(E))`, `G = (4E − e)Ψ₂(E)`. -/
theorem step12_four (hE : Eq12 F c δ Φ l e) {Ψ₂ : MvPolynomial ιZ k}
    (hΦ2 : Φ 2 = ι₀ (eSub (ιY := ιY) c δ Ψ₂)) (s : k) :
    fracGrad (Φ 4) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => eSub c δ ((C 4 * X m - C (e m)) * Ψ₂))
        (fun m => C (-c) * eSub c δ ((C 4 * X m - C (e m)) * Ψ₂)) s) := by
  rw [hE 4 s, ite_eq_right_iff.mpr (fun h => absurd h (by norm_num)), add_zero,
    show (4 : ℤ) - 2 = 2 by norm_num, hΦ2, ← map_mul, ← pForce_mul_right]
  refine congrArg ι₀ (congrArg (fun L => pForce F c L s) (funext fun m => ?_))
  simp only [map_mul, eSub, map_sub, aeval_C, aeval_X, algebraMap_eq]
  push_cast
  simp only [map_ofNat]
  ring

/-- Degree 4 for `d₂ ≥ 2`: the skew test and NZ give `l = 0`. -/
theorem step12_skew (hc : c ≠ 0) (hδ : δ ≠ 0) (hfast : Fast F)
    (hJlin : ∀ l : ιZ → k, l ≠ 0 → ∑ m, C (l m) * shiftAt k 0 (Jg F m) ≠ 0)
    {a₁ a₂ : ιZ} (ha : a₁ ≠ a₂) {Ψ₂ : MvPolynomial ιZ k} (hdΨ₂ : ∀ m, pderiv m Ψ₂ = C (l m))
    (hid4 : ∀ s : k, fracGrad (Φ 4) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => eSub c δ ((C 4 * X m - C (e m)) * Ψ₂))
        (fun m => C (-c) * eSub c δ ((C 4 * X m - C (e m)) * Ψ₂)) s)) : l = 0 := by
  have hcδ : c / δ ≠ 0 := div_ne_zero hc hδ
  have hsk := fun n => sk hfast hc hδ (fun m => (C 4 * X m - C (e m)) * Ψ₂)
    (isClosedForm_fracGrad _) hid4 n
  obtain ⟨v, hv⟩ : ∃ v : ιZ → MvPolynomial (AnVar ιZ ιY) k,
      v = fun n => C 4 * -(C (c / δ) * X (D n)) - C (e n) := ⟨_, rfl⟩
  have hdG : ∀ m n, eSub0 (ιY := ιY) c δ (pderiv m ((C 4 * X n - C (e n)) * Ψ₂)) -
      eSub0 c δ (pderiv n ((C 4 * X m - C (e m)) * Ψ₂)) = v n * C (l m) - v m * C (l n) := by
    intro m n
    subst hv
    simp only [Derivation.leibniz, hdΨ₂, smul_eq_mul, map_sub, pderiv_C,
      pderiv_X, map_add, map_mul, eSub0, aeval_C, aeval_X, algebraMap_eq]
    by_cases h : m = n
    · subst h; simp only [Pi.single_eq_same]; ring
    · simp only [Pi.single_apply, h, Ne.symm h, ite_false, map_zero, mul_zero, add_zero]
      ring
  obtain ⟨LJ, hLJ⟩ : ∃ LJ, LJ = ∑ m, C (l m) * shiftAt k 0 (Jg F m) := ⟨_, rfl⟩
  obtain ⟨VJ, hVJ⟩ : ∃ VJ, VJ = ∑ m, v m * shiftAt k 0 (Jg F m) := ⟨_, rfl⟩
  have hrel : ∀ n, v n * LJ - C (l n) * VJ = 0 := fun n => by
    have h1 : ∑ m, (v n * C (l m) - v m * C (l n)) * shiftAt k 0 (Jg F m) = 0 := by
      rw [← hsk n]
      exact sum_congr rfl fun m _ => by rw [← hdG]
    rw [hLJ, hVJ, mul_sum, mul_sum, ← sum_sub_distrib, ← h1]
    exact sum_congr rfl fun m _ => by ring
  by_contra hl
  obtain ⟨n, hn⟩ : ∃ n, l n ≠ 0 := by
    by_contra h; push Not at h; exact hl (funext h)
  obtain ⟨m, hmn⟩ : ∃ m, m ≠ n := by
    by_cases h : a₁ = n
    · exact ⟨a₂, fun e => ha (h.trans e.symm)⟩
    · exact ⟨a₁, h⟩
  have hfac : (C (l m) * v n - C (l n) * v m) * LJ = 0 := by
    linear_combination C (l m) * hrel n - C (l n) * hrel m
  have hne : C (l m) * v n - C (l n) * v m ≠ 0 := by
    intro h
    have := congrArg (pderiv (D m)) h
    have hDn : (D m : AnVar ιZ ιY) ≠ D n := by simpa using hmn
    subst hv
    simp only [map_sub, pderiv_C_mul, pderiv_C, map_neg, pderiv_X_self,
      pderiv_X_of_ne (Ne.symm hDn), mul_zero, neg_zero, sub_zero, zero_sub, mul_one,
      map_zero] at this
    have h' : C (l n * (4 * (c / δ))) = (0 : MvPolynomial (AnVar ιZ ιY) k) := by
      rw [map_mul, map_mul]; linear_combination this
    have := C_injective _ _ (h'.trans (map_zero C).symm)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hn h1
    · exact hcδ (by linear_combination h1 / 4)
  exact hJlin l hl (hLJ ▸ (mul_eq_zero.1 hfac).resolve_left hne)

/-- A primitive in `E` determines `Φ_j` up to a constant, when the forcing is a gradient. -/
theorem step12_prim (hδ : δ ≠ 0) (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    {j : ℤ} {Γ : MvPolynomial ιZ k}
    (hid : ∀ s : k, fracGrad (Φ j) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (pForce F c (fun m => eSub c δ (pderiv m Γ)) s)) :
    ∃ Ψ : MvPolynomial ιZ k, Φ j = ι₀ (eSub (ιY := ιY) c δ Ψ) ∧ ∀ m, pderiv m Ψ = pderiv m Γ := by
  have hp := (isClosedForm_fracGrad (Φ j)).eq_of_fullRank hX
    (isClosedForm_fracGrad (ι₀ (eSub (ιY := ιY) c δ Γ)))
    fun s => by rw [hid, fracGrad_eSub_dotProduct F hδ]
  obtain ⟨κ, hκ⟩ : ∃ κ : k, algebraMap k 𝕃 κ = Φ j - ι₀ (eSub (ιY := ιY) c δ Γ) :=
    exists_eq_algebraMap_of_fracPderiv_eq_zero fun v => by
      rw [map_sub, ← fracGrad_apply, hp, fracGrad_apply, sub_self]
  refine ⟨Γ + C κ, ?_, fun m => by rw [map_add, pderiv_C, add_zero]⟩
  rw [map_add, map_add, eSub, aeval_C, ← eSub, algebraMap_eq, algebraMap_C_frac, hκ]
  ring

/-- Degrees 4 and 6 for `d₂ = 1`: `l = 0` (Z0 at degree 6). -/
theorem step12_one (hc : c ≠ 0) (hδ : δ ≠ 0) (hfast : Fast F)
    (hJ : ∃ m, shiftAt k 0 (Jg F m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    (hE : Eq12 F c δ Φ l e) (m₀ : ιZ) (hall : ∀ m, m = m₀) {Ψ₂ : MvPolynomial ιZ k}
    (hdΨ₂ : ∀ m, pderiv m Ψ₂ = C (l m))
    (hid4 : ∀ s : k, fracGrad (Φ 4) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => eSub c δ ((C 4 * X m - C (e m)) * Ψ₂))
        (fun m => C (-c) * eSub c δ ((C 4 * X m - C (e m)) * Ψ₂)) s)) : l = 0 := by
  -- degree 4: `Φ_4 = Ψ₄(E)`, `∇Ψ₄ = G`
  obtain ⟨Γ₄, hΓ₄⟩ := exists_pderiv_eq_of_subsingleton m₀ ((C 4 * X m₀ - C (e m₀)) * Ψ₂)
  have hgrad4 : ∀ m, pderiv m Γ₄ = (C 4 * X m - C (e m)) * Ψ₂ := fun m => by
    rw [hall m]; exact hΓ₄
  obtain ⟨Ψ₄, hΦ4, hdΨ₄⟩ := step12_prim (Φ := Φ) (j := 4) hδ hX (Γ := Γ₄) fun s => by
    rw [hid4]; simp only [hgrad4]; rfl
  -- degree 6
  obtain ⟨Γ₆, hΓ₆⟩ := exists_pderiv_eq_of_subsingleton m₀ ((C 4 * X m₀ - C (e m₀)) * Ψ₄)
  have hgrad6 : ∀ m, pderiv m Γ₆ = (C 4 * X m - C (e m)) * Ψ₄ := fun m => by
    rw [hall m]; exact hΓ₆
  obtain ⟨Ψ₀, hΨ₀⟩ : ∃ Ψ₀ : MvPolynomial (AnVar ιZ ιY) k, Ψ₀ = C 4 * eSub c δ Ψ₄ := ⟨_, rfl⟩
  have hid6 : ∀ s : k, (fracGrad (Φ 6) - fracGrad (ι₀ (eSub (ιY := ιY) c δ Γ₆))) ⬝ᵥ
      polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => X (B m) * Ψ₀) (fun m => C (-c) * (X (B m) * Ψ₀)) s) := by
    intro s
    rw [sub_dotProduct, hE 6 s, fracGrad_eSub_dotProduct F hδ,
      ite_eq_right_iff.mpr (fun h => absurd h (by norm_num)), add_zero,
      show (6 : ℤ) - 2 = 4 by norm_num, hΦ4, ← map_mul, ← map_sub, ← pForce_mul_right]
    change ι₀ (pForce F c _ s - pForce F c _ s) = ι₀ (pForce F c _ s)
    rw [pForce_eq, pForce_eq, pForce_eq, ← mul_sub, ← sum_sub_distrib]
    refine congrArg ι₀ (congrArg _ (sum_congr rfl fun m _ => ?_))
    rw [hgrad6, hΨ₀]
    simp only [eSub, map_sub, map_mul, aeval_C, aeval_X, algebraMap_eq]
    push_cast
    simp only [map_ofNat]
    ring
  have hΨy : ∀ l', pderiv (y l') Ψ₀ = 0 := fun l' => by
    rw [hΨ₀, pderiv_C_mul, pderiv_y_eSub, mul_zero]
  have hz := z0 hfast hc hJ hΨy ((isClosedForm_fracGrad _).sub (isClosedForm_fracGrad _)) hid6
  rw [hΨ₀, map_mul, scaleZero_C', scaleZero_eSub] at hz
  have h4 : (C 4 : MvPolynomial (AnVar ιZ ιY) k) ≠ 0 := by
    rw [Ne, ← map_zero C]; intro h; have := C_injective _ _ h; norm_num at this
  have hz' : eSub0 (ιZ := ιZ) (ιY := ιY) c δ Ψ₄ = eSub0 c δ 0 := by
    rw [map_zero]; exact (mul_eq_zero.1 hz).resolve_left h4
  have hΨ4 := eSub0_injective hc hδ hz'
  have hG40 : (C 4 * X m₀ - C (e m₀)) * Ψ₂ = 0 := by rw [← hgrad4, ← hdΨ₄, hΨ4, map_zero]
  have hfac : (C 4 * X m₀ - C (e m₀) : MvPolynomial ιZ k) ≠ 0 := by
    intro h
    have := congrArg (pderiv m₀) h
    simp only [map_sub, pderiv_C_mul, pderiv_X_self, mul_one, pderiv_C, sub_zero,
      map_zero] at this
    have := C_injective _ _ (this.trans (map_zero C).symm)
    norm_num at this
  have hΨ20 : Ψ₂ = 0 := (mul_eq_zero.1 hG40).resolve_left hfac
  funext m
  have := hdΨ₂ m
  rw [hΨ20, map_zero, eq_comm] at this
  exact C_injective _ _ (this.trans (map_zero C).symm)

/-- **(12) at `m = 1`, `n = 2`, Steps 1–3** (blueprint `polynomial-heavy` §6.4): `l = 0`. -/
theorem oneNeuron12_steps (hc : c ≠ 0) (hδ : δ ≠ 0) (hfast : Fast F)
    (hJ : ∃ m, shiftAt k 0 (Jg F m) ≠ 0)
    (hJlin : ∀ l : ιZ → k, l ≠ 0 → ∑ m, C (l m) * shiftAt k 0 (Jg F m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    (hfin : ∃ N : ℤ, ∀ j < N, Φ j = 0) (hE : Eq12 F c δ Φ l e) : l = 0 := by
  have hlow := step12_low hc hδ hfast hJ hX hfin hE
  obtain ⟨Ψ₂, hΦ2, hdΨ₂⟩ := step12_two hδ hfast hJ hX hE hlow
  have hid4 := step12_four (F := F) hE hΦ2
  by_cases hsub : ∀ m n : ιZ, m = n
  · obtain ⟨m₀, -⟩ := id hJ
    exact step12_one hc hδ hfast hJ hX hE m₀ (fun m => hsub m m₀) hdΨ₂ hid4
  · push Not at hsub
    obtain ⟨a₁, a₂, ha⟩ := hsub
    exact step12_skew hc hδ hfast hJlin ha hdΨ₂ hid4

end Steps

end

end Heavy

end ConservationLaws
