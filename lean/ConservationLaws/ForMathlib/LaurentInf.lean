/-
Laurent expansion at infinity in one variable of rational functions in several variables
(blueprint `polynomial-heavy` §6.3: the coordinate `r = 1/v` and LAU-1 in `r`).

Let `𝕂 = k(X_i : i ∈ σ)` and `𝕃 = k(X_o : o ∈ Option σ)`, with `v = X none`. This file defines
`MvPolynomial.optionInf σ k : 𝕃 →+* 𝕂⸨r⸩`, the expansion in `r = 1/v` (`v ↦ r⁻¹`,
`x_i ↦ C x_i`), and proves:

* `∂_{x_i}` becomes the coefficientwise derivative (`optionInf_fracPderiv_some`);
* `v ∂_v` becomes `−r d/dr` (`optionInf_X_none_mul_fracPderiv_none`); in coefficients,
  `ι(∂_v R)_j = −(j − 1) R_{j−1}` (`coeff_optionInf_fracPderiv_none`);
* **LAU-1 at infinity** for a closed form `ω = ω_v dv + Σ ω_i dx_i`, `u = ι(ω_v)`,
  `w_i = ι(ω_i)`: each `w_{·,j}` is closed, and `∂_i u_j = −(j − 1) w_{i,j−1}`.
-/
import ConservationLaws.ForMathlib.LaurentOption

set_option linter.unusedSectionVars false

open HahnSeries LaurentSeries

namespace MvPolynomial

noncomputable section

variable (σ k : Type*) [Field k]

/-- The polynomial part of `optionInf`: `v = X none ↦ r⁻¹`, `X (some i) ↦ C (X i)`. -/
def optionInfPoly :
    MvPolynomial (Option σ) k →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  (Polynomial.eval₂RingHom (HahnSeries.C.comp
      (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))) (single (-1) 1)).comp
    (optionEquivLeft k σ).toRingEquiv.toRingHom

variable {σ k}

theorem coeff_eval₂_inv (q : Polynomial (MvPolynomial σ k)) (i : ℕ) :
    (Polynomial.eval₂ (HahnSeries.C.comp
      (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))) (single (-1) 1) q).coeff
        (-(i : ℤ)) = algebraMap _ _ (q.coeff i) := by
  rw [Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum]
  simp only [RingHom.coe_comp, Function.comp_apply, single_pow, one_pow, C_mul_eq_smul,
    HahnSeries.coeff_smul, coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ Finset.range (q.natDegree + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
      simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj, Nat.cast_inj]
      exact Ne.symm hb
    · intro h; exact absurd hi h
  · have : q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
      simp only [Finset.mem_range, not_lt] at hi; omega)
    rw [this, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
    simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj, Nat.cast_inj]
    rintro rfl; exact hi hb

theorem optionInfPoly_injective : Function.Injective (optionInfPoly σ k) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  apply (optionEquivLeft k σ).injective
  rw [map_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  have := congrArg (fun f => HahnSeries.coeff f (-(i : ℤ))) hp
  simp only [optionInfPoly, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
    HahnSeries.coeff_zero] at this
  erw [coeff_eval₂_inv] at this
  erw [Polynomial.coeff_zero]
  exact (IsFractionRing.injective (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))
    (by rw [map_zero]; exact this)

@[simp] theorem optionInfPoly_X_none : optionInfPoly σ k (X none) = single (-1) 1 := by
  simp [optionInfPoly, optionEquivLeft_X_none]

@[simp] theorem optionInfPoly_X_some (i : σ) :
    optionInfPoly σ k (X (some i)) =
      HahnSeries.C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) := by
  simp [optionInfPoly, optionEquivLeft_X_some]

@[simp] theorem optionInfPoly_C (c : k) :
    optionInfPoly σ k (C c) =
      HahnSeries.C (algebraMap k (FractionRing (MvPolynomial σ k)) c) := by
  simp [optionInfPoly, optionEquivLeft_C,
    IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)),
    algebraMap_eq]

theorem euler_C {K : Type*} [Field K] (a : K) : euler K (HahnSeries.C a) = 0 := by
  ext n
  rw [coeff_euler, HahnSeries.coeff_zero, HahnSeries.C_apply, coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

variable (σ k)

/-- The Laurent expansion `k(v, x) → k(x)⸨r⸩` at `v = ∞`, `r = 1/v`. -/
def optionInf :
    FractionRing (MvPolynomial (Option σ) k) →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  IsFractionRing.lift (optionInfPoly_injective (σ := σ) (k := k))

variable {σ k}

@[simp] theorem optionInf_algebraMap (p : MvPolynomial (Option σ) k) :
    optionInf σ k (algebraMap _ (FractionRing (MvPolynomial (Option σ) k)) p) =
      optionInfPoly σ k p :=
  IsFractionRing.lift_algebraMap _ p

/-! ### Partial derivatives -/

theorem optionInfPoly_pderiv_some (i : σ) (p : MvPolynomial (Option σ) k) :
    optionInfPoly σ k (pderiv (some i) p) =
      (fracPderiv k i).mapLaurent (optionInfPoly σ k p) := by
  refine congrFun (eq_of_leibniz_along (optionInfPoly σ k)
    (D₁ := fun p => optionInfPoly σ k (pderiv (some i) p))
    (D₂ := fun p => (fracPderiv k i).mapLaurent (optionInfPoly σ k p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; rw [map_add, map_add]
  · intro p q; rw [map_add, map_add]
  · intro c; rw [pderiv_C, map_zero]
  · intro c
    rw [optionInfPoly_C, Derivation.mapLaurent_C, Derivation.map_algebraMap, map_zero]
  · intro p q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro p q
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · rintro (_ | j)
    · rw [pderiv_X_of_ne (Option.some_ne_none i).symm, map_zero, optionInfPoly_X_none,
        Derivation.mapLaurent_single, Derivation.map_one_eq_zero, HahnSeries.single_eq_zero]
    · by_cases h : j = i
      · subst h
        rw [pderiv_X_self, map_one, optionInfPoly_X_some, Derivation.mapLaurent_C,
          fracPderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (fun e => h (Option.some_injective _ e)), map_zero,
          optionInfPoly_X_some, Derivation.mapLaurent_C, fracPderiv_X_of_ne h, map_zero]

theorem optionInfPoly_X_none_mul_pderiv_none (p : MvPolynomial (Option σ) k) :
    optionInfPoly σ k (X none * pderiv none p) = -euler _ (optionInfPoly σ k p) := by
  refine congrFun (eq_of_leibniz_along (optionInfPoly σ k)
    (D₁ := fun p => optionInfPoly σ k (X none * pderiv none p))
    (D₂ := fun p => -euler _ (optionInfPoly σ k p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; rw [map_add, mul_add, map_add]
  · intro p q; rw [map_add, map_add, neg_add]
  · intro c; rw [pderiv_C, mul_zero, map_zero]
  · intro c
    rw [optionInfPoly_C, euler_C, neg_zero]
  · intro p q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    simp only [map_add, map_mul]
    ring
  · intro p q
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  · rintro (_ | j)
    · ext n
      rw [pderiv_X_self, mul_one, optionInfPoly_X_none, HahnSeries.coeff_neg, coeff_euler,
        coeff_single]
      split_ifs with h
      · subst h; simp
      · simp
    · rw [pderiv_X_of_ne (Option.some_ne_none j), mul_zero, map_zero, optionInfPoly_X_some,
        euler_C, neg_zero]

/-- `∂_{x_i}` becomes the coefficientwise derivative. -/
theorem optionInf_fracPderiv_some (i : σ) (φ : FractionRing (MvPolynomial (Option σ) k)) :
    optionInf σ k (fracPderiv k (some i) φ) =
      (fracPderiv k i).mapLaurent (optionInf σ k φ) := by
  refine congrFun (IsFractionRing.eq_of_leibniz_along (A := MvPolynomial (Option σ) k)
    (optionInf σ k) (D₁ := fun φ => optionInf σ k (fracPderiv k (some i) φ))
    (D₂ := fun φ => (fracPderiv k i).mapLaurent (optionInf σ k φ)) ?_ ?_ ?_) φ
  · intro x y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro x y
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · intro p
    rw [fracPderiv_algebraMap, optionInf_algebraMap, optionInf_algebraMap,
      optionInfPoly_pderiv_some]

/-- `v ∂_v` becomes `−r d/dr`. -/
theorem optionInf_X_none_mul_fracPderiv_none (φ : FractionRing (MvPolynomial (Option σ) k)) :
    optionInf σ k (algebraMap (MvPolynomial (Option σ) k) _ (X none) * fracPderiv k none φ) =
      -euler _ (optionInf σ k φ) := by
  refine congrFun (IsFractionRing.eq_of_leibniz_along (A := MvPolynomial (Option σ) k)
    (optionInf σ k) (D₁ := fun φ => optionInf σ k (algebraMap (MvPolynomial (Option σ) k) _ (X none) * fracPderiv k none φ))
    (D₂ := fun φ => -euler _ (optionInf σ k φ)) ?_ ?_ ?_) φ
  · intro x y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    simp only [map_add, map_mul]
    ring
  · intro x y
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  · intro p
    rw [fracPderiv_algebraMap, ← map_mul, optionInf_algebraMap, optionInf_algebraMap,
      optionInfPoly_X_none_mul_pderiv_none]

/-- In coefficients: `ι(∂_v R)_j = −(j − 1) R_{j−1}`. -/
theorem coeff_optionInf_fracPderiv_none (φ : FractionRing (MvPolynomial (Option σ) k)) (j : ℤ) :
    (optionInf σ k (fracPderiv k none φ)).coeff j =
      -((j - 1) • (optionInf σ k φ).coeff (j - 1)) := by
  have h := optionInf_X_none_mul_fracPderiv_none φ
  rw [map_mul, optionInf_algebraMap, optionInfPoly_X_none] at h
  have h' : optionInf σ k (fracPderiv k none φ) =
      single 1 1 * -euler _ (optionInf σ k φ) := by
    rw [← h, ← mul_assoc, single_mul_single]
    norm_num
  have e : j = (j - 1) + 1 := by ring
  rw [h', e, coeff_single_mul_add, one_mul, HahnSeries.coeff_neg, coeff_euler, ← e]

theorem coeff_optionInf_fracPderiv_some (i : σ) (φ : FractionRing (MvPolynomial (Option σ) k))
    (j : ℤ) : (optionInf σ k (fracPderiv k (some i) φ)).coeff j =
      fracPderiv k i ((optionInf σ k φ).coeff j) := by
  rw [optionInf_fracPderiv_some, Derivation.coeff_mapLaurent]

/-! ### LAU-1 at infinity -/

section LAU1Inf

variable [Fintype σ] {ω : Option σ → FractionRing (MvPolynomial (Option σ) k)}

/-- (i) The coefficient forms `w_j = Σ_i ι(ω_i)_j dx_i` are closed. -/
theorem IsClosedForm.inf_coeff_closed (hω : IsClosedForm ω) (j : ℤ) (i l : σ) :
    fracPderiv k i ((optionInf σ k (ω (some l))).coeff j) =
      fracPderiv k l ((optionInf σ k (ω (some i))).coeff j) := by
  have h := congrArg (fun R => (optionInf σ k R).coeff j) (hω (some i) (some l))
  simpa only [coeff_optionInf_fracPderiv_some] using h

/-- (ii) `∂_i u_j = −(j − 1) w_{i,j−1}` with `u = ι(ω_v)`. -/
theorem IsClosedForm.inf_coeff_rel (hω : IsClosedForm ω) (j : ℤ) (i : σ) :
    fracPderiv k i ((optionInf σ k (ω none)).coeff j) =
      -((j - 1) • (optionInf σ k (ω (some i))).coeff (j - 1)) := by
  have h := congrArg (fun R => (optionInf σ k R).coeff j) (hω none (some i))
  simp only [coeff_optionInf_fracPderiv_some, coeff_optionInf_fracPderiv_none] at h
  exact h.symm

end LAU1Inf

end

end MvPolynomial
