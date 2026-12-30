/-
Slope scaling: the Laurent expansion of a rational function along `B = ε v`
(blueprint `polynomial-heavy` §2.8, Lemma LAU-2).

Let `𝕂 = k(X_i : i ∈ σ)` and let `s : σ → Prop` select the *scaled* variables (the slopes `B`;
the other variables are `D, y`). This file defines the field embedding

  `slopeLaurent s : 𝕂 →+* 𝕂⸨ε⸩`,  `X_i ↦ ε X_i` if `s i`,  `X_i ↦ X_i` otherwise,

so that `ι(R) = Σ_j ε^j R_j` is the expansion of `R(εv, D, y)` in `ε` (the coefficient field is
again `𝕂`, whose scaled variables play the role of `v`). It proves (LAU-2):

* `slopeLaurent_fracPderiv_of_scaled`: `ε · ι(∂_{B_i} R) = ∂_{v_i} ι(R)` (coefficientwise);
  in coefficients, `ι(∂_{B_i} R)_j = ∂_{v_i} R_{j+1}` (`coeff_slopeLaurent_fracPderiv_of_scaled`);
* `slopeLaurent_fracPderiv_of_not_scaled`: `ι ∘ ∂_{x_i} = ∂_{x_i} ∘ ι` (coefficientwise) for the
  other variables;
* **Euler** (`slopeLaurent_euler`, `slopeLaurent_coeff_euler`):
  `Σ_{s i} v_i ∂_{v_i} R_j = j R_j`.

Construction (the blueprint's main alternative, not the alternative chart): `ι` factors as
`optionLaurent ∘ scaleFrac s`, where `scaleFrac s : k(x) → k(ε, x)` substitutes `X_i ↦ ε X_i`
for the scaled variables. Injectivity on polynomials holds because the substitution `ε ↦ 1` is
a left inverse; this replaces the blueprint's argument through the lowest homogeneous component.
The derivation identities are proved in `k(ε, x)` by the uniqueness of maps satisfying a Leibniz
rule along a ring homomorphism, and then transported by `optionLaurent`.
-/
import ConservationLaws.ForMathlib.LaurentOption

set_option linter.unusedSectionVars false

open HahnSeries LaurentSeries Finset

namespace MvPolynomial

noncomputable section

variable {σ k : Type*} [Field k] (s : σ → Prop) [DecidablePred s]

/-! ### The substitution `X_i ↦ ε X_i` -/

/-- The image of a variable under the slope substitution: `ε X_i` if `s i`, else `X_i`
(with `ε = X none`). -/
def scaleVar (i : σ) : MvPolynomial (Option σ) k :=
  if s i then X none * X (some i) else X (some i)

/-- The slope substitution on polynomials: `X_i ↦ ε X_i` for the scaled variables. -/
def scalePoly : MvPolynomial σ k →ₐ[k] MvPolynomial (Option σ) k :=
  aeval (scaleVar s)

/-- Substituting `ε = 1` undoes the slope substitution. -/
def unscalePoly : MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k :=
  aeval fun o => Option.elim o 1 X

theorem unscalePoly_comp_scalePoly :
    (unscalePoly (k := k) (σ := σ)).comp (scalePoly s) = AlgHom.id k _ := by
  refine algHom_ext fun i => ?_
  simp only [AlgHom.comp_apply, scalePoly, aeval_X, scaleVar, AlgHom.id_apply]
  split_ifs <;> simp [unscalePoly]

theorem scalePoly_injective : Function.Injective (scalePoly (k := k) s) :=
  Function.LeftInverse.injective (g := unscalePoly) fun p => by
    rw [← AlgHom.comp_apply, unscalePoly_comp_scalePoly, AlgHom.id_apply]

@[simp] theorem scalePoly_X (i : σ) : scalePoly (k := k) s (X i) = scaleVar s i := aeval_X _ _

@[simp] theorem scalePoly_C (c : k) : scalePoly (σ := σ) s (C c) = C c := aeval_C _ _

/-- The slope substitution on rational functions, `k(x) → k(ε, x)`. -/
def scaleFrac :
    FractionRing (MvPolynomial σ k) →+* FractionRing (MvPolynomial (Option σ) k) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Option σ) k)
      (FractionRing (MvPolynomial (Option σ) k))).comp (scalePoly s).toRingHom)
    ((IsFractionRing.injective _ _).comp (scalePoly_injective s))

@[simp] theorem scaleFrac_algebraMap (p : MvPolynomial σ k) :
    scaleFrac s (algebraMap _ (FractionRing (MvPolynomial σ k)) p) =
      algebraMap _ (FractionRing (MvPolynomial (Option σ) k)) (scalePoly s p) :=
  IsFractionRing.lift_algebraMap _ p

/-- **LAU-2, the map.** The expansion `ι : k(B, x) → k(v, x)⸨ε⸩` of `R(εv, x)` in `ε`. -/
def slopeLaurent :
    FractionRing (MvPolynomial σ k) →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  (optionLaurent σ k).comp (scaleFrac s)

theorem slopeLaurent_injective : Function.Injective (slopeLaurent (k := k) s) :=
  (slopeLaurent s).injective

theorem slopeLaurent_apply (R : FractionRing (MvPolynomial σ k)) :
    slopeLaurent s R = optionLaurent σ k (scaleFrac s R) := rfl

theorem slopeLaurent_X_of_scaled {i : σ} (hi : s i) :
    slopeLaurent s (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) =
      single 1 (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) := by
  rw [slopeLaurent_apply, scaleFrac_algebraMap, scalePoly_X, scaleVar, ite_eq_left hi,
    optionLaurent_algebraMap, map_mul, optionToLaurentPoly_X_none, optionToLaurentPoly_X_some]
  exact single_mul_single.trans (by rw [add_zero, one_mul])

theorem slopeLaurent_X_of_not_scaled {i : σ} (hi : ¬ s i) :
    slopeLaurent s (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) =
      HahnSeries.C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) := by
  rw [slopeLaurent_apply, scaleFrac_algebraMap, scalePoly_X, scaleVar, ite_eq_right hi,
    optionLaurent_algebraMap, optionToLaurentPoly_X_some]

/-! ### Derivations along the slope substitution -/

/-- The uniqueness principle in the form used here: two maps `k(x) → k(ε, x)` with the Leibniz
rule along `scaleFrac s` agree if they agree on polynomials. -/
theorem scaleFrac_leibniz_ext {D₁ D₂ : FractionRing (MvPolynomial σ k) →
    FractionRing (MvPolynomial (Option σ) k)}
    (h₁ : ∀ x y, D₁ (x * y) = scaleFrac s x * D₁ y + scaleFrac s y * D₁ x)
    (h₂ : ∀ x y, D₂ (x * y) = scaleFrac s x * D₂ y + scaleFrac s y * D₂ x)
    (h : ∀ p : MvPolynomial σ k, D₁ (algebraMap _ (FractionRing (MvPolynomial σ k)) p) =
      D₂ (algebraMap _ (FractionRing (MvPolynomial σ k)) p)) : D₁ = D₂ :=
  IsFractionRing.eq_of_leibniz_along (A := MvPolynomial σ k) (scaleFrac s) h₁ h₂ h

private abbrev ιo (p : MvPolynomial (Option σ) k) : FractionRing (MvPolynomial (Option σ) k) :=
  algebraMap _ _ p

theorem scalePoly_pderiv_of_scaled {i : σ} (hi : s i) (p : MvPolynomial σ k) :
    X none * scalePoly s (pderiv i p) = pderiv (some i) (scalePoly s p) := by
  classical
  refine congrFun (eq_of_leibniz_along (scalePoly s).toRingHom
    (D₁ := fun p => X none * scalePoly s (pderiv i p))
    (D₂ := fun p => pderiv (some i) (scalePoly s p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; simp only [map_add, mul_add]
  · intro p q; simp only [map_add]
  · intro c; simp
  · intro c; simp
  · intro p q
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring
  · intro p q
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · intro j
    by_cases hj : j = i
    · subst hj; simp [scaleVar, hi]
    · have : some j ≠ some i := fun e => hj (Option.some_injective _ e)
      simp only [pderiv_X_of_ne hj, map_zero, mul_zero, scalePoly_X, scaleVar]
      split_ifs <;> simp [pderiv_X_of_ne this]

theorem scalePoly_pderiv_of_not_scaled {i : σ} (hi : ¬ s i) (p : MvPolynomial σ k) :
    scalePoly s (pderiv i p) = pderiv (some i) (scalePoly s p) := by
  classical
  refine congrFun (eq_of_leibniz_along (scalePoly s).toRingHom
    (D₁ := fun p => scalePoly s (pderiv i p))
    (D₂ := fun p => pderiv (some i) (scalePoly s p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; simp only [map_add]
  · intro p q; simp only [map_add]
  · intro c; simp
  · intro c; simp
  · intro p q
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  · intro p q
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · intro j
    by_cases hj : j = i
    · subst hj; simp [scaleVar, hi]
    · have : some j ≠ some i := fun e => hj (Option.some_injective _ e)
      simp only [pderiv_X_of_ne hj, map_zero, scalePoly_X, scaleVar]
      split_ifs <;> simp [pderiv_X_of_ne this, pderiv_X_of_ne (Option.some_ne_none i).symm]

theorem scalePoly_euler [Fintype σ] (p : MvPolynomial σ k) :
    ∑ i ∈ univ.filter s, X (some i) * pderiv (some i) (scalePoly s p) =
      X none * pderiv none (scalePoly s p) := by
  classical
  refine congrFun (eq_of_leibniz_along (scalePoly s).toRingHom
    (D₁ := fun p => ∑ i ∈ univ.filter s, X (some i) * pderiv (some i) (scalePoly s p))
    (D₂ := fun p => X none * pderiv none (scalePoly s p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; simp only [map_add, mul_add, sum_add_distrib]
  · intro p q; simp only [map_add, mul_add]
  · intro c; simp
  · intro c; simp
  · intro p q
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ => by ring
  · intro p q
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring
  · intro j
    simp only [scalePoly_X, scaleVar]
    by_cases hj : s j
    · rw [ite_eq_left hj, sum_eq_single_of_mem j (by simp [hj])]
      · simp; ring
      · intro i _ hij
        have : some j ≠ some i := fun e => hij (Option.some_injective _ e).symm
        simp [pderiv_X_of_ne this, pderiv_X_of_ne (Option.some_ne_none i).symm]
    · rw [ite_eq_right hj, pderiv_X_of_ne (Option.some_ne_none j), mul_zero]
      refine sum_eq_zero fun i hi' => ?_
      have : some j ≠ some i := fun e => hj (by
        rw [Option.some_injective _ e]; exact (mem_filter.1 hi').2)
      rw [pderiv_X_of_ne this, mul_zero]

/-- `ε ∂_{B_i}` and `∂_{v_i}` agree along the slope substitution in `k(ε, x)`. -/
theorem scaleFrac_fracPderiv_of_scaled {i : σ} (hi : s i) (R : FractionRing (MvPolynomial σ k)) :
    ιo (X none) * scaleFrac s (fracPderiv k i R) = fracPderiv k (some i) (scaleFrac s R) := by
  refine congrFun (scaleFrac_leibniz_ext s
    (D₁ := fun R => ιo (X none) * scaleFrac s (fracPderiv k i R))
    (D₂ := fun R => fracPderiv k (some i) (scaleFrac s R)) ?_ ?_ ?_) R
  · intro x y
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring
  · intro x y
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
  · intro p
    simp only [fracPderiv_algebraMap, scaleFrac_algebraMap, ιo, ← map_mul,
      scalePoly_pderiv_of_scaled s hi]

theorem scaleFrac_fracPderiv_of_not_scaled {i : σ} (hi : ¬ s i)
    (R : FractionRing (MvPolynomial σ k)) :
    scaleFrac s (fracPderiv k i R) = fracPderiv k (some i) (scaleFrac s R) := by
  refine congrFun (scaleFrac_leibniz_ext s
    (D₁ := fun R => scaleFrac s (fracPderiv k i R))
    (D₂ := fun R => fracPderiv k (some i) (scaleFrac s R)) ?_ ?_ ?_) R
  · intro x y
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  · intro x y
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
  · intro p
    simp only [fracPderiv_algebraMap, scaleFrac_algebraMap, scalePoly_pderiv_of_not_scaled s hi]

theorem scaleFrac_euler [Fintype σ] (R : FractionRing (MvPolynomial σ k)) :
    ∑ i ∈ univ.filter s, ιo (X (some i)) * fracPderiv k (some i) (scaleFrac s R) =
      ιo (X none) * fracPderiv k none (scaleFrac s R) := by
  refine congrFun (scaleFrac_leibniz_ext s
    (D₁ := fun R => ∑ i ∈ univ.filter s, ιo (X (some i)) * fracPderiv k (some i) (scaleFrac s R))
    (D₂ := fun R => ιo (X none) * fracPderiv k none (scaleFrac s R)) ?_ ?_ ?_) R
  · intro x y
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ => by ring
  · intro x y
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]; ring
  · intro p
    simp only [fracPderiv_algebraMap, scaleFrac_algebraMap, ιo, ← map_mul, ← map_sum,
      scalePoly_euler s]

/-! ### LAU-2 in the Laurent expansion -/

/-- **LAU-2, scaled variables.** `ε · ι(∂_{B_i} R) = ∂_{v_i} ι(R)`, with `∂_{v_i}` acting
coefficientwise; i.e. `ι ∘ ∂_{B_i} = ε⁻¹ ∂_{v_i} ∘ ι`. -/
theorem slopeLaurent_fracPderiv_of_scaled {i : σ} (hi : s i)
    (R : FractionRing (MvPolynomial σ k)) :
    single 1 1 * slopeLaurent s (fracPderiv k i R) =
      (fracPderiv k i).mapLaurent (slopeLaurent s R) := by
  have h := congrArg (optionLaurent σ k) (scaleFrac_fracPderiv_of_scaled s hi R)
  rwa [map_mul, ιo, optionLaurent_X_none, optionLaurent_fracPderiv_some] at h

/-- **LAU-2, scaled variables, in coefficients:** `ι(∂_{B_i} R)_j = ∂_{v_i} R_{j+1}`. -/
theorem coeff_slopeLaurent_fracPderiv_of_scaled {i : σ} (hi : s i)
    (R : FractionRing (MvPolynomial σ k)) (j : ℤ) :
    (slopeLaurent s (fracPderiv k i R)).coeff j =
      fracPderiv k i ((slopeLaurent s R).coeff (j + 1)) := by
  have h := congrArg (fun f => HahnSeries.coeff f (j + 1))
    (slopeLaurent_fracPderiv_of_scaled s hi R)
  rw [coeff_single_mul_add, one_mul, Derivation.coeff_mapLaurent] at h
  exact h

/-- **LAU-2, other variables.** `ι ∘ ∂_{x_i} = ∂_{x_i} ∘ ι`, coefficientwise. -/
theorem slopeLaurent_fracPderiv_of_not_scaled {i : σ} (hi : ¬ s i)
    (R : FractionRing (MvPolynomial σ k)) :
    slopeLaurent s (fracPderiv k i R) = (fracPderiv k i).mapLaurent (slopeLaurent s R) := by
  rw [slopeLaurent_apply, scaleFrac_fracPderiv_of_not_scaled s hi, optionLaurent_fracPderiv_some,
    slopeLaurent_apply]

theorem coeff_slopeLaurent_fracPderiv_of_not_scaled {i : σ} (hi : ¬ s i)
    (R : FractionRing (MvPolynomial σ k)) (j : ℤ) :
    (slopeLaurent s (fracPderiv k i R)).coeff j = fracPderiv k i ((slopeLaurent s R).coeff j) := by
  rw [slopeLaurent_fracPderiv_of_not_scaled s hi, Derivation.coeff_mapLaurent]

/-- **LAU-2, Euler.** `Σ_{s i} v_i ∂_{v_i} ι(R) = ε ∂_ε ι(R)`. -/
theorem slopeLaurent_euler [Fintype σ] (R : FractionRing (MvPolynomial σ k)) :
    ∑ i ∈ univ.filter s,
        HahnSeries.C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) *
          (fracPderiv k i).mapLaurent (slopeLaurent s R) =
      euler _ (slopeLaurent s R) := by
  simp only [slopeLaurent_apply]
  have h := congrArg (optionLaurent σ k) (scaleFrac_euler s R)
  simp only [map_sum, map_mul, ιo, optionLaurent_X_none, optionLaurent_X_some,
    optionLaurent_fracPderiv_some, optionLaurent_fracPderiv_none] at h
  rw [h, derivativeDer_apply, ← mul_assoc, single_mul_single]
  norm_num

/-- **LAU-2, Euler, in coefficients:** `Σ_{s i} v_i ∂_{v_i} R_j = j R_j`. -/
theorem slopeLaurent_coeff_euler [Fintype σ] (R : FractionRing (MvPolynomial σ k)) (j : ℤ) :
    ∑ i ∈ univ.filter s, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i) *
        fracPderiv k i ((slopeLaurent s R).coeff j) = j • (slopeLaurent s R).coeff j := by
  have h := congrArg (fun f => HahnSeries.coeff f j) (slopeLaurent_euler s R)
  simpa only [HahnSeries.coeff_sum, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    Derivation.coeff_mapLaurent, coeff_euler] using h

/-! ### Expansions of polynomials -/

/-- Setting the scaled variables to zero: `p ↦ p(0, x)`. -/
def scaleZero : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if s i then 0 else X i

@[simp] theorem scaleZero_X (i : σ) :
    scaleZero (k := k) s (X i) = if s i then 0 else X i := aeval_X _ _

theorem scaleZero_X_of_scaled {i : σ} (hi : s i) : scaleZero (k := k) s (X i) = 0 := by
  simp [hi]

theorem scaleZero_X_of_not_scaled {i : σ} (hi : ¬ s i) : scaleZero (k := k) s (X i) = X i := by
  simp [hi]

theorem slopeLaurent_algebraMap (p : MvPolynomial σ k) :
    slopeLaurent s (algebraMap _ (FractionRing (MvPolynomial σ k)) p) =
      HahnSeries.ofPowerSeries ℤ _ ((Polynomial.map (algebraMap (MvPolynomial σ k)
        (FractionRing (MvPolynomial σ k))) (optionEquivLeft k σ (scalePoly s p)) :
          PowerSeries (FractionRing (MvPolynomial σ k)))) := by
  rw [slopeLaurent_apply, scaleFrac_algebraMap, optionLaurent_algebraMap]
  rfl

/-- The expansion of a polynomial has no negative powers of `ε`. -/
theorem coeff_slopeLaurent_algebraMap_of_neg (p : MvPolynomial σ k) {j : ℤ} (hj : j < 0) :
    (slopeLaurent s (algebraMap _ (FractionRing (MvPolynomial σ k)) p)).coeff j = 0 := by
  rw [slopeLaurent_algebraMap, PowerSeries.coeff_coe, ite_eq_left hj]

theorem coeff_optionEquivLeft_scalePoly_zero (p : MvPolynomial σ k) :
    (optionEquivLeft k σ (scalePoly s p)).coeff 0 = scaleZero s p := by
  have : (Polynomial.evalRingHom 0).comp
      ((optionEquivLeft k σ).toRingEquiv.toRingHom.comp (scalePoly s).toRingHom) =
      (scaleZero s).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [optionEquivLeft_C]
    · by_cases hi : s i
      · simp [scaleVar, hi, optionEquivLeft_X_none, optionEquivLeft_X_some]
      · simp [scaleVar, hi, optionEquivLeft_X_some]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact RingHom.congr_fun this p

/-- The constant term of the expansion of a polynomial is `p(0, x)`. -/
theorem coeff_zero_slopeLaurent_algebraMap (p : MvPolynomial σ k) :
    (slopeLaurent s (algebraMap _ (FractionRing (MvPolynomial σ k)) p)).coeff 0 =
      algebraMap _ (FractionRing (MvPolynomial σ k)) (scaleZero s p) := by
  rw [slopeLaurent_algebraMap, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe, Polynomial.coeff_map,
    coeff_optionEquivLeft_scalePoly_zero]

@[simp] theorem slopeLaurent_algebraMap_C (c : k) :
    slopeLaurent s (algebraMap k (FractionRing (MvPolynomial σ k)) c) =
      HahnSeries.C (algebraMap k (FractionRing (MvPolynomial σ k)) c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ k), slopeLaurent_apply,
    scaleFrac_algebraMap, algebraMap_eq, scalePoly_C, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, optionLaurent_algebraMap_const,
    IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)),
    algebraMap_eq]

end

end MvPolynomial
