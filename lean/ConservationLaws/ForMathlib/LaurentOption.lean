/-
Laurent expansion in one variable of rational functions in several variables
(blueprint `polynomial-heavy` §2.8, the Laurent framework LAU, and Lemma LAU-1).

Let `𝕂 = k(X_i : i ∈ σ)` and `𝕃 = k(X_o : o ∈ Option σ)`; the variable `X none` plays the role
of `r` and the `X (some i)` are the variables `x_i` of `𝕂`. This file defines:

* `MvPolynomial.optionLaurent σ k : 𝕃 →+* 𝕂⸨X⸩`, the expansion in `r = X none` with
  coefficients in `𝕂` (`r ↦ X`, `x_i ↦ C (x_i)`); it is injective, being a map of fields.
  This replaces the identification `k(r, x) = K(r) ⊆ K((r))` of the blueprint.
* `MvPolynomial.optionIncl σ k : 𝕂 →+* 𝕃`, the inclusion of the rational functions not
  involving `r`; `optionLaurent (optionIncl a) = C a`.
* the compatibility of the partial derivatives: `∂_r` becomes the termwise derivative
  (`optionLaurent_fracPderiv_none`) and `∂_{x_i}` the coefficientwise derivative
  (`optionLaurent_fracPderiv_some`).
* **Lemma LAU-1** (`IsClosedForm.laurent_coeff_closed`, `IsClosedForm.laurent_coeff_succ`,
  `IsClosedForm.laurent_coeff_eq_grad`, `IsClosedForm.laurent_log_coeff`).
-/
import ConservationLaws.ForMathlib.LaurentDeriv

set_option linter.unusedSectionVars false

open HahnSeries LaurentSeries

/-! ### Uniqueness of maps satisfying a Leibniz rule along a ring homomorphism -/

/-- Two maps `F → L` from a fraction field that satisfy the Leibniz rule along a ring hom
`E : F →+* L` into a field and agree on the image of `A` are equal. -/
theorem IsFractionRing.eq_of_leibniz_along {A F L : Type*} [CommRing A] [IsDomain A] [Field F]
    [Algebra A F]
    [IsFractionRing A F] [Field L] (E : F →+* L) {D₁ D₂ : F → L}
    (h₁ : ∀ x y, D₁ (x * y) = E x * D₁ y + E y * D₁ x)
    (h₂ : ∀ x y, D₂ (x * y) = E x * D₂ y + E y * D₂ x)
    (h : ∀ a, D₁ (algebraMap A F a) = D₂ (algebraMap A F a)) : D₁ = D₂ := by
  funext x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb' : algebraMap A F b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hEb : E (algebraMap A F b) ≠ 0 := (map_ne_zero E).2 hb'
  have key : ∀ D : F → L, (∀ x y, D (x * y) = E x * D y + E y * D x) →
      D (algebraMap A F a) = E (algebraMap A F a / algebraMap A F b) * D (algebraMap A F b) +
        E (algebraMap A F b) * D (algebraMap A F a / algebraMap A F b) := by
    intro D hD
    rw [← hD, div_mul_cancel₀ _ hb']
  have e := (key D₁ h₁).symm.trans ((h a).trans (key D₂ h₂))
  rw [h b, add_right_inj] at e
  exact mul_left_cancel₀ hEb e

/-- Two maps on polynomials that are additive, kill the constants, satisfy the Leibniz rule
along a ring hom `g`, and agree on the variables, are equal. -/
theorem MvPolynomial.eq_of_leibniz_along {τ k L : Type*} [CommRing k] [CommRing L]
    (g : MvPolynomial τ k →+* L) {D₁ D₂ : MvPolynomial τ k → L}
    (a₁ : ∀ p q, D₁ (p + q) = D₁ p + D₁ q) (a₂ : ∀ p q, D₂ (p + q) = D₂ p + D₂ q)
    (c₁ : ∀ c, D₁ (C c) = 0) (c₂ : ∀ c, D₂ (C c) = 0)
    (l₁ : ∀ p q, D₁ (p * q) = g p * D₁ q + g q * D₁ p)
    (l₂ : ∀ p q, D₂ (p * q) = g p * D₂ q + g q * D₂ p)
    (hX : ∀ i, D₁ (X i) = D₂ (X i)) : D₁ = D₂ := by
  funext p
  induction p using MvPolynomial.induction_on with
  | C c => rw [c₁, c₂]
  | add p q hp hq => rw [a₁, a₂, hp, hq]
  | mul_X p i hp => rw [l₁, l₂, hp, hX]

namespace MvPolynomial

noncomputable section

variable (σ k : Type*) [Field k]

/-- The polynomial part of `optionLaurent`: `r = X none ↦ X`, `X (some i) ↦ C (X i)`. -/
def optionToLaurentPoly :
    MvPolynomial (Option σ) k →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  (HahnSeries.ofPowerSeries ℤ (FractionRing (MvPolynomial σ k))).comp
    ((Polynomial.coeToPowerSeries.ringHom).comp
      ((Polynomial.mapRingHom
        (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).comp
        (optionEquivLeft k σ).toRingEquiv.toRingHom))

theorem optionToLaurentPoly_injective : Function.Injective (optionToLaurentPoly σ k) := by
  intro p q h
  simp only [optionToLaurentPoly, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coeToPowerSeries.ringHom_apply] at h
  have h1 := Polynomial.coe_injective _ (HahnSeries.ofPowerSeries_injective h)
  have h2 := Polynomial.map_injective _ (IsFractionRing.injective _ _) h1
  exact (optionEquivLeft k σ).injective h2

variable {σ k}

@[simp] theorem optionToLaurentPoly_X_none :
    optionToLaurentPoly σ k (X none) = single 1 1 := by
  simp [optionToLaurentPoly, optionEquivLeft_X_none, Polynomial.coeToPowerSeries.ringHom]

@[simp] theorem optionToLaurentPoly_X_some (i : σ) :
    optionToLaurentPoly σ k (X (some i)) =
      HahnSeries.C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) := by
  simp [optionToLaurentPoly, optionEquivLeft_X_some, Polynomial.coeToPowerSeries.ringHom]

@[simp] theorem optionToLaurentPoly_C (c : k) :
    optionToLaurentPoly σ k (C c) =
      HahnSeries.C (algebraMap k (FractionRing (MvPolynomial σ k)) c) := by
  simp [optionToLaurentPoly, optionEquivLeft_C, Polynomial.coeToPowerSeries.ringHom,
    IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)),
    algebraMap_eq]

variable (σ k)

/-- The Laurent expansion `k(r, x) → k(x)⸨r⸩` in the variable `r = X none`. -/
def optionLaurent :
    FractionRing (MvPolynomial (Option σ) k) →+* LaurentSeries (FractionRing (MvPolynomial σ k)) :=
  IsFractionRing.lift (optionToLaurentPoly_injective σ k)

/-- The inclusion `k(x) → k(r, x)`. -/
def optionIncl :
    FractionRing (MvPolynomial σ k) →+* FractionRing (MvPolynomial (Option σ) k) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Option σ) k)
      (FractionRing (MvPolynomial (Option σ) k))).comp (rename (some : σ → Option σ)).toRingHom)
    ((IsFractionRing.injective _ _).comp (rename_injective _ (Option.some_injective σ)))

variable {σ k}

theorem optionLaurent_injective : Function.Injective (optionLaurent σ k) :=
  (optionLaurent σ k).injective

@[simp] theorem optionLaurent_algebraMap (p : MvPolynomial (Option σ) k) :
    optionLaurent σ k (algebraMap _ (FractionRing (MvPolynomial (Option σ) k)) p) =
      optionToLaurentPoly σ k p :=
  IsFractionRing.lift_algebraMap _ p

theorem optionLaurent_X_none :
    optionLaurent σ k (algebraMap (MvPolynomial (Option σ) k)
      (FractionRing (MvPolynomial (Option σ) k)) (X none)) =
      single 1 1 := by simp

theorem optionLaurent_X_some (i : σ) :
    optionLaurent σ k (algebraMap (MvPolynomial (Option σ) k)
      (FractionRing (MvPolynomial (Option σ) k)) (X (some i))) =
      HahnSeries.C (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) := by
  simp

@[simp] theorem optionLaurent_algebraMap_const (c : k) :
    optionLaurent σ k (algebraMap k (FractionRing (MvPolynomial (Option σ) k)) c) =
      HahnSeries.C (algebraMap k (FractionRing (MvPolynomial σ k)) c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Option σ) k), optionLaurent_algebraMap,
    algebraMap_eq, optionToLaurentPoly_C]

@[simp] theorem optionIncl_algebraMap (p : MvPolynomial σ k) :
    optionIncl σ k (algebraMap _ (FractionRing (MvPolynomial σ k)) p) =
      algebraMap _ (FractionRing (MvPolynomial (Option σ) k)) (rename some p) :=
  IsFractionRing.lift_algebraMap _ p

@[simp] theorem optionLaurent_optionIncl (a : FractionRing (MvPolynomial σ k)) :
    optionLaurent σ k (optionIncl σ k a) = HahnSeries.C a := by
  have : (optionLaurent σ k).comp (optionIncl σ k) = HahnSeries.C := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial σ k)) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)),
        algebraMap_eq]
    · simp
  exact RingHom.congr_fun this a

/-! ### Partial derivatives and the Laurent expansion -/

theorem optionToLaurentPoly_pderiv_none (p : MvPolynomial (Option σ) k) :
    optionToLaurentPoly σ k (pderiv none p) =
      derivativeDer (FractionRing (MvPolynomial σ k)) (optionToLaurentPoly σ k p) := by
  refine congrFun (eq_of_leibniz_along (optionToLaurentPoly σ k)
    (D₁ := fun p => optionToLaurentPoly σ k (pderiv none p))
    (D₂ := fun p => derivativeDer _ (optionToLaurentPoly σ k p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; rw [map_add, map_add]
  · intro p q; rw [map_add, map_add]
  · intro c; rw [pderiv_C, map_zero]
  · intro c; rw [optionToLaurentPoly_C, derivativeDer_C]
  · intro p q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro p q
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · rintro (_ | i)
    · rw [pderiv_X_self, map_one, optionToLaurentPoly_X_none, derivativeDer_single_one_one]
    · rw [pderiv_X_of_ne (Option.some_ne_none i), map_zero, optionToLaurentPoly_X_some,
        derivativeDer_C]

theorem optionToLaurentPoly_pderiv_some (i : σ) (p : MvPolynomial (Option σ) k) :
    optionToLaurentPoly σ k (pderiv (some i) p) =
      (fracPderiv k i).mapLaurent (optionToLaurentPoly σ k p) := by
  refine congrFun (eq_of_leibniz_along (optionToLaurentPoly σ k)
    (D₁ := fun p => optionToLaurentPoly σ k (pderiv (some i) p))
    (D₂ := fun p => (fracPderiv k i).mapLaurent (optionToLaurentPoly σ k p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; rw [map_add, map_add]
  · intro p q; rw [map_add, map_add]
  · intro c; rw [pderiv_C, map_zero]
  · intro c
    rw [optionToLaurentPoly_C, Derivation.mapLaurent_C, Derivation.map_algebraMap, map_zero]
  · intro p q
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro p q
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · rintro (_ | j)
    · rw [pderiv_X_of_ne (Option.some_ne_none i).symm, map_zero, optionToLaurentPoly_X_none,
        Derivation.mapLaurent_single, Derivation.map_one_eq_zero, HahnSeries.single_eq_zero]
    · by_cases h : j = i
      · subst h
        rw [pderiv_X_self, map_one, optionToLaurentPoly_X_some, Derivation.mapLaurent_C,
          fracPderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (fun e => h (Option.some_injective _ e)), map_zero,
          optionToLaurentPoly_X_some, Derivation.mapLaurent_C, fracPderiv_X_of_ne h, map_zero]

/-- `∂_r` becomes the termwise derivative. -/
theorem optionLaurent_fracPderiv_none (φ : FractionRing (MvPolynomial (Option σ) k)) :
    optionLaurent σ k (fracPderiv k none φ) =
      derivativeDer (FractionRing (MvPolynomial σ k)) (optionLaurent σ k φ) := by
  refine congrFun (IsFractionRing.eq_of_leibniz_along (A := MvPolynomial (Option σ) k)
    (optionLaurent σ k) (D₁ := fun φ => optionLaurent σ k (fracPderiv k none φ))
    (D₂ := fun φ => derivativeDer _ (optionLaurent σ k φ)) ?_ ?_ ?_) φ
  · intro x y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro x y
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · intro p
    rw [fracPderiv_algebraMap, optionLaurent_algebraMap, optionLaurent_algebraMap,
      optionToLaurentPoly_pderiv_none]

/-- `∂_{x_i}` becomes the coefficientwise derivative `∂_i`. -/
theorem optionLaurent_fracPderiv_some (i : σ) (φ : FractionRing (MvPolynomial (Option σ) k)) :
    optionLaurent σ k (fracPderiv k (some i) φ) =
      (fracPderiv k i).mapLaurent (optionLaurent σ k φ) := by
  refine congrFun (IsFractionRing.eq_of_leibniz_along (A := MvPolynomial (Option σ) k)
    (optionLaurent σ k) (D₁ := fun φ => optionLaurent σ k (fracPderiv k (some i) φ))
    (D₂ := fun φ => (fracPderiv k i).mapLaurent (optionLaurent σ k φ)) ?_ ?_ ?_) φ
  · intro x y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  · intro x y
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  · intro p
    rw [fracPderiv_algebraMap, optionLaurent_algebraMap, optionLaurent_algebraMap,
      optionToLaurentPoly_pderiv_some]

@[simp] theorem coeff_optionLaurent_fracPderiv_none (φ : FractionRing (MvPolynomial (Option σ) k))
    (j : ℤ) : (optionLaurent σ k (fracPderiv k none φ)).coeff j =
      (j + 1) • (optionLaurent σ k φ).coeff (j + 1) := by
  rw [optionLaurent_fracPderiv_none, coeff_derivativeDer]

@[simp] theorem coeff_optionLaurent_fracPderiv_some (i : σ)
    (φ : FractionRing (MvPolynomial (Option σ) k)) (j : ℤ) :
    (optionLaurent σ k (fracPderiv k (some i) φ)).coeff j =
      fracPderiv k i ((optionLaurent σ k φ).coeff j) := by
  rw [optionLaurent_fracPderiv_some, Derivation.coeff_mapLaurent]

@[simp] theorem fracPderiv_none_optionIncl (a : FractionRing (MvPolynomial σ k)) :
    fracPderiv k none (optionIncl σ k a) = 0 := by
  apply optionLaurent_injective
  rw [optionLaurent_fracPderiv_none, optionLaurent_optionIncl, derivativeDer_C, map_zero]

@[simp] theorem fracPderiv_some_optionIncl (i : σ) (a : FractionRing (MvPolynomial σ k)) :
    fracPderiv k (some i) (optionIncl σ k a) = optionIncl σ k (fracPderiv k i a) := by
  apply optionLaurent_injective
  rw [optionLaurent_fracPderiv_some, optionLaurent_optionIncl, optionLaurent_optionIncl,
    Derivation.mapLaurent_C]

/-! ### Lemma LAU-1: the Laurent coefficients of a closed form -/

section LAU1

variable [Fintype σ] {ω : Option σ → FractionRing (MvPolynomial (Option σ) k)}

/-- **Lemma LAU-1 (i)** (blueprint `polynomial-heavy` §2.8). For a closed form
`ω = ρ dr + ∑ ωᵢ dxᵢ` over `k(r, x)`, each Laurent coefficient `ω'_j = ((ωᵢ)_j)ᵢ` in `r` is a
closed form over `k(x)`. -/
theorem IsClosedForm.laurent_coeff_closed (hω : IsClosedForm ω) (j : ℤ) :
    IsClosedForm fun i => (optionLaurent σ k (ω (some i))).coeff j := fun i l => by
  have := congrArg (fun f => (optionLaurent σ k f).coeff j) (hω (some i) (some l))
  simpa only [coeff_optionLaurent_fracPderiv_some] using this

/-- **Lemma LAU-1 (ii)**: `(j + 1) ω'_{j+1} = d_x ρ_j`. -/
theorem IsClosedForm.laurent_coeff_succ (hω : IsClosedForm ω) (i : σ) (j : ℤ) :
    (j + 1) • (optionLaurent σ k (ω (some i))).coeff (j + 1) =
      fracPderiv k i ((optionLaurent σ k (ω none)).coeff j) := by
  have := congrArg (fun f => (optionLaurent σ k f).coeff j) (hω (some i) none)
  simp only [coeff_optionLaurent_fracPderiv_some, coeff_optionLaurent_fracPderiv_none] at this
  exact this.symm

/-- **Lemma LAU-1 (iv)**: the log coefficient `λ = ρ_{-1}` is a constant. -/
theorem IsClosedForm.laurent_log_coeff [CharZero k] (hω : IsClosedForm ω) :
    ∃ c : k, algebraMap k _ c = (optionLaurent σ k (ω none)).coeff (-1) :=
  exists_eq_algebraMap_of_fracPderiv_eq_zero fun i => by
    rw [← hω.laurent_coeff_succ i (-1)]; simp

/-- **Lemma LAU-1**, the primitives: for `j ≠ 0`, `ω'_j = d_x φ_j` with `φ_j = ρ_{j-1} / j`. -/
theorem IsClosedForm.laurent_coeff_eq_grad [CharZero k] (hω : IsClosedForm ω) {j : ℤ}
    (hj : j ≠ 0) :
    (fun i => (optionLaurent σ k (ω (some i))).coeff j) =
      fracGrad ((optionLaurent σ k (ω none)).coeff (j - 1) /
        (j : FractionRing (MvPolynomial σ k))) := by
  funext i
  have h := hω.laurent_coeff_succ i (j - 1)
  rw [sub_add_cancel, zsmul_eq_mul] at h
  have hj' : (j : FractionRing (MvPolynomial σ k)) ≠ 0 := by exact_mod_cast hj
  rw [fracGrad_apply, Derivation.leibniz_div_const _ _ _ (Derivation.map_intCast _ j), ← h,
    smul_eq_mul, inv_mul_cancel_left₀ hj']

end LAU1

end

end MvPolynomial
