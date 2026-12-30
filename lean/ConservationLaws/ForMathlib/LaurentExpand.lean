/-
Laurent coefficients of products with polynomials in the Laurent variable, and the first-order
Taylor formula for multivariate polynomials modulo the square of an ideal.

Blueprint `polynomial-heavy`, §2.8 (Laurent framework LAU) and §6.6
(the coefficient equations (P)).

* `HahnSeries.coeff_mul_eq_zero_of_vanish`: if `x` vanishes at all indices `≤ e - m` and `y` at all
  indices `< m`, then `(x * y)` has coefficient `0` at `e`.
* `MvPolynomial.optionToLaurentPoly_shape`: the expansion in `r = X none` of a polynomial
  `A + rⁿ B + rⁿ⁺¹ H` with `A, B` free of `r`.
* `MvPolynomial.coeff_optionLaurent_dotProduct_fracGrad`: for a 1-form `ω` whose Laurent
  coefficients vanish at all indices `≤ e - n`, the coefficient of `rᵉ` in
  `ω(∇(A + rⁿ B + rⁿ⁺¹ H))` is `ω'_e(∇_x A) + n ρ_{e-n+1} B` (`ρ = ω_r`, `ω'_e` the `x`-part).
* `MvPolynomial.aeval_add_sub_mem`, `MvPolynomial.aeval_add_sub_sub_mem_sq`: for `h` with values
  in an ideal `I`, `F(x + h) ≡ F(x)` mod `I` and `F(x + h) ≡ F(x) + Σ hᵢ ∂ᵢF(x)` mod `I²`.
-/
import ConservationLaws.ForMathlib.LaurentOption

set_option linter.unusedSectionVars false

open HahnSeries LaurentSeries

namespace HahnSeries

variable {R : Type*} [Ring R]

/-- If `x` vanishes at all indices `≤ e - m` and `y` at all indices `< m`, then the coefficient
of `x * y` at `e` is zero. -/
theorem coeff_mul_eq_zero_of_vanish {x y : HahnSeries ℤ R} {e m : ℤ}
    (hx : ∀ a ≤ e - m, x.coeff a = 0) (hy : ∀ b < m, y.coeff b = 0) : (x * y).coeff e = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ij.2 < m
  · rw [hy _ h, mul_zero]
  · rw [hx _ (by omega), zero_mul]

theorem coeff_mul_single_sub (x : HahnSeries ℤ R) (e n : ℤ) (r : R) :
    (x * single n r).coeff e = x.coeff (e - n) * r := by
  have := coeff_mul_single_add (x := x) (r := r) (a := e - n) (b := n)
  rwa [sub_add_cancel] at this

theorem coeff_single_mul_sub (x : HahnSeries ℤ R) (e n : ℤ) (r : R) :
    (single n r * x).coeff e = r * x.coeff (e - n) := by
  have := coeff_single_mul_add (x := x) (r := r) (a := e - n) (b := n)
  rwa [sub_add_cancel] at this

theorem coeff_mul_C' (x : HahnSeries ℤ R) (e : ℤ) (r : R) :
    (x * C r).coeff e = x.coeff e * r := by
  rw [C_apply, coeff_mul_single_sub, sub_zero]

theorem coeff_C_mul' (x : HahnSeries ℤ R) (e : ℤ) (r : R) :
    (C r * x).coeff e = r * x.coeff e := by
  rw [C_apply, coeff_single_mul_sub, sub_zero]

/-- `single n r * y` vanishes below `n + m` if `y` vanishes below `m`. -/
theorem vanish_single_mul {y : HahnSeries ℤ R} {m : ℤ} (hy : ∀ b < m, y.coeff b = 0) (n : ℤ)
    (r : R) : ∀ b < n + m, (single n r * y).coeff b = 0 := fun b hb => by
  rw [coeff_single_mul_sub, hy _ (by omega), mul_zero]

end HahnSeries

namespace LaurentSeries

variable {K : Type*} [CommRing K]

/-- The derivative lowers the vanishing order by one. -/
theorem vanish_derivativeDer {y : LaurentSeries K} {m : ℤ} (hy : ∀ b < m + 1, y.coeff b = 0) :
    ∀ b < m, (derivativeDer K y).coeff b = 0 := fun b hb => by
  rw [coeff_derivativeDer, hy _ (by omega), smul_zero]

end LaurentSeries

namespace Derivation

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- A coefficientwise derivation preserves the vanishing order. -/
theorem vanish_mapLaurent (δ : Derivation R K K) {y : LaurentSeries K} {m : ℤ}
    (hy : ∀ b < m, y.coeff b = 0) : ∀ b < m, (δ.mapLaurent y).coeff b = 0 := fun b hb => by
  rw [coeff_mapLaurent, hy _ hb, map_zero]

end Derivation

namespace MvPolynomial

noncomputable section

/-! ### First-order Taylor formula modulo an ideal -/

section Taylor

variable {R S σ : Type*} [CommSemiring R] [CommRing S] [Algebra R S] (I : Ideal S)

/-- If `h` takes values in `I`, then `F(x + h) ≡ F(x)` modulo `I`. -/
theorem aeval_add_sub_mem {x h : σ → S} (hh : ∀ i, h i ∈ I) (F : MvPolynomial σ R) :
    aeval (x + h) F - aeval x F ∈ I := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have e : aeval (x + h) (p + q) - aeval x (p + q) =
        (aeval (x + h) p - aeval x p) + (aeval (x + h) q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have e : aeval (x + h) (p * X i) - aeval x (p * X i) =
        (aeval (x + h) p - aeval x p) * x i + aeval (x + h) p * h i := by
      simp only [map_mul, aeval_X, Pi.add_apply]; ring
    rw [e]; exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hh i))

/-- **First-order Taylor formula**: if `h` takes values in `I`, then
`F(x + h) ≡ F(x) + Σᵢ hᵢ ∂ᵢF(x)` modulo `I²`. -/
theorem aeval_add_sub_sub_mem_sq [Fintype σ] [DecidableEq σ] {x h : σ → S}
    (hh : ∀ i, h i ∈ I) (F : MvPolynomial σ R) :
    aeval (x + h) F - aeval x F - ∑ i, h i * aeval x (pderiv i F) ∈ I ^ 2 := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have e : aeval (x + h) (p + q) - aeval x (p + q) - ∑ i, h i * aeval x (pderiv i (p + q)) =
        (aeval (x + h) p - aeval x p - ∑ i, h i * aeval x (pderiv i p)) +
        (aeval (x + h) q - aeval x q - ∑ i, h i * aeval x (pderiv i q)) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hX : ∀ j, aeval x (pderiv j (X i : MvPolynomial σ R)) = if i = j then 1 else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp
      · rw [pderiv_X_of_ne hij, ite_eq_right_iff.2 (fun h => absurd h hij), map_zero]
    have hs : ∑ j, h j * aeval x (pderiv j (p * X i)) =
        (∑ j, h j * aeval x (pderiv j p)) * x i + h i * aeval x p := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, mul_add,
        Finset.sum_add_distrib, hX, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_; ring
      · simp
    have e : aeval (x + h) (p * X i) - aeval x (p * X i) -
          ∑ j, h j * aeval x (pderiv j (p * X i)) =
        (aeval (x + h) p - aeval x p - ∑ j, h j * aeval x (pderiv j p)) * x i +
        (aeval (x + h) p - aeval x p) * h i := by
      rw [hs]; simp only [map_mul, aeval_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (aeval_add_sub_mem I hh p) (hh i)

end Taylor

/-! ### Laurent expansion of polynomials of the shape `A + rⁿ B + rⁿ⁺¹ H` -/

variable {σ k : Type*} [Field k]

local notation "𝕂" => FractionRing (MvPolynomial σ k)
local notation "ι" => algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))

/-- A polynomial free of `r` expands to a constant Laurent series. -/
theorem optionToLaurentPoly_rename_some (A : MvPolynomial σ k) :
    optionToLaurentPoly σ k (rename some A) = HahnSeries.C (ι A) := by
  have : (optionToLaurentPoly σ k).comp (rename (some : σ → Option σ)).toRingHom =
      HahnSeries.C.comp ι := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) 𝕂, algebraMap_eq]
    · simp
  exact RingHom.congr_fun this A

/-- Laurent series coming from polynomials have no negative terms. -/
theorem coeff_optionToLaurentPoly_of_neg (P : MvPolynomial (Option σ) k) {e : ℤ} (he : e < 0) :
    (optionToLaurentPoly σ k P).coeff e = 0 := by
  simp only [optionToLaurentPoly, RingHom.coe_comp, Function.comp_apply]
  rw [PowerSeries.coeff_coe, ite_eq_left_iff.2 (fun h => absurd he h)]

/-- The expansion of `A + rⁿ B + rⁿ⁺¹ H`. -/
theorem optionToLaurentPoly_shape (n : ℕ) (A B : MvPolynomial σ k) (H : MvPolynomial (Option σ) k) :
    optionToLaurentPoly σ k (rename some A + X none ^ n * rename some B + X none ^ (n + 1) * H) =
      HahnSeries.C (ι A) + single (n : ℤ) (ι B) +
        single ((n : ℤ) + 1) 1 * optionToLaurentPoly σ k H := by
  simp only [map_add, map_mul, map_pow, optionToLaurentPoly_X_none, single_pow,
    optionToLaurentPoly_rename_some, one_pow, nsmul_eq_mul, mul_one]
  congr 2
  rw [HahnSeries.C_apply, single_mul_single, add_zero, one_mul]

/-- The expansion of `A + rⁿ H`. -/
theorem optionToLaurentPoly_shape0 (n : ℕ) (A : MvPolynomial σ k) (H : MvPolynomial (Option σ) k) :
    optionToLaurentPoly σ k (rename some A + X none ^ n * H) =
      HahnSeries.C (ι A) + single (n : ℤ) 1 * optionToLaurentPoly σ k H := by
  simp only [map_add, map_mul, map_pow, optionToLaurentPoly_X_none, single_pow,
    optionToLaurentPoly_rename_some, one_pow, nsmul_eq_mul, mul_one]

/-- The constant term of `A + rⁿ H` (`n ≥ 1`) is `A`. -/
theorem coeff_zero_optionLaurent_shape0 {n : ℕ} (hn : 1 ≤ n) (A : MvPolynomial σ k)
    (H : MvPolynomial (Option σ) k) :
    (optionLaurent σ k (algebraMap _ (FractionRing (MvPolynomial (Option σ) k))
      (rename some A + X none ^ n * H))).coeff 0 = ι A := by
  rw [optionLaurent_algebraMap, optionToLaurentPoly_shape0, coeff_add, HahnSeries.C_apply,
    coeff_single_same, coeff_single_mul_sub, coeff_optionToLaurentPoly_of_neg _ (by omega),
    mul_zero, add_zero]

/-- The negative coefficients of a polynomial vanish. -/
theorem coeff_optionLaurent_algebraMap_of_neg (P : MvPolynomial (Option σ) k) {e : ℤ}
    (he : e < 0) :
    (optionLaurent σ k (algebraMap _ (FractionRing (MvPolynomial (Option σ) k)) P)).coeff e = 0 := by
  rw [optionLaurent_algebraMap, coeff_optionToLaurentPoly_of_neg _ he]

/-- The coefficient of `rᵉ` in `(A + rⁿ H) Φ` is `A Φ_e` when `Φ` vanishes at all indices
`≤ e - n`. -/
theorem coeff_optionLaurent_shape0_mul {n : ℕ} (A : MvPolynomial σ k) (H : MvPolynomial (Option σ) k)
    (Φ : FractionRing (MvPolynomial (Option σ) k)) (e : ℤ)
    (hΦ : ∀ a ≤ e - n, (optionLaurent σ k Φ).coeff a = 0) :
    (optionLaurent σ k (algebraMap _ (FractionRing (MvPolynomial (Option σ) k))
      (rename some A + X none ^ n * H) * Φ)).coeff e = ι A * (optionLaurent σ k Φ).coeff e := by
  rw [map_mul, optionLaurent_algebraMap, optionToLaurentPoly_shape0, add_mul, coeff_add,
    coeff_C_mul', mul_comm (single _ _ * _), coeff_mul_eq_zero_of_vanish hΦ
      (fun b hb => vanish_single_mul (m := 0) (fun b hb => coeff_optionToLaurentPoly_of_neg _ hb)
        _ _ b (by omega)), add_zero]

variable [Fintype σ] [DecidableEq σ]

/-- **The coefficient equations (P)** (blueprint `polynomial-heavy` §6.6). Let `P = A + rⁿ B + rⁿ⁺¹ H`
with `A, B` free of `r`, and let `ω` be a 1-form over `k(r, x)` whose Laurent
coefficients all vanish at the indices `≤ e - n`. Then the coefficient of `rᵉ` in `ω(∇P)` is
`Σₓ (ωₓ)_e ∂ₓA + n ρ_{e-n+1} B`, where `ρ = ω_r`. -/
theorem coeff_optionLaurent_dotProduct_fracGrad {n : ℕ}
    (ω : Option σ → FractionRing (MvPolynomial (Option σ) k)) (A B : MvPolynomial σ k)
    (H : MvPolynomial (Option σ) k) (e : ℤ)
    (hω : ∀ s, ∀ a ≤ e - n, (optionLaurent σ k (ω s)).coeff a = 0) :
    (optionLaurent σ k (ω ⬝ᵥ fracGrad (algebraMap _ (FractionRing (MvPolynomial (Option σ) k))
      (rename some A + X none ^ n * rename some B + X none ^ (n + 1) * H)))).coeff e =
      ∑ x, (optionLaurent σ k (ω (some x))).coeff e * ι (pderiv x A) +
        n * (optionLaurent σ k (ω none)).coeff (e - n + 1) * ι B := by
  set P := rename some A + X none ^ n * rename some B + X none ^ (n + 1) * H
  have hH : ∀ b < (n : ℤ) + 1 + 0,
      (single ((n : ℤ) + 1) (1 : 𝕂) * optionToLaurentPoly σ k H).coeff b = 0 :=
    vanish_single_mul (fun b hb => coeff_optionToLaurentPoly_of_neg _ hb) _ _
  rw [dotProduct, map_sum]
  simp only [HahnSeries.coeff_sum]
  rw [Fintype.sum_option, add_comm]
  congr 1
  · -- the `x`-directions
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, fracGrad_apply, optionLaurent_fracPderiv_some, optionLaurent_algebraMap,
      optionToLaurentPoly_shape, map_add, map_add, Derivation.mapLaurent_C,
      Derivation.mapLaurent_single, mul_add, mul_add, coeff_add, coeff_add, coeff_mul_C',
      coeff_mul_single_sub, hω (some x) _ le_rfl, zero_mul, add_zero,
      coeff_mul_eq_zero_of_vanish (m := (n : ℤ) + 1 + 0) (fun a ha => hω (some x) a (by omega))
        ((fracPderiv k x).vanish_mapLaurent hH), add_zero, fracPderiv_algebraMap]
  · -- the `r`-direction
    rw [map_mul, fracGrad_apply, optionLaurent_fracPderiv_none, optionLaurent_algebraMap,
      optionToLaurentPoly_shape, map_add, map_add, derivativeDer_C, zero_add,
      derivativeDer_single, mul_add, coeff_add, coeff_mul_single_sub,
      coeff_mul_eq_zero_of_vanish (m := (n : ℤ)) (fun a ha => hω none a ha)
        (vanish_derivativeDer (m := (n : ℤ)) (fun b hb => hH b (by omega))), add_zero]
    rw [show e - ((n : ℤ) - 1) = e - n + 1 by ring, zsmul_eq_mul]
    push_cast; ring

end

end MvPolynomial
