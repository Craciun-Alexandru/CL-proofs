/-
Derivations of Laurent series (blueprint `polynomial-heavy` §2.8, the Laurent framework LAU).

* `LaurentSeries.coeffDerivation Φ hΦ`: for linear maps `Φ n : K → K` with
  `Φ (i + j) (a * b) = Φ i a * b + a * Φ j b`, the map `∑ aₙ Xⁿ ↦ ∑ Φ n (aₙ) Xⁿ` is a derivation.
  Special cases:
  - `Derivation.mapLaurent δ`: a derivation `δ` of `K` acting coefficientwise;
  - `LaurentSeries.euler K`: the Euler derivation `X d/dX` (`aₙ ↦ n aₙ`).
* `LaurentSeries.derivativeDer K`: the termwise derivative `d/dX` as a derivation; it agrees with
  Mathlib's linear map `LaurentSeries.derivative K` (`derivativeDer_eq_derivative`).
* `d/dX` commutes with every coefficientwise derivation (`derivativeDer_mapLaurent_comm`), and the
  coefficientwise extensions of two commuting derivations commute (`mapLaurent_comm`).
-/
import ConservationLaws.ForMathlib.ClosedForm
import Mathlib.RingTheory.LaurentSeries

set_option linter.unusedSectionVars false

open HahnSeries

noncomputable section

namespace LaurentSeries

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- The algebra map `R → K⸨X⸩` (which Mathlib routes through `PowerSeries K`) is
`C ∘ algebraMap`. -/
theorem algebraMap_eq_C (r : R) :
    algebraMap R (LaurentSeries K) r = HahnSeries.C (algebraMap R K r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, ofPowerSeries_C]

/-- The coefficientwise map `∑ aₙ Xⁿ ↦ ∑ Φ n (aₙ) Xⁿ`. -/
def coeffMap (Φ : ℤ → K →ₗ[R] K) (f : LaurentSeries K) : LaurentSeries K where
  coeff n := Φ n (f.coeff n)
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h; exact hn (by simp [h])

@[simp] theorem coeff_coeffMap (Φ : ℤ → K →ₗ[R] K) (f : LaurentSeries K) (n : ℤ) :
    (coeffMap Φ f).coeff n = Φ n (f.coeff n) := rfl

theorem support_coeffMap_subset (Φ : ℤ → K →ₗ[R] K) (f : LaurentSeries K) :
    (coeffMap Φ f).support ⊆ f.support := fun n hn => by
  simp only [mem_support, coeff_coeffMap, ne_eq] at hn ⊢
  intro h; exact hn (by simp [h])

/-- `coeffMap` as a linear map. -/
def coeffMapₗ (Φ : ℤ → K →ₗ[R] K) : LaurentSeries K →ₗ[R] LaurentSeries K where
  toFun := coeffMap Φ
  map_add' f g := by ext n; simp
  map_smul' r f := by ext n; simp

theorem coeffMap_mul (Φ : ℤ → K →ₗ[R] K)
    (hΦ : ∀ i j a b, Φ (i + j) (a * b) = Φ i a * b + a * Φ j b) (f g : LaurentSeries K) :
    coeffMap Φ (f * g) = f * coeffMap Φ g + g * coeffMap Φ f := by
  ext n
  rw [coeff_coeffMap, coeff_add, coeff_mul, map_sum,
    coeff_mul_right' (y := coeffMap Φ g) g.isPWO_support (support_coeffMap_subset Φ g),
    mul_comm g, coeff_mul_left' (x := coeffMap Φ f) f.isPWO_support
      (support_coeffMap_subset Φ f), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← hij.2.2, hΦ]
  simp only [coeff_coeffMap]; ring

/-- A coefficientwise map that satisfies a graded Leibniz rule is a derivation. -/
def coeffDerivation (Φ : ℤ → K →ₗ[R] K)
    (hΦ : ∀ i j a b, Φ (i + j) (a * b) = Φ i a * b + a * Φ j b) :
    Derivation R (LaurentSeries K) (LaurentSeries K) where
  toFun := coeffMap Φ
  map_add' f g := HahnSeries.ext (funext fun n => (Φ n).map_add _ _)
  map_smul' r f := by
    ext n
    simp only [coeffMap, RingHom.id_apply, Algebra.smul_def]
    rw [algebraMap_eq_C, C_mul_eq_smul, coeff_smul, coeff_smul, smul_eq_mul, ← Algebra.smul_def,
      map_smul]
  map_one_eq_zero' := by
    have := coeffMap_mul Φ hΦ 1 1
    simp only [one_mul] at this
    change coeffMap Φ 1 = 0
    linear_combination -this
  leibniz' f g := coeffMap_mul Φ hΦ f g

@[simp] theorem coeff_coeffDerivation (Φ : ℤ → K →ₗ[R] K) (hΦ) (f : LaurentSeries K) (n : ℤ) :
    (coeffDerivation Φ hΦ f).coeff n = Φ n (f.coeff n) := rfl

theorem coeffDerivation_single (Φ : ℤ → K →ₗ[R] K) (hΦ) (n : ℤ) (a : K) :
    coeffDerivation Φ hΦ (single n a) = single n (Φ n a) := by
  ext m
  by_cases h : m = n
  · subst h; simp
  · simp [coeff_single_of_ne h]

end LaurentSeries


namespace Derivation

open LaurentSeries

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- A derivation of `K` acting coefficientwise on `K⸨X⸩`. -/
def mapLaurent (δ : Derivation R K K) : Derivation R (LaurentSeries K) (LaurentSeries K) :=
  coeffDerivation (fun _ => (δ : K →ₗ[R] K)) fun _ _ a b => by
    simp [Derivation.leibniz, smul_eq_mul]; ring

@[simp] theorem coeff_mapLaurent (δ : Derivation R K K) (f : LaurentSeries K) (n : ℤ) :
    (δ.mapLaurent f).coeff n = δ (f.coeff n) := rfl

@[simp] theorem mapLaurent_single (δ : Derivation R K K) (n : ℤ) (a : K) :
    δ.mapLaurent (single n a) = single n (δ a) :=
  coeffDerivation_single _ _ n a

@[simp] theorem mapLaurent_C (δ : Derivation R K K) (a : K) :
    δ.mapLaurent (HahnSeries.C a) = HahnSeries.C (δ a) := by
  simp [HahnSeries.C_apply]

/-- The coefficientwise extensions of two commuting derivations commute. -/
theorem mapLaurent_comm {δ₁ δ₂ : Derivation R K K} (h : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (f : LaurentSeries K) : δ₁.mapLaurent (δ₂.mapLaurent f) = δ₂.mapLaurent (δ₁.mapLaurent f) := by
  ext n; simp [h]

end Derivation

namespace LaurentSeries

variable (K : Type*) [CommRing K]

/-- The Euler derivation `X d/dX : ∑ aₙ Xⁿ ↦ ∑ n aₙ Xⁿ`. -/
def euler : Derivation K (LaurentSeries K) (LaurentSeries K) :=
  coeffDerivation (fun n => n • LinearMap.id) fun i j a b => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_smul, smul_mul_assoc, mul_smul_comm]

@[simp] theorem coeff_euler (f : LaurentSeries K) (n : ℤ) : (euler K f).coeff n = n • f.coeff n :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The termwise derivative `d/dX` of Laurent series, as a derivation. -/
def derivativeDer : Derivation K (LaurentSeries K) (LaurentSeries K) where
  toFun f := single (-1 : ℤ) (1 : K) * euler K f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [(euler K).map_smul c f, ← C_mul_eq_smul, ← C_mul_eq_smul]
    ring
  map_one_eq_zero' := by
    show single (-1 : ℤ) (1 : K) * euler K 1 = 0
    rw [Derivation.map_one_eq_zero, mul_zero]
  leibniz' f g := by
    show single (-1 : ℤ) (1 : K) * euler K (f * g) =
      f • (single (-1 : ℤ) (1 : K) * euler K g) + g • (single (-1 : ℤ) (1 : K) * euler K f)
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

theorem derivativeDer_apply (f : LaurentSeries K) :
    derivativeDer K f = single (-1 : ℤ) (1 : K) * euler K f := rfl

variable {K}

@[simp] theorem coeff_derivativeDer (f : LaurentSeries K) (n : ℤ) :
    (derivativeDer K f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have : n = (n + 1) + (-1) := by ring
  rw [derivativeDer_apply, this, coeff_single_mul_add, one_mul, coeff_euler, ← this]

/-- `derivativeDer` is Mathlib's `LaurentSeries.derivative`. -/
theorem derivativeDer_eq_derivative (f : LaurentSeries K) :
    derivativeDer K f = derivative K f := by
  ext n
  simp only [coeff_derivativeDer, derivative_apply, hasseDeriv_coeff, Nat.cast_one]
  rw [Ring.choose_one_right]

@[simp] theorem derivativeDer_single (n : ℤ) (a : K) :
    derivativeDer K (single n a) = single (n - 1) (n • a) := by
  ext m
  rw [coeff_derivativeDer, coeff_single, coeff_single]
  by_cases h : m = n - 1
  · subst h; simp
  · have : m + 1 ≠ n := fun h' => h (by omega)
    simp [h, this]

@[simp] theorem derivativeDer_C (a : K) : derivativeDer K (HahnSeries.C a) = 0 := by
  simp [HahnSeries.C_apply]

@[simp] theorem derivativeDer_single_one_one : derivativeDer K (single (1 : ℤ) (1 : K)) = 1 := by
  rw [derivativeDer_single]; simp [HahnSeries.single_zero_one]

/-- `d/dX` commutes with coefficientwise derivations. -/
theorem derivativeDer_mapLaurent_comm {R : Type*} [CommRing R] [Algebra R K]
    (δ : Derivation R K K) (f : LaurentSeries K) :
    derivativeDer K (δ.mapLaurent f) = δ.mapLaurent (derivativeDer K f) := by
  ext n; simp

end LaurentSeries

end
