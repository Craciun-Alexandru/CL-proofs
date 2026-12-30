/-
Derivations of rational function fields.

* `Derivation.liftOfIsLocalization`: a derivation `A → S` into a localization `S` of `A`
  extends uniquely to a derivation `S → S` (`Derivation.eq_of_isLocalization`). The construction
  goes through the ring homomorphism `S → S[ε]/(ε²)` (`TrivSqZeroExt S S`).
* `MvPolynomial.fracPderiv k i`: the partial derivative `∂/∂X i` on the field of rational functions
  `FractionRing (MvPolynomial σ k)`, extending `MvPolynomial.pderiv i`; the partial derivatives
  commute (`fracPderiv_comm`); every derivation is `∑ D(X i) • ∂ᵢ` (`derivation_eq_sum_fracPderiv`).
* Lemma CONST of the heavy blueprint (blueprint `polynomial-heavy` §1): a rational function over a field
  of characteristic zero all of whose partial derivatives vanish is a constant
  (`MvPolynomial.exists_eq_algebraMap_of_fracPderiv_eq_zero`); the polynomial version is
  `MvPolynomial.eq_C_of_pderiv_eq_zero`.
-/
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! ### Extension of derivations to localizations -/

namespace Derivation

section Localization

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra A S]
  [Algebra R S] [IsScalarTower R A S]

/-- The ring homomorphism `a ↦ a + d(a) ε` into the dual numbers `S[ε]/(ε²)` attached to a
derivation `d : A → S`. -/
noncomputable def toTrivSqZeroExt (d : Derivation R A S) : A →+* TrivSqZeroExt S S where
  toFun a := TrivSqZeroExt.inl (algebraMap A S a) + TrivSqZeroExt.inr (d a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm, add_left_comm]

omit [IsScalarTower R A S] in
@[simp] lemma toTrivSqZeroExt_fst (d : Derivation R A S) (a : A) :
    (d.toTrivSqZeroExt a).fst = algebraMap A S a := by simp [toTrivSqZeroExt]

omit [IsScalarTower R A S] in
@[simp] lemma toTrivSqZeroExt_snd (d : Derivation R A S) (a : A) :
    (d.toTrivSqZeroExt a).snd = d a := by simp [toTrivSqZeroExt]

variable (M : Submonoid A) [IsLocalization M S]

/-- The extension of `toTrivSqZeroExt` to the localization. -/
noncomputable def liftTrivSqZeroExt (d : Derivation R A S) : S →+* TrivSqZeroExt S S :=
  IsLocalization.lift (M := M) (g := d.toTrivSqZeroExt) fun y => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, toTrivSqZeroExt_fst]
    exact IsLocalization.map_units S y

omit [IsScalarTower R A S] in
@[simp] lemma liftTrivSqZeroExt_algebraMap (d : Derivation R A S) (a : A) :
    d.liftTrivSqZeroExt M (algebraMap A S a) = d.toTrivSqZeroExt a :=
  IsLocalization.lift_eq _ a

omit [IsScalarTower R A S] in
@[simp] lemma liftTrivSqZeroExt_fst (d : Derivation R A S) (x : S) :
    (d.liftTrivSqZeroExt M x).fst = x := by
  have : (TrivSqZeroExt.fstHom S S S).toRingHom.comp (d.liftTrivSqZeroExt M) = RingHom.id S :=
    IsLocalization.ringHom_ext M (RingHom.ext fun a => by simp)
  exact RingHom.congr_fun this x

/-- A derivation `d : A → S` into a localization `S` of `A` extends to a derivation of `S`.
The extension is unique (`Derivation.eq_of_isLocalization`) and satisfies
`liftOfIsLocalization M d (algebraMap A S a) = d a`. -/
noncomputable def liftOfIsLocalization (d : Derivation R A S) : Derivation R S S :=
  Derivation.mk'
    { toFun := fun x => (d.liftTrivSqZeroExt M x).snd
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply R A S,
          liftTrivSqZeroExt_algebraMap, TrivSqZeroExt.snd_mul]
        simp [← IsScalarTower.algebraMap_apply, Algebra.smul_def] }
    fun x y => by
      simp [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop, add_comm, mul_comm]

@[simp] lemma liftOfIsLocalization_algebraMap (d : Derivation R A S) (a : A) :
    d.liftOfIsLocalization M (algebraMap A S a) = d a := by
  simp [liftOfIsLocalization]

omit [Algebra R A] [IsScalarTower R A S] in
/-- Uniqueness of extensions of derivations to localizations: two derivations of a localization
`S` of `A` that agree on the image of `A` are equal. -/
theorem eq_of_isLocalization (M : Submonoid A) [IsLocalization M S] {N : Type*} [AddCommGroup N]
    [Module R N] [Module S N]
    [IsScalarTower R S N] {D₁ D₂ : Derivation R S N}
    (h : ∀ a : A, D₁ (algebraMap A S a) = D₂ (algebraMap A S a)) : D₁ = D₂ := by
  ext x
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  have key : ∀ D : Derivation R S N, D (algebraMap A S a) =
      IsLocalization.mk' S a m • D (algebraMap A S m) +
        algebraMap A S m • D (IsLocalization.mk' S a m) := by
    intro D
    rw [← IsLocalization.mk'_spec S a m, D.leibniz]
  have hm : IsUnit (algebraMap A S m) := IsLocalization.map_units S m
  have h2 := (key D₁).symm.trans ((h a).trans (key D₂))
  rw [h m, add_left_cancel_iff] at h2
  exact (hm.smul_left_cancel).1 h2

/-- The lifts of two derivations of `A` to a localization `S` have as commutator the lift of the
commutator. -/
theorem commutator_liftOfIsLocalization (d₁ d₂ : Derivation R A A) :
    ⁅((Algebra.linearMap A S).compDer d₁).liftOfIsLocalization M,
      ((Algebra.linearMap A S).compDer d₂).liftOfIsLocalization M⁆ =
      ((Algebra.linearMap A S).compDer (⁅d₁, d₂⁆ : Derivation R A A)).liftOfIsLocalization M := by
  refine eq_of_isLocalization M fun a => ?_
  have e : ∀ (d : Derivation R A A) (x : A),
      (Algebra.linearMap A S).compDer d x = algebraMap A S (d x) := fun _ _ => rfl
  simp only [commutator_apply, liftOfIsLocalization_algebraMap, e, map_sub]

end Localization

end Derivation

/-! ### Partial derivatives of rational functions -/

namespace MvPolynomial

open Derivation

section CommRing

variable {σ k : Type*} [CommRing k]

local notation "𝔽" => FractionRing (MvPolynomial σ k)
local notation "ι" => algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))

variable (k) in
/-- The partial derivative `∂/∂X i` on the rational functions `𝔽`,
the unique extension of `MvPolynomial.pderiv i`. -/
noncomputable def fracPderiv (i : σ) :
    Derivation k (𝔽) (𝔽) :=
  ((Algebra.linearMap (MvPolynomial σ k) (𝔽)).compDer
    (pderiv i)).liftOfIsLocalization (nonZeroDivisors _)

variable (i j : σ)

@[simp] theorem fracPderiv_algebraMap (p : MvPolynomial σ k) :
    fracPderiv k i (ι p) =
      ι (pderiv i p) := by
  simp [fracPderiv]

theorem fracPderiv_X [DecidableEq σ] :
    fracPderiv k i (ι (X j)) =
      Pi.single (M := fun _ => 𝔽) i 1 j := by
  rw [fracPderiv_algebraMap, pderiv_X]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp] theorem fracPderiv_X_self :
    fracPderiv k i (ι (X i)) = 1 := by
  simp

theorem fracPderiv_X_of_ne {i j : σ} (h : j ≠ i) :
    fracPderiv k i (ι (X j)) = 0 := by
  simp [pderiv_X_of_ne h]

/-- Two `k`-derivations of the rational functions agree if they agree on the variables. -/
theorem fracDerivation_ext {D₁ D₂ : Derivation k 𝔽 𝔽}
    (h : ∀ i, D₁ (ι (X i)) = D₂ (ι (X i))) : D₁ = D₂ := by
  refine eq_of_isLocalization (A := MvPolynomial σ k) (nonZeroDivisors _) fun a => ?_
  have := MvPolynomial.derivation_ext (D₁ := D₁.compAlgebraMap (MvPolynomial σ k))
    (D₂ := D₂.compAlgebraMap (MvPolynomial σ k)) (by simpa using h)
  simpa using congrArg (fun D => D a) this

/-- The partial derivatives of rational functions commute. -/
theorem fracPderiv_comm (φ : 𝔽) :
    fracPderiv k i (fracPderiv k j φ) = fracPderiv k j (fracPderiv k i φ) := by
  have : (⁅fracPderiv k i, fracPderiv k j⁆ : Derivation k 𝔽 𝔽) = 0 := by
    refine Derivation.eq_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) fun p => ?_
    simp only [commutator_apply, fracPderiv_algebraMap, pderiv_comm i j, sub_self,
      zero_apply]
  simpa [commutator_apply, sub_eq_zero] using congrArg (fun D => D φ) this

/-- Every `k`-derivation of the rational functions in finitely many variables is
`∑ i, D (X i) • ∂ᵢ`. -/
theorem derivation_eq_sum_fracPderiv [Fintype σ]
    (D : Derivation k (𝔽) (𝔽)) :
    D = ∑ i, D (ι (X i)) • fracPderiv k i := by
  classical
  refine fracDerivation_ext fun l => ?_
  simp [Pi.single_apply]

end CommRing

/-! ### Constants (Lemma CONST) -/

section Field

variable {σ k : Type*} [Field k]

local notation "𝔽" => FractionRing (MvPolynomial σ k)
local notation "ι" => algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))

/-- The degree in `X i` drops under `∂/∂X i` (unless the derivative is zero). -/
theorem degreeOf_pderiv_lt {i : σ} {p : MvPolynomial σ k} (h : pderiv i p ≠ 0) :
    degreeOf i (pderiv i p) < degreeOf i p := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, m i + 1 ≤ degreeOf i p := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    simpa using monomial_le_degreeOf i hm'
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rwa [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]
  have hpos : 0 < degreeOf i p := lt_of_lt_of_le (Nat.succ_pos _) (key m hm)
  exact (degreeOf_lt_iff hpos).2 fun m hm => key m hm

/-- If a polynomial divides its own `X i`-derivative, then the derivative is zero. -/
theorem pderiv_eq_zero_of_dvd {i : σ} {p : MvPolynomial σ k} (h : p ∣ pderiv i p) :
    pderiv i p = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := h
  have hp : p ≠ 0 := by rintro rfl; simp at hne
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hne hq
  have h1 := degreeOf_pderiv_lt hne
  rw [hq, degreeOf_mul_eq hp hq0] at h1
  omega

variable [CharZero k]

/-- A polynomial over a field of characteristic zero all of whose partial derivatives vanish is a
constant. -/
theorem eq_C_of_pderiv_eq_zero {p : MvPolynomial σ k} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  rw [coeff_C, ite_eq_right_iff.2 (fun h => absurd h hm)]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! H; exact hm (Finsupp.ext H)
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  have := congrArg (fun q : MvPolynomial σ k => q.coeff (m - Finsupp.single i 1)) (h i)
  rw [coeff_pderiv, hm'] at this
  have h0 : ((m i - 1 : ℕ) : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  simpa [h0] using this

/-- **Lemma CONST** (blueprint `polynomial-heavy` §1). A rational function over a field `k` of
characteristic zero all of whose partial derivatives vanish is a constant. -/
theorem exists_eq_algebraMap_of_fracPderiv_eq_zero {φ : 𝔽}
    (h : ∀ i, fracPderiv k i φ = 0) : ∃ c : k, algebraMap k _ c = φ := by
  obtain ⟨P, Q, hPQ, rfl⟩ :=
    IsFractionRing.exists_reduced_fraction (MvPolynomial σ k) φ
  have hQ0 : (Q : MvPolynomial σ k) ≠ 0 := nonZeroDivisors.coe_ne_zero Q
  have inj := IsFractionRing.injective (MvPolynomial σ k) (𝔽)
  -- the cross relation `P ∂Q = ∂P Q`
  have cross : ∀ i, P * pderiv i (Q : MvPolynomial σ k) = pderiv i P * Q := by
    intro i
    have hspec : IsLocalization.mk' 𝔽 P Q * ι (Q : MvPolynomial σ k) = ι P :=
      IsLocalization.mk'_spec _ P Q
    have h1 := congrArg (fracPderiv k i) hspec
    rw [Derivation.leibniz, h i, smul_zero, add_zero, fracPderiv_algebraMap,
      fracPderiv_algebraMap, smul_eq_mul] at h1
    apply inj
    rw [map_mul, map_mul, ← h1, ← hspec]; ring
  have hQ : ∀ i, pderiv i (Q : MvPolynomial σ k) = 0 := fun i =>
    pderiv_eq_zero_of_dvd (hPQ.symm.dvd_of_dvd_mul_left ⟨pderiv i P, by rw [cross i, mul_comm]⟩)
  have hP : ∀ i, pderiv i P = 0 := fun i => by
    have := cross i
    rw [hQ i, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hQ0
  refine ⟨P.coeff 0 / (Q : MvPolynomial σ k).coeff 0, ?_⟩
  have hQc := eq_C_of_pderiv_eq_zero hQ
  have hPc := eq_C_of_pderiv_eq_zero hP
  rw [IsFractionRing.mk'_eq_div, hPc, hQc, map_div₀]
  simp [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (𝔽),
    algebraMap_eq]

/-- A rational function is constant iff all its partial derivatives vanish. -/
theorem fracPderiv_eq_zero_iff {φ : 𝔽} :
    (∀ i, fracPderiv k i φ = 0) ↔ ∃ c : k, algebraMap k _ c = φ :=
  ⟨exists_eq_algebraMap_of_fracPderiv_eq_zero, by rintro ⟨c, rfl⟩ i; simp⟩

end Field

end MvPolynomial
