/-
WP-B3 of the blueprint `polynomial-b2` (§2.4, Lemma LOC), the general part: the
`O_π`-span `𝔐_π` of a family of polynomial fields, without fraction fields.

For an irreducible `π ∈ ℝ[v]` and a set `S` of polynomial fields on `ℝ^n` (closed under the
bracket `fbr`), `Mpi π S = {X : ∃ b, π ∤ b, b X ∈ span_{ℝ[v]} S}` is the set of polynomial
fields in the `O_π`-span of `S` (the blueprint's `𝔐_π ∩ ℝ[v]^n`).
* `Mpi` is an `ℝ[v]`-submodule (`π` is prime), closed under `fbr` (`fbr_mem_Mpi`), by the
  Leibniz rule `[bX, b'Y] = bb'[X, Y] + b X(b') Y − b' Y(b) X` (`fbr_smul_smul`).
* `coeff_mem_of_infinite`: if a polynomial map `t ↦ Σ_k t^k c_k` with values in a real vector
  space takes values in a subspace for infinitely many `t`, every `c_k` lies in it (this
  replaces the interpolation at good nodes of the blueprint).
-/
import ConservationLaws.Poly.B2.Diagonal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ}

/-- The derivative of a polynomial along a polynomial field: `X(b) = Σ_j X_j ∂_j b`. -/
noncomputable def fder (X : Fin n → MvPolynomial (Fin n) ℝ) (b : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j, X j * pderiv j b

theorem fbr_add_left (X X' Y : Fin n → MvPolynomial (Fin n) ℝ) :
    fbr (X + X') Y = fbr X Y + fbr X' Y := by
  funext i; simp only [fbr, Pi.add_apply, map_add, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem fbr_add_right (X Y Y' : Fin n → MvPolynomial (Fin n) ℝ) :
    fbr X (Y + Y') = fbr X Y + fbr X Y' := by
  funext i; simp only [fbr, Pi.add_apply, map_add, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem fbr_zero_left (Y : Fin n → MvPolynomial (Fin n) ℝ) : fbr 0 Y = 0 := by
  funext i; simp [fbr]

theorem fbr_zero_right (X : Fin n → MvPolynomial (Fin n) ℝ) : fbr X 0 = 0 := by
  funext i; simp [fbr]

theorem fbr_smul_left (c : MvPolynomial (Fin n) ℝ) (X Y : Fin n → MvPolynomial (Fin n) ℝ) :
    fbr (c • X) Y = c • fbr X Y - fder Y c • X := by
  funext i
  simp only [fbr, fder, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Derivation.leibniz,
    mul_sum, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem fbr_smul_right (c : MvPolynomial (Fin n) ℝ) (X Y : Fin n → MvPolynomial (Fin n) ℝ) :
    fbr X (c • Y) = c • fbr X Y + fder X c • Y := by
  funext i
  simp only [fbr, fder, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz,
    mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The bracket of elements of the `ℝ[v]`-span of a bracket-closed set stays in the span. -/
theorem fbr_mem_span {S : Set (Fin n → MvPolynomial (Fin n) ℝ)}
    (hS : ∀ X ∈ S, ∀ Y ∈ S, fbr X Y ∈ S) {X Y : Fin n → MvPolynomial (Fin n) ℝ}
    (hX : X ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S)
    (hY : Y ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S) :
    fbr X Y ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S := by
  have h1 : ∀ X ∈ S, ∀ Y ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S,
      fbr X Y ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S := by
    intro X hX Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY => exact Submodule.subset_span (hS X hX Y hY)
    | zero => rw [fbr_zero_right]; exact zero_mem _
    | add Y Y' _ _ h h' => rw [fbr_add_right]; exact add_mem h h'
    | smul c Y hY' h =>
      rw [fbr_smul_right]
      exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hY')
  induction hX using Submodule.span_induction with
  | mem X hX => exact h1 X hX Y hY
  | zero => rw [fbr_zero_left]; exact zero_mem _
  | add X X' _ _ h h' => rw [fbr_add_left]; exact add_mem h h'
  | smul c X hX' h =>
    rw [fbr_smul_left]
    exact sub_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hX')

/-- **The `O_π`-span** of a set of polynomial fields, intersected with `ℝ[v]^n`. -/
def Mpi (π : MvPolynomial (Fin n) ℝ) (hπ : Prime π) (S : Set (Fin n → MvPolynomial (Fin n) ℝ)) :
    Submodule (MvPolynomial (Fin n) ℝ) (Fin n → MvPolynomial (Fin n) ℝ) where
  carrier := {X | ∃ b, ¬ π ∣ b ∧ b • X ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S}
  add_mem' := by
    rintro X Y ⟨b, hb, hX⟩ ⟨b', hb', hY⟩
    refine ⟨b * b', fun h => (hπ.dvd_or_dvd h).elim hb hb', ?_⟩
    rw [smul_add, mul_comm b b', mul_smul, mul_comm b' b, mul_smul]
    exact add_mem (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hY)
  zero_mem' := ⟨1, fun h => hπ.not_unit (isUnit_of_dvd_one h), by simp⟩
  smul_mem' := by
    rintro c X ⟨b, hb, hX⟩
    refine ⟨b, hb, ?_⟩
    rw [smul_comm]
    exact Submodule.smul_mem _ _ hX

theorem mem_Mpi_of_mem {π : MvPolynomial (Fin n) ℝ} {hπ : Prime π}
    {S : Set (Fin n → MvPolynomial (Fin n) ℝ)} {X : Fin n → MvPolynomial (Fin n) ℝ}
    (hX : X ∈ Submodule.span (MvPolynomial (Fin n) ℝ) S) : X ∈ Mpi π hπ S :=
  ⟨1, fun h => hπ.not_unit (isUnit_of_dvd_one h), by simpa using hX⟩

/-- The Leibniz rule `[bX, b'Y] = bb'[X, Y] + b X(b') Y − b' Y(b) X`. -/
theorem fbr_smul_smul (b b' : MvPolynomial (Fin n) ℝ) (X Y : Fin n → MvPolynomial (Fin n) ℝ) :
    fbr (b • X) (b' • Y) = (b * b') • fbr X Y + (b * fder X b') • Y - (b' * fder Y b) • X := by
  rw [fbr_smul_left, fbr_smul_right, smul_add, smul_smul, smul_smul]
  have : fder (b' • Y) b = b' * fder Y b := by
    simp only [fder, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [this]

/-- **`𝔐_π` is closed under brackets** (blueprint §2.4, "A Lie algebra"). -/
theorem fbr_mem_Mpi {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π)
    {S : Set (Fin n → MvPolynomial (Fin n) ℝ)} (hS : ∀ X ∈ S, ∀ Y ∈ S, fbr X Y ∈ S)
    {X Y : Fin n → MvPolynomial (Fin n) ℝ} (hX : X ∈ Mpi π hπ S) (hY : Y ∈ Mpi π hπ S) :
    fbr X Y ∈ Mpi π hπ S := by
  obtain ⟨b, hb, hbX⟩ := hX
  obtain ⟨b', hb', hbY⟩ := hY
  have hbb : ¬ π ∣ b * b' := fun h => (hπ.dvd_or_dvd h).elim hb hb'
  refine ⟨(b * b') * (b * b'), fun h => (hπ.dvd_or_dvd h).elim hbb hbb, ?_⟩
  have e := fbr_smul_smul b b' X Y
  have key : ((b * b') * (b * b')) • fbr X Y
      = (b * b') • fbr (b • X) (b' • Y) - (b * fder X b' * b) • (b' • Y)
        + (b' * fder Y b * b') • (b • X) := by
    rw [e, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]
  refine add_mem (sub_mem (Submodule.smul_mem _ _ (fbr_mem_span hS hbX hbY))
    (Submodule.smul_mem _ _ hbY)) (Submodule.smul_mem _ _ hbX)

/-- **Coefficients of a polynomial map lying infinitely often in a subspace.** -/
theorem coeff_mem_of_infinite {E : Type*} [AddCommGroup E] [Module ℝ E] (N : Submodule ℝ E)
    {K : ℕ} (c : Fin (K + 1) → E)
    (hinf : Set.Infinite {t : ℝ | ∑ k : Fin (K + 1), t ^ (k : ℕ) • c k ∈ N}) (k : Fin (K + 1)) :
    c k ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro f
  set p : Polynomial ℝ := ∑ k : Fin (K + 1), Polynomial.C (f (N.mkQ (c k))) * Polynomial.X ^ (k : ℕ)
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hinf.mono fun t ht => ?_)
    have h1 : N.mkQ (∑ k : Fin (K + 1), t ^ (k : ℕ) • c k) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr ht
    have h2 := congrArg f h1
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h2
    simp only [Polynomial.IsRoot, p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h2]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff k) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
    at hc
  rw [Finset.sum_eq_single k (fun b _ hb => if_neg (fun e => hb (Fin.ext e.symm)))
    (fun h => absurd (mem_univ k) h), if_pos rfl] at hc
  exact hc

end PolyB2

end ConservationLaws
