/-
Lemma `an-dil` (dilation test): a family of vectors over a domain without a common nonzero
annihilator contains a square subfamily with nonzero determinant. (Linear algebra over the field
of fractions.)
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Artinian.Ring

namespace ConservationLaws

namespace Dilation

open Module

theorem exists_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {X : Type*} (S : Set X) (Φ : X → κ → R)
    (h : ∀ c : κ → R, (∀ x ∈ S, ∑ α, Φ x α * c α = 0) → c = 0) :
    ∃ pts : κ → X, (∀ α, pts α ∈ S) ∧ (Matrix.of fun α β => Φ (pts α) β).det ≠ 0 := by
  classical
  let K := FractionRing R
  let Φ' : X → κ → K := fun x α => algebraMap R K (Φ x α)
  have hW : Submodule.span K (Φ' '' S) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hle⟩ :=
      (Submodule.span K (Φ' '' S)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      (fun α : κ => φ fun j => if α = j then (1 : K) else 0)
    choose c hc using hb
    have hb0 : algebraMap R K (b : R) ≠ 0 := by
      intro h0
      have := (IsFractionRing.injective R K) (h0.trans (map_zero _).symm)
      exact (nonZeroDivisors.ne_zero b.2) this
    have hc0 : c = 0 := by
      apply h
      intro x hx
      apply IsFractionRing.injective R K
      rw [map_sum, map_zero]
      have hx0 : φ (Φ' x) = 0 := hle (Submodule.subset_span ⟨x, hx, rfl⟩)
      rw [φ.pi_apply_eq_sum_univ] at hx0
      have e : ∀ α, algebraMap R K (Φ x α * c α)
          = algebraMap R K (b : R) * (Φ' x α • φ fun j => if α = j then (1 : K) else 0) := by
        intro α
        rw [map_mul, hc α, Algebra.smul_def, smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl fun α _ => e α, ← Finset.mul_sum, hx0, mul_zero]
    apply hφ0
    refine LinearMap.ext fun v => ?_
    rw [φ.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun α _ => ?_
    have h1 := hc α
    rw [hc0, Pi.zero_apply, map_zero, Algebra.smul_def] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left hb0
    rw [h2, smul_zero]
  obtain ⟨w, hwS, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Φ' '' S)
  have hcard : Fintype.card κ = Fintype.card (Fin (finrank K (Submodule.span K (Φ' '' S)))) := by
    rw [Fintype.card_fin, hW, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ Fin (finrank K (Submodule.span K (Φ' '' S))) := Fintype.equivOfCardEq hcard
  choose p hpS hp using hwS
  refine ⟨fun α => p (e α), fun α => hpS _, ?_⟩
  have hrow : LinearIndependent K
      (Matrix.of fun α β => algebraMap R K (Φ (p (e α)) β) : Matrix κ κ K).row := by
    have h1 := hli.comp e e.injective
    have h2 : (Matrix.of fun α β => algebraMap R K (Φ (p (e α)) β) : Matrix κ κ K).row
        = w ∘ e := by
      funext α
      exact hp (e α)
    rw [h2]
    exact h1
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)
  intro h0
  have h3 := RingHom.map_det (algebraMap R K) (Matrix.of fun α β => Φ (p (e α)) β)
  rw [h0, map_zero] at h3
  have h4 : (algebraMap R K).mapMatrix (Matrix.of fun α β => Φ (p (e α)) β)
      = (Matrix.of fun α β => algebraMap R K (Φ (p (e α)) β) : Matrix κ κ K) := by
    ext α β
    rfl
  rw [h4] at h3
  rw [← h3] at hunit
  exact not_isUnit_zero hunit

end Dilation

end ConservationLaws
