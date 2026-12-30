/-
**Positive reals linearly independent over `ℚ`.**

* `Real.exists_pos_linearIndependent_rat`: for every `n` there are `n` positive reals which are
  linearly independent over `ℚ` (the span over `ℚ` of finitely many reals is countable, `(0, ∞)` is
  not).
* `Real.sum_nat_mul_injective_of_linearIndependent`: for `ℚ`-independent `w_ν` and `κ ≠ 0`, the map
  `n ↦ ∑ n_ν κ w_ν` is injective on `ℕ^ι` (different multi-indices have different weights).
-/
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.Module.Rat

open Cardinal

namespace Real

/-- For every `n` there are `n` positive reals, linearly independent over `ℚ`. -/
theorem exists_pos_linearIndependent_rat (n : ℕ) :
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧ LinearIndependent ℚ y := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨y, hpos, hli⟩ := ih
    have hcount : (Submodule.span ℚ (Set.range y) : Set ℝ).Countable :=
      Set.countable_coe_iff.mp (inferInstanceAs (Countable (Submodule.span ℚ (Set.range y))))
    obtain ⟨x, hx0, hx⟩ : ∃ x ∈ Set.Ioi (0 : ℝ), x ∉ (Submodule.span ℚ (Set.range y) : Set ℝ) := by
      by_contra h
      push_neg at h
      have hc : (Set.Ioi (0 : ℝ)).Countable := hcount.mono h
      have h1 := Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype
      rw [Cardinal.mk_Ioi_real] at h1
      exact absurd h1 (not_le.mpr Cardinal.aleph0_lt_continuum)
    refine ⟨Fin.cons x y, fun i => ?_, hli.finCons hx⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx0
    · simpa using hpos j

/-- For `ℚ`-independent `w` and `κ ≠ 0`, `n ↦ ∑_ν n_ν κ w_ν` is injective on `ι →₀ ℕ`. -/
theorem sum_nat_mul_injective_of_linearIndependent {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : LinearIndependent ℚ w) {κ : ℝ} (hκ : κ ≠ 0) (n m : ι →₀ ℕ)
    (h : ∑ ν, (n ν : ℝ) * (κ * w ν) = ∑ ν, (m ν : ℝ) * (κ * w ν)) : n = m := by
  have h0 : ∑ ν, ((n ν : ℚ) - m ν) • w ν = 0 := by
    have : ∑ ν, ((n ν : ℚ) - m ν) • w ν
        = κ⁻¹ * (∑ ν, (n ν : ℝ) * (κ * w ν) - ∑ ν, (m ν : ℝ) * (κ * w ν)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Rat.smul_def]
      push_cast
      field_simp
    rw [this, h, sub_self, mul_zero]
  have := Fintype.linearIndependent_iff.mp hw _ h0
  ext ν
  have hν := this ν
  rw [sub_eq_zero] at hν
  exact_mod_cast hν

end Real
