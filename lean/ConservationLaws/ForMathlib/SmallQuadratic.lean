/-
Two elementary facts about quadratic expressions.

* A polynomial `α a² + β a` which vanishes for all `a` near `0` has `α = β = 0`.
* `∑_x (u_x + c δ_{x j} a)² = ∑_x u_x² + 2 c a u_j + c² a²`.

The statements are independent of the project.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Filter Topology

namespace SmallQuadratic

/-- A quadratic polynomial without constant term which vanishes near `0` is zero. -/
theorem eq_zero_of_eventually {α β : ℝ}
    (h : ∀ᶠ a in 𝓝 (0 : ℝ), α * a ^ 2 + β * a = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.mp h
  have h1 := hδh (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have h2 := hδh (y := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  have hb : β * δ = 0 := by linear_combination h1 - h2
  have hβ : β = 0 := (mul_eq_zero.mp hb).resolve_right hδ.ne'
  refine ⟨?_, hβ⟩
  have : α * (δ / 2) ^ 2 = 0 := by rw [hβ] at h1; linarith
  exact (mul_eq_zero.mp this).resolve_right (by positivity)

/-- `∑_x (u_x + c δ_{x j} a)² = ∑_x u_x² + 2 c a u_j + c² a²`. -/
theorem sum_sq_add_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (a c : ℝ)
    (j : ι) :
    ∑ x, (u x + c * (if x = j then a else 0)) ^ 2
      = ∑ x, u x ^ 2 + 2 * c * a * u j + c ^ 2 * a ^ 2 := by
  have : ∀ x, (u x + c * (if x = j then a else 0)) ^ 2
      = u x ^ 2 + 2 * c * a * (if x = j then u x else 0)
        + c ^ 2 * a ^ 2 * (if x = j then 1 else 0) := by
    intro x; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_one]

end SmallQuadratic
