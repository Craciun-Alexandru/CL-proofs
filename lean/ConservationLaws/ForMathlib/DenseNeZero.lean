/-
The complement of finitely many hyperplanes is dense.

In a finite-dimensional real normed space, the set of points at which finitely many nonzero
linear forms all do not vanish is open and dense.

Used for the admissible inputs of a two-layer network (the inputs off the hyperplanes
`w_k^T x = 0`) in Proposition `app-prop:polyres` (sections/appendix/c-no-laws.tex). The statement
is independent of the project.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set

namespace Module.Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set where a nonzero linear form (not necessarily continuous) does not vanish is
dense. -/
theorem dense_setOf_ne_zero {φ : Module.Dual ℝ E} (hφ : φ ≠ 0) : Dense {x | φ x ≠ 0} := by
  have hc : {x | φ x ≠ 0} = (LinearMap.ker φ : Set E)ᶜ := by
    ext x; simp
  rw [hc, ← interior_eq_empty_iff_dense_compl]
  by_contra hne
  have htop := Submodule.eq_top_of_nonempty_interior' (LinearMap.ker φ)
    (Set.ne_empty_iff_nonempty.mp hne)
  exact hφ (LinearMap.ker_eq_top.mp htop)

/-- **The complement of finitely many hyperplanes is dense**: if the linear forms `φ i` are
nonzero, the set of `x` with `φ i x ≠ 0` for all `i` is dense. -/
theorem dense_setOf_forall_ne_zero [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
    {φ : ι → Module.Dual ℝ E} (hφ : ∀ i, φ i ≠ 0) : Dense {x | ∀ i, φ i x ≠ 0} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h : {x | ∀ i, φ i x ≠ 0} = ⋂ i, {x | φ i x ≠ 0} := by ext x; simp
  rw [h]
  exact dense_iInter_of_isOpen (fun i => isOpen_ne_fun
    (LinearMap.continuous_of_finiteDimensional (φ i)) continuous_const)
    fun i => dense_setOf_ne_zero (hφ i)

end Module.Dual
