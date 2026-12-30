/-
A generic point on a hyperplane for pairwise non-proportional affine functions, used in the
proof of Theorem `app-thm:two-count` (sections/appendix/g-other.tex): a point `x*` on
`H_k = {φ_k x + c_k = 0}` which lies on no other `H_j`.
-/
import ConservationLaws.TwoLayer.Box

namespace ConservationLaws

namespace TwoCount

open Polynomial Filter Set TwoLayer

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **A generic point on `H_k`**: if `φ_k ≠ 0` and the affine functions `φ_j x + c_j`, `j ≠ k`,
are not multiples of `φ_k x + c_k`, some point of `H_k` lies on no `H_j`, `j ≠ k`. -/
theorem exists_generic_aff {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Module.Dual ℝ E)
    (c : ι → ℝ) (k : ι) (hφk : φ k ≠ 0)
    (hpar : ∀ j, j ≠ k → ∀ s : ℝ, φ j ≠ s • φ k ∨ c j ≠ s * c k) :
    ∃ x, φ k x + c k = 0 ∧ ∀ j, j ≠ k → φ j x + c j ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := exists_eq_one hφk
  set x0 : E := (-c k) • e with hx0
  have hx0k : φ k x0 + c k = 0 := by simp [hx0, he]
  let y : ι → E := fun j => if hj : ∀ s : ℝ, φ j ≠ s • φ k then (exists_ker_one hj).choose else 0
  have hyk : ∀ j, φ k (y j) = 0 := by
    intro j
    by_cases hj : ∀ s : ℝ, φ j ≠ s • φ k
    · simp only [y, dif_pos hj]; exact (exists_ker_one hj).choose_spec.1
    · simp only [y, dif_neg hj, map_zero]
  -- for each `j ≠ k`: either `φ_j (y j) = 1`, or `φ_j x0 + c_j ≠ 0`
  have hyj : ∀ j, j ≠ k → φ j (y j) = 1 ∨ φ j x0 + c j ≠ 0 := by
    intro j hjk
    by_cases hj : ∀ s : ℝ, φ j ≠ s • φ k
    · left; simp only [y, dif_pos hj]; exact (exists_ker_one hj).choose_spec.2
    · right
      push Not at hj
      obtain ⟨s, hs⟩ := hj
      have hc := (hpar j hjk s).resolve_left (not_not.mpr hs)
      rw [hs]
      simp only [LinearMap.smul_apply, smul_eq_mul]
      have : φ k x0 = -c k := by linarith
      rw [this]
      intro h0
      exact hc (by linarith)
  let ex : ι → ℕ := fun j => (Fintype.equivFin ι j : ℕ) + 1
  have hex : ∀ i j, ex i = ex j → i = j := by
    intro i j h
    have : (Fintype.equivFin ι i : ℕ) = Fintype.equivFin ι j := by simp only [ex] at h; omega
    exact (Fintype.equivFin ι).injective (Fin.ext this)
  let pt : ℝ → E := fun t => x0 + ∑ j, t ^ ex j • y j
  let Q : ι → ℝ[X] := fun i => C (φ i x0 + c i) + ∑ j, C (φ i (y j)) * X ^ ex j
  have hQ : ∀ i t, φ i (pt t) + c i = (Q i).eval t := by
    intro i t
    simp only [pt, Q, map_add, map_smul, map_sum, smul_eq_mul, eval_add, eval_C,
      eval_finsetSum, eval_mul, eval_pow, eval_X]
    rw [Finset.sum_congr rfl fun j _ => mul_comm (t ^ ex j) (φ i (y j))]
    ring
  have hQne : ∀ i, i ≠ k → Q i ≠ 0 := by
    intro i hi hQ0
    rcases hyj i hi with h1 | h1
    · have hc := congrArg (fun p => p.coeff (ex i)) hQ0
      simp only [Q, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
      rw [if_neg (by simp [ex]), zero_add, Finset.sum_eq_single i] at hc
      · rw [if_pos rfl, h1] at hc; exact one_ne_zero hc
      · intro j _ hji
        rw [if_neg fun h => hji (hex i j h).symm]
      · simp
    · have hc := congrArg (fun p => p.coeff 0) hQ0
      simp only [Q, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
      rw [Finset.sum_eq_zero fun j _ => if_neg (by simp [ex]), add_zero] at hc
      exact h1 hc
  let bad : Set ℝ := ⋃ i ∈ (Finset.univ.erase k : Finset ι), {t | (Q i).IsRoot t}
  have hbad : bad.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
    exact Polynomial.finite_setOfPred_isRoot (hQne i (Finset.ne_of_mem_erase hi))
  obtain ⟨t, ht⟩ := hbad.exists_notMem
  refine ⟨pt t, ?_, fun j hj => ?_⟩
  · simp only [pt, map_add, map_smul, map_sum, hyk, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact hx0k
  · rw [hQ]
    intro h0
    exact ht (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0)

end TwoCount

end ConservationLaws
