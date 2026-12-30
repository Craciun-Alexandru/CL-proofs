/-
The Gaussian `σ(z) = e^{-z²}` as an instance of the relation `R σ' = σ - q` of Section
`an-dilation` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex):
`σ' = -2z σ`, so `R = -1/(2z)`, `q = 0`, and `σ` is transcendental over the polynomials.
-/
import ConservationLaws.Dilation.RatRel
import ConservationLaws.Dilation.Examples

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Finset Polynomial Filter

/-- The Gaussian activation. -/
noncomputable def gauss (z : ℝ) : ℝ := Real.exp (-(z ^ 2))

theorem analyticOnNhd_gauss : AnalyticOnNhd ℝ gauss Set.univ := fun _ _ =>
  ((analyticAt_id.pow 2).neg).rexp

theorem deriv_gauss (z : ℝ) : deriv gauss z = -(2 * z) * gauss z := by
  have h : HasDerivAt gauss (Real.exp (-(z ^ 2)) * -(2 * z)) z := by
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * z)) z := h0.fun_neg
    exact h1.exp
  rw [h.deriv, gauss]
  ring

theorem gauss_pow (z : ℝ) (i : ℕ) : gauss z ^ i = Real.exp (-((i : ℝ) * z ^ 2)) := by
  rw [gauss, ← Real.exp_natCast_mul]
  congr 1
  ring

/-- A polynomial times `e^{-k z²}`, `k > 0`, tends to `0` at `+∞`. -/
theorem tendsto_eval_mul_exp_sq (A : ℝ[X]) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun z => A.eval z * Real.exp (-(k * z ^ 2))) atTop (𝓝 0) := by
  have h := (tendsto_eval_mul_exp A hk).norm
  rw [norm_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have h1 : z ≤ z ^ 2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  linarith

/-- No nontrivial relation `∑ p_i e^{-i z²} = 0` on the line with polynomial coefficients. -/
theorem gauss_rel_zero : ∀ (N : ℕ) (p : ℕ → ℝ[X]),
    (∀ z : ℝ, ∑ i ∈ range (N + 1), (p i).eval z * gauss z ^ i = 0) → ∀ i ≤ N, p i = 0 := by
  intro N
  induction N with
  | zero =>
    intro p hrel i hi
    obtain rfl : i = 0 := by omega
    exact Polynomial.funext fun z => by simpa using hrel z
  | succ N ih =>
    intro p hrel
    have hsplit : ∀ z : ℝ, (p 0).eval z
        + ∑ i ∈ range (N + 1), (p (i + 1)).eval z * gauss z ^ (i + 1) = 0 := by
      intro z
      have h := hrel z
      rw [Finset.sum_range_succ'] at h
      simp only [pow_zero, mul_one] at h
      linarith
    have hp0 : p 0 = 0 := by
      apply eq_zero_of_tendsto
      have t : Tendsto (fun z : ℝ => ∑ i ∈ range (N + 1),
          (p (i + 1)).eval z * Real.exp (-(((i : ℝ) + 1) * z ^ 2))) atTop (𝓝 0) := by
        have := tendsto_finsetSum (range (N + 1)) (fun i _ =>
          tendsto_eval_mul_exp_sq (p (i + 1)) (by positivity : (0 : ℝ) < (i : ℝ) + 1))
        simpa using this
      have t' := t.neg
      rw [neg_zero] at t'
      refine t'.congr fun z => ?_
      have h := hsplit z
      have e : ∑ i ∈ range (N + 1), (p (i + 1)).eval z * gauss z ^ (i + 1)
          = ∑ i ∈ range (N + 1), (p (i + 1)).eval z * Real.exp (-(((i : ℝ) + 1) * z ^ 2)) :=
        Finset.sum_congr rfl fun i _ => by
          rw [gauss_pow]
          push_cast
          rfl
      rw [e] at h
      linarith
    have hrest : ∀ z : ℝ, ∑ i ∈ range (N + 1), (p (i + 1)).eval z * gauss z ^ i = 0 := by
      intro z
      have h := hsplit z
      rw [hp0, eval_zero, zero_add] at h
      have e : ∑ i ∈ range (N + 1), (p (i + 1)).eval z * gauss z ^ (i + 1)
          = gauss z * ∑ i ∈ range (N + 1), (p (i + 1)).eval z * gauss z ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
    have hih := ih (fun i => p (i + 1)) hrest
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hp0
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact hih j (by omega)

/-- The Gaussian is transcendental over the polynomials. -/
theorem gauss_htr (N : ℕ) (p : Fin (N + 1) → ℝ[X])
    (hp : ∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * gauss z ^ (i : ℕ) = 0) : p = 0 := by
  have hF : AnalyticOnNhd ℝ (fun z => ∑ i, (p i).eval z * gauss z ^ (i : ℕ)) Set.univ := by
    have e : (fun z => ∑ i, (p i).eval z * gauss z ^ (i : ℕ))
        = ∑ i : Fin (N + 1), fun z => (p i).eval z * gauss z ^ (i : ℕ) := by
      funext z
      simp
    rw [e]
    exact (An Set.univ).sum_mem fun i _ =>
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (p i)).mul (analyticOnNhd_gauss.pow _)
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hp
  have haux := gauss_rel_zero N (fun i => if h : i < N + 1 then p ⟨i, h⟩ else 0) (fun z => by
    have hz : ∑ i, (p i).eval z * gauss z ^ (i : ℕ) = 0 := hall (Set.mem_univ z)
    rw [← hz, ← Fin.sum_univ_eq_sum_range
      (fun i => (if h : i < N + 1 then p ⟨i, h⟩ else 0).eval z * gauss z ^ i) (N + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.2, dite_true, Fin.eta])
  funext i
  have h1 := haux i (by have := i.2; omega)
  simpa [i.2] using h1

/-- The data of `Dilation/RatRel.lean` for the Gaussian: `σ' + 2z σ = 0`. -/
noncomputable def gaussData : RatRelData gauss where
  P0 := 0
  P1 := C 2 * X
  P2 := 1
  hrel := fun z => by
    rw [deriv_gauss]
    simp
  hP1 := by
    intro h
    have := congrArg (eval 1) h
    simp at this
  hP2 := one_ne_zero
  hna := fun a b h => by
    have := congrArg (eval 0) h
    simp at this
  htr := gauss_htr

end Dilation

open _root_.ConservationLaws.Dilation in
/-- **Full Lie rank for the Gaussian activation `e^{-z²}`**, with biases (`wb = True`) and
without (`wb = False`), for every architecture with scalar input and output (Theorem `an-main`,
Section `an-dilation`). -/
theorem AnalyticStatement.fullRankScalar_gauss (wb : Prop) :
    AnalyticStatement.FullRankScalar wb gauss :=
  AnalyticStatement.fullRankScalar_of_ratRelData analyticOnNhd_gauss gaussData wb

end ConservationLaws
