/-
Facts about a real-analytic activation which is not affine, used in steps (iv) and (v) of the
proof of Theorem `thm:recurrent`.

* `exists_near_ne`: `σ` is not constant near any point.
* `exists_near_deriv_ne`: `t ↦ σ'(w σ(t) + c + t)` does not vanish identically near any point.
* `eq_zero_of_deriv_mul_eq_zero`: if `σ'((W σ(z) + z)_k) (M σ(z))_k = 0` for all `k` and all
  `z` near a point (`σ(z)` taken componentwise), then `M = 0`. This is the end of step (v):
  `h_1 = σ(z)` runs through an open set, so it spans `ℝ^m`.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Monoid

namespace ConservationLaws

namespace Recurrent

open Set Filter Metric Finset
open scoped Topology

variable {σ : ℝ → ℝ}

/-- An analytic function whose derivative is constant near some point is affine. -/
theorem affine_of_deriv_eventually_const (hσ : AnalyticOnNhd ℝ σ univ) {y₀ c : ℝ}
    (h : ∀ᶠ y in 𝓝 y₀, deriv σ y = c) : ∃ a b : ℝ, σ = fun z => a * z + b := by
  have hd : AnalyticOnNhd ℝ (deriv σ) univ := hσ.deriv
  have hall : ∀ z, deriv σ z = c := fun z =>
    hd.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => c) analyticOnNhd_const
      isPreconnected_univ (mem_univ y₀) h (mem_univ z)
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hg : Differentiable ℝ fun z => σ z - c * z :=
    hdiff.sub ((differentiable_id).const_mul c)
  have hg' : ∀ z, deriv (fun z => σ z - c * z) z = 0 := by
    intro z
    have := ((hdiff z).hasDerivAt.sub ((hasDerivAt_id z).const_mul c)).deriv
    simp only [id] at this
    change deriv (fun y => σ y - c * y) z = deriv σ z - c * 1 at this
    rw [this, hall z]
    simp
  refine ⟨c, σ 0, funext fun z => ?_⟩
  have := is_const_of_deriv_eq_zero hg hg' z 0
  simp only [mul_zero, sub_zero] at this
  linarith

/-- **A non-affine analytic `σ` is not constant near any point.** -/
theorem exists_near_ne (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, |t - a| < ε ∧ σ t ≠ σ a := by
  by_contra hno
  push Not at hno
  have hev : σ =ᶠ[𝓝 a] fun _ => σ a := by
    filter_upwards [ball_mem_nhds a hε] with t ht
    exact hno t (by simpa [Real.dist_eq] using ht)
  have hall : ∀ z, σ z = σ a := fun z =>
    hσ.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => σ a) analyticOnNhd_const
      isPreconnected_univ (mem_univ a) hev (mem_univ z)
  exact hna ⟨0, σ a, funext fun z => by simp [hall z]⟩

/-- **`t ↦ σ'(w σ(t) + c + t)` does not vanish identically near any point**, for a non-affine
analytic `σ`. -/
theorem exists_near_deriv_ne (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (a w c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, |t - a| < ε ∧ deriv σ (w * σ t + c + t) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  set F : ℝ → ℝ := fun t => w * σ t + c + t with hF
  have hFc : Continuous F := ((hdiff.continuous.const_smul w).add continuous_const).add
    continuous_id
  have hball : ∀ t ∈ ball a ε, deriv σ (F t) = 0 := fun t ht =>
    hno t (by simpa [Real.dist_eq] using ht)
  by_cases hcst : ∃ t₁ ∈ ball a ε, ∃ t₂ ∈ ball a ε, F t₁ ≠ F t₂
  · obtain ⟨t₁, h₁, t₂, h₂, hne⟩ := hcst
    -- `σ' = 0` on the interval between `F t₁` and `F t₂`
    have hsub : uIcc t₁ t₂ ⊆ ball a ε := by
      rw [← segment_eq_uIcc]; exact (convex_ball a ε).segment_subset h₁ h₂
    have himg : uIcc (F t₁) (F t₂) ⊆ F '' uIcc t₁ t₂ :=
      intermediate_value_uIcc hFc.continuousOn
    have hzero : ∀ y ∈ uIcc (F t₁) (F t₂), deriv σ y = 0 := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := himg hy
      exact hball t (hsub ht)
    set m := (F t₁ + F t₂) / 2
    have hlo : min (F t₁) (F t₂) < max (F t₁) (F t₂) := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h.le, h]
      · simp [h.le, h]
    have hm : m ∈ Ioo (min (F t₁) (F t₂)) (max (F t₁) (F t₂)) := by
      constructor
      · rcases le_total (F t₁) (F t₂) with h | h
        · rw [min_eq_left h] at hlo ⊢; rw [max_eq_right h] at hlo; simp only [m]; linarith
        · rw [min_eq_right h] at hlo ⊢; rw [max_eq_left h] at hlo; simp only [m]; linarith
      · rcases le_total (F t₁) (F t₂) with h | h
        · rw [max_eq_right h] at hlo ⊢; rw [min_eq_left h] at hlo; simp only [m]; linarith
        · rw [max_eq_left h] at hlo ⊢; rw [min_eq_right h] at hlo; simp only [m]; linarith
    have hev : ∀ᶠ y in 𝓝 m, deriv σ y = 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hm] with y hy
      exact hzero y (Ioo_subset_Icc_self hy)
    exact hna (affine_of_deriv_eventually_const hσ hev)
  · push Not at hcst
    have hFa : ∀ t ∈ ball a ε, F t = F a := fun t ht => hcst t ht a (mem_ball_self hε)
    have hev : ∀ᶠ t in 𝓝 a, deriv σ t = -1 / w := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with t ht
      have hloc : F =ᶠ[𝓝 t] fun _ => F a := by
        filter_upwards [isOpen_ball.mem_nhds ht] with s hs
        exact hFa s hs
      have hd0 : deriv F t = 0 := by rw [hloc.deriv_eq]; simp
      have hdF : HasDerivAt F (w * deriv σ t + 1) t :=
        (((hdiff t).hasDerivAt.const_mul w).add_const c).add (hasDerivAt_id t)
      rw [hdF.deriv] at hd0
      have hw : w ≠ 0 := by
        rintro rfl
        simp at hd0
      field_simp
      linarith
    exact hna (affine_of_deriv_eventually_const hσ hev)

/-- `∑_j f_j (update z i t)_j` splits off the term `j = i`. -/
theorem sum_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ → ℝ) (z : ι → ℝ)
    (i : ι) (t : ℝ) :
    ∑ j, f j (Function.update z i t j) = f i t + ∑ j ∈ univ.erase i, f j (z j) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **End of step (v) of the proof of Theorem `thm:recurrent`.** Let `σ` be analytic and not
affine. If `σ'((W σ(z) + z)_k) (M σ(z))_k = 0` for all `k` and all `z` near `z₀`, then
`M = 0`. -/
theorem eq_zero_of_deriv_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (W M : ι × ι → ℝ) (z₀ : ι → ℝ)
    (h : ∀ᶠ z in 𝓝 z₀, ∀ k, deriv σ (∑ j, W (k, j) * σ (z j) + z k)
      * ∑ j, M (k, j) * σ (z j) = 0) (k j : ι) : M (k, j) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  have hdiff : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  set P : (ι → ℝ) → ℝ := fun z => ∑ j, M (k, j) * σ (z j) with hP
  -- `P = 0` near `z₀`
  have hP0 : ∀ z, dist z z₀ < ε / 2 → P z = 0 := by
    intro z hz
    by_contra hne
    have hcont : Continuous fun t : ℝ => P (Function.update z k t) := by
      have hu : Continuous fun t : ℝ => Function.update z k t :=
        continuous_const.update k continuous_id
      exact continuous_finsetSum _ fun j _ => continuous_const.mul
        (hdiff.continuous.comp ((continuous_apply j).comp hu))
    have hnear : ∀ᶠ t in 𝓝 (z k), P (Function.update z k t) ≠ 0 := by
      refine hcont.continuousAt.eventually_ne ?_
      simpa using hne
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨t, ht, htd⟩ := exists_near_deriv_ne hσ hna (z k) (W (k, k))
      (∑ j ∈ univ.erase k, W (k, j) * σ (z j)) (lt_min hδ (half_pos hε))
    set z' := Function.update z k t
    have hz' : dist z' z₀ < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      by_cases hik : i = k
      · subst hik
        have h1 : dist (z' i) (z i) < ε / 2 := by
          simp only [z', Function.update_self, Real.dist_eq]
          exact lt_of_lt_of_le ht (min_le_right _ _)
        have h2 : dist (z i) (z₀ i) < ε / 2 := lt_of_le_of_lt (dist_le_pi_dist z z₀ i) hz
        linarith [dist_triangle (z' i) (z i) (z₀ i)]
      · simp only [z', Function.update_of_ne hik]
        exact lt_of_le_of_lt (dist_le_pi_dist z z₀ i) (by linarith)
    have hPz' : P z' ≠ 0 := hδP (by
      rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _))
    have hQ := hball hz' k
    have harg : ∑ j, W (k, j) * σ (z' j) + z' k
        = W (k, k) * σ t + ∑ j ∈ univ.erase k, W (k, j) * σ (z j) + t := by
      simp only [z']
      rw [sum_update_eq (fun j s => W (k, j) * σ s) z k t, Function.update_self]
    rw [harg] at hQ
    exact (mul_ne_zero htd hPz') hQ
  -- then `M (k, j) = 0`
  obtain ⟨t, ht, hσt⟩ := exists_near_ne hσ hna (z₀ j) (half_pos hε)
  have hz' : dist (Function.update z₀ j t) z₀ < ε / 2 := by
    rw [dist_pi_lt_iff (half_pos hε)]
    intro i
    by_cases hij : i = j
    · subst hij; simpa [Real.dist_eq] using ht
    · simp [Function.update_of_ne hij, half_pos hε]
  have h1 := hP0 _ hz'
  have h2 := hP0 z₀ (by simp [half_pos hε])
  simp only [hP] at h1 h2
  rw [sum_update_eq (fun i s => M (k, i) * σ s) z₀ j t] at h1
  rw [← Finset.add_sum_erase _ _ (mem_univ j)] at h2
  have : M (k, j) * (σ t - σ (z₀ j)) = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hσt)

end Recurrent

end ConservationLaws
