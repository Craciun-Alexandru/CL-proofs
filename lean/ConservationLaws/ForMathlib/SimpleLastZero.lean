/-
Stability of a simple last zero under perturbation.

Let `F : E × ℝ → ℝ` be `C¹` near `{x₀} × [τ, b]`. If `t ↦ F(x₀, t)` vanishes at `τ` with
positive derivative and is positive on `(τ, b]`, then for all `x` near `x₀` the function
`t ↦ F(x, t)` has a zero `τ'` close to `τ`, with positive derivative, and is positive on
`(τ', b]`. In particular `τ'` is the largest zero of `F(x, ·)` in `(τ - ε, b]`.

This is the openness argument of Lemma `app-lem:goodopen` (sections/appendix/g-other.tex) for a
single neuron; the statement does not depend on the project.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

open Filter Set
open scoped Topology

/-- The partial derivative in `t` of a function differentiable at `(x, t)`. -/
theorem hasDerivAt_snd_of_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {x : E} {t : ℝ} (hF : DifferentiableAt ℝ F (x, t)) :
    HasDerivAt (fun s => F (x, s)) (fderiv ℝ F (x, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((x, s) : E × ℝ)) ((0 : E), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hF.hasFDerivAt.comp_hasDerivAt t h1

/-- **Stability of a simple last zero.** Let `F : E × ℝ → ℝ` be `C¹` at every point of
`{x₀} × [τ, b]`, with `F(x₀, τ) = 0`, `∂ₜ F(x₀, τ) > 0` and `F(x₀, t) > 0` for `τ < t ≤ b`.
Then for every `ε > 0` and all `x` near `x₀` there is `τ'` with `|τ' - τ| < ε`,
`F(x, τ') = 0`, `∂ₜ F(x, τ') > 0` and `F(x, t) > 0` for `τ' < t ≤ b`. -/
theorem eventually_exists_simple_last_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {x₀ : E} {τ b : ℝ} (hτb : τ < b)
    (hF : ∀ t ∈ Icc τ b, ContDiffAt ℝ 1 F (x₀, t))
    (h0 : F (x₀, τ) = 0) (hd : 0 < deriv (fun t => F (x₀, t)) τ)
    (hpos : ∀ t ∈ Ioc τ b, 0 < F (x₀, t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ τ' ∈ Ioo (τ - ε) (τ + ε), F (x, τ') = 0 ∧
      0 < deriv (fun t => F (x, t)) τ' ∧ ∀ t ∈ Ioc τ' b, 0 < F (x, t) := by
  set D : E × ℝ → ℝ := fun q => fderiv ℝ F q (0, 1) with hD
  have hτ := hF τ ⟨le_rfl, hτb.le⟩
  -- the partial derivative is the derivative of the restriction
  have hderiv : ∀ q : E × ℝ, ContDiffAt ℝ 1 F q → deriv (fun s => F (q.1, s)) q.2 = D q :=
    fun q hq => (hasDerivAt_snd_of_differentiableAt
      (hq.differentiableAt (by norm_num))).deriv
  -- Step 1: near `(x₀, τ)`, `F` is `C¹` and `∂ₜ F > 0`
  have hDc : ContinuousAt D (x₀, τ) := by
    have h := hτ.continuousAt_fderiv (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).continuous.continuousAt.comp h
  have hD0 : 0 < D (x₀, τ) := by rw [← hderiv _ hτ]; exact hd
  have hev : ∀ᶠ q in 𝓝 (x₀, τ), ContDiffAt ℝ 1 F q ∧ 0 < D q :=
    (hτ.eventually (by simp)).and (hDc.eventually (lt_mem_nhds hD0))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨ρ, hρ, hρv⟩ := Metric.mem_nhds_iff.mp hv
  set δ := min (min (ε / 2) (ρ / 2)) ((b - τ) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hδb : τ + δ < b := by
    have : δ ≤ (b - τ) / 2 := min_le_right _ _
    linarith
  have hIv : Icc (τ - δ) (τ + δ) ⊆ v := by
    intro t ht
    apply hρv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δ ≤ ρ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  have hbox : ∀ x ∈ u, ∀ t ∈ Icc (τ - δ) (τ + δ), ContDiffAt ℝ 1 F (x, t) ∧ 0 < D (x, t) :=
    fun x hx t ht => huv ⟨hx, hIv ht⟩
  -- Step 2: for `x ∈ u`, `F(x, ·)` is strictly increasing on `[τ - δ, τ + δ]`
  have hmono : ∀ x ∈ u, StrictMonoOn (fun t => F (x, t)) (Icc (τ - δ) (τ + δ)) := by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · intro t ht
      have h := (hbox x hx t ht).1.continuousAt
      exact (h.comp (Continuous.continuousAt (by fun_prop))).continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [hderiv (x, t) (hbox x hx t ht').1]
      exact (hbox x hx t ht').2
  have hx₀u : x₀ ∈ u := mem_of_mem_nhds hu
  have hm₀ := hmono x₀ hx₀u
  have hlo : F (x₀, τ - δ) < 0 := by
    rw [← h0]
    exact hm₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  -- Step 3: the sign at `τ - δ` persists
  have hev1 : ∀ᶠ x in 𝓝 x₀, F (x, τ - δ) < 0 := by
    have hc := (hbox x₀ hx₀u (τ - δ) ⟨le_rfl, by linarith⟩).1.continuousAt
    have hc' : ContinuousAt (fun x => F (x, τ - δ)) x₀ :=
      ContinuousAt.comp (g := F) (f := fun x => (x, τ - δ)) hc
        (Continuous.continuousAt (by fun_prop))
    exact hc'.eventually (gt_mem_nhds hlo)
  -- Step 4: positivity on `[τ + δ, b]` persists (tube lemma)
  have hev2 : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc (τ + δ) b, 0 < F (x, t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have htb : t ∈ Ioc τ b := ⟨by linarith [ht.1], ht.2⟩
    have hc := (hF t ⟨htb.1.le, htb.2⟩).continuousAt
    exact hc.eventually (lt_mem_nhds (hpos t htb))
  filter_upwards [hu, hev1, hev2] with x hx h1 h2
  have hhi : 0 < F (x, τ + δ) := h2 _ ⟨le_rfl, hδb.le⟩
  have hcont : ContinuousOn (fun t => F (x, t)) (Icc (τ - δ) (τ + δ)) := by
    intro t ht
    have h := (hbox x hx t ht).1.continuousAt
    exact (h.comp (Continuous.continuousAt (by fun_prop))).continuousWithinAt
  obtain ⟨τ', hτ', hz⟩ := intermediate_value_Ioo (by linarith) hcont ⟨h1, hhi⟩
  have hτ'I : τ' ∈ Icc (τ - δ) (τ + δ) := Ioo_subset_Icc_self hτ'
  refine ⟨τ', ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩, hz, ?_, ?_⟩
  · rw [hderiv (x, τ') (hbox x hx τ' hτ'I).1]
    exact (hbox x hx τ' hτ'I).2
  · intro t ht
    by_cases htd : t ≤ τ + δ
    · have := hmono x hx hτ'I ⟨by linarith [hτ'.1, ht.1], htd⟩ ht.1
      simp only at this hz
      rw [hz] at this
      exact this
    · exact h2 t ⟨by linarith, ht.2⟩
