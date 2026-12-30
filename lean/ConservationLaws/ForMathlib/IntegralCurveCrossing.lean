import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integral curves crossing a hypersurface

Let `Y` be a `C¹` vector field and `ρ` a `C¹` function with `ρ p = 0` and `Dρ(p) (Y p) ≠ 0`, so
that `Y` is transverse to the level set `{ρ = 0}` at `p`. If a set `S` accumulates at `p` and is
invariant along integral curves of `Y`, then `S` meets `{ρ = 0}` in every neighbourhood of `p`:
the integral curve through a point of `S` close to `p` crosses the level set within a short time.

## Main results

* `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem_closedBall`: the
  Picard–Lindelöf theorem, with the additional information that the solution stays in the closed
  ball on which the hypotheses hold.
* `ContDiffAt.exists_forall_mem_closedBall_exists_forall_mem_Icc_mem_closedBall`: for a `C¹`
  vector field, integral curves on a uniform time interval `[-ε, ε]` from all points close to `p`,
  staying in a prescribed ball around `p`.
* `exists_mem_zero_of_invariant`: the crossing statement.
-/

open Set Metric Filter Topology
open scoped NNReal

section PicardLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : E} {a r L K : ℝ≥0}

/-- **Picard–Lindelöf theorem**, with the solution staying in the closed ball `closedBall x₀ a` on
which the hypotheses on the vector field hold. -/
theorem IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem_closedBall
    (hf : IsPicardLindelof f t₀ x₀ a r L K) (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t ∧ α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ⟨?_, α.compProj_mem_closedBall hf.mul_max_le⟩⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

end PicardLindelof

namespace ContDiffAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A vector field which is `C¹` at `p` admits, for every `δ > 0`, integral curves defined on a
common interval `[-ε, ε]` through all points of a ball `closedBall p r`, which stay in
`closedBall p δ`. -/
theorem exists_forall_mem_closedBall_exists_forall_mem_Icc_mem_closedBall {Y : E → E} {p : E}
    (hY : ContDiffAt ℝ 1 Y p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ closedBall p r, ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt α (Y (α t)) (Icc (-ε) ε) t ∧
        α t ∈ closedBall p δ := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hY
  have ha : (0 : ℝ) < a := by
    have h1 := (hpl 0).mul_max_le
    have h2 : (0 : ℝ) ≤ L * max (0 + ε - 0) (0 - (0 - ε)) := by
      have : (0 : ℝ) ≤ max (0 + ε - 0) (0 - (0 - ε)) := le_max_of_le_left (by linarith)
      positivity
    have h3 : (0 : ℝ) < r := hr
    simp only at h1
    linarith
  set a' : ℝ≥0 := min a ⟨δ, hδ.le⟩ with ha'
  have ha'pos : 0 < a' := lt_min (by exact_mod_cast ha) (by exact_mod_cast hδ)
  obtain ⟨ε', hε', hpl'⟩ :=
    (hpl 0).exists_shrink_radius hε (a' := a') (r' := a' / 2) (min_le_left _ _)
      (half_lt_self ha'pos)
  refine ⟨ε', hε', a' / 2, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨α, hα0, hα⟩ := hpl'.exists_eq_forall_mem_Icc_hasDerivWithinAt_and_mem_closedBall hx
  refine ⟨α, hα0, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (0 - ε') (0 + ε') := by simpa using ht
  obtain ⟨h1, h2⟩ := hα t ht'
  refine ⟨by simpa using h1, closedBall_subset_closedBall ?_ h2⟩
  have : (a' : ℝ) ≤ δ := by
    have : a' ≤ ⟨δ, hδ.le⟩ := min_le_right _ _
    exact_mod_cast this
  exact this

end ContDiffAt

section Crossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Auxiliary version of `exists_mem_zero_of_invariant'` with a positive transversality sign. -/
theorem exists_mem_zero_of_invariant_of_pos {Y : E → E} {p : E} (hY : ContDiffAt ℝ 1 Y p)
    {ρ : E → ℝ} (hρ : ContDiffAt ℝ 1 ρ p) (hp : ρ p = 0) (htr : 0 < fderiv ℝ ρ p (Y p))
    {S : Set E} (hS : p ∈ closure S)
    (hinv : ∀ (a b : ℝ) (c : ℝ → E),
      (∀ t ∈ Icc a b, HasDerivWithinAt c (Y (c t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, c t ∈ S → ∀ t' ∈ Icc a b, c t' ∈ S)
    {V : Set E} (hV : V ∈ 𝓝 p) : ∃ q ∈ V, q ∈ S ∧ ρ q = 0 := by
  set m := fderiv ℝ ρ p (Y p) / 2 with hm_def
  have hm : 0 < m := half_pos htr
  have hg : ContinuousAt (fun x ↦ fderiv ℝ ρ x (Y x)) p :=
    (hρ.continuousAt_fderiv one_ne_zero).clm_apply hY.continuousAt
  have h1 : ∀ᶠ x in 𝓝 p, m < fderiv ℝ ρ x (Y x) :=
    hg.eventually (lt_mem_nhds (half_lt_self htr))
  have h2 : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ ρ x :=
    (hρ.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (h1.and (h2.and hV))
  obtain ⟨ε, hε, r, hr, hflow⟩ :=
    hY.exists_forall_mem_closedBall_exists_forall_mem_Icc_mem_closedBall (half_pos hδ)
  have hU : ∀ᶠ x in 𝓝 p, x ∈ ball p r ∧ ρ x ∈ ball (ρ p) (m * ε) :=
    Filter.Eventually.and (ball_mem_nhds p hr) (hρ.continuousAt.eventually (ball_mem_nhds _ (mul_pos hm hε)))
  obtain ⟨q₀, ⟨hq₀r, hq₀ρ⟩, hq₀S⟩ := mem_closure_iff_nhds.mp hS _ hU
  rw [hp, mem_ball, Real.dist_eq, sub_zero] at hq₀ρ
  obtain ⟨α, hα0, hα⟩ := hflow q₀ (ball_subset_closedBall hq₀r)
  have hin : ∀ t ∈ Icc (-ε) ε, α t ∈ ball p δ := fun t ht ↦
    closedBall_subset_ball (half_lt_self hδ) (hα t ht).2
  have hd : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt (fun s ↦ ρ (α s))
      (fderiv ℝ ρ (α t) (Y (α t))) (Icc (-ε) ε) t := fun t ht ↦
    (hball (hin t ht)).2.1.hasFDerivAt.comp_hasDerivWithinAt t (hα t ht).1
  have hcont : ContinuousOn (fun s ↦ ρ (α s)) (Icc (-ε) ε) := fun t ht ↦
    (hd t ht).continuousWithinAt
  have hmono : MonotoneOn (fun s ↦ ρ (α s) - m * s) (Icc (-ε) ε) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hcont.sub (continuousOn_const.mul continuousOn_id))
      (f' := fun t ↦ fderiv ℝ ρ (α t) (Y (α t)) - m) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht ⊢
      have := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      refine HasDerivAt.hasDerivWithinAt ?_
      convert this.fun_sub ((hasDerivAt_id t).const_mul m) using 1
      · funext s
        simp
      · ring
    · rw [interior_Icc] at ht
      have := (hball (hin t (Ioo_subset_Icc_self ht))).1
      have h' : m < fderiv ℝ ρ (α t) (Y (α t)) := this
      linarith
  have hεε : -ε ≤ ε := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, by linarith⟩
  have hq₀ := abs_lt.mp hq₀ρ
  have hneg : ρ (α (-ε)) ≤ 0 := by
    have := hmono (left_mem_Icc.2 hεε) h0 (by linarith)
    simp only [mul_zero, sub_zero, hα0, mul_neg] at this
    linarith
  have hpos : 0 ≤ ρ (α ε) := by
    have := hmono h0 (right_mem_Icc.2 hεε) (by linarith)
    simp only [mul_zero, sub_zero, hα0] at this
    linarith
  obtain ⟨t₁, ht₁, ht₁z⟩ := intermediate_value_Icc hεε hcont ⟨hneg, hpos⟩
  exact ⟨α t₁, (hball (hin t₁ ht₁)).2.2,
    hinv (-ε) ε α (fun t ht ↦ (hα t ht).1) 0 h0 (hα0 ▸ hq₀S) t₁ ht₁, ht₁z⟩

/-- Let `Y` be a vector field and `ρ` a function, both `C¹` at `p`, with `ρ p = 0` and
`Dρ(p) (Y p) ≠ 0`. Let `S` be a set with `p` in its closure which is invariant along integral
curves of `Y` on compact intervals. Then every neighbourhood of `p` contains a point `q ∈ S` with
`ρ q = 0`. -/
theorem exists_mem_zero_of_invariant' {Y : E → E} {p : E} (hY : ContDiffAt ℝ 1 Y p)
    {ρ : E → ℝ} (hρ : ContDiffAt ℝ 1 ρ p) (hp : ρ p = 0) (htr : fderiv ℝ ρ p (Y p) ≠ 0)
    {S : Set E} (hS : p ∈ closure S)
    (hinv : ∀ (a b : ℝ) (c : ℝ → E),
      (∀ t ∈ Icc a b, HasDerivWithinAt c (Y (c t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, c t ∈ S → ∀ t' ∈ Icc a b, c t' ∈ S)
    {V : Set E} (hV : V ∈ 𝓝 p) : ∃ q ∈ V, q ∈ S ∧ ρ q = 0 := by
  rcases htr.lt_or_gt with h | h
  · obtain ⟨q, hqV, hqS, hq⟩ := exists_mem_zero_of_invariant_of_pos hY hρ.neg
      (by simp [hp]) (by simpa [fderiv_neg] using h) hS hinv hV
    exact ⟨q, hqV, hqS, by simpa using hq⟩
  · exact exists_mem_zero_of_invariant_of_pos hY hρ hp h hS hinv hV

end Crossing

/-- Let `Y` and `ρ` be `C¹`, with `ρ p = 0` and `Dρ(p) (Y p) ≠ 0`. Let `S` be a set with `p` in
its closure which is invariant along integral curves of `Y` on compact intervals. Then every
neighbourhood of `p` contains a point `q ∈ S` with `ρ q = 0`. -/
theorem exists_mem_zero_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : E → E}
    (hY : ContDiff ℝ 1 Y) {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) {p : E} (hp : ρ p = 0)
    (htr : fderiv ℝ ρ p (Y p) ≠ 0) {S : Set E} (hS : p ∈ closure S)
    (hinv : ∀ (a b : ℝ) (c : ℝ → E),
      (∀ t ∈ Icc a b, HasDerivWithinAt c (Y (c t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, c t ∈ S → ∀ t' ∈ Icc a b, c t' ∈ S)
    {V : Set E} (hV : V ∈ 𝓝 p) : ∃ q ∈ V, q ∈ S ∧ ρ q = 0 :=
  haveI := FiniteDimensional.completeSpace ℝ E
  exists_mem_zero_of_invariant' hY.contDiffAt hρ.contDiffAt hp htr hS hinv hV
