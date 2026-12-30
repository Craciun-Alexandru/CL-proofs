/-
**Slices** (Section `an-rad`, paragraph "Paths": "apply the chain lemma on slices"; blueprint
blueprint `paths`, Part C, item C4 with the repair "use balls", and the last paragraph of
Part C, "Alternatively (needs only an open set)").

For an arbitrary network `G` and a family of embedded sub-networks `G'` (all copies of the same
graph, embedded by injective maps `ι j`, no biases in `G'`), whose restrictions together see every
coordinate of the parameter: suppose that

* `G'` has full Lie rank at some parameter, and
* on a dense subset of a nonempty open set `U` of parameters of `G`, every vector of the tangent
  kernel of `G` restricts, on every copy `ι j`, to a vector of the tangent kernel of `G'` at the
  restricted parameter.

Then `G` has full Lie rank at some parameter (`Graph.exists_lieRank_eq_finrank_of_slices`).

Proof: otherwise the theorem of Frobenius (`Family.frobeniusHyp`) gives a nonconstant smooth law
`H` on a connected open `U' ⊆ U`. Its gradient is in the kernel, so by continuity its
restrictions are orthogonal to the fields of `G'` on all of `U'`. On a ball `B(θ₀, ε) ⊆ U'` the
slice `w ↦ H(θ₀ + ext(w - restr θ₀))` is a law of `G'` on the ball `B(restr θ₀, ε)` (the
extension by zero is isometric), hence constant (full rank of `G'` at one parameter and
analyticity, `Graph.eq_of_lieRank_eq_finrank`), so `restr (∇H θ₀) = 0` for every copy, so
`∇H = 0` and `H` is constant: a contradiction.
-/
import ConservationLaws.Frobenius
import ConservationLaws.InputReduction

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-- The slice through `θ₀` along the copy `ι` of `G'`: the parameter `θ₀` with the weights on
the copy replaced by those of `w`. -/
noncomputable def slice (G : Graph V) (G' : Graph V') (ι : V' → V) (θ₀ : G.Param)
    (w : G'.Param) : G.Param :=
  θ₀ + extL (G := G) ι (w - restrL (G' := G') ι θ₀)

section slice

variable {ι : V' → V} (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
  (hnb' : ∀ v, ¬ G'.biased v)
include hι hadj hnb'

theorem inner_ext_ext (η : G'.Param) :
    ⟪ext (G := G) ι η, ext (G := G) ι η⟫ = ⟪η, η⟫ := by
  rw [inner_ext hι hadj, restr_ext hι hadj hnb']

/-- Extension by zero is isometric. -/
theorem norm_ext (η : G'.Param) : ‖ext (G := G) ι η‖ = ‖η‖ := by
  have h := inner_ext_ext hι hadj hnb' η
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem restr_slice (θ₀ : G.Param) (w : G'.Param) :
    restr (G' := G') ι (slice G G' ι θ₀ w) = w := by
  rw [slice, ← restrL_apply, map_add, extL_apply, restrL_apply, restrL_apply,
    restr_ext hι hadj hnb']
  abel

theorem dist_slice (θ₀ : G.Param) (w : G'.Param) :
    dist (slice G G' ι θ₀ w) θ₀ = dist w (restr (G' := G') ι θ₀) := by
  rw [dist_eq_norm, dist_eq_norm, slice, add_sub_cancel_left, extL_apply, restrL_apply,
    norm_ext hι hadj hnb']

omit hι hadj hnb' in
theorem contDiff_slice (θ₀ : G.Param) {n : WithTop ℕ∞} : ContDiff ℝ n (slice G G' ι θ₀) := by
  have h : ContDiff ℝ n (fun w : G'.Param => extL (G := G) ι (w - restrL (G' := G') ι θ₀)) :=
    by fun_prop
  exact contDiff_const.add h

omit hnb' in
/-- The gradient of a function along a slice is the restriction of its gradient. -/
theorem hasGradientAt_comp_slice {θ₀ : G.Param} {w : G'.Param} {H : G.Param → ℝ}
    (hH : DifferentiableAt ℝ H (slice G G' ι θ₀ w)) :
    HasGradientAt (fun w => H (slice G G' ι θ₀ w))
      (restr (G' := G') ι (∇ H (slice G G' ι θ₀ w))) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (slice G G' ι θ₀) (extL (G := G) (G' := G') ι) w := by
    have h := ((extL (G := G) (G' := G') ι).hasFDerivAt (x := w - restrL (G' := G') ι θ₀)).comp w
      ((hasFDerivAt_id w).sub_const (restrL (G' := G') ι θ₀))
    have h' := h.const_add θ₀
    rw [ContinuousLinearMap.comp_id] at h'
    exact h'
  have h2 := hasGradientAt_iff_hasFDerivAt.mp hH.hasGradientAt
  refine (h2.comp w h1).congr_fderiv ?_
  ext η
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, extL_apply, real_inner_comm, inner_ext hι hadj,
    real_inner_comm]

end slice

/-- **Full rank from slices** (Section `an-rad`, paragraph "Paths", last step; blueprint C4 and
the end of Part C). Let `G'` be a graph without biases, embedded into `G` by injective maps `ι j`
which preserve and reflect adjacency, such that a parameter of `G` whose restrictions to all
copies vanish is zero. Let `σ` be real-analytic, let `G'` have full Lie rank at some parameter,
and suppose that on a dense subset `S` of a nonempty open set `U`, every vector `v` orthogonal
to all fields of `G` at `θ` has restrictions orthogonal to all fields of `G'` at the restricted
parameter. Then `G` has full Lie rank at some parameter. -/
theorem exists_lieRank_eq_finrank_of_slices {J : Type*} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (ι : J → V' → V) (hι : ∀ j, Function.Injective (ι j))
    (hadj : ∀ j a v, G'.adj a v ↔ G.adj (ι j a) (ι j v)) (hnb' : ∀ v, ¬ G'.biased v)
    (hcov : ∀ ξ : G.Param, (∀ j, restr (G' := G') (ι j) ξ = 0) → ξ = 0)
    {θc : G'.Param} (hc : (G'.family σ ∅).lieRank θc = finrank ℝ G'.Param)
    {U S : Set G.Param} (hU : IsOpen U) (hUne : U.Nonempty) (hS : U ⊆ closure S)
    (hdesc : ∀ θ ∈ S, θ ∈ U → ∀ v : G.Param, (∀ x o, ⟪v, (G.family σ ∅).field θ x o⟫ = 0) →
      ∀ j x' o', ⟪restr (G' := G') (ι j) v,
        (G'.family σ ∅).field (restr (G' := G') (ι j) θ) x' o'⟫ = 0) :
    ∃ θ, (G.family σ ∅).lieRank θ = finrank ℝ G.Param := by
  by_contra hne
  push Not at hne
  have hlt : ∀ θ ∈ U, (G.family σ ∅).lieRank θ < finrank ℝ G.Param := fun θ _ =>
    lt_of_le_of_ne (Submodule.finrank_le _) (hne θ)
  obtain ⟨U', hU'U, hU', hconn, H, hH, horth, θ₁, h₁, θ₂, h₂, hne'⟩ :=
    Family.frobeniusHyp _ (fun x o => G.contDiff_field hσ x o) U hU hUne hlt
  apply hne'
  have hH1 : ContDiffOn ℝ 1 H U' := hH.of_le (by norm_num)
  have hH2 : ContDiffOn ℝ 2 H U' := hH.of_le (by norm_num)
  -- Step 1: the restrictions of `∇H` are orthogonal to the fields of `G'` on all of `U'`.
  have hstep1 : ∀ θ ∈ U', ∀ j x' o', ⟪restr (G' := G') (ι j) (∇ H θ),
      (G'.family σ ∅).field (restr (G' := G') (ι j) θ) x' o'⟫ = 0 := by
    intro θ hθ j x' o'
    by_contra hne0
    have hcont : ContinuousAt (fun θ => ⟪restrL (G' := G') (ι j) (∇ H θ),
        (G'.family σ ∅).field (restrL (G' := G') (ι j) θ) x' o'⟫) θ := by
      refine ContinuousAt.inner ?_ ?_
      · exact (restrL (ι j)).continuous.continuousAt.comp
          ((Family.continuousOn_gradient hU' hH1).continuousAt (hU'.mem_nhds hθ))
      · exact ((G'.contDiff_field hσ x' o' (n := 0)).continuous.comp
          (restrL (ι j)).continuous).continuousAt
    have hev := (hU'.eventually_mem hθ).and (hcont.eventually_ne hne0)
    obtain ⟨θ', hθ'S, hθ'U, hθ'ne⟩ :=
      ((mem_closure_iff_frequently.mp (hS (hU'U hθ))).and_eventually hev).exists
    exact hθ'ne (hdesc θ' hθ'S (hU'U hθ'U) _ (horth θ' hθ'U) j x' o')
  -- Step 2: on every slice through a point of `U'`, `H` is a law of `G'`, hence constant.
  refine Family.eq_of_gradient_eq_zero_of_isPreconnected hU' hconn hH1 (fun θ₀ hθ₀ => ?_) h₁ h₂
  refine hcov _ fun j => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU' θ₀ hθ₀
  set E := slice G G' (ι j) θ₀ with hE
  set w₀ := restr (G' := G') (ι j) θ₀
  have hmaps : MapsTo E (Metric.ball w₀ ε) U' := fun w hw => hball (by
    rw [Metric.mem_ball, hE, dist_slice (hι j) (hadj j) hnb']; exact hw)
  have hdiff : ∀ w ∈ Metric.ball w₀ ε, DifferentiableAt ℝ H (E w) := fun w hw =>
    (hH1.differentiableOn one_ne_zero (E w) (hmaps hw)).differentiableAt
      (hU'.mem_nhds (hmaps hw))
  have hcomp : ContDiffOn ℝ 2 (fun w => H (E w)) (Metric.ball w₀ ε) :=
    hH2.comp (contDiff_slice θ₀).contDiffOn hmaps
  have horth' : ∀ w ∈ Metric.ball w₀ ε, ∀ x' o',
      ⟪∇ (fun w => H (E w)) w, (G'.family σ ∅).field w x' o'⟫ = 0 := by
    intro w hw x' o'
    rw [(hasGradientAt_comp_slice (hι j) (hadj j) (hdiff w hw)).gradient]
    have := hstep1 (E w) (hmaps hw) j x' o'
    rwa [hE, restr_slice (hι j) (hadj j) hnb'] at this
  have hconst : ∀ w ∈ Metric.ball w₀ ε, H (E w) = H (E w₀) := fun w hw =>
    G'.eq_of_lieRank_eq_finrank hσ hc Metric.isOpen_ball (convex_ball w₀ ε).isPreconnected
      hcomp horth' hw (Metric.mem_ball_self hε)
  have hev : (fun w => H (E w)) =ᶠ[𝓝 w₀] fun _ => H (E w₀) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ hε) hconst
  have hg : ∇ (fun w => H (E w)) w₀ = restr (G' := G') (ι j) (∇ H (E w₀)) :=
    (hasGradientAt_comp_slice (hι j) (hadj j) (hdiff w₀ (Metric.mem_ball_self hε))).gradient
  have hE0 : E w₀ = θ₀ := by
    simp only [hE, slice, w₀, restrL_apply, sub_self, map_zero, add_zero]
  rw [hE0] at hg
  rw [← hg, gradient, hev.fderiv_eq]
  simp

end Graph

end ConservationLaws
