/-
**Proposition `prop:glue` (c)** (Composition, a fully connected last block),
sections/discussion.tex.

The blocks `F_1, …, F_{L-1}` are composed into the front `h(α, x)`, real analytic in the
parameters `α = (θ_1, …, θ_{L-1})` of these blocks and in the input `x`. The last block `F_L` is
the fully connected network of architecture `(d_0, …, d_h)`, with biases (`wb = True`) or
without (`wb = False`), and parameter `η`. The composition is `Blocks.compFamily`, with
parameter `θ = (α, η)`, and the network truncated after the first linear layer of `F_L` is
`Blocks.truncFamily`, `x ↦ B h(α, x) + b`.

"Depends locally only on `θ_1, …, θ_{L-1}` and on the first linear layer of `F_L`" is stated
for the coordinates: two parameters with the same `α`, the same weights out of the inputs and
the same biases of the first layer have the same value of the law, if both lie in one convex
subset of the domain, in particular in a small ball around any given point.
-/
import ConservationLaws.Blocks.Generic
import ConservationLaws.MainText.RationalIndep

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Glue

open Graph Blocks
open scoped RealInnerProductSpace Gradient Topology Classical
open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]

theorem weight_sub' (ξ ζ : G.Param) (a v : V) :
    weight (ξ - ζ) a v = weight ξ a v - weight ζ a v := by
  unfold weight; split_ifs <;> simp

theorem bias_sub' (ξ ζ : G.Param) (v : V) : bias (ξ - ζ) v = bias ξ v - bias ζ v := by
  unfold bias; split_ifs <;> simp

/-- A direction with zero entries at the front, at the weights out of the inputs and at the
biases of the first layer is orthogonal to every direction in `later`. -/
theorem inner_eq_zero_of_mem_later {g dθ : CParam G ιA} (hg : g ∈ later G ιA)
    (hα : cAlpha dθ = 0) (hw : ∀ a v, G.IsInput a → weight (cEta dθ) a v = 0)
    (hb : ∀ v, IsFirst G v → bias (cEta dθ) v = 0) : ⟪g, dθ⟫ = 0 := by
  have hg' := (mem_later_iff g).mp hg
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with a | e | b
  · have : dθ (Sum.inl a) = 0 := by
      have := congrArg (fun α : EuclideanSpace ℝ ιA => α a) hα
      simpa using this
    simp [this]
  · by_cases he : G.IsInput e.1.1
    · have h1 := hw e.1.1 e.1.2 he
      have : dθ (Sum.inr (Sum.inl e)) = 0 := by
        simpa [weight, e.2] using h1
      simp [this]
    · have : g (Sum.inr (Sum.inl e)) = 0 := hg' ⟨Sum.inl e, he⟩
      simp [this]
  · by_cases hf : IsFirst G b.1
    · have h1 := hb b.1 hf
      have : dθ (Sum.inr (Sum.inr b)) = 0 := by
        simpa [bias, b.2] using h1
      simp [this]
    · have : g (Sum.inr (Sum.inr b)) = 0 := hg' ⟨Sum.inr b, hf⟩
      simp [this]

/-- A `C¹` function on an open set `U` whose gradient lies in `later` takes the same value at two
points of a convex subset of `U` which differ only at the later layers. -/
theorem eq_of_gradient_mem_later {U S : Set (CParam G ιA)} {H : CParam G ιA → ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (hgrad : ∀ θ ∈ U, ∇ H θ ∈ later G ιA)
    (hSU : S ⊆ U) (hS : Convex ℝ S) {θ θ' : CParam G ιA} (hθ : θ ∈ S) (hθ' : θ' ∈ S)
    (hα : cAlpha θ = cAlpha θ')
    (hw : ∀ a v, G.IsInput a → weight (cEta θ) a v = weight (cEta θ') a v)
    (hb : ∀ v, IsFirst G v → bias (cEta θ) v = bias (cEta θ') v) : H θ = H θ' := by
  set dθ := θ - θ' with hdθ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, θ' + t • dθ ∈ U := by
    intro t ht
    refine hSU ?_
    have := hS.add_smul_sub_mem hθ' hθ ht
    simpa [hdθ] using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => H (θ' + s • dθ)) 0 t := by
    intro t ht
    have hHd : DifferentiableAt ℝ H (θ' + t • dθ) :=
      (hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hmem t ht))
    have hline : HasDerivAt (fun s : ℝ => θ' + s • dθ) dθ t := by
      simpa using ((hasDerivAt_id t).smul_const dθ).const_add θ'
    have h2 := hHd.hasFDerivAt.comp_hasDerivAt t hline
    have h0 : fderiv ℝ H (θ' + t • dθ) dθ = 0 := by
      rw [← inner_gradient_eq_fderiv, real_inner_comm]
      refine inner_eq_zero_of_mem_later (hgrad _ (hmem t ht)) ?_ ?_ ?_
      · rw [hdθ, map_sub, hα, sub_self]
      · intro a v ha
        rw [hdθ, map_sub, weight_sub', hw a v ha, sub_self]
      · intro v hv
        rw [hdθ, map_sub, bias_sub', hb v hv, sub_self]
    rw [h0] at h2
    exact h2
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => H (θ' + s • dθ)) (fun _ => 0)
    zero_lt_one (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hc
  have : θ' + dθ = θ := by rw [hdθ]; abel
  rw [this] at hc
  linarith

/-- **Proposition `prop:glue` (c).** Let the last block `F_L` be the fully connected network of
architecture `(d_0, …, d_h)` with positive widths, with or without biases, whose activation `σ`
is real analytic with `1, σ, σ'` linearly independent over the rational functions. Let the
composition `h(α, x)` of the other blocks be real analytic in `(α, x)` and, for some `α`, not
constant in `x`. Let `H` be a conservation law of `f = F_L ∘ h` on an open set `U`. Then
* `H` depends locally only on `θ_1, …, θ_{L-1}` and on the first linear layer of `F_L`: on every
  convex subset of `U`, and in particular on a neighbourhood of every point of `U`, `H` takes
  the same value at two parameters with the same front parameter `α`, the same weights out of
  the inputs and the same biases of the first layer;
* `H` is a conservation law of the truncated network `x ↦ B h(α, x) + b` on `U`. -/
theorem glue_tail {hl : ℕ} {d : Fin (hl + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) {wb : Prop}
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hind : IndepRatFun σ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {h : EuclideanSpace ℝ ιA → X → (layered d wb).Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α x x', h α x ≠ h α x')
    {U : Set (CParam (layered d wb) ιA)} {H : CParam (layered d wb) ιA → ℝ}
    (hH : (compFamily (layered d wb) σ h).IsLaw U H) :
    (∀ S ⊆ U, Convex ℝ S → ∀ θ ∈ S, ∀ θ' ∈ S, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (∀ θ₀ ∈ U, ∃ W ∈ 𝓝 θ₀, W ⊆ U ∧ ∀ θ ∈ W, ∀ θ' ∈ W, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ') ∧
    (truncFamily (layered d wb) h).IsLaw U H := by
  have hind3 := (indepRatFun_iff_indep3 hσ).mp hind
  -- the hypothesis of `IsLaw.of_compFamily`, as in `kernel_compFamily_layered_generic`
  have hnc' : ∃ α₀, (∃ a x x', h α₀ x a ≠ h α₀ x' a) ∧ ∀ v, IsFirst (layered d wb) v →
      ∃ a : (layered d wb).Input, (layered d wb).adj a.1 v ∧ ∃ x x', h α₀ x a ≠ h α₀ x' a := by
    obtain ⟨α, x, x', hne⟩ := hnc
    obtain ⟨a, ha⟩ : ∃ a, h α x a ≠ h α x' a := by
      by_contra H
      push Not at H
      exact hne (funext H)
    refine ⟨α, ⟨a, x, x', ha⟩, fun v hv => ⟨a, ?_, x, x', ha⟩⟩
    obtain ⟨b, hb, hbi⟩ := hv
    have ha0 : a.1.1.val = 0 := (layered.isInput_iff hd a.1).mp a.2
    have hb0 : b.1.val = 0 := (layered.isInput_iff hd b).mp hbi
    have hbv : b.1.val + 1 = v.1.val := hb
    show a.1.1.val + 1 = v.1.val
    omega
  obtain ⟨hgrad, htr⟩ := IsLaw.of_compFamily hσ hind3 hh hnc' hH
  have hconv : ∀ S ⊆ U, Convex ℝ S → ∀ θ ∈ S, ∀ θ' ∈ S, cAlpha θ = cAlpha θ' →
      (∀ a v, (layered d wb).IsInput a → weight (cEta θ) a v = weight (cEta θ') a v) →
      (∀ v, IsFirst (layered d wb) v → bias (cEta θ) v = bias (cEta θ') v) → H θ = H θ' :=
    fun S hSU hS θ hθ θ' hθ' hα hw hb =>
      eq_of_gradient_mem_later hH.isOpen hH.contDiffOn hgrad hSU hS hθ hθ' hα hw hb
  refine ⟨hconv, fun θ₀ hθ₀ => ?_, htr⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hH.isOpen θ₀ hθ₀
  exact ⟨Metric.ball θ₀ ε, Metric.ball_mem_nhds θ₀ hε, hball,
    hconv _ hball (convex_ball θ₀ ε)⟩

end Glue

end MainText

end ConservationLaws
