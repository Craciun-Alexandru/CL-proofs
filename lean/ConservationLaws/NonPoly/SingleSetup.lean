/-
Tools for the proof of Lemma `na-lem:single` (sections/appendix/c-no-laws.tex, Subsection
`app-sec:laws`) in a layered network with scalar input: the scalar network ending at a neuron
`v` of a layer `k = m + 2` whose layer `k - 1 = m + 1` consists of one neuron `v'`. Then
`u_v = ω σ(u_{v'}) + b`, with the weight `ω` of the edge `v' → v` and the bias `b` of `v`.

* `analyticAt_pa_prod`: `u_v(θ, x)` is analytic in the pair `(θ, x)`.
* `contDiff_gradient_pa_prod`: `∇_θ u_v(θ, x)` is smooth in the pair `(θ, x)`.
* `exists_contDiff_eq_near`: a vector field smooth near a point agrees near this point with a
  smooth vector field on the whole space (a bump function).
* `fderiv_pa_single`: the variation `u̇_v = ω̇ σ(u_{v'}) + ω σ'(u_{v'}) u̇_{v'} + ḃ`.
* `fderiv_gradient_pa_single`: hence `F^x φ = σ(u_{v'}) ∂_ω φ + ω σ'(u_{v'}) F'^x φ + ∂_b φ`.
* `tw_single`: `t = ω² / 2`.
* `exists_generic_single`: in every nonempty open set of parameters and of inputs there are
  `θ₀`, `x₀` with `ω ≠ 0`, `σ(u_{v'}(x₀)) ≠ 0` and `∂_x σ(u_{v'}(x₀)) ≠ 0`.
-/
import ConservationLaws.NonPoly.LiftNet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric

/-! ### Joint regularity in the parameter and the input -/

/-- The pre-activation `G.pre σ θ (x, …, x) v` is analytic in the pair `(θ, x)`. -/
theorem Graph.analyticAt_pre_prod {V : Type*} [Fintype V] {G : Graph V} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (v : V) (q : G.Param × ℝ) :
    AnalyticAt ℝ (fun q : G.Param × ℝ => G.pre σ q.1 (fun _ => q.2) v) q := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun q : G.Param × ℝ => G.pre σ q.1 (fun _ => q.2) v) = fun q =>
        (∑ a, if G.adj a v then Graph.weight q.1 a v * G.act σ q.1 (fun _ => q.2) a else 0)
          + Graph.bias q.1 v :=
      funext fun q => Graph.pre_eq_sum_ite σ q.1 _ v
    rw [hfun]
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun a _ => ?_) ?_
    · by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        refine AnalyticAt.fun_mul ?_ ?_
        · have e : (fun q : G.Param × ℝ => Graph.weight q.1 a v)
              = ⇑((Graph.weightL (G := G) a v).comp (ContinuousLinearMap.fst ℝ G.Param ℝ)) := by
            funext q; simp
          rw [e]
          exact ContinuousLinearMap.analyticAt _ _
        · by_cases ha : G.IsInput a
          · simp only [Graph.act_of_isInput σ _ _ ha]
            exact analyticAt_snd
          · simp only [Graph.act_of_not_isInput σ _ _ ha]
            exact (hσ _ (mem_univ _)).comp (ih a h)
      · simp only [h, ↓reduceIte]
        exact analyticAt_const
    · have e : (fun q : G.Param × ℝ => Graph.bias q.1 v)
          = ⇑((Graph.biasL (G := G) v).comp (ContinuousLinearMap.fst ℝ G.Param ℝ)) := by
        funext q; simp
      rw [e]
      exact ContinuousLinearMap.analyticAt _ _

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- **`u_v(θ, x)` is analytic in the pair `(θ, x)`.** -/
theorem analyticAt_pa_prod {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (v : LayeredVertex d)
    (q : (layered d wb).Param × ℝ) :
    AnalyticAt ℝ (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) q :=
  Graph.analyticAt_pre_prod hσ v q

theorem contDiff_pa_prod {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (v : LayeredVertex d)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) := by
  have han : AnalyticOnNhd ℝ (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) univ :=
    fun q _ => analyticAt_pa_prod hσ v q
  exact han.contDiff

/-- **`∇_θ u_v(θ, x)` is smooth in the pair `(θ, x)`.** -/
theorem contDiff_gradient_pa_prod {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (v : LayeredVertex d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : (layered d wb).Param × ℝ => ∇ (fun θ' => pa σ θ' q.2 v) q.1) := by
  have h1 : ContDiff ℝ ω (fun q : (layered d wb).Param × ℝ =>
      fderiv ℝ (fun θ' => pa σ θ' q.2 v) q.1) := by
    refine ContDiff.fderiv (f := fun (q : (layered d wb).Param × ℝ) θ' => pa σ θ' q.2 v)
      ?_ contDiff_fst le_rfl
    have : (Function.uncurry fun (q : (layered d wb).Param × ℝ) θ' => pa σ θ' q.2 v)
        = (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v)
          ∘ (fun p : ((layered d wb).Param × ℝ) × (layered d wb).Param => (p.2, p.1.2)) := by
      funext p; rfl
    rw [this]
    exact (contDiff_pa_prod hσ v).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have h2 := (InnerProductSpace.toDual ℝ (layered d wb).Param).symm.contDiff.comp h1
  exact h2.of_le le_top

/-! ### A bump function -/

/-- **A vector field which is smooth near `p` agrees near `p` with a smooth vector field.** -/
theorem exists_contDiff_eq_near {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} {p : E} {r : ℝ} (hr : 0 < r)
    (hG : ∀ q ∈ ball p r, ContDiffAt ℝ ∞ G q) :
    ∃ G' : E → F, ContDiff ℝ ∞ G' ∧ ∀ q ∈ ball p (r / 2), G' q = G q := by
  let f : ContDiffBump p := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  refine ⟨fun q => f q • G q, contDiff_iff_contDiffAt.mpr fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : dist q p < r
    · exact f.contDiff.contDiffAt.smul (hG q hq)
    · have hev : (fun q => f q • G q) =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {q' : E | 3 * r / 4 < dist q' p} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        have hmem : q ∈ {q' : E | 3 * r / 4 < dist q' p} := by
          simp only [mem_ofPred_eq]; push Not at hq; linarith
        filter_upwards [ho.mem_nhds hmem] with q' hq'
        rw [f.zero_of_le_dist (le_of_lt hq'), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : f q = 1 := f.one_of_mem_closedBall (by
      rw [mem_closedBall]; exact le_of_lt (mem_ball.mp hq))
    simp [h1]

/-! ### The network ending at a neuron above a single neuron -/

section single

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)

/-- The first neuron of the layer `m + 1`; it is the only one if this layer has one neuron. -/
def lowV : LayeredVertex d := ⟨⟨m + 1, by omega⟩, ⟨0, hd _⟩⟩

/-- The neuron `j` of the layer `m + 2`. -/
def topV (j : Fin (d ⟨m + 2, hk⟩)) : LayeredVertex d := ⟨⟨m + 2, hk⟩, j⟩

theorem adj_lowV_topV (j : Fin (d ⟨m + 2, hk⟩)) :
    (layered d wb).adj (lowV hd hk) (topV hk j) := by
  show m + 1 + 1 = m + 2
  rfl

/-- The coordinate of the weight `ω` of the edge `v' → v`. -/
def edgeIdx (j : Fin (d ⟨m + 2, hk⟩)) : (layered d wb).Index :=
  Sum.inl ⟨(lowV hd hk, topV hk j), adj_lowV_topV hd hk j⟩

theorem weight_eq_edgeIdx (θ : (layered d wb).Param) (j : Fin (d ⟨m + 2, hk⟩)) :
    Graph.weight θ (lowV hd hk) (topV hk j) = θ (edgeIdx hd hk j) :=
  weight_eq_apply θ ⟨(lowV hd hk, topV hk j), adj_lowV_topV hd hk j⟩

theorem tgt_edgeIdx (j : Fin (d ⟨m + 2, hk⟩)) :
    tgt (edgeIdx (wb := wb) hd hk j) = topV hk j := rfl

theorem not_inNet_lowV_of_tgt {i : (layered d wb).Index} (j : Fin (d ⟨m + 2, hk⟩))
    (hi : tgt i = topV hk j) : ¬ InNet (lowV hd hk) i := by
  rintro (h' | h')
  · rw [hi] at h'; simp [lowV, topV] at h'
  · rw [hi] at h'; simp [lowV, topV] at h'

variable (hd1 : d ⟨m + 1, by omega⟩ = 1)
include hd1

/-- In a layer with one neuron every neuron is `lowV`. -/
theorem eq_lowV (i : Fin (d ⟨m + 1, by omega⟩)) :
    (⟨⟨m + 1, by omega⟩, i⟩ : LayeredVertex d) = lowV hd hk :=
  Sigma.ext rfl (heq_of_eq (Fin.ext (by
    have : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt hd1
    simp [lowV]; omega)))

/-- **The variation of `u_v`**: `u̇_v = ω̇ σ(u_{v'}) + ω σ'(u_{v'}) u̇_{v'} + ḃ`. -/
theorem fderiv_pa_single (hσ : Differentiable ℝ σ) (j : Fin (d ⟨m + 2, hk⟩))
    (θ g : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ (fun θ' => pa σ θ' x (topV hk j)) θ g
      = Graph.weight g (lowV hd hk) (topV hk j) * σ (pa σ θ x (lowV hd hk))
        + Graph.weight θ (lowV hd hk) (topV hk j) * (deriv σ (pa σ θ x (lowV hd hk))
          * fderiv ℝ (fun θ' => pa σ θ' x (lowV hd hk)) θ g)
        + Graph.bias g (topV hk j) := by
  have h1 := fderiv_pa_succ (k := m + 1) hσ hd θ g x hk j
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
  unfold topV
  rw [h1]
  congr 1
  rw [Finset.sum_eq_single (⟨0, hd _⟩ : Fin (d ⟨m + 1, by omega⟩))]
  · rfl
  · intro b _ hb
    exact absurd (Fin.ext (by have : (b : ℕ) < 1 := lt_of_lt_of_eq b.isLt hd1; simp; omega)) hb
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **`F^x φ = σ(u_{v'}) ∂_ω φ + ω σ'(u_{v'}) F'^x φ + ∂_b φ`**, where `∂_b φ` is the bias
of `∇φ` at `v` (zero without biases). -/
theorem fderiv_gradient_pa_single (hσ : Differentiable ℝ σ) (j : Fin (d ⟨m + 2, hk⟩))
    (φ : (layered d wb).Param → ℝ) (θ : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (topV hk j)) θ)
      = σ (pa σ θ x (lowV hd hk)) * fderiv ℝ φ θ (EuclideanSpace.single (edgeIdx hd hk j) 1)
        + Graph.weight θ (lowV hd hk) (topV hk j) * (deriv σ (pa σ θ x (lowV hd hk))
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ))
        + Graph.bias (∇ φ θ) (topV hk j) := by
  rw [fderiv_gradient_comm, fderiv_pa_single hd hk hd1 hσ j θ (∇ φ θ) x,
    weight_eq_edgeIdx, ← fderiv_single_eq, fderiv_gradient_comm φ]
  ring

/-- **`t = ω² / 2`** for the neuron `v`. -/
theorem tw_single (θ : (layered d wb).Param) (j : Fin (d ⟨m + 2, hk⟩)) :
    tw θ (topV hk j) = Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2 := by
  unfold tw
  rw [Finset.sum_eq_single (lowV hd hk)]
  · ring
  · intro a _ ha
    rw [Graph.weight_of_not_adj θ (fun hav => ha ?_)]
    · ring
    obtain ⟨⟨ℓ, hℓ⟩, i⟩ := a
    have h1 : ℓ + 1 = m + 2 := hav
    have h2 : ℓ = m + 1 := by omega
    subst h2
    exact eq_lowV hd hk hd1 i
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- `u_v = ω σ(u_{v'}) + b`. -/
theorem pa_single (j : Fin (d ⟨m + 2, hk⟩)) (θ : (layered d wb).Param) (x : ℝ) :
    pa σ θ x (topV hk j) = Graph.weight θ (lowV hd hk) (topV hk j) * σ (pa σ θ x (lowV hd hk))
      + Graph.bias θ (topV hk j) := by
  unfold pa
  rw [Graph.pre_eq]
  congr 1
  have hnin : ¬ (layered d wb).IsInput (lowV hd hk) := by
    intro hin
    have := (layered.isInput_iff hd _).mp hin
    simp [lowV] at this
  rw [Finset.sum_eq_single (lowV hd hk), Graph.act_of_not_isInput _ _ _ hnin]
  · intro a _ ha
    rw [Graph.weight_of_not_adj θ (fun hav => ha ?_), zero_mul]
    obtain ⟨⟨ℓ, hℓ⟩, i⟩ := a
    have h1 : ℓ + 1 = m + 2 := hav
    have h2 : ℓ = m + 1 := by omega
    subst h2
    exact eq_lowV hd hk hd1 i
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **A generic point.** In every nonempty open set of parameters and every nonempty open set of
inputs there are `θ₀` and `x₀` with `ω ≠ 0`, `σ(u_{v'}(x₀)) ≠ 0` and `∂_x σ(u_{v'}(x₀)) ≠ 0`. -/
theorem exists_generic_single (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd0 : d 0 = 1) (j : Fin (d ⟨m + 2, hk⟩)) {O : Set (layered d wb).Param} (hO : IsOpen O)
    (hOne : O.Nonempty) {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) :
    ∃ θ₀ ∈ O, ∃ x₀ ∈ J, Graph.weight θ₀ (lowV hd hk) (topV hk j) ≠ 0
      ∧ σ (pa σ θ₀ x₀ (lowV hd hk)) ≠ 0
      ∧ deriv (fun x => σ (pa σ θ₀ x (lowV hd hk))) x₀ ≠ 0 := by
  -- the parameters with `ω ≠ 0`
  set S₂ := {θ : (layered d wb).Param | Graph.weight θ (lowV hd hk) (topV hk j) ≠ 0}
  have hS₂o : IsOpen S₂ :=
    isOpen_ne_fun (Graph.contDiff_weight (G := layered d wb) _ _ (n := 0)).continuous
      continuous_const
  have hS₂d : Dense S₂ := by
    have han : AnalyticOnNhd ℝ (fun θ : (layered d wb).Param =>
        Graph.weight θ (lowV hd hk) (topV hk j)) univ := by
      intro θ _
      have e : (fun θ : (layered d wb).Param => Graph.weight θ (lowV hd hk) (topV hk j))
          = ⇑(Graph.weightL (G := layered d wb) (lowV hd hk) (topV hk j)) := by
        funext θ; simp
      rw [e]
      exact ContinuousLinearMap.analyticAt _ _
    refine dense_ne_zero han (e₀ := onesParam) ?_
    rw [weight_onesParam, ite_eq_left (adj_lowV_topV hd hk j)]
    exact one_ne_zero
  -- the parameters at which `u_v` is not constant
  set S₁ := {θ : (layered d wb).Param |
    ∃ x x', pa σ θ x (topV hk j) ≠ pa σ θ x' (topV hk j)}
  have hS₁d : Dense S₁ :=
    dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id (m := m + 1) hk j
      (e₀ := onesParam) (fun _ _ => rfl)
  obtain ⟨θ₁, hθ₁O, hθ₁S₂⟩ := hS₂d.inter_open_nonempty O hO hOne
  obtain ⟨θ₀, ⟨hθ₀O, hθ₀S₂⟩, hθ₀S₁⟩ :=
    hS₁d.inter_open_nonempty (O ∩ S₂) (hO.inter hS₂o) ⟨θ₁, hθ₁O, hθ₁S₂⟩
  refine ⟨θ₀, hθ₀O, ?_⟩
  -- the function `g(x) = σ(u_{v'}(x))`
  set g : ℝ → ℝ := fun x => σ (pa σ θ₀ x (lowV hd hk)) with hg
  have hgan : AnalyticOnNhd ℝ g univ := fun x _ =>
    (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ₀ _ x)
  have hgnc : ∃ x x', g x ≠ g x' := by
    obtain ⟨x, x', hxx⟩ := hθ₀S₁
    refine ⟨x, x', fun he => hxx ?_⟩
    rw [pa_single hd hk hd1, pa_single hd hk hd1]
    simp only [hg] at he
    rw [he]
  have hgd : AnalyticOnNhd ℝ (deriv g) univ := hgan.deriv
  have hg'ne : ∃ x, deriv g x ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x, x', hxx⟩ := hgnc
    exact hxx (is_const_of_deriv_eq_zero (fun z => (hgan z (mem_univ _)).differentiableAt)
      hall x x')
  have hgne : ∃ x, g x ≠ 0 := by
    obtain ⟨x, x', hxx⟩ := hgnc
    by_cases hx : g x = 0
    · exact ⟨x', fun h' => hxx (by rw [hx, h'])⟩
    · exact ⟨x, hx⟩
  obtain ⟨x₁, hx₁⟩ := hg'ne
  obtain ⟨x₂, hx₂⟩ := hgne
  have hD1 := dense_ne_zero hgd (e₀ := x₁) hx₁
  have hD2 := dense_ne_zero hgan (e₀ := x₂) hx₂
  have ho1 : IsOpen {x | deriv g x ≠ 0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x =>
      (hgd x (mem_univ _)).continuousAt) continuous_const
  obtain ⟨x₃, hx₃J, hx₃⟩ := hD1.inter_open_nonempty J hJ hJne
  obtain ⟨x₀, ⟨hx₀J, hx₀d⟩, hx₀g⟩ :=
    hD2.inter_open_nonempty (J ∩ {x | deriv g x ≠ 0}) (hJ.inter ho1) ⟨x₃, hx₃J, hx₃⟩
  exact ⟨x₀, hx₀J, hθ₀S₂, hx₀g, hx₀d⟩

end single

/-! ### The implicit function -/

/-- **The level sets of `σ(u_v(θ, x))`.** If `∂_x σ(u_v(θ₀, x₀)) ≠ 0`, there is a function
`ξ(θ, y)`, analytic near `(θ₀, y₀)`, `y₀ = σ(u_v(θ₀, x₀))`, with `σ(u_v(θ, ξ(θ, y))) = y` and
`ξ(θ, y) ∈ J` there. -/
theorem exists_implicit_pa {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (v : LayeredVertex d)
    {θ₀ : (layered d wb).Param} {x₀ : ℝ} (hder : deriv (fun x => σ (pa σ θ₀ x v)) x₀ ≠ 0)
    {J : Set ℝ} (hJ : IsOpen J) (hx₀ : x₀ ∈ J) :
    ∃ ξ : (layered d wb).Param × ℝ → ℝ, ∃ r > 0, ∀ q ∈ ball (θ₀, σ (pa σ θ₀ x₀ v)) r,
      ContDiffAt ℝ ω ξ q ∧ σ (pa σ q.1 (ξ q) v) = q.2 ∧ ξ q ∈ J := by
  set y₀ := σ (pa σ θ₀ x₀ v)
  set F : ((layered d wb).Param × ℝ) × ℝ → ℝ := fun p => σ (pa σ p.1.1 p.2 v) - p.1.2 with hF
  set u : ((layered d wb).Param × ℝ) × ℝ := ((θ₀, y₀), x₀)
  have hFan : ∀ p, AnalyticAt ℝ F p := by
    intro p
    refine AnalyticAt.sub ?_ (analyticAt_snd.comp analyticAt_fst)
    refine (hσ _ (mem_univ _)).comp ?_
    have h1 := analyticAt_pa_prod (wb := wb) hσ v (p.1.1, p.2)
    have hl : AnalyticAt ℝ (fun p : ((layered d wb).Param × ℝ) × ℝ => (p.1.1, p.2)) p :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    exact AnalyticAt.comp (g := fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v)
      (f := fun p : ((layered d wb).Param × ℝ) × ℝ => (p.1.1, p.2)) h1 hl
  have cdf : ContDiffAt ℝ ω F u := (hFan u).contDiffAt
  have pn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  -- the derivative in `x`
  have hFd : HasFDerivAt F (fderiv ℝ F u) u := (hFan u).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ => (((θ₀, y₀), x) : ((layered d wb).Param × ℝ) × ℝ))
      (((0 : (layered d wb).Param × ℝ), (1 : ℝ))) x₀ := by
    simpa using (hasDerivAt_const x₀ ((θ₀, y₀) : (layered d wb).Param × ℝ)).prodMk
      (hasDerivAt_id x₀)
  have hcomp := hFd.comp_hasDerivAt x₀ hline
  have hc : fderiv ℝ F u ((0 : (layered d wb).Param × ℝ), (1 : ℝ))
      = deriv (fun x => σ (pa σ θ₀ x v)) x₀ := by
    rw [← hcomp.deriv]
    have e : (F ∘ fun x : ℝ => (((θ₀, y₀), x) : ((layered d wb).Param × ℝ) × ℝ))
        = fun x => σ (pa σ θ₀ x v) - y₀ := by
      funext x; rfl
    rw [e, deriv_sub_const]
  set L := fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ ((layered d wb).Param × ℝ) ℝ with hL
  have hL1 : L 1 = deriv (fun x => σ (pa σ θ₀ x v)) x₀ := by
    rw [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hc]
  set c := deriv (fun x => σ (pa σ θ₀ x v)) x₀
  have if₂ : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      have : L c⁻¹ = c⁻¹ * L 1 := by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp [hL1, hder]
    · refine ContinuousLinearMap.ext_ring ?_
      simp [hL1, hder]
  set ξ := cdf.implicitFunction pn if₂
  have hξ0 : ξ (θ₀, y₀) = x₀ := cdf.implicitFunction_apply_self pn if₂
  have hξc : ContDiffAt ℝ ω ξ (θ₀, y₀) := cdf.contDiffAt_implicitFunction pn if₂
  have hev1 : ∀ᶠ q in 𝓝 (θ₀, y₀), ContDiffAt ℝ ω ξ q := hξc.eventually (by simp)
  have hev2 : ∀ᶠ q in 𝓝 (θ₀, y₀), F (q, ξ q) = F u := cdf.eventually_apply_implicitFunction pn if₂
  have hev3 : ∀ᶠ q in 𝓝 (θ₀, y₀), ξ q ∈ J :=
    hξc.continuousAt.eventually_mem (by rw [hξ0]; exact hJ.mem_nhds hx₀)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and (hev2.and hev3))
  refine ⟨ξ, r, hr, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball q hq
  refine ⟨h1, ?_, h3⟩
  have hFu : F u = 0 := by simp [hF, u, y₀]
  rw [hFu] at h2
  simp only [hF] at h2
  linarith

end NonPoly

end ConservationLaws
