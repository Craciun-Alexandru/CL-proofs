/-
Proposition `prop:glue` (c): the kernel of a composition at a generic parameter, and its laws.
Paper: Proposition `prop:glue` (c), proof, last two paragraphs.

* `Blocks.truncAug`: the truncated network together with the coordinates of the later layers as
  further outputs; its kernel is `N^tr(θ) ⊓ later` (`Blocks.kernel_truncAug`), so that
  Lemma `app-s-lem:generic` applies to it.
* `Blocks.kernel_compFamily_generic`: `N(θ) = N^tr(θ) ⊓ later` outside of the zero set of a
  real-analytic function `g ≢ 0`, for a front `h` and a tail on any directed acyclic graph whose
  first-layer vertices all have an input antecedent `a` with `h_a(α₀, ·)` not constant.
* `Blocks.kernel_compFamily_layered_generic`: the same for a fully connected tail, with or
  without biases, under the hypothesis that `h(α₀, ·)` is not constant for one `α₀`.
* `Blocks.IsLaw.of_compFamily`: every conservation law of the composition has zero derivatives
  in the directions of the later layers and is a conservation law of the truncated network.
-/
import ConservationLaws.Blocks.OnePoint

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Blocks

open Graph Module
open scoped RealInnerProductSpace Gradient Topology Classical
open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (G) in
/-- The coordinates of the later layers: the edges out of non-inputs and the biases off the
first layer. -/
def IsLaterIdx : G.Index → Prop
  | Sum.inl e => ¬ G.IsInput e.1.1
  | Sum.inr b => ¬ IsFirst G b.1

variable (G) in
/-- The truncated network with the coordinates of the later layers as further outputs. -/
noncomputable def truncAug (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X ({v // IsFirst G v} ⊕ {j : G.Index // IsLaterIdx G j}) where
  f θ x i := match i with
    | Sum.inl v => (truncFamily G h).f θ x v
    | Sum.inr j => θ (Sum.inr j.1)
  dom _ := univ

theorem mem_later_iff (dθ : CParam G ιA) :
    dθ ∈ later G ιA ↔ ∀ j : {j : G.Index // IsLaterIdx G j}, dθ (Sum.inr j.1) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ ⟨j, hj⟩
    rcases j with e | b
    · have := h1 e.1.1 e.1.2 hj
      simpa [weight, e.2] using this
    · have := h2 b.1 hj
      simpa [bias, b.2] using this
  · intro H
    refine ⟨fun a v ha => ?_, fun v hv => ?_⟩
    · unfold weight
      split_ifs with hav
      · exact H ⟨Sum.inl ⟨(a, v), hav⟩, ha⟩
      · rfl
    · unfold bias
      split_ifs with hb
      · exact H ⟨Sum.inr ⟨v, hb⟩, hv⟩
      · rfl

theorem fderiv_coord_cParam (i : ιA ⊕ G.Index) (θ dθ : CParam G ιA) :
    fderiv ℝ (fun θ' : CParam G ιA => θ' i) θ dθ = dθ i := by
  have e : (fun θ' : CParam G ιA => θ' i) = ⇑(EuclideanSpace.proj i : CParam G ιA →L[ℝ] ℝ) :=
    funext fun _ => rfl
  rw [e, (EuclideanSpace.proj i : CParam G ιA →L[ℝ] ℝ).fderiv]
  rfl

theorem kernel_truncAug (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) (θ : CParam G ιA) :
    (truncAug G h).kernel θ = (truncFamily G h).kernel θ ⊓ later G ιA := by
  ext dθ
  rw [Submodule.mem_inf, mem_later_iff, Family.mem_kernel_iff_fderiv,
    Family.mem_kernel_iff_fderiv]
  constructor
  · intro H
    refine ⟨fun x _ v => H x (mem_univ _) (Sum.inl v), fun j => ?_⟩
    obtain ⟨x⟩ : Nonempty X := ⟨0⟩
    have := H x (mem_univ _) (Sum.inr j)
    rwa [show (fun θ' => (truncAug G h).f θ' x (Sum.inr j)) = fun θ' => θ' (Sum.inr j.1) from rfl,
      fderiv_coord_cParam] at this
  · rintro ⟨H1, H2⟩ x _ i
    rcases i with v | j
    · exact H1 x (mem_univ _) v
    · rw [show (fun θ' => (truncAug G h).f θ' x (Sum.inr j)) = fun θ' => θ' (Sum.inr j.1) from rfl,
        fderiv_coord_cParam]
      exact H2 j

theorem analyticOnNhd_field_truncAug {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (x : X) (i : {v // IsFirst G v} ⊕ {j : G.Index // IsLaterIdx G j}) :
    AnalyticOnNhd ℝ (fun θ => (truncAug G h).field θ x i) univ := by
  rcases i with v | j
  · exact analyticOnNhd_field_truncFamily hh x v
  · have H : AnalyticOnNhd ℝ (fun θ' : CParam G ιA => θ' (Sum.inr j.1)) univ := fun θ _ =>
      (EuclideanSpace.proj (Sum.inr j.1) : CParam G ιA →L[ℝ] ℝ).analyticAt θ
    exact analyticOnNhd_gradient H

/-! ### The generic parameter -/

/-- **Proposition `prop:glue` (c), the kernel.** Let `σ` be real analytic on `ℝ` with `1, σ, σ'`
linearly independent over the polynomials, let the front `h(α, x)` be real analytic in
`(α, x) ∈ ℝ^a × X`, and let the tail be a network on any directed acyclic graph `G`, with any
set of biased vertices. Assume that there is `α₀` such that `h(α₀, ·)` is not constant and every
vertex of the first layer has an input antecedent `a` with `h_a(α₀, ·)` not constant. Then for
generic `θ = (α, η)`, namely outside of the zero set of a real-analytic function `g ≢ 0`,
the kernel of the composition is the kernel of the truncated network `x ↦ B h(α, x) + b`,
extended by zero to the later layers:
`N(θ) = N^tr(θ) ⊓ later`. -/
theorem kernel_compFamily_generic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hind : Dilation.Indep3 σ) {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α₀, (∃ a x x', h α₀ x a ≠ h α₀ x' a) ∧
      ∀ v, IsFirst G v → ∃ a : G.Input, G.adj a.1 v ∧ ∃ x x', h α₀ x a ≠ h α₀ x' a) :
    ∃ g : CParam G ιA → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (compFamily G σ h).kernel θ = (truncFamily G h).kernel θ ⊓ later G ιA := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  -- the least dimension of `N^tr(θ) ⊓ later`
  have hex : ∃ m, ∃ θ : CParam G ιA, finrank ℝ ↥((truncFamily G h).kernel θ ⊓ later G ιA) = m :=
    ⟨_, 0, rfl⟩
  set m₀ := Nat.find hex with hm₀
  obtain ⟨θ₀, hθ₀⟩ := Nat.find_spec hex
  have hmin : ∀ θ, m₀ ≤ finrank ℝ ↥((truncFamily G h).kernel θ ⊓ later G ιA) :=
    fun θ => Nat.find_min' hex ⟨θ, rfl⟩
  -- near `θ₀` the dimension is at most `m₀`
  obtain ⟨gT, hgT, hgT0, hgTle⟩ := (truncAug G h).exists_analytic_finrank_kernel_le
    (fun _ _ => mem_univ _) (analyticOnNhd_field_truncAug hh) (θ₀ := θ₀) (n := m₀)
    (by rw [kernel_truncAug h]; exact hθ₀.le)
  -- the admissible parameters
  obtain ⟨α₀, ⟨a₀, x₀, x₀', hne₀⟩, hfirst⟩ := hnc
  choose av hav xv xv' hxv using hfirst
  set gA : CParam G ιA → ℝ := fun θ =>
    (h (cAlpha θ) x₀ a₀ - h (cAlpha θ) x₀' a₀) * ∏ v : {v // IsFirst G v},
      (inPart (cEta θ) (h (cAlpha θ) (xv v.1 v.2)) v.1
        - inPart (cEta θ) (h (cAlpha θ) (xv' v.1 v.2)) v.1) with hgA
  have hgAan : AnalyticOnNhd ℝ gA univ := by
    intro θ _
    refine AnalyticAt.fun_mul ((analyticAt_front hh _ _ θ).sub (analyticAt_front hh _ _ θ))
      (Finset.analyticAt_fun_prod _ fun v _ => ?_)
    have h1 := analyticAt_truncFamily hh (xv v.1 v.2) v.1 θ
    have h2 := analyticAt_truncFamily hh (xv' v.1 v.2) v.1 θ
    have e : (fun θ' : CParam G ιA => inPart (cEta θ') (h (cAlpha θ') (xv v.1 v.2)) v.1
        - inPart (cEta θ') (h (cAlpha θ') (xv' v.1 v.2)) v.1)
        = (fun θ' : CParam G ιA => inPart (cEta θ') (h (cAlpha θ') (xv v.1 v.2)) v.1
            + bias (cEta θ') v.1)
          - (fun θ' : CParam G ιA => inPart (cEta θ') (h (cAlpha θ') (xv' v.1 v.2)) v.1
            + bias (cEta θ') v.1) := by
      funext θ'; simp only [Pi.sub_apply]; ring
    rw [e]
    exact h1.sub h2
  set ηA : G.Param := rowParam G (fun v a =>
    if hv : IsFirst G v then (if a = (av v hv).1 then 1 else 0) else 0) (fun _ => 0) (fun _ => 1)
  have hgAne : gA (cMk α₀ ηA) ≠ 0 := by
    simp only [hgA, cAlpha_cMk, cEta_cMk]
    refine mul_ne_zero (sub_ne_zero.mpr hne₀) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    have hin : ∀ y, inPart ηA y v.1 = y (av v.1 v.2) := by
      intro y
      unfold inPart
      rw [Finset.sum_eq_single (av v.1 v.2)]
      · rw [weight_rowParam]
        simp [hav v.1 v.2, v.2]
      · intro b _ hb
        have hb' : b.1 ≠ (av v.1 v.2).1 := fun e => hb (Subtype.ext e)
        rw [weight_rowParam]
        simp [hb', v.2]
      · simp
    rw [hin, hin]
    exact sub_ne_zero.mpr (hxv v.1 v.2)
  -- a parameter which is admissible and at which the dimension is `m₀`
  obtain ⟨θ₁, hθ₁T, hθ₁A⟩ : ∃ θ₁, gT θ₁ ≠ 0 ∧ gA θ₁ ≠ 0 := by
    have hopen : IsOpen {θ | gT θ ≠ 0} :=
      isOpen_ne_fun (continuous_iff_continuousAt.mpr fun θ => (hgT θ (mem_univ θ)).continuousAt)
        continuous_const
    obtain ⟨θ, h1, h2⟩ := (Family.dense_ne_zero_of_analytic hgAan hgAne).inter_open_nonempty _
      hopen ⟨θ₀, hgT0⟩
    exact ⟨θ, h1, h2⟩
  have hθ₁le : finrank ℝ ↥((truncFamily G h).kernel θ₁ ⊓ later G ιA) ≤ m₀ := by
    have := hgTle θ₁ hθ₁T
    rwa [kernel_truncAug h] at this
  have hθ₁A' := hθ₁A
  simp only [hgA] at hθ₁A'
  obtain ⟨hA1, hA2⟩ := mul_ne_zero_iff.mp hθ₁A'
  obtain ⟨θs, -, -, hkers, hdims⟩ := exists_kernel_eq_trunc hσ hind hh θ₁
    ⟨a₀, x₀, x₀', sub_ne_zero.mp hA1⟩
    (fun v hv => ⟨xv v hv, xv' v hv, sub_ne_zero.mp
      (Finset.prod_ne_zero_iff.mp hA2 ⟨v, hv⟩ (Finset.mem_univ _))⟩)
  -- the generic dimension of `N(θ)`
  obtain ⟨g, hg, hg0, hgle⟩ := (compFamily G σ h).exists_analytic_finrank_kernel_le
    (fun _ _ => mem_univ _) (analyticOnNhd_field_compFamily hh hσ) (θ₀ := θs) (n := m₀)
    (by rw [hkers]; exact hdims.trans hθ₁le)
  refine ⟨g, hg, ⟨θs, hg0⟩, fun θ hθ => ?_⟩
  exact (Submodule.eq_of_le_of_finrank_le (kernel_trunc_inf_later_le hh hσd θ)
    ((hgle θ hθ).trans (hmin θ))).symm

/-- **Proposition `prop:glue` (c), the kernel, for a fully connected tail.** For the architecture
`(d_0, …, d_h)` with positive widths, with biases (`wb = True`) or without (`wb = False`), and a
real-analytic front `h(α, x)` which is not constant in `x` for some `α`: for generic `θ`,
`N(θ) = N^tr(θ) ⊓ later`. -/
theorem kernel_compFamily_layered_generic {hl : ℕ} {d : Fin (hl + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ)
    {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hind : Dilation.Indep3 σ)
    {h : EuclideanSpace ℝ ιA → X → (layered d wb).Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α x x', h α x ≠ h α x') :
    ∃ g : CParam (layered d wb) ιA → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (compFamily (layered d wb) σ h).kernel θ
        = (truncFamily (layered d wb) h).kernel θ ⊓ later (layered d wb) ιA := by
  obtain ⟨α, x, x', hne⟩ := hnc
  obtain ⟨a, ha⟩ : ∃ a, h α x a ≠ h α x' a := by
    by_contra H
    push Not at H
    exact hne (funext H)
  refine kernel_compFamily_generic hσ hind hh ⟨α, ⟨a, x, x', ha⟩, fun v hv => ⟨a, ?_, x, x', ha⟩⟩
  obtain ⟨b, hb, hbi⟩ := hv
  have ha0 : a.1.1.val = 0 := (layered.isInput_iff hd a.1).mp a.2
  have hb0 : b.1.val = 0 := (layered.isInput_iff hd b).mp hbi
  have hbv : b.1.val + 1 = v.1.val := hb
  show a.1.1.val + 1 = v.1.val
  omega

/-! ### The conservation laws -/

/-- A function continuous on an open set which vanishes on a dense subset of it vanishes on it. -/
theorem eq_zero_of_dense_of_continuousOn {E : Type*} [TopologicalSpace E] {U D : Set E}
    {F : E → ℝ} (hU : IsOpen U) (hD : Dense D) (hF : ContinuousOn F U)
    (h0 : ∀ θ ∈ U, θ ∈ D → F θ = 0) {θ : E} (hθ : θ ∈ U) : F θ = 0 := by
  by_contra hne
  have hev : ∀ᶠ θ' in 𝓝 θ, θ' ∈ U ∧ F θ' ≠ 0 :=
    (hU.eventually_mem hθ).and ((hF.continuousAt (hU.mem_nhds hθ)).eventually_ne hne)
  obtain ⟨θ', hθ'D, hθ'U, hθ'ne⟩ :=
    ((mem_closure_iff_frequently.mp (hD.closure_eq ▸ mem_univ θ)).and_eventually hev).exists
  exact hθ'ne (h0 θ' hθ'U hθ'D)

/-- **Proposition `prop:glue` (c), the laws.** Under the hypotheses of
`kernel_compFamily_generic`, let `H` be a conservation law of the composition on an open set
`U`. Then at every `θ ∈ U` the gradient of `H` has zero entries at the later layers (the weights
out of non-inputs and the biases off the first layer), and `H` is a conservation law of the
truncated network `x ↦ B h(α, x) + b` on `U`. -/
theorem IsLaw.of_compFamily {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hind : Dilation.Indep3 σ) {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α₀, (∃ a x x', h α₀ x a ≠ h α₀ x' a) ∧
      ∀ v, IsFirst G v → ∃ a : G.Input, G.adj a.1 v ∧ ∃ x x', h α₀ x a ≠ h α₀ x' a)
    {U : Set (CParam G ιA)} {H : CParam G ιA → ℝ} (hH : (compFamily G σ h).IsLaw U H) :
    (∀ θ ∈ U, ∇ H θ ∈ later G ιA) ∧ (truncFamily G h).IsLaw U H := by
  obtain ⟨g, hg, ⟨θg, hθg⟩, hgk⟩ := kernel_compFamily_generic hσ hind hh hnc
  have hD : Dense {θ | g θ ≠ 0} := Family.dense_ne_zero_of_analytic hg hθg
  have hgrad : ContinuousOn (∇ H) U := Family.continuousOn_gradient hH.isOpen hH.contDiffOn
  have key : ∀ θ ∈ U, ∇ H θ ∈ (truncAug G h).kernel θ := by
    intro θ hθ x _ i
    refine eq_zero_of_dense_of_continuousOn (F := fun θ' => ⟪∇ H θ', (truncAug G h).field θ' x i⟫)
      hH.isOpen hD ?_ (fun θ' hθ'U hθ'D => ?_) hθ
    · exact hgrad.inner ((analyticOnNhd_field_truncAug hh x i).continuousOn.mono (subset_univ _))
    · have h1 := hH.gradient_mem_kernel hθ'U
      rw [hgk θ' hθ'D, ← kernel_truncAug h] at h1
      exact h1 x (mem_univ _) i
  refine ⟨fun θ hθ => ?_, ⟨hH.isOpen, hH.contDiffOn, fun θ hθ x _ v => ?_⟩⟩
  · have := key θ hθ
    rw [kernel_truncAug h] at this
    exact this.2
  · have := key θ hθ
    rw [kernel_truncAug h] at this
    exact this.1 x (mem_univ _) v

end Blocks

end ConservationLaws
