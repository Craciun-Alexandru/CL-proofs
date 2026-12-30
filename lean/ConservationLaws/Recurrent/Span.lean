/-
Step (ii) of the proof of Theorem `thm:recurrent` with a law: at a parameter `θ = (η, W)` at
which the feedforward network has `K(η) + m = D`, the `η`-part of the gradient of a law of the
recurrent network lies in the span of the vectors `ζ_k(η)` of the feedforward network
(`eta_gradient_mem_span`). On the slice `W = const` the law is a law of the feedforward
network; its gradient is orthogonal to the evaluation of the Lie algebra of the fields, whose
orthogonal complement is spanned by the `m` independent vectors `ζ_k(η)`.

Then the law is constant along every path inside a fibre of `L = (L_1, …, L_m)` which stays in
such parameters (`eq_of_path`).
-/
import ConservationLaws.Recurrent.Fibre
import ConservationLaws.NoLawC1
import ConservationLaws.LawCountBasis
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Set Module

variable {V : Type*} [Fintype V] {G : Graph V}

/-- In a network with one hidden layer the vectors `ζ_k(η)` are independent if `r ≠ 0` and no
column `V[:,k]` vanishes. -/
theorem linearIndependent_graphZeta (hG' : HiddenOfInput G) (p q : ℝ) {r : ℝ} (hr : r ≠ 0)
    (η : G.Param) (hV : ∀ k : G.Hidden, outSq k η ≠ 0) :
    LinearIndependent ℝ fun k : G.Hidden => Graph.zeta p q r k.1 η := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  obtain ⟨t, ht⟩ : ∃ t, Graph.weight η k t ≠ 0 := by
    by_contra h
    push Not at h
    exact hV k (by simp [outSq, h])
  have hadj : G.adj k t := by
    by_contra h; exact ht (Graph.weight_of_not_adj _ h)
  have hne : ∀ j : G.Hidden, t ≠ j.1 := by
    intro j htj
    exact not_isInput_of_isHidden k.2 (hG' k t (htj ▸ j.2) hadj)
  have h := congrArg (fun ξ : G.Param => Graph.weight ξ k t) hg
  simp only [Graph.weight_sum, Graph.weight_smul, Graph.weight_zeta, hne, ↓reduceIte,
    zero_add, Graph.weight_zero, mul_ite, mul_zero, Subtype.ext_iff.symm,
    Finset.sum_ite_eq, Finset.mem_univ] at h
  have : g k * r * Graph.weight η k t = 0 := by linear_combination -h
  simpa [hr, ht] using this

/-- The gradient of the slice function is the `η`-part of the gradient. -/
theorem gradient_slice {H : RParam G → ℝ} {W : WSpace G} {η : G.Param}
    (hH : DifferentiableAt ℝ H (embEta η + embW W)) :
    ∇ (fun η' => H (embEta η' + embW W)) η = eta (∇ H (embEta η + embW W)) := by
  refine ext_inner_left ℝ fun ξ => ?_
  rw [inner_gradient_eq_fderiv, fderiv_slice hH, ContinuousLinearMap.comp_apply,
    ← inner_gradient_eq_fderiv, inner_embEta]

/-- **Step (ii) with a law.** -/
theorem eta_gradient_mem_span (hG : OutOfHidden G) (hG' : HiddenOfInput G) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ} (hH : PropertyH σ p q r)
    (hbias : ∀ v : G.Hidden, G.biased v.1 ∨ q = 0) {Ω : Set (RParam G)} (hΩ : IsOpen Ω)
    {H : RParam G → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0)
    {η : G.Param} {W : WSpace G} (hmem : embEta η + embW W ∈ Ω)
    (hrank : (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param)
    (hV : ∀ k : G.Hidden, outSq k η ≠ 0) :
    eta (∇ H (embEta η + embW W))
      ∈ Submodule.span ℝ (range fun k : G.Hidden => Graph.zeta p q r k.1 η) := by
  have hd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z := fun z _ => hd z
  have hF : ∀ x o, ContDiff ℝ ∞ fun θ => (G.family σ ∅).field θ x o :=
    fun x o => G.contDiff_field hσ x o
  obtain ⟨hC1, hor⟩ := sliceLaw hG hd hΩ hH1 horth W
  have hgrad := Family.gradient_mem_orthogonal_lieEval hF (isOpen_slice hΩ W) hC1 hor hmem
  rw [gradient_slice ((hH1.differentiableOn one_ne_zero _ hmem).differentiableAt
    (hΩ.mem_nhds hmem))] at hgrad
  have hle : Submodule.span ℝ (range fun k : G.Hidden => Graph.zeta p q r k.1 η)
      ≤ ((G.family σ ∅).lieEval η)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show Graph.zeta p q r k.1 η ∈ _
    rw [← Graph.gradient_Lambda]
    refine Family.gradient_mem_orthogonal_lieEval hF isOpen_univ
      (Graph.contDiff_Lambda p q r k.1).contDiffOn (fun θ _ x o => ?_) (mem_univ η)
    rw [Graph.gradient_Lambda]
    exact Graph.inner_zeta_field hH hK k.2 (hbias k) (by simp [Graph.admissible]) o
  have heq : Submodule.span ℝ (range fun k : G.Hidden => Graph.zeta p q r k.1 η)
      = ((G.family σ ∅).lieEval η)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card (linearIndependent_graphZeta hG' p q hH.r_ne η hV)]
    have h1 := ((G.family σ ∅).lieEval η).finrank_add_finrank_orthogonal
    unfold Family.lieRank at hrank
    omega
  rw [heq]
  exact hgrad

/-- **The law is constant along a path inside a fibre of `L`.** Let `γ` be a path, defined
near `[0, 1]`, along which the neuron laws `L_k` are locally constant, and at whose points the
`η`-part of the gradient of `H` lies in the span of the `ζ_k`. Then `H(γ(1), W) = H(γ(0), W)`. -/
theorem eq_of_path {Ω : Set (RParam G)} (hΩ : IsOpen Ω) {H : RParam G → ℝ}
    (hH1 : ContDiffOn ℝ 1 H Ω) (p q r : ℝ) (W : WSpace G) (γ : ℝ → G.Param)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ s)
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : G.Hidden,
      ∀ᶠ s' in 𝓝 s, G.Lambda p q r k (γ s') = G.Lambda p q r k (γ s))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, embEta (γ s) + embW W ∈ Ω)
    (hspan : ∀ s ∈ Icc (0 : ℝ) 1, eta (∇ H (embEta (γ s) + embW W))
      ∈ Submodule.span ℝ (range fun k : G.Hidden => Graph.zeta p q r k.1 (γ s))) :
    H (embEta (γ 1) + embW W) = H (embEta (γ 0) + embW W) := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => H (embEta (γ s) + embW W)) 0 s := by
    intro s hs
    set θ := embEta (γ s) + embW W
    have hHd : HasFDerivAt H (fderiv ℝ H θ) θ :=
      ((hH1.differentiableOn one_ne_zero _ (hmem s hs)).differentiableAt
        (hΩ.mem_nhds (hmem s hs))).hasFDerivAt
    have hpath : HasDerivAt (fun s => embEta (γ s) + embW W) (embEta (deriv γ s)) s :=
      ((embEta : G.Param →L[ℝ] RParam G).hasFDerivAt.comp_hasDerivAt s
        (hγ s hs).hasDerivAt).add_const _
    have h1 := hHd.comp_hasDerivAt s hpath
    refine HasDerivAt.congr_deriv (f := fun s => H (embEta (γ s) + embW W)) h1 ?_
    -- the derivative vanishes
    rw [← inner_gradient_eq_fderiv, inner_embEta]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)
      (v := fun k : G.Hidden => Graph.zeta p q r k.1 (γ s))).mp (hspan s hs)
    rw [← hc, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right]
    have hk : HasDerivAt (fun s => G.Lambda p q r k (γ s))
        ⟪Graph.zeta p q r k.1 (γ s), deriv γ s⟫ s := by
      have := (Graph.hasGradientAt_Lambda p q r k.1 (γ s)).hasFDerivAt.comp_hasDerivAt s
        (hγ s hs).hasDerivAt
      exact this
    have h0 : HasDerivAt (fun s => G.Lambda p q r k (γ s)) 0 s :=
      (hasDerivAt_const s _).congr_of_eventuallyEq (hL s hs k)
    rw [real_inner_comm, hk.unique h0, mul_zero]
  have hcont : ContinuousOn (fun s => H (embEta (γ s) + embW W)) (Icc 0 1) := fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
    (right_mem_Icc.mpr zero_le_one)

end Recurrent

end ConservationLaws
