/-
Step (iii) of the proof of Theorem `thm:recurrent` with a law: near a generic parameter
`θ₀ = (η₀, W₀)`, a law `H` of the recurrent network depends only on `(L(η), W)`, where
`L = (L_1, …, L_m)` are the neuron laws of the feedforward network.

Precisely, `H(η, W) = H(S(L(η)), W)` near `θ₀`, with `S(ℓ) = F(η₀, ℓ)` the point of the fibre
`L = ℓ` obtained from `η₀` by scaling the columns of `V` (`eq_retract`): the path
`s ↦ F(η + s (η₀ - η), L(η))` joins `η` to `S(L(η))` inside the fibre, and the law is constant
along it (`eq_of_path`). Differentiating `H(S(L(η)), W)` gives
`∇H(θ) = ∑_k g_k ζ_k(θ) + (0, M)` where `g_k` and `M` are functions of `(L(η), W)` only
(`gradient_eq_retract`): this is the function `M` of step (iii), and the fact that it depends
only on `(L, W)` is obtained without a regularity statement on the function `G` with
`H = G(L, W)`.
-/
import ConservationLaws.Recurrent.Span

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Set Module Filter Metric

variable {V : Type*} [Fintype V] {G : Graph V}

theorem continuous_lawVec (p q r : ℝ) : Continuous (lawVec (G := G) p q r) :=
  continuous_pi fun k => (Graph.contDiff_Lambda (G := G) p q r k.1 (n := 0)).continuous

theorem hasFDerivAt_lawVec (p q r : ℝ) (η : G.Param) :
    HasFDerivAt (lawVec (G := G) p q r)
      (ContinuousLinearMap.pi fun k : G.Hidden =>
        InnerProductSpace.toDual ℝ G.Param (Graph.zeta p q r k.1 η)) η :=
  hasFDerivAt_pi.2 fun k => (Graph.hasGradientAt_Lambda p q r k.1 η).hasFDerivAt

theorem zetaW_congr (p r : ℝ) (k : G.Hidden) {θ θ' : RParam G} (h : wpart θ = wpart θ') :
    zetaW p r k θ = zetaW p r k θ' := by
  have h' : ∀ i, θ (Sum.inr i) = θ' (Sum.inr i) := fun i => by
    simpa using congrArg (fun w : WSpace G => w i) h
  ext i
  simp [zetaW, h']

section core

variable (hG : OutOfHidden G) (hG' : HiddenOfInput G) {σ : ℝ → ℝ}
  (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ} (hH : PropertyH σ p q r)
  (hbias : ∀ v : G.Hidden, G.biased v.1 ∨ q = 0) {B : Set G.Param} (hB : IsOpen B)
  (hrank : ∀ η ∈ B, (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param)
  {η₀ : G.Param} (hη₀ : η₀ ∈ B) (hV₀ : ∀ k : G.Hidden, outSq k η₀ ≠ 0) {W₀ : WSpace G}
  {Ω : Set (RParam G)} (hΩ : IsOpen Ω) (hθ₀ : embEta η₀ + embW W₀ ∈ Ω) {H : RParam G → ℝ}
  (hH1 : ContDiffOn ℝ 1 H Ω)
  (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0)

include hG hG' hσ hH hbias hB hrank hη₀ hV₀ hΩ hθ₀ hH1 horth in
/-- **`H(η, W) = H(S(L(η)), W)` near `θ₀`.** -/
theorem eq_retract :
    ∀ᶠ θ in 𝓝 (embEta η₀ + embW W₀), (η₀, lawVec p q r (eta θ)) ∈ PSet (G := G) p q r ∧
      embEta (Fib p q r η₀ (lawVec p q r (eta θ))) + embW (wpart θ) ∈ Ω ∧
      H θ = H (embEta (Fib p q r η₀ (lawVec p q r (eta θ))) + embW (wpart θ)) := by
  have hr : r ≠ 0 := hH.r_ne
  set ℓ₀ := lawVec (G := G) p q r η₀ with hℓ₀
  -- the good parameters of the feedforward network
  set B' := B ∩ {η | ∀ k : G.Hidden, outSq k η ≠ 0}
  have hB' : IsOpen B' := by
    refine hB.inter ?_
    have : {η : G.Param | ∀ k : G.Hidden, outSq k η ≠ 0} = ⋂ k, {η | outSq k η ≠ 0} := by
      ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (continuous_outSq k) continuous_const
  set Q : Set (G.Param × WSpace G) := {x | x.1 ∈ B' ∧ embEta x.1 + embW x.2 ∈ Ω}
  have hQ : IsOpen Q := by
    refine (hB'.preimage continuous_fst).inter (hΩ.preimage ?_)
    exact ((embEta : G.Param →L[ℝ] RParam G).continuous.comp continuous_fst).add
      ((embW : WSpace G →L[ℝ] RParam G).continuous.comp continuous_snd)
  obtain ⟨ε, hε, hεQ⟩ := Metric.isOpen_iff.mp hQ (η₀, W₀) ⟨⟨hη₀, hV₀⟩, hθ₀⟩
  -- `F` near `(η₀, ℓ₀)`
  have hP₀ : (η₀, ℓ₀) ∈ PSet (G := G) p q r := mem_PSet_self hr hV₀
  have hFc := (differentiableAt_Fib hP₀).continuousAt
  have hF₀ : Fib p q r η₀ ℓ₀ = η₀ := Fib_self hr hV₀
  have hT : PSet (G := G) p q r ∩ {x | dist (Fib p q r x.1 x.2) η₀ < ε} ∈ 𝓝 (η₀, ℓ₀) := by
    refine inter_mem ((isOpen_PSet p q r).mem_nhds hP₀) ?_
    have := hFc.preimage_mem_nhds (ball_mem_nhds (Fib p q r η₀ ℓ₀) hε)
    refine Filter.mem_of_superset this fun y hy => ?_
    simp only [Set.mem_preimage, Metric.mem_ball, hF₀] at hy
    exact hy
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.mp hT
  -- the conditions on `θ`
  have te : Tendsto (fun θ : RParam G => eta θ) (𝓝 (embEta η₀ + embW W₀)) (𝓝 η₀) := by
    have := (eta : RParam G →L[ℝ] G.Param).continuous.tendsto (embEta η₀ + embW W₀)
    simpa using this
  have tw : Tendsto (fun θ : RParam G => wpart θ) (𝓝 (embEta η₀ + embW W₀)) (𝓝 W₀) := by
    have := (wpart : RParam G →L[ℝ] WSpace G).continuous.tendsto (embEta η₀ + embW W₀)
    simpa using this
  have tl : Tendsto (fun θ : RParam G => lawVec (G := G) p q r (eta θ))
      (𝓝 (embEta η₀ + embW W₀)) (𝓝 ℓ₀) :=
    ((continuous_lawVec (G := G) p q r).tendsto η₀).comp te
  have hc1 : ∀ᶠ θ in 𝓝 (embEta η₀ + embW W₀), dist (eta θ) η₀ < δ :=
    te.eventually (ball_mem_nhds η₀ hδ)
  have hc2 : ∀ᶠ θ in 𝓝 (embEta η₀ + embW W₀), dist (lawVec p q r (eta θ)) ℓ₀ < δ :=
    tl.eventually (ball_mem_nhds ℓ₀ hδ)
  have hc3 : ∀ᶠ θ in 𝓝 (embEta η₀ + embW W₀), dist (wpart θ) W₀ < ε :=
    tw.eventually (ball_mem_nhds W₀ hε)
  filter_upwards [hc1, hc2, hc3] with θ h1 h2 h3
  set η := eta θ
  set ℓ := lawVec (G := G) p q r η
  set W := wpart θ
  set x : ℝ → G.Param × (G.Hidden → ℝ) := fun s => (η + s • (η₀ - η), ℓ) with hx
  have hxc : Continuous x := by
    refine Continuous.prodMk ?_ continuous_const
    exact continuous_const.add (continuous_id.smul continuous_const)
  set J := {s : ℝ | dist (x s) (η₀, ℓ₀) < δ}
  have hJ : IsOpen J := isOpen_lt (hxc.dist continuous_const) continuous_const
  have hIJ : Icc (0 : ℝ) 1 ⊆ J := by
    intro s hs
    show dist (x s) (η₀, ℓ₀) < δ
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, h2⟩
    have : η + s • (η₀ - η) - η₀ = (1 - s) • (η - η₀) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2]),
      ← dist_eq_norm]
    calc (1 - s) * dist η η₀ ≤ 1 * dist η η₀ := by
          gcongr; linarith [hs.1]
      _ < δ := by rw [one_mul]; exact h1
  have hJP : ∀ s ∈ J, x s ∈ PSet (G := G) p q r ∧ Fib p q r (x s).1 (x s).2 ∈ B' ∧
      embEta (Fib p q r (x s).1 (x s).2) + embW W ∈ Ω := by
    intro s hs
    have hT' := hδT (show x s ∈ ball (η₀, ℓ₀) δ from hs)
    have hQ' := hεQ (show (Fib p q r (x s).1 (x s).2, W) ∈ ball (η₀, W₀) ε by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hT'.2, h3⟩)
    exact ⟨hT'.1, hQ'.1, hQ'.2⟩
  set γ : ℝ → G.Param := fun s => Fib p q r (x s).1 (x s).2 with hγ
  have hpath := eq_of_path hΩ hH1 p q r W γ
    (fun s hs => (differentiableAt_Fib (hJP s (hIJ hs)).1).comp s
      (((differentiableAt_const _).add (differentiableAt_id.smul_const _)).prodMk
        (differentiableAt_const _)))
    (fun s hs k => by
      filter_upwards [hJ.mem_nhds (hIJ hs)] with s' hs'
      simp only [hγ]
      rw [Lambda_Fib hG' (hJP s' hs').1, Lambda_Fib hG' (hJP s (hIJ hs)).1])
    (fun s hs => (hJP s (hIJ hs)).2.2)
    (fun s hs => eta_gradient_mem_span hG hG' hσ hH hbias hΩ hH1 horth (hJP s (hIJ hs)).2.2
      (hrank _ (hJP s (hIJ hs)).2.1.1) (hJP s (hIJ hs)).2.1.2)
  have h0 : γ 0 = η := by
    have hP := (hJP 0 (hIJ (left_mem_Icc.mpr zero_le_one))).1
    have hVη : ∀ k : G.Hidden, outSq k η ≠ 0 := fun k => by
      have := rOut_ne hP k
      simp only [hx, zero_smul, add_zero] at this
      exact right_ne_zero_of_mul this
    simp only [hγ, hx, zero_smul, add_zero]
    exact Fib_self hr hVη
  have h1' : γ 1 = Fib p q r η₀ ℓ := by
    simp only [hγ, hx, one_smul, add_sub_cancel]
  have hθ : embEta η + embW W = θ := embEta_add_embW θ
  have hP1 := hJP 1 (hIJ (right_mem_Icc.mpr zero_le_one))
  simp only [hx, one_smul, add_sub_cancel] at hP1
  refine ⟨hP1.1, hP1.2.2, ?_⟩
  rw [h0, h1', hθ] at hpath
  exact hpath.symm

end core

end Recurrent

end ConservationLaws
