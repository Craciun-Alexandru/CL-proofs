/-
Steps (iv) and (v) of the proof of Theorem `thm:recurrent` with a law: at a generic parameter
`θ₀ = (η₀, W₀)` the gradient of a law of the recurrent network lies in the span of the
gradients of the laws `Λ_k`.

By step (iii) (`gradient_eq_retract`), near `θ₀`
`∇H(θ) = ∑_k g_k ζ_k(θ) + (0, M(L(η), W))`. Take `x_1 = x_2 = e_{j₀}` and the parameters
`θ(z, a) = (F(η₀ + (move of U[:, j₀] to z) + a w_k, L(η₀)), W₀)` in the fibre `L = L(η₀)`,
`W = W₀`, so that `M(θ(z, a)) = M₀ := M(L(η₀), W₀)` does not depend on `(z, a)`. The direction
`w_k` changes the weights into the neuron `k` and its bias only, and not `U[k, j₀] + b_k`, so
that the hidden states `h_1 = σ(z)`, `u_2 = W₀ σ(z) + z` do not depend on `a`; but it changes
`L_k` by a nonconstant polynomial in `a`, and so the factor `μ_k` by which `F` scales the column
`V[:, k]`. Since the `ζ_j` are orthogonal to the gradients of the outputs (Proposition `thm:H`),
the law equation for `t = 2` reads `∑_v μ_v V₀[o, v] σ'(u_{2,v}) (M₀ h_1)_v = 0`. Only `μ_k`
moves with `a`, so `V₀[o, k] σ'(u_{2,k}) (M₀ h_1)_k = 0` (step (iv)), and `M₀ = 0` by the
analytic lemma of step (v).
-/
import ConservationLaws.Recurrent.GradForm
import ConservationLaws.Recurrent.NoLaw
import ConservationLaws.ForMathlib.SmallQuadratic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Set Module Filter Metric

variable {V : Type*} [Fintype V] {G : Graph V}

/-- A hidden neuron with a nonzero outgoing weight has a nonzero weight to an output. -/
theorem exists_output_weight_ne (hG' : HiddenOfInput G) {k : G.Hidden} {η : G.Param}
    (h : outSq k η ≠ 0) : ∃ o : G.Output, Graph.weight η k o ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hadj : G.adj k t
  · have ht : G.IsOutput t := by
      refine ⟨⟨k, hadj⟩, fun s hs => ?_⟩
      exact not_isInput_of_isHidden k.2 (hG' k t ⟨⟨k, hadj⟩, s, hs⟩ hadj)
    rw [hno ⟨t, ht⟩, sq, mul_zero]
  · rw [Graph.weight_of_not_adj _ hadj, sq, mul_zero]

section direction

variable {w : G.Param} {k : G.Hidden}

theorem weight_out_eq_zero (hG' : HiddenOfInput G) (hw : ∀ a t, Graph.weight w a t ≠ 0 → t = k.1)
    (v : G.Hidden) (t : V) : Graph.weight w v t = 0 := by
  by_contra h
  have ht := hw _ _ h
  have hadj : G.adj v t := by
    by_contra hn; exact h (Graph.weight_of_not_adj _ hn)
  rw [ht] at hadj
  exact not_isInput_of_isHidden v.2 (hG' _ _ k.2 hadj)

/-- A move of the weights into `k` does not change the outgoing weights. -/
theorem outSq_add_smul (hG' : HiddenOfInput G)
    (hw : ∀ a t, Graph.weight w a t ≠ 0 → t = k.1) (η : G.Param) (a : ℝ) (v : G.Hidden) :
    outSq v (η + a • w) = outSq v η := by
  simp only [outSq, Graph.weight_add, Graph.weight_smul, weight_out_eq_zero hG' hw, mul_zero,
    add_zero]

/-- A move of the weights into `k` and of the bias of `k` does not change the other `L_v`. -/
theorem Lambda_add_smul_of_ne (hG' : HiddenOfInput G)
    (hw : ∀ a t, Graph.weight w a t ≠ 0 → t = k.1) (hb : ∀ v, Graph.bias w v ≠ 0 → v = k.1)
    (p q r : ℝ) (η : G.Param) (a : ℝ) {v : G.Hidden} (hv : v ≠ k) :
    G.Lambda p q r v (η + a • w) = G.Lambda p q r v η := by
  have hin : ∀ x, Graph.weight w x v = 0 := fun x => by
    by_contra h; exact hv (Subtype.ext (hw _ _ h))
  have hb' : Graph.bias w v = 0 := by
    by_contra h; exact hv (Subtype.ext (hb _ h))
  simp only [Graph.Lambda, Graph.weight_add, Graph.weight_smul, Graph.bias_add, Graph.bias_smul,
    hin, hb', weight_out_eq_zero hG' hw, mul_zero, add_zero]

theorem muF_add_smul_of_ne (hG' : HiddenOfInput G)
    (hw : ∀ a t, Graph.weight w a t ≠ 0 → t = k.1) (hb : ∀ v, Graph.bias w v ≠ 0 → v = k.1)
    (p q r : ℝ) (η : G.Param) (ℓ : G.Hidden → ℝ) (a : ℝ) {v : G.Hidden} (hv : v ≠ k) :
    muF p q r (η + a • w) ℓ v = muF p q r η ℓ v := by
  simp only [muF, Lambda_add_smul_of_ne hG' hw hb p q r η a hv, outSq_add_smul hG' hw]

end direction

section core

variable (hG : OutOfHidden G) (hG' : HiddenOfInput G) {j₀ : G.Input}
  (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) {σ : ℝ → ℝ}
  (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
  {p q r : ℝ} (hH : PropertyH σ p q r)
  (hbias : ∀ v : G.Hidden, G.biased v.1 ∨ q = 0) {w : G.Hidden → G.Param}
  (hw1 : ∀ k a t, Graph.weight (w k) a t ≠ 0 → t = k.1)
  (hw2 : ∀ k v, Graph.bias (w k) v ≠ 0 → v = k.1)
  (hw3 : ∀ k (v : G.Hidden), Graph.weight (w k) j₀ v + Graph.bias (w k) v = 0)
  (hw4 : ∀ (k : G.Hidden) (η : G.Param), ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
    ∀ a, G.Lambda p q r k (η + a • w k) = G.Lambda p q r k η + α * a ^ 2 + β * a)
  {B : Set G.Param} (hB : IsOpen B)
  (hrank : ∀ η ∈ B, (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param)
  {η₀ : G.Param} (hη₀ : η₀ ∈ B) (hV₀ : ∀ k : G.Hidden, outSq k η₀ ≠ 0) {W₀ : WSpace G}
  {Ω : Set (RParam G)} (hΩ : IsOpen Ω) (hθ₀ : embEta η₀ + embW W₀ ∈ Ω) {H : RParam G → ℝ}
  (hH1 : ContDiffOn ℝ 1 H Ω)
  (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (t, xs) o⟫ = 0)

include hG hG' hj₀ hσ hna hH hbias hw1 hw2 hw3 hw4 hB hrank hη₀ hV₀ hΩ hθ₀ hH1 horth in
/-- **Theorem `thm:recurrent`, completeness (core).** Let `G` have one hidden layer, with an
input `j₀` connected to every hidden neuron, let `σ` be analytic, not affine, with property (H)
for `(p, q, r)`, and let the directions `w_k` move only the weights into `k` and the bias of `k`,
leave `U[k, j₀] + b_k` unchanged and change `L_k` by a nonconstant polynomial. Let `η₀` be a
parameter of the feedforward network of full Lie rank `dim - m` on an open set `B`, whose
outgoing columns `V[:, k]` do not vanish. Then for every `W₀` and every `C¹` function `H` on an
open neighbourhood of `θ₀ = (η₀, W₀)` which satisfies the law equations for `t = 1, 2`,
`∇H(θ₀)` lies in the span of the `∇Λ_k(θ₀)`. -/
theorem gradient_mem_span :
    ∇ H (embEta η₀ + embW W₀) ∈ Submodule.span ℝ
      (Set.range fun k : G.Hidden => ∇ (Lambda p q r k) (embEta η₀ + embW W₀)) := by
  have hd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ z)).differentiableAt
  have hr : r ≠ 0 := hH.r_ne
  have h0 : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0 :=
    fun θ hθ xs o => horth θ hθ 0 (by norm_num) xs o
  set θ₀ := embEta η₀ + embW W₀ with hθ₀def
  set ℓ₀ := lawVec (G := G) p q r η₀ with hℓ₀
  set M₀ := mRec p q r η₀ H ℓ₀ W₀ with hM₀
  have hE := gradient_eq_retract hG hG' hσ hH hbias hB hrank hη₀ hV₀ hΩ hθ₀ hH1 h0
  have heta₀ : eta θ₀ = η₀ := by simp [θ₀]
  have hwp₀ : wpart θ₀ = W₀ := by simp [θ₀]
  -- step (iii) at `θ₀`
  obtain ⟨-, hg₀⟩ := hE.self_of_nhds
  rw [heta₀, hwp₀] at hg₀
  suffices hM : M₀ = 0 by
    rw [hg₀, ← hM₀, hM, map_zero, add_zero]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, gradient_Lambda p q r k θ₀⟩)
  -- the parameters `θ(z, a)`
  set z₀ : G.Hidden → ℝ := fun v => G.pre σ η₀ (unitInput j₀) v with hz₀
  set η₁ : (G.Hidden → ℝ) → G.Param := fun z => η₀ + colMove hj₀ (z - z₀) with hη₁
  set Θ : (G.Hidden → ℝ) → G.Hidden → ℝ → RParam G :=
    fun z k a => embEta (Fib p q r (η₁ z + a • w k) ℓ₀) + embW W₀ with hΘ
  have hP₀ : (η₀, ℓ₀) ∈ PSet (G := G) p q r := mem_PSet_self hr hV₀
  have hF₀ : Fib p q r η₀ ℓ₀ = η₀ := Fib_self hr hV₀
  have hev : ∀ k, ∀ᶠ y : (G.Hidden → ℝ) × ℝ in 𝓝 (z₀, 0),
      (η₁ y.1 + y.2 • w k, ℓ₀) ∈ PSet (G := G) p q r ∧ Θ y.1 k y.2 ∈ Ω ∧
      ((η₀, lawVec p q r (eta (Θ y.1 k y.2))) ∈ PSet (G := G) p q r ∧
        ∇ H (Θ y.1 k y.2) = ∑ k', gCoef p q r η₀ H (lawVec p q r (eta (Θ y.1 k y.2)))
            (wpart (Θ y.1 k y.2)) k' • zeta p q r k' (Θ y.1 k y.2)
          + embW (mRec p q r η₀ H (lawVec p q r (eta (Θ y.1 k y.2))) (wpart (Θ y.1 k y.2)))) := by
    intro k
    have hc1 : Continuous fun y : (G.Hidden → ℝ) × ℝ => η₁ y.1 + y.2 • w k :=
      (continuous_const.add ((continuous_colMove hj₀).comp
        (continuous_fst.sub continuous_const))).add (continuous_snd.smul continuous_const)
    have hv1 : η₁ z₀ + (0 : ℝ) • w k = η₀ := by simp [η₁]
    have tP : Tendsto (fun y : (G.Hidden → ℝ) × ℝ => (η₁ y.1 + y.2 • w k, ℓ₀)) (𝓝 (z₀, 0))
        (𝓝 (η₀, ℓ₀)) := by
      have := (hc1.prodMk (continuous_const (y := ℓ₀))).tendsto (z₀, (0 : ℝ))
      simp only [hv1] at this
      exact this
    have tF : Tendsto (fun y : (G.Hidden → ℝ) × ℝ => Fib p q r (η₁ y.1 + y.2 • w k) ℓ₀)
        (𝓝 (z₀, 0)) (𝓝 η₀) := by
      have := (differentiableAt_Fib hP₀).continuousAt.tendsto.comp tP
      rw [hF₀] at this
      exact this
    have tΘ : Tendsto (fun y : (G.Hidden → ℝ) × ℝ => Θ y.1 k y.2) (𝓝 (z₀, 0)) (𝓝 θ₀) :=
      (((embEta : G.Param →L[ℝ] RParam G).continuous.tendsto η₀).comp tF).add
        tendsto_const_nhds
    exact (tP.eventually ((isOpen_PSet p q r).mem_nhds hP₀)).and
      ((tΘ.eventually (hΩ.mem_nhds hθ₀)).and (tΘ.eventually hE))
  have hev' : ∀ᶠ z in 𝓝 z₀, ∀ k, ∀ᶠ a in 𝓝 (0 : ℝ),
      (η₁ z + a • w k, ℓ₀) ∈ PSet (G := G) p q r ∧ Θ z k a ∈ Ω ∧
      ((η₀, lawVec p q r (eta (Θ z k a))) ∈ PSet (G := G) p q r ∧
        ∇ H (Θ z k a) = ∑ k', gCoef p q r η₀ H (lawVec p q r (eta (Θ z k a)))
            (wpart (Θ z k a)) k' • zeta p q r k' (Θ z k a)
          + embW (mRec p q r η₀ H (lawVec p q r (eta (Θ z k a))) (wpart (Θ z k a)))) := by
    refine Filter.eventually_all.2 fun k => ?_
    have := hev k
    rw [nhds_prod_eq] at this
    exact this.curry
  -- the law equation for `t = 2` at `θ(z, a)`
  set X : (G.Hidden → ℝ) → G.Hidden → ℝ := fun z v =>
    deriv σ (∑ j, W₀ (v, j) * σ (z j) + z v) * ∑ j, M₀ (v, j) * σ (z j) with hX
  have heqn : ∀ z k a, (η₁ z + a • w k, ℓ₀) ∈ PSet (G := G) p q r → Θ z k a ∈ Ω →
      (∇ H (Θ z k a) = ∑ k', gCoef p q r η₀ H (lawVec p q r (eta (Θ z k a)))
            (wpart (Θ z k a)) k' • zeta p q r k' (Θ z k a)
          + embW (mRec p q r η₀ H (lawVec p q r (eta (Θ z k a))) (wpart (Θ z k a)))) →
      ∀ o : G.Output,
        ∑ v, muF p q r (η₁ z + a • w k) ℓ₀ v * (Graph.weight η₀ v o * X z v) = 0 := by
    intro z k a hP hΩ' hgrad o
    have hetaΘ : eta (Θ z k a) = Fib p q r (η₁ z + a • w k) ℓ₀ := by simp [Θ]
    have hwΘ : wpart (Θ z k a) = W₀ := by simp [Θ]
    have hlaw : lawVec p q r (eta (Θ z k a)) = ℓ₀ := by
      funext v
      rw [hetaΘ]
      exact Lambda_Fib hG' hP v
    rw [hlaw, hwΘ] at hgrad
    have h1 := horth _ hΩ' 1 (by norm_num) (fun _ => unitInput j₀) o
    rw [hgrad, inner_add_left, sum_inner] at h1
    simp only [real_inner_smul_left, inner_zeta_field hH hd (hbias _), mul_zero,
      Finset.sum_const_zero, zero_add] at h1
    rw [inner_embW_field_one hd] at h1
    -- the hidden states at `θ(z, a)` are those at `θ₀ + (move of U[:, j₀])`
    have hcong := hid_congr (σ := σ) (θ := Θ z k a) (θ' := θ₀ + embEta (colMove hj₀ (z - z₀)))
      (xs := fun _ => unitInput j₀) (by simp [Θ, θ₀]) (fun t v => by
        rw [hetaΘ, Fib, pre_scaleV hG' σ _ _ _ v.2, pre_unitInput hG' σ _ _ v.2,
          pre_unitInput hG' σ _ _ v.2]
        simp only [θ₀, η₁, map_add, eta_embEta, eta_embW, add_zero, Graph.weight_add,
          Graph.weight_smul, Graph.bias_add, Graph.bias_smul]
        linear_combination a * hw3 k v) 1
    rw [hcong.1, hcong.2] at h1
    have hh := fun v => (preR_one_colMove hG' σ hj₀ θ₀ (z - z₀) v).1
    have hp := fun v => (preR_one_colMove hG' σ hj₀ θ₀ (z - z₀) v).2
    simp only [hp, hh, heta₀] at h1
    have hzz : ∀ v : G.Hidden, G.pre σ η₀ (unitInput j₀) v + (z - z₀) v = z v := fun v => by
      simp [z₀]
    simp only [hzz] at h1
    have hwt : ∀ v : G.Hidden, Graph.weight (eta (Θ z k a)) v o
        = muF p q r (η₁ z + a • w k) ℓ₀ v * Graph.weight η₀ v o := fun v => by
      rw [hetaΘ, Fib, weight_scaleV]; simp only [v.2, ↓reduceDIte]
      have hne : (o : V) ≠ k.1 := output_ne_hidden o k
      have hwo : Graph.weight (w k) v o = 0 := by
        by_contra h; exact hne (hw1 k _ _ h)
      simp only [η₁, Graph.weight_add, Graph.weight_smul, weight_colMove_out, hwo, mul_zero,
        add_zero]
    simp only [hwt] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [X, θ₀, hM₀]
    simp
    ring
  -- step (iv): `σ'(u_{2,k}) (M₀ h_1)_k = 0`
  have hXz : ∀ᶠ z in 𝓝 z₀, ∀ k, X z k = 0 := by
    filter_upwards [hev'] with z hz k
    obtain ⟨o, ho⟩ := exists_output_weight_ne hG' (hV₀ k)
    have hall := hz k
    obtain ⟨hP0, hΩ0, -, hg0⟩ := hall.self_of_nhds
    have he0 := heqn z k 0 hP0 hΩ0 hg0 o
    have hk : ∀ᶠ a in 𝓝 (0 : ℝ), (muF p q r (η₁ z + a • w k) ℓ₀ k
        - muF p q r (η₁ z + (0 : ℝ) • w k) ℓ₀ k) * (Graph.weight η₀ k o * X z k) = 0 := by
      filter_upwards [hall] with a hPΩ
      obtain ⟨hPa, hΩa, -, hga⟩ := hPΩ
      have hea := heqn z k a hPa hΩa hga o
      have hdiff : ∑ v, (muF p q r (η₁ z + a • w k) ℓ₀ v - muF p q r (η₁ z + (0 : ℝ) • w k) ℓ₀ v)
          * (Graph.weight η₀ v o * X z v)
          = (muF p q r (η₁ z + a • w k) ℓ₀ k - muF p q r (η₁ z + (0 : ℝ) • w k) ℓ₀ k)
            * (Graph.weight η₀ k o * X z k) := by
        refine Finset.sum_eq_single k (fun v _ hv => ?_) (by simp)
        rw [muF_add_smul_of_ne hG' (hw1 k) (hw2 k) p q r _ ℓ₀ a hv,
          muF_add_smul_of_ne hG' (hw1 k) (hw2 k) p q r _ ℓ₀ 0 hv, sub_self, zero_mul]
      rw [← hdiff]
      simp only [sub_mul, Finset.sum_sub_distrib, hea, he0, sub_zero]
    by_contra hXk
    have hY : Graph.weight η₀ k o * X z k ≠ 0 := mul_ne_zero ho hXk
    obtain ⟨α, β, hαβ, hL⟩ := hw4 k (η₁ z)
    apply absurd (SmallQuadratic.eq_zero_of_eventually (α := α) (β := β) ?_) (by tauto)
    filter_upwards [hk, hall] with a ha hPΩ
    have hPa := hPΩ.1
    have hμ : muF p q r (η₁ z + a • w k) ℓ₀ k = muF p q r (η₁ z + (0 : ℝ) • w k) ℓ₀ k :=
      sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hY)
    have hsq := congrArg (· ^ 2) hμ
    simp only [muF] at hsq
    rw [Real.sq_sqrt (arg_pos hPa k).le, Real.sq_sqrt (arg_pos hP0 k).le] at hsq
    have hO := rOut_ne hP0 k
    simp only [outSq_add_smul hG' (hw1 k), hL, zero_smul, add_zero] at hsq hO
    rw [div_left_inj₀ hO] at hsq
    linear_combination hsq / 2
  -- step (v): `M₀ = 0`
  ext ⟨k, j⟩
  exact eq_zero_of_deriv_mul_eq_zero hσ hna (fun p => W₀ p) (fun p => M₀ p) z₀ hXz k j

end core

end Recurrent

end ConservationLaws
