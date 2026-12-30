/-
Theorem `thm:recurrent`, the case without a law: if the feedforward network `(d, m, n)` has no
nonconstant conservation law, neither has the recurrent network.

The proof follows steps (ii)-(v) of the proof of Theorem `thm:recurrent` in the case where the
feedforward network has only constant laws, so that `H = G(W)` near every parameter:
* (ii) on every slice `W = const` the law is a law of the feedforward network, hence locally
  constant there: `∂_η H = 0` (`fderiv_embEta_eq_zero_of_onlyConst`);
* (iii) `∇H = (0, M)` with `M = ∂_W H`, and the equation for `t = 2` reads
  `∑_k V_{ok} σ'(u_{2,k}) (M h_1)_k = 0` (`inner_embW_wpart_gradient`);
* (iv) `M` does not change when `η` moves a little (`gradient_add_embEta`); moving the single
  entry `V_{ok}` gives `σ'(u_{2,k}) (M h_1)_k = 0` (`deriv_mul_eq_zero_of_onlyConst`);
* (v) with `x_1 = x_2 = e_{j₀}` and the column `U[:, j₀]` moving freely, `h_1 = σ(z)` with `z`
  in an open set, and `M = 0` (`eq_zero_of_deriv_mul_eq_zero`). Hence `∇H = 0`.
-/
import ConservationLaws.Recurrent.Moves
import ConservationLaws.Recurrent.Analytic
import ConservationLaws.Unified.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter Metric

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The feedforward network has only constant `C¹` laws on connected open sets. -/
def OnlyConst (G : Graph V) (σ : ℝ → ℝ) : Prop :=
  ∀ U : Set G.Param, IsOpen U → IsPreconnected U → ∀ H : G.Param → ℝ, ContDiffOn ℝ 1 H U →
    (∀ η ∈ U, ∀ x o, ⟪∇ H η, (G.family σ ∅).field η x o⟫ = 0) →
    ∀ η ∈ U, ∀ η' ∈ U, H η = H η'

theorem fderiv_embW (H : RParam G → ℝ) (θ : RParam G) (w : WSpace G) :
    fderiv ℝ H θ (embW w) = ⟪w, wpart (∇ H θ)⟫ := by
  rw [← inner_gradient_eq_fderiv, inner_embW]

theorem fderiv_embEta (H : RParam G → ℝ) (θ : RParam G) (ξ : G.Param) :
    fderiv ℝ H θ (embEta ξ) = ⟪ξ, eta (∇ H θ)⟫ := by
  rw [← inner_gradient_eq_fderiv, inner_embEta]

/-- **Step (ii), no law**: the derivative of the law in the directions of `η` vanishes. -/
theorem fderiv_embEta_eq_zero_of_onlyConst (hG : OutOfHidden G) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (hOC : OnlyConst G σ) {Ω : Set (RParam G)} (hΩ : IsOpen Ω)
    {H : RParam G → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0)
    {θ : RParam G} (hθ : θ ∈ Ω) (ξ : G.Param) : fderiv ℝ H θ (embEta ξ) = 0 := by
  set W := wpart θ
  set f : G.Param → ℝ := fun η => H (embEta η + embW W) with hf
  have hη : eta θ ∈ slice Ω W := by
    show embEta (eta θ) + embW (wpart θ) ∈ Ω
    rw [embEta_add_embW]; exact hθ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slice hΩ W) _ hη
  obtain ⟨hC1, hor⟩ := sliceLaw hG hσ hΩ hH1 horth W
  have hev : f =ᶠ[𝓝 (eta θ)] fun _ => f (eta θ) := by
    filter_upwards [ball_mem_nhds _ hε] with η hη'
    exact hOC _ isOpen_ball (convex_ball _ _).isPreconnected f (hC1.mono hball)
      (fun η h x o => hor η (hball h) x o) η hη' _ (mem_ball_self hε)
  have h0 : fderiv ℝ f (eta θ) = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply _
  exact fderiv_embEta_eq_zero ((hH1.differentiableOn one_ne_zero θ hθ).differentiableAt
    (hΩ.mem_nhds hθ)) h0 ξ

/-- **Step (iii)**: if `∂_η H(θ) = 0`, the equation for `t = 2` becomes
`⟨(0, ∂_W H), ∇_θ y^o_2⟩ = 0`. -/
theorem inner_embW_wpart_gradient {H : RParam G → ℝ} {θ F : RParam G}
    (hA : ∀ ξ, fderiv ℝ H θ (embEta ξ) = 0) (horth : ⟪∇ H θ, F⟫ = 0) :
    ⟪embW (wpart (∇ H θ)), F⟫ = 0 := by
  have h1 : ⟪∇ H θ, F⟫ = ⟪∇ H θ, embEta (eta F)⟫ + ⟪∇ H θ, embW (wpart F)⟫ := by
    rw [← inner_add_right, embEta_add_embW]
  have h2 : ⟪∇ H θ, embEta (eta F)⟫ = 0 := by
    rw [real_inner_comm, inner_gradient_eq_fderiv, hA]
  rw [inner_embW, real_inner_comm, ← inner_embW, real_inner_comm]
  linarith

/-- **Step (iv), no law**: near `θ`, the gradient of the law does not change when `η` moves. -/
theorem gradient_add_embEta {Ω : Set (RParam G)} (hΩ : IsOpen Ω) {H : RParam G → ℝ}
    (hH1 : ContDiffOn ℝ 1 H Ω) (hA : ∀ θ ∈ Ω, ∀ ξ, fderiv ℝ H θ (embEta ξ) = 0)
    {θ : RParam G} (hθ : θ ∈ Ω) :
    ∀ᶠ ξ in 𝓝 (0 : G.Param), θ + embEta ξ ∈ Ω ∧ ∇ H (θ + embEta ξ) = ∇ H θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ θ hθ
  have hc : Tendsto (fun ξ : G.Param => embEta ξ) (𝓝 0) (𝓝 0) := by
    simpa using (embEta : G.Param →L[ℝ] RParam G).continuous.tendsto 0
  filter_upwards [hc (ball_mem_nhds 0 (half_pos hε))] with ξ hξ
  have hξ' : ‖embEta ξ‖ < ε / 2 := by simpa using hξ
  have hdiff : DifferentiableOn ℝ H Ω := hH1.differentiableOn one_ne_zero
  have hmem : ∀ y ∈ ball θ (ε / 2), ∀ s ∈ Icc (0 : ℝ) 1, y + s • embEta ξ ∈ Ω := by
    intro y hy s hs
    apply hball
    rw [mem_ball] at hy ⊢
    calc dist (y + s • embEta ξ) θ ≤ dist y θ + ‖s • embEta ξ‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ dist y θ + ‖embEta ξ‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
      _ < ε := by linarith
  have hloc : (fun y => H (y + embEta ξ)) =ᶠ[𝓝 θ] H := by
    filter_upwards [ball_mem_nhds θ (half_pos hε)] with y hy
    exact eq_add_of_fderiv_eq_zero hΩ hdiff (fun z hz => hA z hz ξ) (hmem y hy)
  refine ⟨by simpa using hmem θ (mem_ball_self (half_pos hε)) 1 (right_mem_Icc.mpr zero_le_one),
    ?_⟩
  have hf : fderiv ℝ H (θ + embEta ξ) = fderiv ℝ H θ := by
    rw [← fderiv_comp_add_right, hloc.fderiv_eq]
  simp only [gradient, hf]

/-- **Step (iv), no law**: `σ'(u_{2,k}) (M h_1)_k = 0` for `M = ∂_W H`. -/
theorem deriv_mul_eq_zero_of_onlyConst (hG' : HiddenOfInput G)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {o₀ : G.Output} (ho₀ : ∀ v : G.Hidden, G.adj v o₀)
    {Ω : Set (RParam G)} (hΩ : IsOpen Ω) {H : RParam G → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (hA : ∀ θ ∈ Ω, ∀ ξ, fderiv ℝ H θ (embEta ξ) = 0)
    (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (1, xs) o⟫ = 0)
    {θ : RParam G} (hθ : θ ∈ Ω) (xs : ℕ → G.Input → ℝ) (v : G.Hidden) :
    deriv σ (preR G σ θ xs 1 v) * ∑ j, wpart (∇ H θ) (v, j) * hid G σ θ xs 1 j = 0 := by
  set e := edgeVec (ho₀ v) with he
  have hc : Tendsto (fun s : ℝ => s • e) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (f := fun s : ℝ => s • e) (by fun_prop) 0 0 (by simp)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp
    (hc.eventually (gradient_add_embEta hΩ hH1 hA hθ))
  set s := δ / 2
  have hs0 : s ≠ 0 := (half_pos hδ).ne'
  obtain ⟨hθ', hgrad⟩ := hδP (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  set θ' := θ + embEta (s • e)
  -- the hidden layer does not see the move
  have hpre : ∀ (t : ℕ) (w : G.Hidden), G.pre σ (eta θ) (xs t) w = G.pre σ (eta θ') (xs t) w := by
    intro t w
    rw [pre_hidden hG' σ _ _ w.2, pre_hidden hG' σ _ _ w.2]
    have hne : (w : V) ≠ o₀ := fun h => output_ne_hidden o₀ w h.symm
    simp [θ', he, Graph.weight_add, Graph.weight_smul, weight_edgeVec, Graph.bias_add,
      Graph.bias_smul, bias_edgeVec, hne]
  have hW : wpart θ = wpart θ' := by simp [θ']
  have hc' := hid_congr (xs := xs) hW hpre 1
  have h1 := inner_embW_wpart_gradient (hA θ hθ) (horth θ hθ xs o₀)
  have h2 := inner_embW_wpart_gradient (hA θ' hθ') (horth θ' hθ' xs o₀)
  rw [inner_embW_field_one hσ] at h1 h2
  rw [hgrad, ← hc'.1, ← hc'.2] at h2
  have hw : ∀ w : G.Hidden, Graph.weight (eta θ') w o₀
      = Graph.weight (eta θ) w o₀ + s * (if w = v then 1 else 0) := by
    intro w
    simp [θ', he, Graph.weight_add, Graph.weight_smul, weight_edgeVec, Subtype.ext_iff]
  simp only [hw, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc] at h2
  have : s * (deriv σ (preR G σ θ xs 1 v) * ∑ j, wpart (∇ H θ) (v, j) * hid G σ θ xs 1 j)
      = 0 := by linear_combination h2 - h1
  exact (mul_eq_zero.mp this).resolve_left hs0

/-- The move of the column `U[:, j₀]` by `c`. -/
noncomputable def colMove {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) (c : G.Hidden → ℝ) :
    G.Param :=
  ∑ v : G.Hidden, c v • edgeVec (hj₀ v)

theorem continuous_colMove {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) :
    Continuous (colMove hj₀) :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const

@[simp] theorem colMove_zero {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) :
    colMove hj₀ 0 = 0 := by
  simp [colMove]

theorem weight_colMove {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) (c : G.Hidden → ℝ)
    (w : G.Hidden) (a : V) :
    Graph.weight (colMove hj₀ c) a w = if a = j₀ then c w else 0 := by
  simp only [colMove, Graph.weight_sum, Graph.weight_smul, weight_edgeVec]
  by_cases ha : a = j₀
  · simp [ha, Subtype.coe_inj]
  · simp [ha]

theorem weight_colMove_out {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) (c : G.Hidden → ℝ)
    (o : G.Output) (a : V) : Graph.weight (colMove hj₀ c) a o = 0 := by
  simp only [colMove, Graph.weight_sum, Graph.weight_smul, weight_edgeVec]
  refine Finset.sum_eq_zero fun w _ => ?_
  have : (o : V) ≠ w.1 := output_ne_hidden o w
  simp [this]

theorem bias_colMove {j₀ : V} (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) (c : G.Hidden → ℝ) (v : V) :
    Graph.bias (colMove hj₀ c) v = 0 := by
  simp [colMove, Graph.bias_sum, Graph.bias_smul, bias_edgeVec]

/-- **Step (v)**: at the input `x_1 = x_2 = e_{j₀}`, after the move of the column `U[:, j₀]` by
`c`, `h_1 = σ(z)` and `u_2 = W σ(z) + z` with `z = U[:, j₀] + b + c`. -/
theorem preR_one_colMove (hG' : HiddenOfInput G) (σ : ℝ → ℝ) {j₀ : G.Input}
    (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) (θ : RParam G) (c : G.Hidden → ℝ) (v : G.Hidden) :
    hid G σ (θ + embEta (colMove hj₀ c)) (fun _ => unitInput j₀) 1 v
        = σ (G.pre σ (eta θ) (unitInput j₀) v + c v) ∧
      preR G σ (θ + embEta (colMove hj₀ c)) (fun _ => unitInput j₀) 1 v
        = ∑ j, θ (Sum.inr (v, j)) * σ (G.pre σ (eta θ) (unitInput j₀) j + c j)
          + (G.pre σ (eta θ) (unitInput j₀) v + c v) := by
  have hp : ∀ w : G.Hidden, G.pre σ (eta (θ + embEta (colMove hj₀ c))) (unitInput j₀) w
      = G.pre σ (eta θ) (unitInput j₀) w + c w := by
    intro w
    rw [pre_unitInput hG' σ _ _ w.2, pre_unitInput hG' σ _ _ w.2]
    simp [Graph.weight_add, Graph.bias_add, weight_colMove, bias_colMove]
    ring
  refine ⟨by rw [hid_one, hp], ?_⟩
  simp only [preR, hid_one, hp]
  simp

/-- **Theorem `thm:recurrent`, no law (core).** Let `G` have one hidden layer, an input `j₀`
connected to every hidden neuron and an output `o₀` connected to every hidden neuron. Let `σ` be
analytic and not affine, and let the feedforward network have only constant laws. Then every
`C¹` function on a connected open set which satisfies the law equations for `t = 1, 2` is
constant. -/
theorem eq_of_onlyConst (hG : OutOfHidden G) (hG' : HiddenOfInput G) {j₀ : G.Input}
    (hj₀ : ∀ v : G.Hidden, G.adj j₀ v) {o₀ : G.Output} (ho₀ : ∀ v : G.Hidden, G.adj v o₀)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b)
    (hOC : OnlyConst G σ) {Ω : Set (RParam G)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {H : RParam G → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (t, xs) o⟫ = 0)
    {θ θ' : RParam G} (hθ : θ ∈ Ω) (hθ' : θ' ∈ Ω) : H θ = H θ' := by
  have hd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ z)).differentiableAt
  have h0 : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0 :=
    fun θ hθ xs o => horth θ hθ 0 (by norm_num) xs o
  have h1 : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (1, xs) o⟫ = 0 :=
    fun θ hθ xs o => horth θ hθ 1 (by norm_num) xs o
  have hA : ∀ θ ∈ Ω, ∀ ξ, fderiv ℝ H θ (embEta ξ) = 0 :=
    fun θ hθ ξ => fderiv_embEta_eq_zero_of_onlyConst hG hd hOC hΩ hH1 h0 hθ ξ
  have hD := fun θ (hθ : θ ∈ Ω) => deriv_mul_eq_zero_of_onlyConst hG' hd ho₀ hΩ hH1 hA h1 hθ
  -- step (v): `∂_W H = 0`
  have hM : ∀ θ ∈ Ω, wpart (∇ H θ) = 0 := by
    intro θ hθ
    set z₀ : G.Hidden → ℝ := fun v => G.pre σ (eta θ) (unitInput j₀) v
    have hev : ∀ᶠ c in 𝓝 (0 : G.Hidden → ℝ), θ + embEta (colMove hj₀ c) ∈ Ω ∧
        ∇ H (θ + embEta (colMove hj₀ c)) = ∇ H θ := by
      have ht : Tendsto (colMove hj₀) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_colMove hj₀).tendsto 0
      exact ht.eventually (gradient_add_embEta hΩ hH1 hA hθ)
    have hev' : ∀ᶠ z in 𝓝 z₀, ∀ k, deriv σ (∑ j, θ (Sum.inr (k, j)) * σ (z j) + z k)
        * ∑ j, wpart (∇ H θ) (k, j) * σ (z j) = 0 := by
      have ht : Tendsto (fun z => z - z₀) (𝓝 z₀) (𝓝 0) :=
        Continuous.tendsto' (f := fun z => z - z₀) (by fun_prop) z₀ 0 (by simp)
      filter_upwards [ht.eventually hev] with z ⟨hzΩ, hzg⟩ k
      have h := hD _ hzΩ (fun _ => unitInput j₀) k
      have hh := fun v => (preR_one_colMove hG' σ hj₀ θ (z - z₀) v).1
      have hp := fun v => (preR_one_colMove hG' σ hj₀ θ (z - z₀) v).2
      simp only [hzg] at h
      rw [hp] at h
      simp only [hh] at h
      simpa [z₀, wpart_apply] using h
    ext ⟨k, j⟩
    exact eq_zero_of_deriv_mul_eq_zero hσ hna (fun p => θ (Sum.inr p))
      (fun p => wpart (∇ H θ) p) z₀ hev' k j
  -- hence `∇H = 0`
  have hgrad : ∀ θ ∈ Ω, ∇ H θ = 0 := by
    intro θ hθ
    have he : eta (∇ H θ) = 0 := by
      have := hA θ hθ (eta (∇ H θ))
      rw [fderiv_embEta] at this
      exact inner_self_eq_zero.mp this
    rw [← embEta_add_embW (∇ H θ), he, hM θ hθ, map_zero, map_zero, add_zero]
  exact Family.eq_of_gradient_eq_zero_of_isPreconnected hΩ hconn hH1 hgrad hθ hθ'

end Recurrent

end ConservationLaws
