/-
**Theorem `thm:conv`** (Convolutional networks), sections/results.tex.

A convolutional network without padding (`Conv.ConvBox`): `k` spatial dimensions, the input box
`{π ∈ ℕ^k : π_i < M_i}`, `L = h - 1` hidden levels with `C n > 0` channels, and for every weight
layer `n ≤ L` a stride `ρ_n ≥ 1` and a finite window `J_n ⊆ ℕ^k` of offsets with `0 ∈ J_n`
which lies in the box of its level (`hfit`); the positions of the level `n + 1` are the `π`
with `ρ_n π + J_n` inside the level `n`. Kernel sizes and dilations are windows.

* The last layer *on all positions*: the network of the reading architecture
  `(B.toReadArch hfit).toArch` itself, whose last weight layer `L` has the window `J_L`; the
  linear layer with separate weights for all positions of the level `L` is the case
  `J_L =` the box of the level `L` (one output position, `V(π) = K_L[·, ·, π]`). The statements
  hold for every last window.
* The last layer *after global average pooling*: `Cnn.poolFamily` with the factor
  `κ = 1/N`, `N` the number of positions of the level `L`, for which the last weight layer reads
  `κ ∑_τ a^L_c(φ_L(s, τ))` with one weight matrix `V` for all offsets; with `J_L` the box of the
  level `L` this is `c_i + ∑_c V_{ic} (1/N) ∑_π a^L_c(π)`. The statements hold for every
  factor `κ ≠ 0` (`conv_pool`).

For the hidden channel `c` of the level `m + 1` the channel law is
`Λ_c = p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²` (`Arch.Lambda`, resp. `Cnn.LambdaP`,
where `K^out_c = V[:, c]` for the channels of the last hidden level; written out in
`Cnn.LambdaP_eq`). The models of the two last layers are checked in `MainText/ConvModel.lean`:
`Cnn.output_allPositions`, `Cnn.output_pool`.
-/
import ConservationLaws.MainText.ConvParts
import ConservationLaws.MainText.ConvModel
import ConservationLaws.MainText.ConvLaw
import ConservationLaws.MainText.RationalIndep
import ConservationLaws.MainText.RationalAct

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Finset Module ConservationLaws.Conv ConservationLaws.Conv.ReadArch

/-! ### Auxiliary statements -/

/-- The triples of property (H) for `c e^{γ z}`: `p = 0` and `r = q γ` with `q ≠ 0`. -/
theorem propertyH_exp_eq {c γ p q r : ℝ} (hc : c ≠ 0)
    (hH : PropertyH (fun z => c * Real.exp (γ * z)) p q r) : p = 0 ∧ r = q * γ ∧ q ≠ 0 := by
  have hd : ∀ z, deriv (fun z => c * Real.exp (γ * z)) z = c * (Real.exp (γ * z) * (γ * 1)) :=
    fun z => ((((hasDerivAt_id z).const_mul γ).exp).const_mul c).deriv
  have he : ∀ z, (p * z + q) * γ = r := by
    intro z
    have h := hH.eqn z (by fun_prop)
    rw [hd] at h
    have hne : c * Real.exp (γ * z) ≠ 0 := mul_ne_zero hc (Real.exp_pos _).ne'
    have : ((p * z + q) * γ - r) * (c * Real.exp (γ * z)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
  have h0 := he 0
  have h1 := he 1
  have hr : r = q * γ := by linarith
  have hpγ : p * γ = 0 := by linarith
  have hγ : γ ≠ 0 := fun hγ => hH.r_ne (by rw [hr, hγ, mul_zero])
  have hp : p = 0 := (mul_eq_zero.mp hpγ).resolve_right hγ
  exact ⟨hp, hr, fun hq => hH.pq_ne.elim (fun h => h hp) (fun h => h hq)⟩

/-- Completeness is invariant under multiplying all the laws by the same `t ≠ 0`. -/
theorem completeNear_smul {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : Family E X ι} {κ : Type*} [Fintype κ] {Λ Λ' : κ → E → ℝ} {θ₀ : E}
    (h : CompleteNear F Λ θ₀) {t : ℝ} (ht : t ≠ 0) (hΛ : ∀ k θ, Λ' k θ = t * Λ k θ) :
    CompleteNear F Λ' θ₀ := by
  intro Ω H hlaw hθ
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := h Ω H hlaw hθ
  let L : (κ → ℝ) →L[ℝ] (κ → ℝ) := t⁻¹ • ContinuousLinearMap.id ℝ (κ → ℝ)
  have hL : ∀ θ, L (fun k => Λ' k θ) = fun k => Λ k θ := fun θ => by
    funext k
    simp [L, hΛ, inv_mul_cancel_left₀ ht]
  refine ⟨V, hV, L ⁻¹' W, hW.preimage L.continuous, Ψ ∘ L, hΨ.comp_continuousLinearMap L,
    fun θ hθ => ?_⟩
  obtain ⟨h1, h2⟩ := hVW θ hθ
  refine ⟨?_, ?_⟩
  · show L _ ∈ W
    rw [hL]; exact h1
  · simp only [Function.comp_apply, hL]; exact h2

theorem Lambda_exp_eq {N : Arch} {wb : Prop} (q γ : ℝ) (m : ℕ) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) : Arch.Lambda 0 q (q * γ) m c θ = q * Arch.Lambda 0 1 γ m c θ := by
  simp only [Arch.Lambda]; ring

theorem LambdaP_exp_eq {R : ReadArch} {wb : Prop} (q γ : ℝ) (h : R.toArch.Hidden)
    (θs : R.SParam wb) : LambdaP 0 q (q * γ) h θs = q * LambdaP 0 1 γ h θs := by
  simp only [LambdaP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases sidx R wb j with ⟨n, d, d', τ⟩ | ⟨⟨n, d⟩, _⟩ <;> simp only [Arch.wcoef, Arch.bcoef] <;>
    split_ifs <;> ring

variable {σ : ℝ → ℝ}

theorem indep3_or_rat (hσ : AnalyticOnNhd ℝ σ univ)
    (h : IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ)) :
    (AnalyticOnNhd ℝ σ univ ∧ Dilation.Indep3 σ) ∨
      (AnalyticStatement.IsRat σ ∧ ¬ AnalyticStatement.IsPoly σ) := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl ⟨hσ, (indepRatFun_iff_indep3 hσ).mp h⟩
  · exact Or.inr ⟨(isRationalFun_iff_isRat (continuousOn_univ.mp hσ.continuousOn)).mp h1, h2⟩

/-! ### The last layer on all positions -/

/-- **Theorem `thm:conv`, last layer on all positions.** Let `σ` be real-analytic and not
affine, and consider a convolutional network without padding with `L` hidden levels of positive
channel numbers, any strides, windows (kernel sizes) and spatial dimension, whose windows lie in
the boxes of their levels, followed by a linear layer (`J_L`: on all positions of the level `L`
for the box of the level `L`).
* **(a)** If `σ` has property (H) for `(p, q, r)`, the channel law
  `p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²` of every hidden channel `c` is a conservation
  law, and the channel laws are independent off the zero set of a real-analytic `g ≢ 0`.
  Without biases the same holds under (H₀) (`q = 0`).
* **(b)** If `1, σ, σ'` are linearly independent over the rational functions, or `σ` is rational
  and not a polynomial, every conservation law on a connected open set is constant, with and
  without biases.
* **(c)** If `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, then with biases the channel laws (for every
  triple of property (H)) are complete near every parameter off the zero set of a real-analytic
  `g ≢ 0`, and without biases every conservation law on a connected open set is constant. -/
theorem conv_allPositions (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        ((B.toReadArch hfit).toArch.family True σ ∅).IsLaw univ (Arch.Lambda p q r h.1.1 h.2)) ∧
      ∃ g : (B.toReadArch hfit).toArch.Param True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (Arch.Lambda p q r h.1.1 h.2) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        ((B.toReadArch hfit).toArch.family False σ ∅).IsLaw univ (Arch.Lambda p 0 r h.1.1 h.2)) ∧
      ∃ g : (B.toReadArch hfit).toArch.Param False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (Arch.Lambda p 0 r h.1.1 h.2) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).toArch.Param wb))
        (H : (B.toReadArch hfit).toArch.Param wb → ℝ),
        ((B.toReadArch hfit).toArch.family wb σ ∅).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).toArch.Param True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear ((B.toReadArch hfit).toArch.family True σ ∅)
            (fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda p q r h.1.1 h.2) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).toArch.Param False))
        (H : (B.toReadArch hfit).toArch.Param False → ℝ),
        ((B.toReadArch hfit).toArch.family False σ ∅).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hC' : ∀ n ≤ (B.toReadArch hfit).L + 1, 0 < (B.toReadArch hfit).C n := hC
  refine ⟨fun p q r hH => ⟨fun h => Arch.isLaw_Lambda hH (fun z _ => hσd z) h.1.2 h.2
      (Or.inl trivial), outG, analyticOnNhd_outG, ⟨ones, outG_ones hC'⟩,
      fun θ hθ => linearIndependent_of_outG p q r hH.r_ne hθ⟩,
    fun p r hH => ⟨fun h => Arch.isLaw_Lambda hH (fun z _ => hσd z) h.1.2 h.2 (Or.inr rfl),
      outG, analyticOnNhd_outG, ⟨ones, outG_ones hC'⟩,
      fun θ hθ => linearIndependent_of_outG p 0 r hH.r_ne hθ⟩,
    fun hb wb Ω H hH hconn θ hθ θ' hθ' =>
      ConvBox.IsLaw.eq_of_indep3_or_rat (indep3_or_rat hσ hb) hC hfit hH hconn hθ hθ', ?_⟩
  intro c γ hc hγ hσe
  subst hσe
  refine ⟨?_, fun Ω H hH hconn => ?_⟩
  · obtain ⟨g, hg, hg0, hspan⟩ := ConvBox.kernel_eq_span_generic_exp hc hγ hC hfit
    refine ⟨g, hg, hg0, fun θ₀ hθ₀ p q r hH => ?_⟩
    obtain ⟨rfl, rfl, hq⟩ := propertyH_exp_eq hc hH
    have hgrad : ∀ θ, (fun h : (B.toReadArch hfit).toArch.Hidden =>
        ∇ (Arch.Lambda (wb := True) 0 1 γ h.1.1 h.2) θ)
          = fun h => Arch.zeta 0 1 γ h.1.1 h.2 θ :=
      fun θ => funext fun h => Arch.gradient_Lambda 0 1 γ h.1.2 h.2 θ
    have h1 : CompleteNear ((B.toReadArch hfit).toArch.family True
        (fun z => c * Real.exp (γ * z)) ∅)
        (fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2) θ₀ :=
      completeNear_of_kernel_eq_span
        (Λ := fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda (wb := True) 0 1 γ h.1.1 h.2)
        (fun h => Arch.contDiff_Lambda (N := (B.toReadArch hfit).toArch) 0 1 γ h.1.2 h.2)
        (continuousOn_univ.mp hg.continuousOn)
        (fun θ hθ => by rw [hgrad]; exact (hspan θ hθ).1)
        (fun θ _ => by rw [hgrad]; exact linearIndependent_zeta_exp γ θ) hθ₀
    exact completeNear_smul h1 hq fun h θ => Lambda_exp_eq q γ h.1.1 h.2 θ
  · obtain ⟨g, hg, hg0, h0⟩ := ConvBox.kernel_eq_bot_generic_exp hc hγ hC hfit
    exact eq_of_generic_kernel_eq_bot hg hg0 h0 hH hconn

/-! ### The last layer after pooling -/

/-- **Theorem `thm:conv`, last layer after pooling with a factor `κ ≠ 0`** (`κ = 1/N`: global
average pooling; `κ = 1`: sum pooling). Hypotheses as in `conv_allPositions`; the channel laws
`LambdaP p q r` are the same for every `κ`, with `K^out_c = V[:, c]` for the channels of the
last hidden level. -/
theorem conv_pool (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) True σ κ).IsLaw univ (LambdaP p q r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p q r h) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) False σ κ).IsLaw univ (LambdaP p 0 r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p 0 r h) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).SParam wb))
        (H : (B.toReadArch hfit).SParam wb → ℝ),
        (poolFamily (B.toReadArch hfit) wb σ κ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear (poolFamily (B.toReadArch hfit) True σ κ)
            (fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP p q r h) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).SParam False))
        (H : (B.toReadArch hfit).SParam False → ℝ),
        (poolFamily (B.toReadArch hfit) False σ κ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hC' : ∀ n ≤ (B.toReadArch hfit).L + 1, 0 < (B.toReadArch hfit).C n := hC
  refine ⟨fun p q r hH => ⟨fun h => isLaw_LambdaP_pool hH hσd (Or.inl trivial) κ h,
      fun θs => outG (embF θs), analyticOnNhd_outG_embF, ⟨_, outG_embF_res_ones hC'⟩,
      fun θ hθ => linearIndependent_zetaP_of_outG p q r hH.r_ne hθ⟩,
    fun p r hH => ⟨fun h => isLaw_LambdaP_pool hH hσd (Or.inr rfl) κ h,
      fun θs => outG (embF θs), analyticOnNhd_outG_embF, ⟨_, outG_embF_res_ones hC'⟩,
      fun θ hθ => linearIndependent_zetaP_of_outG p 0 r hH.r_ne hθ⟩, ?_, ?_⟩
  · intro hb wb Ω H hH hconn
    have hgen : ∃ g : (B.toReadArch hfit).SParam wb → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θs, g θs ≠ 0) ∧ ∀ θs, g θs ≠ 0 → (sfamily (B.toReadArch hfit) wb σ).kernel θs = ⊥ := by
      rcases indep3_or_rat hσ hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ConvBox.kernel_eq_bot_generic_shared_indep3 h1 h2 hC hfit
      · exact ConvBox.kernel_eq_bot_generic_shared_rat h1 h2 hC hfit
    obtain ⟨g, hg, hg0, h0⟩ := generic_comp_scale hκ hgen
    exact eq_of_generic_kernel_eq_bot hg hg0 (fun θ hθ => kernel_pool_eq_bot hσd hκ (h0 θ hθ))
      hH hconn
  intro c γ hc hγ hσe
  subst hσe
  refine ⟨?_, fun Ω H hH hconn => ?_⟩
  · obtain ⟨g, hg, hg0, hspan⟩ := generic_comp_scale hκ
      (ConvBox.kernel_eq_span_generic_shared_exp hc hγ hC hfit)
    refine ⟨g, hg, hg0, fun θ₀ hθ₀ p q r hH => ?_⟩
    obtain ⟨rfl, rfl, hq⟩ := propertyH_exp_eq hc hH
    have hgrad : ∀ θs, (fun h : (B.toReadArch hfit).toArch.Hidden =>
        ∇ (LambdaP (wb := True) 0 1 γ h) θs) = fun h => zetaP 0 1 γ h θs :=
      fun θs => funext fun h => gradient_LambdaP 0 1 γ h θs
    have h1 : CompleteNear (poolFamily (B.toReadArch hfit) True (fun z => c * Real.exp (γ * z)) κ)
        (fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP 0 1 γ h) θ₀ :=
      completeNear_of_kernel_eq_span
        (Λ := fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP (wb := True) 0 1 γ h)
        (fun h => contDiff_LambdaP 0 1 γ h)
        (continuousOn_univ.mp hg.continuousOn)
        (fun θ hθ => by
          rw [hgrad]
          exact kernel_pool_eq_span hσd hκ
            (hspan θ hθ).1)
        (fun θ _ => by rw [hgrad]; exact linearIndependent_zetaS γ θ) hθ₀
    exact completeNear_smul h1 hq fun h θ => LambdaP_exp_eq q γ h θ
  · obtain ⟨g, hg, hg0, h0⟩ := generic_comp_scale hκ
      (ConvBox.kernel_eq_bot_generic_shared_exp hc hγ hC hfit)
    exact eq_of_generic_kernel_eq_bot hg hg0
      (fun θ hθ => kernel_pool_eq_bot hσd hκ (h0 θ hθ))
      hH hconn

/-- **Theorem `thm:conv`, last layer after global average pooling.** Let `σ` be real-analytic
and not affine, and consider a convolutional network without padding with `L` hidden levels of
positive channel numbers, any strides, windows and spatial dimension, whose windows lie in the
boxes of their levels, and whose last weight layer is the linear layer after global average
pooling over the `N` positions of the level `L` (the last window is the box of the level `L`;
first conjunct: `f_i = ∑_c V_{ic} (1/N) ∑_π a^L_c(π) + b_i`). Then (a), (b), (c) hold as in
`conv_allPositions`, with the channel laws `LambdaP p q r`
(`p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²`, `K^out_c = V[:, c]` on the last hidden
level). -/
theorem conv_avgPool (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) :
    (∀ (wb : Prop) (θ : (B.toReadArch hfit).SParam wb) (x : (B.toReadArch hfit).toArch.Input)
        (o : (B.toReadArch hfit).toArch.Output),
      (poolFamily (B.toReadArch hfit) wb σ (Fintype.card (B.P B.L) : ℝ)⁻¹).f θ x o
        = ∑ c : Fin (B.C B.L), θ (Sum.inl (Sum.inr (o.1, c)))
            * ((Fintype.card (B.P B.L) : ℝ)⁻¹ * ∑ π : B.P B.L, Arch.act σ (embF θ) x B.L c π)
          + Arch.bias (embF θ) B.L o.1) ∧
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) True σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          univ (LambdaP p q r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p q r h) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) False σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          univ (LambdaP p 0 r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p 0 r h) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).SParam wb))
        (H : (B.toReadArch hfit).SParam wb → ℝ),
        (poolFamily (B.toReadArch hfit) wb σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear (poolFamily (B.toReadArch hfit) True σ (Fintype.card (B.P B.L) : ℝ)⁻¹)
            (fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP p q r h) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).SParam False))
        (H : (B.toReadArch hfit).SParam False → ℝ),
        (poolFamily (B.toReadArch hfit) False σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := by
  have hN : (Fintype.card (B.P B.L) : ℝ)⁻¹ ≠ 0 := by
    have : Nonempty (B.P B.L) := ⟨⟨0, B.zero_mem_P hfit B.L⟩⟩
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨fun wb θ x o => ?_, conv_pool hσ hna B hC hfit hN⟩
  rw [output_pool B hfit hlast]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end Cnn

end MainText

end ConservationLaws
