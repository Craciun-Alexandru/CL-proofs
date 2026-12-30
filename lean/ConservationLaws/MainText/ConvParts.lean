/-
Pieces of Theorem `thm:conv` (sections/results.tex) in the form of the main text.

* `eq_of_generic_kernel_eq_bot`: if `N(θ) = 0` off the zero set of an analytic `g ≢ 0`, every
  conservation law on a connected open set is constant.
* `completeNear_of_kernel_eq_span`: if `N(θ)` is spanned by the independent gradients of the
  laws `Λ_k` wherever `g(θ) ≠ 0`, the `Λ_k` are complete near every such `θ`.
* `outG`: the generic set for the independence of the channel laws, `∏_c ‖K^out_c(·, 0)‖²`
  (the outgoing kernel of every hidden channel at the offset `0`); `linearIndependent_of_outG`,
  `linearIndependent_zetaP_of_outG`.
-/
import ConservationLaws.MainText.ConvPool
import ConservationLaws.MainText.RecurrentParts
import ConservationLaws.MainText.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Finset Module ConservationLaws.Conv ConservationLaws.Conv.ReadArch

section abstract

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Family E X ι}

/-- **No laws off a proper analytic subset.** If `N(θ) = 0` wherever an analytic `g ≢ 0` does
not vanish, every conservation law on a connected open set is constant. -/
theorem eq_of_generic_kernel_eq_bot {g : E → ℝ} (hg : AnalyticOnNhd ℝ g univ)
    (hg0 : ∃ θ, g θ ≠ 0) (hN : ∀ θ, g θ ≠ 0 → F.kernel θ = ⊥) {U : Set E} {H : E → ℝ}
    (hH : F.IsLaw U H) (hconn : IsPreconnected U) : ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := hg0
  intro θ hθ θ' hθ'
  refine hH.eq_of_kernel_eq_bot hconn (S := {θ | g θ ≠ 0}) ?_ (fun θ₁ h₁ _ => hN θ₁ h₁) hθ hθ'
  rw [(Family.dense_ne_zero_of_analytic hg h0).closure_eq]
  exact subset_univ U

/-- **Completeness from the span of the kernel.** Let `Λ_k`, `k ∈ κ`, be `C¹` functions, and let
`N(θ)` be the span of the linearly independent `∇Λ_k(θ)` wherever the continuous function `g`
does not vanish. Then the `Λ_k` are complete near every `θ₀` with `g(θ₀) ≠ 0`. -/
theorem completeNear_of_kernel_eq_span [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ]
    {Λ : κ → E → ℝ} (hΛ : ∀ k, ContDiff ℝ 1 (Λ k)) {g : E → ℝ} (hg : Continuous g)
    (hspan : ∀ θ, g θ ≠ 0 → F.kernel θ = Submodule.span ℝ (range fun k => ∇ (Λ k) θ))
    (hli : ∀ θ, g θ ≠ 0 → LinearIndependent ℝ fun k => ∇ (Λ k) θ) {θ₀ : E}
    (hθ₀ : g θ₀ ≠ 0) : CompleteNear F Λ θ₀ := by
  intro Ω H hlaw hθΩ
  have hU : IsOpen (Ω ∩ {θ | g θ ≠ 0}) := hlaw.isOpen.inter (isOpen_ne_fun hg continuous_const)
  refine Rnn.exists_eq_comp_of_gradient_mem_span_fintype hU (fun k => (hΛ k).contDiffOn)
    (hlaw.contDiffOn.mono inter_subset_left) (fun θ hθ => ?_) ⟨hθΩ, hθ₀⟩ (hli θ₀ hθ₀)
  rw [← hspan θ hθ.2]
  exact hlaw.gradient_mem_kernel hθ.1

end abstract

/-! ### The generic set for the independence of the channel laws -/

variable {R : ReadArch} {wb : Prop}

/-- `∏_{(m, c)} ∑_{d''} K_{m+1}[d'', c, 0]²`, over the hidden channels `c` of the levels `m + 1`:
nonzero if and only if every hidden channel has a nonzero outgoing kernel entry at the base
offset. -/
noncomputable def outG (θ : R.toArch.Param wb) : ℝ :=
  ∏ h : R.toArch.Hidden, ∑ d'' : Fin (R.C (h.1.1 + 1 + 1)),
    Arch.kern θ (h.1.1 + 1) d'' h.2 (R.t0 (h.1.1 + 1)) ^ 2

theorem analyticOnNhd_kern {N : Arch} (n : ℕ) (d : Fin (N.C (n + 1))) (d' : Fin (N.C n))
    (τ : N.T n) : AnalyticOnNhd ℝ (fun θ : N.Param wb => Arch.kern θ n d d' τ) univ := by
  intro θ _
  by_cases h : n < N.L + 1
  · simp only [Arch.kern, h, ↓reduceDIte]
    exact (EuclideanSpace.proj _ : N.Param wb →L[ℝ] ℝ).analyticAt θ
  · simp only [Arch.kern, h, ↓reduceDIte]
    exact analyticAt_const

theorem analyticOnNhd_outG : AnalyticOnNhd ℝ (outG (R := R) (wb := wb)) univ := by
  intro θ _
  refine Finset.analyticAt_fun_prod _ fun h _ => Finset.analyticAt_fun_sum _ fun d'' _ => ?_
  exact (analyticOnNhd_kern _ _ _ _ θ (mem_univ _)).pow 2

/-- The parameter with all coordinates `1`. -/
noncomputable def ones : R.toArch.Param wb := WithLp.toLp 2 fun _ => 1

theorem outG_ones (hC : ∀ n ≤ R.L + 1, 0 < R.C n) : outG (ones (R := R) (wb := wb)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun h _ => ?_
  have hlt : h.1.1 + 1 < R.L + 1 := Nat.succ_lt_succ h.1.2
  have hk : ∀ d'', Arch.kern (ones (R := R) (wb := wb)) (h.1.1 + 1) d'' h.2 (R.t0 (h.1.1 + 1))
      = 1 := fun d'' => by simp [Arch.kern, ones, hlt]
  simp only [hk, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ne_eq, Nat.cast_eq_zero]
  have := hC (h.1.1 + 1 + 1) (Nat.succ_le_succ h.1.2)
  omega

theorem exists_out_ne_of_outG {θ : R.toArch.Param wb} (hθ : outG θ ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ∀ h : R.toArch.Hidden, ∃ d'' τ, r * Arch.kern θ (h.1.1 + 1) d'' h.2 τ ≠ 0 := by
  intro h
  have h1 := Finset.prod_ne_zero_iff.mp hθ h (Finset.mem_univ h)
  obtain ⟨d'', _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨d'', R.t0 (h.1.1 + 1), mul_ne_zero hr fun h0 => hd (by rw [h0]; ring)⟩

/-- **The channel laws of the position-wise network are independent** wherever `outG ≠ 0`. -/
theorem linearIndependent_of_outG (p q r : ℝ) (hr : r ≠ 0) {θ : R.toArch.Param wb}
    (hθ : outG θ ≠ 0) :
    LinearIndependent ℝ fun h : R.toArch.Hidden => ∇ (Arch.Lambda p q r h.1.1 h.2) θ := by
  have e : (fun h : R.toArch.Hidden => ∇ (Arch.Lambda p q r h.1.1 h.2) θ)
      = fun h => Arch.zeta p q r h.1.1 h.2 θ :=
    funext fun h => Arch.gradient_Lambda p q r h.1.2 h.2 θ
  rw [e]
  exact Arch.linearIndependent_zeta_of_out p q r θ (exists_out_ne_of_outG hθ hr)

/-- **The channel laws of the pooled network are independent** wherever `outG ∘ embF ≠ 0`. -/
theorem linearIndependent_zetaP_of_outG (p q r : ℝ) (hr : r ≠ 0) {θs : R.SParam wb}
    (hθ : outG (embF θs) ≠ 0) :
    LinearIndependent ℝ fun h : R.toArch.Hidden => ∇ (LambdaP p q r h) θs := by
  have hli := Arch.linearIndependent_zeta_of_out p q r (embF θs) (exists_out_ne_of_outG hθ hr)
  have e : (fun h : R.toArch.Hidden => Arch.zeta p q r h.1.1 h.2 (embF θs))
      = (embL : R.SParam wb →L[ℝ] R.toArch.Param wb) ∘ fun h => ∇ (LambdaP p q r h) θs := by
    funext h; simp [gradient_LambdaP, embF_zetaP]
  rw [e] at hli
  exact LinearIndependent.of_comp _ hli

theorem analyticOnNhd_outG_embF :
    AnalyticOnNhd ℝ (fun θs : R.SParam wb => outG (embF θs)) univ := fun θs _ =>
  (analyticOnNhd_outG (embL θs) (mem_univ _)).comp ((embL (R := R) (wb := wb)).analyticAt θs)

theorem outG_embF_res_ones (hC : ∀ n ≤ R.L + 1, 0 < R.C n) :
    outG (embF (res (ones (R := R) (wb := wb)))) ≠ 0 := by
  rw [embF_res fun d d' τ => by simp [Arch.kern, ones]]
  exact outG_ones hC

end Cnn

end MainText

end ConservationLaws
