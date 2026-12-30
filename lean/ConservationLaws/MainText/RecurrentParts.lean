/-
Pieces of Theorem `thm:recurrent` (sections/results.tex) in the form of the main text.

* `exists_eq_comp_of_gradient_mem_span_fintype`: the calculus statement "gradient in the span of
  independent gradients on an open set ⇒ locally a `C¹` function of them", for laws indexed by
  any finite type.
* `complete_fun_of_span`: from "the gradient of a law lies in the span of the `∇Λ_k`" near a
  generic parameter to "every law is locally `Ψ(Λ_1, …, Λ_m)`".
* `eq_const_mul_pow_of_propertyH₀`: an analytic activation which is not affine and has
  property `(H₀)` is `c z^n` with `c ≠ 0` and an integer `n ≥ 2`.
* `complete_withoutBiases_const_mul_pow`: the completeness step without biases for
  `σ(z) = c z^n`, for every `(p, r)` with property `(H₀)`.
-/
import ConservationLaws.Recurrent.CompleteLayered
import ConservationLaws.MainText.ConstMul
import ConservationLaws.Completeness
import ConservationLaws.ClassH

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Rnn

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Filter Module ConservationLaws.Recurrent

/-- A `C¹` function whose gradient lies, on an open set, in the span of the gradients of
`C¹` functions `H_k`, `k ∈ κ`, which are linearly independent at `θ₀`, is near `θ₀` a `C¹`
function of the `H_k`. (The form of `exists_eq_comp_of_gradient_mem_span` for any finite
index type.) -/
theorem exists_eq_comp_of_gradient_mem_span_fintype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {κ : Type*} [Fintype κ] {H : κ → E → ℝ} (hH : ∀ k, ContDiffOn ℝ 1 (H k) U) {G : E → ℝ}
    (hG : ContDiffOn ℝ 1 G U)
    (hspan : ∀ θ ∈ U, ∇ G θ ∈ Submodule.span ℝ (range fun k => ∇ (H k) θ))
    {θ₀ : E} (hθ₀ : θ₀ ∈ U) (hli : LinearIndependent ℝ fun k => ∇ (H k) θ₀) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (κ → ℝ), IsOpen W ∧ ∃ Ψ : (κ → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun k => H k θ) ∈ W ∧ G θ = Ψ fun k => H k θ := by
  set e := Fintype.equivFin κ
  set H' : Fin (Fintype.card κ) → E → ℝ := fun j => H (e.symm j)
  have hrange : ∀ θ, (range fun j => ∇ (H' j) θ) = range fun k => ∇ (H k) θ := fun θ =>
    e.symm.surjective.range_comp (fun k => ∇ (H k) θ)
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := exists_eq_comp_of_gradient_mem_span hU
    (H := H') (fun j => hH _) hG (fun θ hθ => by rw [hrange]; exact hspan θ hθ) hθ₀
    (hli.comp e.symm e.symm.injective)
  let L : (κ → ℝ) →L[ℝ] (Fin (Fintype.card κ) → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  refine ⟨V, hV, L ⁻¹' W, hW.preimage L.continuous, Ψ ∘ L, hΨ.comp_continuousLinearMap L,
    fun θ hθ => ?_⟩
  exact hVW θ hθ

variable {d : Fin 3 → ℕ}

/-- The generic set of the recurrent network: `g(η)` times `∏_k ‖V[:, k]‖²`, as a function of
`θ = (η, W)`. -/
noncomputable def genericFun {V : Type*} [Fintype V] {G : Graph V} (g : G.Param → ℝ)
    (θ : RParam G) : ℝ :=
  g (eta θ) * ∏ k : G.Hidden, Recurrent.outSq k (eta θ)

theorem genericFun_analytic {V : Type*} [Fintype V] {G : Graph V} {g : G.Param → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hg0 : ∃ η, g η ≠ 0) :
    AnalyticOnNhd ℝ (genericFun g) univ ∧ ∃ θ, genericFun g θ ≠ 0 := by
  obtain ⟨hga, η, hη⟩ := exists_generic hg hg0
  refine ⟨fun θ _ => (hga (eta θ) (mem_univ _)).comp (eta.analyticAt θ), embEta η, ?_⟩
  simpa [genericFun] using hη

/-- **From the span statement to the function form.** Let the gradient of every `C¹` function
which satisfies the law equations for `t = 1, 2` near `θ₀` lie in the span of the `∇Λ_k(θ₀)`
whenever `g(η₀) ≠ 0`. Then near every `θ₀` with `g(η₀) ∏_k ‖V[:, k]‖² ≠ 0`, every
conservation law of the recurrent network on an open set containing `θ₀` is `Ψ(Λ_1, …, Λ_m)`
with `Ψ` of class `C¹`. -/
theorem complete_fun_of_span {V : Type*} [Fintype V] {G : Graph V} (hG' : HiddenOfInput G)
    {σ : ℝ → ℝ} {p q r : ℝ} (hr : r ≠ 0) {g : G.Param → ℝ} (hg : Continuous g)
    (hspan : ∀ θ₀ : RParam G, g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam G)}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam G → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ (Set.range fun k : G.Hidden => ∇ (Lambda p q r k) θ₀))
    {θ₀ : RParam G} (hθ₀ : genericFun g θ₀ ≠ 0) {Ω : Set (RParam G)} {H : RParam G → ℝ}
    (hlaw : (family G σ).IsLaw Ω H) (hθΩ : θ₀ ∈ Ω) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (G.Hidden → ℝ), IsOpen W ∧ ∃ Ψ : (G.Hidden → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun k => Lambda p q r k θ) ∈ W ∧
        H θ = Ψ fun k => Lambda p q r k θ := by
  have hcont : Continuous (genericFun g) := by
    unfold genericFun
    exact (hg.comp eta.continuous).mul (continuous_finsetProd _ fun k _ =>
      (continuous_outSq k).comp eta.continuous)
  set U := Ω ∩ {θ | genericFun g θ ≠ 0}
  have hU : IsOpen U := hlaw.isOpen.inter (isOpen_ne_fun hcont continuous_const)
  have horth : ∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (t, xs) o⟫ = 0 :=
    fun θ hθ t _ xs o => hlaw.orth θ hθ (t, xs) (mem_univ _) o
  refine exists_eq_comp_of_gradient_mem_span_fintype hU
    (fun k => ((contDiff_Lambda p q r k).contDiffOn)) (hlaw.contDiffOn.mono inter_subset_left)
    (fun θ hθ => hspan θ (left_ne_zero_of_mul hθ.2) hlaw.isOpen hθ.1 hlaw.contDiffOn horth)
    ⟨hθΩ, hθ₀⟩ ?_
  refine linearIndependent_gradient_Lambda p q hr θ₀ fun k => exists_output_weight_ne hG' ?_
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ₀) k (Finset.mem_univ k)

/-- **`(H₀)` for an analytic activation** (Proposition `prop:classH`, last statement, in the
form needed here): if `σ` is real-analytic, not affine, and has property `(H₀)`, then
`σ(z) = c z^n` with `c ≠ 0` and an integer `n ≥ 2`. -/
theorem eq_const_mul_pow_of_propertyH₀ {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p r : ℝ} (hH : PropertyH σ p 0 r) :
    ∃ (c : ℝ) (n : ℕ), c ≠ 0 ∧ 2 ≤ n ∧ σ = fun z => c * z ^ n := by
  have h0 : σ ≠ 0 := fun h => hna ⟨0, 0, by rw [h]; funext z; simp⟩
  have hσ0 : σ 0 = 0 := by
    have := hH.eqn 0 (hσ 0 (mem_univ _)).differentiableAt
    simp only [mul_zero, add_zero, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hH.r_ne
  rcases (analytic_propertyH_iff hσ h0).mp ⟨p, 0, r, hH⟩ with
    ⟨c, z₀, n, hc, hn, rfl⟩ | ⟨c, γ, hc, -, rfl⟩
  · have hz₀ : z₀ = 0 := by
      simp only [zero_sub] at hσ0
      rcases mul_eq_zero.mp hσ0 with h | h
      · exact absurd h hc
      · exact neg_eq_zero.mp (pow_eq_zero_iff hn |>.mp h)
    subst hz₀
    refine ⟨c, n, hc, ?_, by funext z; simp⟩
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact hna ⟨c, 0, by funext z; simp⟩
  · simp at hσ0
    exact absurd hσ0 hc

theorem not_affine_const_mul_pow {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ a b : ℝ, (fun z : ℝ => c * z ^ n) = fun z => a * z + b := by
  rintro ⟨a, b, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [zero_pow (by omega : n ≠ 0), mul_zero, zero_add, one_pow, mul_one] at h0 h1 h2
  have h3 : c * 2 ^ n = c * 2 := by rw [h2, h1, ← h0]; ring
  have h4 : (2 : ℝ) ^ n = 2 := mul_left_cancel₀ hc h3
  have h5 : (2 : ℝ) ^ n ≥ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hn
  linarith

/-- **Completeness without biases for `σ(z) = c z^n`**, `c ≠ 0`, `n ≥ 2`, for every `(p, r)`
with property `(H₀)`, if `d_0 ≥ 2`. The rank statement for the feedforward part is that for
`z^n` (`layered.monomial_several_outputs_unified`), transported by
`layered.lieRank_const_mul_pow`. -/
theorem complete_withoutBiases_const_mul_pow {c : ℝ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {p r : ℝ} (hH : PropertyH (fun z => c * z ^ n) p 0 r) (d : Fin 3 → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : 2 ≤ d 0) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ η, g η ≠ 0) ∧
      ∀ θ₀ : RParam (layered d False), g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam (layered d False))}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam (layered d False) → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
        ⟪∇ H θ, (family (layered d False) (fun z => c * z ^ n)).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ
        (Set.range fun k : (layered d False).Hidden => ∇ (Lambda p 0 r k) θ₀) := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => c * z ^ n) univ := fun z _ =>
    analyticAt_const.mul (analyticAt_id.pow _)
  have hp : p ≠ 0 := by simpa using hH.pq_ne
  obtain ⟨g₀, hg, hg0, hrank⟩ := ConservationLaws.layered.monomial_several_outputs_unified hn
    (h := 2) (by norm_num) d hd (fun ℓ hℓ => by
      rcases ℓ with ⟨_ | m, hm⟩
      · exact hd0
      · exact absurd hℓ (by simp))
  have hrank' : ∀ η, g₀ η ≠ 0 →
      ((layered d False).family (fun z => c * z ^ n) ∅).lieRank η
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
    intro η hη
    rw [MainText.layered.lieRank_const_mul_pow hd (by norm_num) hc]
    exact hrank η hη
  obtain ⟨hga, hgne⟩ := exists_generic hg hg0
  refine ⟨_, hga, hgne, fun θ₀ hθ₀ Ω hΩ hθΩ H hH1 horth => ?_⟩
  refine gradient_mem_span_of_generic hg hrank' hθ₀ fun B hB hrB hηB hV => ?_
  set j₁ := inputVertex' hd hd0 False
  have hj₀ := adj_inputVertex hd False
  have hj₁ := adj_inputVertex' hd hd0 False
  have hne := inputVertex'_ne hd hd0 False
  have hjh : ¬ (layered d False).IsHidden j₁ := input_not_hidden j₁
  rw [← embEta_add_embW θ₀] at hθΩ
  refine gradient_mem_span (layered_outOfHidden hd False) (layered_hiddenOfInput hd False) hj₀ hσ
    (not_affine_const_mul_pow hc hn) hH (fun k => Or.inr rfl) (w := fun k => edgeVec (hj₁ k))
    ?_ ?_ ?_ ?_ hB hrB hηB hV hΩ hθΩ hH1 horth
  · intro k a t h
    by_contra ht
    apply h
    simp [weight_edgeVec, ht]
  · intro k v h
    exact absurd (bias_edgeVec _ v) h
  · intro k v
    simp [weight_edgeVec, bias_edgeVec, hne]
  · intro k η
    exact ⟨p / 2, p * Graph.weight η j₁ k, Or.inl (by simpa using hp),
      fun a => Lambda_add_smul_edgeDir p 0 r η hjh (hj₁ k) a⟩

end Rnn

end MainText

end ConservationLaws
