/-
The consequences for conservation laws stated after Theorem `app-thm:kernel` (Appendix C).

* (b) with biases: for `σ(z) = c e^{γ z}` the `S` neuron laws `Λ_v` (with `(p, q, r) = (0, 1, γ)`)
  are complete near every parameter; without biases every law on a connected open set is constant.
* (c): for `σ = c_± |z - z₀|^r` of class (P), with biases or with `z₀ = 0` and two antecedents per
  hidden neuron, the `S` neuron laws `Λ_v` (with `(p, q, r) = (1, -z₀, r)`) have linearly
  independent gradients on all of `U` and are complete near every point of `U`.
* (d): for a rational `σ`, analytic on `ℝ` and not a polynomial, every law of a layered network on
  a connected open set is constant, with and without biases.
-/
import ConservationLaws.Kernel.Exp
import ConservationLaws.Kernel.PolesMain
import ConservationLaws.Kernel.Power
import ConservationLaws.MainText.Basic
import ConservationLaws.MainText.RationalAct

namespace ConservationLaws.Appendix.KernelLaws

open Set
open scoped Classical Gradient

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Theorem `app-thm:kernel` (b), laws.** Let `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, on a directed
acyclic graph. With biases the `S` neuron laws `Λ_v` are conservation laws on the whole parameter
space and are complete near every parameter. Without biases every conservation law on a
connected open set is constant. -/
theorem exp_laws {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    (G.WithBiases →
      (∀ v : G.Hidden,
        (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw univ (Graph.Lambda 0 1 γ v.1)) ∧
      ∀ θ₀ : G.Param, MainText.CompleteNear (G.family (fun z => c * Real.exp (γ * z)) ∅)
        (fun v : G.Hidden => Graph.Lambda 0 1 γ v.1) θ₀) ∧
    (G.WithoutBiases →
      ∀ (U : Set G.Param) (H : G.Param → ℝ), IsPreconnected U →
        (G.family (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H →
          ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ') := by
  refine ⟨fun hG => ⟨fun v => ?_, fun θ₀ Ω H hL hθ₀ =>
    Graph.IsLaw.exists_eq_comp_Lambda_exp hG hc hγ hL hθ₀⟩, fun hG U H hconn hL θ hθ θ' hθ' => ?_⟩
  · exact Graph.isLaw_Lambda (propertyH_exp c hγ)
      (fun z _ => ((Graph.analyticOnNhd_exp c γ) z (mem_univ _)).differentiableAt) v.2
      (Or.inl (Graph.biased_of_withBiases hG v.2))
  · obtain ⟨g, -, ⟨θ₀, hθ₀⟩, hgK⟩ := Graph.kernel_eq_bot_generic_exp (G := G) hG hc hγ
    exact Graph.IsLaw.eq_of_kernel_eq_bot_of_analytic (Graph.analyticOnNhd_exp c γ) (hgK θ₀ hθ₀)
      hL hconn hθ hθ'

/-- On the set `U` of Theorem `app-thm:kernel` (c) every hidden neuron `v` has an incoming weight
`w_{av} ≠ 0`, or a bias with `b_v - z₀ ≠ 0`, if every hidden neuron without a bias comes with
`z₀ = 0`. -/
theorem nondeg_of_mem_powerU {cp cm z0 r : ℝ}
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) {θ : G.Param}
    (hθ : θ ∈ G.powerU cp cm z0 r) (v : V) (hv : G.IsHidden v) :
    (∃ a, G.adj a v ∧ 1 * Graph.weight θ a v ≠ 0) ∨
      (G.biased v ∧ 1 * Graph.bias θ v + -z0 ≠ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hb⟩ := hcon
  obtain ⟨x, hx⟩ := hθ
  have hpre : G.pre (powerAbout cp cm z0 r) θ x v = Graph.bias θ v := by
    rw [Graph.pre_eq_sum_ite, Finset.sum_eq_zero fun a _ => ?_, zero_add]
    split_ifs with ha
    · rw [show Graph.weight θ a v = 0 by simpa using hw a ha, zero_mul]
    · rfl
  have hne : G.pre (powerAbout cp cm z0 r) θ x v ≠ z0 := by
    rcases hx v hv with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  rw [hpre] at hne
  by_cases hbv : G.biased v
  · exact hne (by linarith [hb hbv])
  · rw [Graph.bias_of_not_biased θ hbv] at hne
    exact hne ((hbias v hv).resolve_left hbv).symm

/-- **Theorem `app-thm:kernel` (c), laws.** Let `σ = c_± |z - z₀|^r` be of class (P) with a degree
`r > 0` that is not an integer, on a directed acyclic graph with biases, or with `z₀ = 0` and at
least two antecedents for every hidden neuron. Then the `S` neuron laws
`Λ_v = ½(‖w_{·v}‖² + (b_v - z₀)²) - r/2 ‖w_{v·}‖²` (written with `(p, q, r) = (1, -z₀, r)`) are
conservation laws on the whole parameter space, their gradients are linearly independent at
every point of `U`, and they are complete near every point of `U`. -/
theorem power_laws {cp cm z0 r : ℝ} (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    (∀ v : G.Hidden,
      (G.family (powerAbout cp cm z0 r) {z0}).IsLaw univ (Graph.Lambda 1 (-z0) r v.1)) ∧
    (∀ θ ∈ G.powerU cp cm z0 r,
      LinearIndependent ℝ fun v : G.Hidden => ∇ (Graph.Lambda 1 (-z0) r v.1) θ) ∧
    ∀ θ₀ ∈ G.powerU cp cm z0 r,
      MainText.CompleteNear (G.family (powerAbout cp cm z0 r) {z0})
        (fun v : G.Hidden => Graph.Lambda 1 (-z0) r v.1) θ₀ := by
  have hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0 := fun v hv =>
    hG.imp (fun h => Graph.biased_of_withBiases h hv) fun h => h.1
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => Graph.differentiableAt_powerAbout_of_notMem hz
  have hH := propertyH_powerAbout cp cm z0 hr0
  have hdense := (Graph.kernel_eq_span_zeta_power_of_case (cp := cp) (cm := cm) hr0 hr hG).2.2.1
  refine ⟨fun v => Graph.isLaw_Lambda hH hK v.2
      ((hbias v.1 v.2).imp id fun h => by rw [h, neg_zero]),
    fun θ hθ => Graph.linearIndependent_gradient_Lambda 1 (-z0) r θ
      (nondeg_of_mem_powerU hbias hθ), fun θ₀ hθ₀ Ω H hL hΩ => ?_⟩
  have hL' : (G.family (powerAbout cp cm z0 r) {z0}).IsLaw (Ω ∩ G.powerU cp cm z0 r) H :=
    hL.mono (hL.isOpen.inter (Graph.isOpen_powerU cp cm z0 r)) inter_subset_left
  refine Graph.IsLaw.exists_eq_comp_Lambda hH hK
    (hG.imp (fun h v hv => Graph.biased_of_withBiases h hv) fun h => by rw [h.1, neg_zero])
    (U := Ω ∩ G.powerU cp cm z0 r) (S := G.powerGood cp cm z0 r)
    (fun θ hθ => nondeg_of_mem_powerU hbias hθ.2)
    (fun θ hθ => hdense hθ.2) (fun θ hθ _ => ?_) hL' ⟨hΩ, hθ₀⟩
  rw [hθ.2]
  congr 1
  ext ξ
  simp only [mem_range, Graph.gradient_Lambda]

/-- **Theorem `app-thm:kernel` (d), laws.** Let `σ` be rational, analytic on `ℝ`, and not a
polynomial. For every layered network `(d_0, …, d_h)` with `h ≥ 1` and positive widths, with and
without biases, every conservation law on a connected open set is constant. -/
theorem rat_laws {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hrat : MainText.IsRationalFun σ)
    (hp : ¬ ∃ P : Polynomial ℝ, σ = fun z => P.eval z) {h : ℕ} (hh : 0 < h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop)
    (U : Set (layered d wb).Param) (H : (layered d wb).Param → ℝ) (hconn : IsPreconnected U)
    (hL : ((layered d wb).family σ ∅).IsLaw U H) :
    ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  intro θ hθ θ' hθ'
  have hr := (MainText.isRationalFun_iff_isRat hσ.continuous).1 hrat
  obtain ⟨g, -, ⟨θ₀, hθ₀⟩, hgK⟩ := layered.kernel_eq_bot_generic_rat_poles hr hp wb d hd hh
  exact Graph.IsLaw.eq_of_kernel_eq_bot_of_analytic hσ (hgK θ₀ hθ₀) hL hconn hθ hθ'

end ConservationLaws.Appendix.KernelLaws
