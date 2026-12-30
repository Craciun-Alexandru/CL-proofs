/-
Softplus with sharpness `β` has no exact conservation law.
Paper: the sentence after Proposition `prop:drift` (sections/results.tex), "a softplus network
has no exact law", for `σ_β(z) = β⁻¹ log(1 + e^{βz})`.

The independence of `1, σ, σ'` over the polynomials is invariant under `σ ↦ (z ↦ c σ(βz))` with
`β, c ≠ 0` (`indep3_rescale`): a relation `P₀ + P₁ τ + P₂ τ' = 0` for `τ(z) = c σ(βz)` becomes,
after the substitution `z = w/β`, the relation
`P₀(w/β) + c P₁(w/β) σ(w) + cβ P₂(w/β) σ'(w) = 0` for `σ`. With the independence for softplus,
Theorem `app-thm:kernel` (a) applies on every directed acyclic graph, with any set of biased
vertices.
-/
import ConservationLaws.Kernel.Analytic
import ConservationLaws.Dilation.Examples
import ConservationLaws.Dilation.KnownActivations
import ConservationLaws.Drift.Softplus
import ConservationLaws.Layered

namespace ConservationLaws

namespace Appendix

namespace SoftplusSharp

open scoped Topology Classical
open Polynomial Filter ConservationLaws.Dilation

/-- The rescaled activation `z ↦ c σ(βz)` is real analytic if `σ` is. -/
theorem analyticOnNhd_rescale {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (c β : ℝ) :
    AnalyticOnNhd ℝ (fun z => c * σ (β * z)) Set.univ := fun z _ =>
  analyticAt_const.mul (AnalyticAt.comp (g := σ) (f := fun z => β * z)
    (hσ (β * z) (Set.mem_univ _)) (analyticAt_const.mul analyticAt_id))

/-- **Independence of `1, σ, σ'` is invariant under dilation and scaling**: if `1, σ, σ'` are
linearly independent over the polynomials, then so are `1, τ, τ'` for `τ(z) = c σ(βz)`,
`β, c ≠ 0`. -/
theorem indep3_rescale {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep3 σ)
    {c β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) : Indep3 (fun z => c * σ (β * z)) := by
  refine indep3_of_global (analyticOnNhd_rescale hσ c β) fun P0 P1 P2 h => ?_
  have hd : ∀ z, deriv (fun z => c * σ (β * z)) z = c * β * deriv σ (β * z) := fun z => by
    have h1 : HasDerivAt (fun z => β * z) β z := by
      simpa using (hasDerivAt_id z).const_mul β
    have h2 : HasDerivAt (fun z => c * σ (β * z)) (c * (deriv σ (β * z) * β)) z :=
      ((hσ (β * z) (Set.mem_univ _)).differentiableAt.hasDerivAt.comp z h1).const_mul c
    rw [h2.deriv]
    ring
  -- the substitution `z = w / β`
  set L : ℝ[X] := C β⁻¹ * X with hL
  have hLe : ∀ w, L.eval w = w / β := fun w => by
    rw [hL, eval_mul, eval_C, eval_X, div_eq_inv_mul]
  have hQ := hind ![P0.comp L, C c * P1.comp L, C (c * β) * P2.comp L] (Eventually.of_forall
    fun w => by
      have hw := h (w / β)
      rw [hd, mul_div_cancel₀ w hβ] at hw
      simp only [Fin.sum_univ_three, f3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_comp, eval_mul, eval_C,
        hLe, mul_one]
      linear_combination hw)
  have hz : ∀ P : ℝ[X], ∀ a : ℝ, a ≠ 0 → C a * P.comp L = 0 → P = 0 := by
    intro P a ha hP
    refine Polynomial.funext fun z => ?_
    have := congrArg (eval (β * z)) hP
    rw [eval_mul, eval_C, eval_comp, hLe, mul_div_cancel_left₀ z hβ, eval_zero] at this
    rw [eval_zero]
    exact (mul_eq_zero.mp this).resolve_left ha
  refine ⟨hz P0 1 one_ne_zero ?_, hz P1 c hc ?_, hz P2 (c * β) (mul_ne_zero hc hβ) ?_⟩
  · simpa using congrFun hQ 0
  · simpa using congrFun hQ 1
  · simpa using congrFun hQ 2

/-- Softplus with sharpness `β` is a rescaled softplus: `σ_β(z) = β⁻¹ softplus(βz)`. -/
theorem softplusβ_eq (β : ℝ) :
    Drift.softplusβ β = fun z => β⁻¹ * softplus (β * z) := by
  funext z
  rw [Drift.softplusβ, softplus, div_eq_inv_mul]

theorem analyticOnNhd_softplusβ (β : ℝ) : AnalyticOnNhd ℝ (Drift.softplusβ β) Set.univ := by
  rw [softplusβ_eq]
  exact analyticOnNhd_rescale analyticOnNhd_softplus _ _

/-- `1, σ_β, σ_β'` are linearly independent over the polynomials for `β ≠ 0`. -/
theorem indep3_softplusβ {β : ℝ} (hβ : β ≠ 0) : Indep3 (Drift.softplusβ β) := by
  rw [softplusβ_eq]
  exact indep3_rescale analyticOnNhd_softplus indep3_softplus (inv_ne_zero hβ) hβ

/-- **A softplus network has no exact law** (after Proposition `prop:drift`): for
`σ_β(z) = β⁻¹ log(1 + e^{βz})`, `β ≠ 0`, on every directed acyclic graph with any set of biased
vertices (in particular every fully connected network with and without biases), every
conservation law on a connected open set is constant. -/
theorem IsLaw.eq_softplusβ {V : Type*} [Fintype V] {G : Graph V} {β : ℝ} (hβ : β ≠ 0)
    {U : Set G.Param} {H : G.Param → ℝ} (hH : (G.family (Drift.softplusβ β) ∅).IsLaw U H)
    (hU : IsPreconnected U) {θ θ' : G.Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  Graph.IsLaw.eq_of_indep3 (analyticOnNhd_softplusβ β) (indep3_softplusβ hβ) hH hU hθ hθ'

/-- **A softplus network has no exact law**, for the fully connected network of widths `d`
(with biases if `wb`, without biases otherwise). -/
theorem IsLaw.eq_softplusβ_layered {h : ℕ} (d : Fin (h + 1) → ℕ) (wb : Prop) {β : ℝ}
    (hβ : β ≠ 0) {U : Set (layered d wb).Param} {H : (layered d wb).Param → ℝ}
    (hH : ((layered d wb).family (Drift.softplusβ β) ∅).IsLaw U H) (hU : IsPreconnected U)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  IsLaw.eq_softplusβ hβ hH hU hθ hθ'

/-- For `σ_β`, `β ≠ 0`, the kernel `N(θ)` vanishes at a generic parameter, on every directed
acyclic graph with any set of biased vertices. -/
theorem kernel_eq_bot_generic_softplusβ {V : Type*} [Fintype V] {G : Graph V} {β : ℝ}
    (hβ : β ≠ 0) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (G.family (Drift.softplusβ β) ∅).kernel θ = ⊥ :=
  Graph.kernel_eq_bot_generic_of_indep3 (analyticOnNhd_softplusβ β) (indep3_softplusβ hβ)

end SoftplusSharp

end Appendix

end ConservationLaws
