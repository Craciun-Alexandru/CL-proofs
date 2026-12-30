/-
Challenge: Proposition app-prop:whyH. σ differentiable and not constant, a curve (α, β, λ, s)
through (1, 0, 1, 0) at τ = 0, differentiable there with derivative (p, q, -r, s_0),
(p, q) ≠ (0, 0), along which λ σ(α z + β) = σ(z) + s for τ near 0; on a DAG with biases:
(p z + q) σ' = r σ + s_0; the vector ξ_v (xi, copied below: ζ_v and the entry -s_0 w_{vt} in the
bias of every successor t; paramOf is in Defs/ParamOf.lean) lies in N(θ) for every hidden v and θ; it is a gradient field iff
s_0 = 0; and then r ≠ 0, σ has (H) for (p, q, r), and ξ_v = ζ_v = ∇Λ_v.
Solution: ConservationLaws.Appendix.WhyH.whyH (ConservationLaws/Appendix/WhyH.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.ParamOf

namespace ConservationLaws

namespace Appendix

namespace WhyH

open scoped Classical Gradient RealInnerProductSpace Topology

open Finset Graph Filter

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The part of `ξ_v(θ)` in the biases of the successors: `-w_{vt}` in `b_t`. -/
noncomputable def extra (v : V) (θ : G.Param) : G.Param :=
  paramOf (fun _ _ => 0) (fun t => -weight θ v t)

/-- **The vector `ξ_v(θ)` of Proposition `app-prop:whyH`**: the entries of `ζ_v(θ)`
(equation `app-eq:zeta`), and the entry `-s₀ w_{vt}` in the bias `b_t` of every successor `t`
of `v`. -/
noncomputable def xi (p q r s₀ : ℝ) (v : V) (θ : G.Param) : G.Param :=
  zeta p q r v θ + s₀ • extra v θ

/-- **Proposition `app-prop:whyH`.** Let `σ` be differentiable and not constant, and let
`τ ↦ (α, β, λ, s)(τ)` be a curve through `(1, 0, 1, 0)` at `τ = 0`, differentiable at `0` with
derivative `(p, q, -r, s₀)`, along which `λ σ(α z + β) = σ(z) + s` holds for all `z` (for `τ`
near `0`), where `(p, q) ≠ (0, 0)`. Then, for a network with biases on any graph:
1. `(p z + q) σ'(z) = r σ(z) + s₀` for all `z` (equation `app-eq:affsym-inf`);
2. for every hidden neuron `v` and every `θ`, the vector `ξ_v(θ)` with the entries
   `app-eq:zeta` and `-s₀ w_{vt}` in `b_t` lies in `N(θ)`;
3. the vector field `ξ_v` is a gradient field if and only if `s₀ = 0`;
4. in this case `r ≠ 0`, `σ` has property (H) with `(p, q, r)`, and `ξ_v = ζ_v = ∇Λ_v`. -/
theorem whyH {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hnc : ∃ a b, σ a ≠ σ b)
    {α β lam s : ℝ → ℝ} {p q r s₀ : ℝ} (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0)
    (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1) (hs0 : s 0 = 0)
    (hsym : ∀ᶠ τ in 𝓝 0, ∀ z, lam τ * σ (α τ * z + β τ) = σ z + s τ)
    (hpq : p ≠ 0 ∨ q ≠ 0) (hG : G.WithBiases) (K : Set ℝ) :
    (∀ z, (p * z + q) * deriv σ z = r * σ z + s₀) ∧
    (∀ v, G.IsHidden v → ∀ θ, xi p q r s₀ v θ ∈ (G.family σ K).kernel θ) ∧
    (∀ v, G.IsHidden v →
      ((∃ Φ : G.Param → ℝ, ∀ θ, HasGradientAt Φ (xi p q r s₀ v θ) θ) ↔ s₀ = 0)) ∧
    (s₀ = 0 → r ≠ 0 ∧ PropertyH σ p q r ∧
      ∀ v θ, xi p q r s₀ v θ = zeta p q r v θ ∧ ∇ (Lambda (G := G) p q r v) θ = xi p q r s₀ v θ) := sorry

end WhyH

end Appendix

end ConservationLaws
