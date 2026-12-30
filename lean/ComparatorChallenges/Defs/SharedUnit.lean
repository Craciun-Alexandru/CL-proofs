/-
Trusted definitions: the abstract unit of arch-sec:shared (a network with one unit used at
finitely many places, with the activations of the unit as free variables), the conditions on the
unit, the forward pass perturbed at the places of the unit, and the total derivative with
respect to the activation at one place. Source: ConservationLaws/Appendix/SharedUnit.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ConservationLaws

namespace Appendix

namespace SharedUnit

open scoped RealInnerProductSpace Gradient Topology

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : ℕ} {ι : Type*}

/-- **A network with one distinguished unit used at the places `0, …, n - 1`**, written with the
activations `α` of the unit at its places as free variables: the pre-activations `pre θ α s` of
the unit and the outputs `out θ α i`. The pre-activation at `s` depends only on the activations at
the earlier places. -/
structure UnitNet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    (ι : Type*) where
  /-- The pre-activation `u(s)` of the unit at the place `s`. -/
  pre : E → (Fin n → ℝ) → Fin n → ℝ
  /-- The outputs. -/
  out : E → (Fin n → ℝ) → ι → ℝ
  pre_tri : ∀ θ α α' s, (∀ s', s' < s → α s' = α' s') → pre θ α s = pre θ α' s
  pre_diff : ∀ s, Differentiable ℝ fun z : E × (Fin n → ℝ) => pre z.1 z.2 s
  out_diff : ∀ i, Differentiable ℝ fun z : E × (Fin n → ℝ) => out z.1 z.2 i

/-- **The conditions on the unit**, for the directions `ζ_in` (incoming weights and bias) and
`ζ_out` (outgoing weights): along `ζ_in` at fixed activations the pre-activations move by
`p u + q` and the outputs do not move; moving `θ` along `ζ_out` and the activations by `r α`
changes nothing. -/
structure IsUnit (N : UnitNet E n ι) (p q r : ℝ) (ζin ζout : E → E) : Prop where
  in_pre : ∀ θ α s, HasDerivAt (fun τ : ℝ => N.pre (θ + τ • ζin θ) α s) (p * N.pre θ α s + q) 0
  in_out : ∀ θ α i, HasDerivAt (fun τ : ℝ => N.out (θ + τ • ζin θ) α i) 0 0
  out_pre : ∀ θ α s,
    HasDerivAt (fun τ : ℝ => N.pre (θ + τ • ζout θ) (α + τ • (r • α)) s) 0 0
  out_out : ∀ θ α i,
    HasDerivAt (fun τ : ℝ => N.out (θ + τ • ζout θ) (α + τ • (r • α)) i) 0 0

namespace UnitNet

variable (N : UnitNet E n ι) (σ : ℝ → ℝ)

/-- The iteration `α ↦ σ(u(α)) + δ`, started at `0`. -/
noncomputable def iter (θ : E) (δ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => fun s => σ (N.pre θ (iter θ δ k) s) + δ s

/-- **The forward pass perturbed by `δ`**: the activations `α_s = σ(u(s)) + δ_s` (the `n`-th
iterate, which is the fixed point by `act_eq`). -/
noncomputable def act (θ : E) (δ : Fin n → ℝ) : Fin n → ℝ := N.iter σ θ δ n

/-- **The outputs of the network**: `f_θ = out θ (act θ 0)`. -/
noncomputable def f (θ : E) (i : ι) : ℝ := N.out θ (N.act σ θ 0) i

variable [Fintype ι]

/-- **The total derivative of a function `g` of the outputs with respect to the activation of
the unit at the place `s`**: the derivative at `ε = 0` of `g` at the outputs of the forward pass
perturbed by `ε` at the place `s`. -/
noncomputable def unitPartial (θ : E) (s : Fin n) (g : (ι → ℝ) → ℝ) : ℝ :=
  deriv (fun ε : ℝ => g fun i => N.out θ (N.act σ θ (ε • Pi.single s 1)) i) 0

end UnitNet

end SharedUnit

end Appendix

end ConservationLaws
