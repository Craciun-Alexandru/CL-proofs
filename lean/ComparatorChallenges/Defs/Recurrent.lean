/-
Trusted definitions: the network with one recurrent hidden layer. The feedforward part is a
network on a graph with parameter η = (U, b, V, c); the recurrent weights W are indexed by pairs
of hidden neurons. With h_0 = 0: u_t = W h_{t-1} + U x_t + b, h_t = σ(u_t), y_t = V h_t + c.
The time is shifted by one: hid σ θ xs t is h_t, out σ θ xs t is y_{t+1}, xs t is x_{t+1}; the
family has the inputs (t, xs) and the outputs y_{t+1}. Lambda is the function Λ_k.
Source: ConservationLaws/Recurrent/Basic.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Balance

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

variable {V : Type*} [Fintype V] (G : Graph V)

/-- The space of the recurrent weight matrices `W`. -/
abbrev WSpace : Type _ := EuclideanSpace ℝ (G.Hidden × G.Hidden)

/-- The parameter space `θ = (η, W)` of the recurrent network. -/
abbrev RParam : Type _ := EuclideanSpace ℝ (G.Index ⊕ (G.Hidden × G.Hidden))

variable {G}

/-- The feedforward part `η = (U, b, V, c)` of a parameter, as a linear map. -/
noncomputable def etaₗ : RParam G →ₗ[ℝ] G.Param where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The feedforward part `η` of a parameter. -/
noncomputable def eta : RParam G →L[ℝ] G.Param := LinearMap.toContinuousLinearMap etaₗ

variable (G)

/-- The hidden state `h_t` (`hid σ θ xs 0 = h_0 = 0`), and the pre-activation
`u_{t+1} = W h_t + U x_{t+1} + b`. -/
noncomputable def hid (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) : ℕ → G.Hidden → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun v =>
      σ (∑ j, θ (Sum.inr (v, j)) * hid σ θ xs t j + G.pre σ (eta θ) (xs t) v)

/-- The output `y_{t+1} = V h_{t+1} + c`. -/
noncomputable def out (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (t : ℕ)
    (o : G.Output) : ℝ :=
  ∑ v : G.Hidden, Graph.weight (eta θ) v o * hid G σ θ xs (t + 1) v + Graph.bias (eta θ) o

/-- **The recurrent network as a parametrized family**: the input is a pair `(t, xs)` of a time
and an input sequence, and the output is `y_{t+1}`. Its conservation laws are the functions `H`
with `⟨∇H(θ), ∇_θ y^o_t(x_1, …, x_t)⟩ = 0` for all `t ≥ 1`, all input sequences and all
outputs `o`. -/
noncomputable def family (σ : ℝ → ℝ) :
    Family (RParam G) (ℕ × (ℕ → G.Input → ℝ)) G.Output where
  f θ x o := out G σ θ x.2 x.1 o
  dom _ := Set.univ

variable {G}

/-- **The function `Λ_k`** of Theorem `thm:recurrent`:
`Λ_k = p/2 (‖W[k,:]‖² + ‖U[k,:]‖² + b_k²) + q b_k - r/2 (‖W[:,k]‖² + ‖V[:,k]‖²)`. -/
noncomputable def Lambda (p q r : ℝ) (k : G.Hidden) (θ : RParam G) : ℝ :=
  Graph.Lambda p q r k.1 (eta θ) + p / 2 * ∑ j, θ (Sum.inr (k, j)) ^ 2
    - r / 2 * ∑ j, θ (Sum.inr (j, k)) ^ 2

end Recurrent

end ConservationLaws
