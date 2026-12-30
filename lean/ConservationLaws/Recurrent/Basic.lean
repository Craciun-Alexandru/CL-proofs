/-
A network with one recurrent hidden layer.
Paper: Theorem `thm:recurrent` (the setting).

The feedforward part is a network on a graph `G` (for the theorem: the architecture
`(d, m, n)` with one hidden layer, with or without biases); its parameter `η = (U, b, V, c)`
is a point of `G.Param`. The recurrent weights form a matrix `W` indexed by pairs of hidden
neurons, `W (v, j)` being the weight of the connection from the state of `j` at time `t - 1` to
the pre-activation of `v` at time `t`. With `h_0 = 0`,
`u_t = W h_{t-1} + U x_t + b`, `h_t = σ(u_t)`, `y_t = V h_t + c` for `t = 1, 2, …`;
here `U x_t + b` is the pre-activation of the hidden neurons of `G` at the input `x_t`.

The parameter space is `EuclideanSpace ℝ (G.Index ⊕ (G.Hidden × G.Hidden))`, so that the
parameter `θ = (η, W)` has the feedforward coordinates and the recurrent coordinates side by
side. The time `t` is shifted by one in the definitions: `hid σ θ xs t` is `h_t` and
`preR σ θ xs t` is `u_{t+1}`, `out σ θ xs t` is `y_{t+1}`, and `xs t` is `x_{t+1}`.
-/
import ConservationLaws.NeuronLawDAG

set_option linter.unusedSectionVars false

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

/-- The recurrent part `W` of a parameter, as a linear map. -/
noncomputable def wpartₗ : RParam G →ₗ[ℝ] WSpace G where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inr i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The parameter `(η, 0)`, as a linear map of `η`. -/
noncomputable def embEtaₗ : G.Param →ₗ[ℝ] RParam G where
  toFun η := WithLp.toLp 2 (Sum.elim (fun i => η i) fun _ => 0)
  map_add' _ _ := by ext i; rcases i with i | i <;> simp
  map_smul' _ _ := by ext i; rcases i with i | i <;> simp

/-- The parameter `(0, W)`, as a linear map of `W`. -/
noncomputable def embWₗ : WSpace G →ₗ[ℝ] RParam G where
  toFun W := WithLp.toLp 2 (Sum.elim (fun _ => 0) fun i => W i)
  map_add' _ _ := by ext i; rcases i with i | i <;> simp
  map_smul' _ _ := by ext i; rcases i with i | i <;> simp

/-- The feedforward part `η` of a parameter. -/
noncomputable def eta : RParam G →L[ℝ] G.Param := LinearMap.toContinuousLinearMap etaₗ

/-- The recurrent part `W` of a parameter. -/
noncomputable def wpart : RParam G →L[ℝ] WSpace G := LinearMap.toContinuousLinearMap wpartₗ

/-- `η ↦ (η, 0)`. -/
noncomputable def embEta : G.Param →L[ℝ] RParam G := LinearMap.toContinuousLinearMap embEtaₗ

/-- `W ↦ (0, W)`. -/
noncomputable def embW : WSpace G →L[ℝ] RParam G := LinearMap.toContinuousLinearMap embWₗ

@[simp] theorem eta_apply (θ : RParam G) (i : G.Index) : eta θ i = θ (Sum.inl i) := rfl

@[simp] theorem wpart_apply (θ : RParam G) (i : G.Hidden × G.Hidden) :
    wpart θ i = θ (Sum.inr i) := rfl

@[simp] theorem embEta_inl (η : G.Param) (i : G.Index) : embEta η (Sum.inl i) = η i := rfl

@[simp] theorem embEta_inr (η : G.Param) (i : G.Hidden × G.Hidden) :
    embEta η (Sum.inr i) = 0 := rfl

@[simp] theorem embW_inl (W : WSpace G) (i : G.Index) : embW W (Sum.inl i) = 0 := rfl

@[simp] theorem embW_inr (W : WSpace G) (i : G.Hidden × G.Hidden) :
    embW W (Sum.inr i) = W i := rfl

@[simp] theorem eta_embEta (η : G.Param) : eta (embEta η) = η := by ext; simp

@[simp] theorem eta_embW (W : WSpace G) : eta (embW W) = 0 := by ext; simp

@[simp] theorem wpart_embEta (η : G.Param) : wpart (embEta η) = 0 := by ext; simp

@[simp] theorem wpart_embW (W : WSpace G) : wpart (embW W) = W := by ext; simp

/-- `θ = (η, 0) + (0, W)`. -/
theorem embEta_add_embW (θ : RParam G) : embEta (eta θ) + embW (wpart θ) = θ := by
  ext i; rcases i with i | i <;> simp

/-- The inner product splits into the feedforward and the recurrent part. -/
theorem inner_eq (θ θ' : RParam G) :
    ⟪θ, θ'⟫ = ⟪eta θ, eta θ'⟫ + ⟪wpart θ, wpart θ'⟫ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, eta_apply, wpart_apply]

theorem inner_embEta (ξ : G.Param) (θ : RParam G) : ⟪embEta ξ, θ⟫ = ⟪ξ, eta θ⟫ := by
  rw [inner_eq]; simp

theorem inner_embW (w : WSpace G) (θ : RParam G) : ⟪embW w, θ⟫ = ⟪w, wpart θ⟫ := by
  rw [inner_eq]; simp

/-- The gradient of a function of the feedforward part only. -/
theorem gradient_comp_eta {f : G.Param → ℝ} {θ : RParam G}
    (hf : DifferentiableAt ℝ f (eta θ)) :
    ∇ (fun θ' => f (eta θ')) θ = embEta (∇ f (eta θ)) := by
  refine ext_inner_left ℝ fun v => ?_
  have h : fderiv ℝ (fun θ' => f (eta θ')) θ = (fderiv ℝ f (eta θ)).comp eta :=
    (hf.hasFDerivAt.comp θ eta.hasFDerivAt).fderiv
  rw [inner_gradient_eq_fderiv, h, ContinuousLinearMap.comp_apply, ← inner_gradient_eq_fderiv,
    real_inner_comm]
  rw [real_inner_comm (embEta _) v, inner_embEta]

/-! ### The forward pass -/

variable (G)

/-- The hidden state `h_t` (`hid σ θ xs 0 = h_0 = 0`), and the pre-activation
`u_{t+1} = W h_t + U x_{t+1} + b`. -/
noncomputable def hid (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) : ℕ → G.Hidden → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun v =>
      σ (∑ j, θ (Sum.inr (v, j)) * hid σ θ xs t j + G.pre σ (eta θ) (xs t) v)

/-- The pre-activation `u_{t+1} = W h_t + U x_{t+1} + b` of the hidden neuron `v`. -/
noncomputable def preR (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (t : ℕ)
    (v : G.Hidden) : ℝ :=
  ∑ j, θ (Sum.inr (v, j)) * hid G σ θ xs t j + G.pre σ (eta θ) (xs t) v

/-- The output `y_{t+1} = V h_{t+1} + c`. -/
noncomputable def out (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (t : ℕ)
    (o : G.Output) : ℝ :=
  ∑ v : G.Hidden, Graph.weight (eta θ) v o * hid G σ θ xs (t + 1) v + Graph.bias (eta θ) o

@[simp] theorem hid_zero (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (v : G.Hidden) :
    hid G σ θ xs 0 v = 0 := rfl

theorem hid_succ (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (t : ℕ) (v : G.Hidden) :
    hid G σ θ xs (t + 1) v = σ (preR G σ θ xs t v) := rfl

/-- **The recurrent network as a parametrized family**: the input is a pair `(t, xs)` of a time
and an input sequence, and the output is `y_{t+1}`. Its conservation laws are the functions `H`
with `⟨∇H(θ), ∇_θ y^o_t(x_1, …, x_t)⟩ = 0` for all `t ≥ 1`, all input sequences and all
outputs `o`. -/
noncomputable def family (σ : ℝ → ℝ) :
    Family (RParam G) (ℕ × (ℕ → G.Input → ℝ)) G.Output where
  f θ x o := out G σ θ x.2 x.1 o
  dom _ := Set.univ

/-! ### The laws `Λ_k` -/

variable {G}

/-- The recurrent part of the vector `ζ_k`: `p W[k, j]` at the entries of the row `k` and
`-r W[j, k]` at the entries of the column `k` (both at the diagonal entry). -/
noncomputable def zetaW (p r : ℝ) (k : G.Hidden) (θ : RParam G) : WSpace G :=
  WithLp.toLp 2 fun ij => (if ij.1 = k then p * θ (Sum.inr ij) else 0)
    + (if ij.2 = k then -(r * θ (Sum.inr ij)) else 0)

/-- **The vector `ζ_k(θ) = ∇Λ_k(θ)`** of the recurrent network: the vector `ζ_k(η)` of the
feedforward network in the coordinates of `η`, and `zetaW` in the coordinates of `W`. -/
noncomputable def zeta (p q r : ℝ) (k : G.Hidden) (θ : RParam G) : RParam G :=
  embEta (Graph.zeta p q r k.1 (eta θ)) + embW (zetaW p r k θ)

/-- **The function `Λ_k`** of Theorem `thm:recurrent`:
`Λ_k = p/2 (‖W[k,:]‖² + ‖U[k,:]‖² + b_k²) + q b_k - r/2 (‖W[:,k]‖² + ‖V[:,k]‖²)`. -/
noncomputable def Lambda (p q r : ℝ) (k : G.Hidden) (θ : RParam G) : ℝ :=
  Graph.Lambda p q r k.1 (eta θ) + p / 2 * ∑ j, θ (Sum.inr (k, j)) ^ 2
    - r / 2 * ∑ j, θ (Sum.inr (j, k)) ^ 2

end Recurrent

end ConservationLaws
