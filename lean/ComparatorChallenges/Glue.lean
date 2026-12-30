/-
Challenge: Proposition prop:glue: gluing architectures. (a) Let a block F with parameter θ₁
receive the input y(θ₂, x) and let the rest of the network compute Ψ(θ₂, x, F_{θ₁}(y(θ₂, x)))
(comp). If the block is differentiable in θ₁ at its admissible inputs and Ψ is
differentiable in the output of the block, every conservation law H of the block on U gives the
conservation law (θ₁, θ₂) ↦ H(θ₁) of the composition on U × E₂. (b) If a family with the
parameter (A, B, ϑ) (LinParam, matA, matB, rest) depends on the matrices A and B only through
A B, every entry of AᵀA - BBᵀ (balance) is a conservation law on the whole parameter space.
(c) Let σ be real analytic with 1, σ, σ' linearly independent over the polynomials (Indep3,
copied below), let the front h(α, x) be real analytic in (α, x), and let the tail be a network
on a directed acyclic graph G. The composition is x ↦ G_η(h(α, x)) with the parameter
θ = (α, η) (compFamily), the truncated network is x ↦ B h(α, x) + b, the pre-activations of
the vertices with an input antecedent (truncFamily, IsFirst, inPart), and later is the space of
the directions with zero weights out of non-inputs and zero biases off the first layer. If for
some α₀ every vertex of the first layer has an input antecedent a with h_a(α₀, ·) not constant
(and some h_a(α₀, ·) is not constant), then off the zero set of a real-analytic function which
is not identically zero, N(θ) = N^tr(θ) ⊓ later; for a fully connected tail with positive
widths, with or without biases, it is enough that h(α, ·) is not constant for some α. Every
conservation law H of the composition on an open set U has a gradient in later at every point
of U and is a conservation law of the truncated network on U. The theorems weight_add,
weight_smul, bias_add, bias_smul, weight_zero and bias_zero are stated here because the
definition of later refers to them.
Solutions: ConservationLaws.Blocks.isLaw_comp (ConservationLaws/Blocks/Compose.lean),
isLaw_balance (ConservationLaws/Blocks/Linear.lean), kernel_compFamily_generic,
kernel_compFamily_layered_generic, IsLaw.of_compFamily
(ConservationLaws/Blocks/Generic.lean).
-/
import ComparatorChallenges.Defs.Network
import ComparatorChallenges.Defs.Compose
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

namespace Graph

variable {V : Type*} (G : Graph V)

variable [Fintype V]

variable {G}

@[simp] theorem weight_add (θ ξ : G.Param) (a v : V) :
    weight (θ + ξ) a v = weight θ a v + weight ξ a v := sorry

@[simp] theorem weight_smul (c : ℝ) (θ : G.Param) (a v : V) :
    weight (c • θ) a v = c * weight θ a v := sorry

@[simp] theorem bias_add (θ ξ : G.Param) (v : V) : bias (θ + ξ) v = bias θ v + bias ξ v := sorry

@[simp] theorem bias_smul (c : ℝ) (θ : G.Param) (v : V) : bias (c • θ) v = c * bias θ v := sorry

@[simp] theorem weight_zero (a v : V) : weight (0 : G.Param) a v = 0 := sorry

@[simp] theorem bias_zero (v : V) : bias (0 : G.Param) v = 0 := sorry

variable (G)

variable {G}

variable (G)

variable {G}

end Graph

end ConservationLaws

namespace ConservationLaws

namespace Dilation

open scoped Topology

open Finset Polynomial Filter Module

/-- The functions `1, σ, σ'`. -/
noncomputable def f3 (σ : ℝ → ℝ) : Fin 3 → ℝ → ℝ := ![fun _ => 1, σ, deriv σ]

/-- `1, σ, σ'` are linearly independent over the polynomials (near `0`; for real-analytic `σ`
this is independence over `ℂ(z)`). -/
def Indep3 (σ : ℝ → ℝ) : Prop :=
  ∀ P : Fin 3 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f3 σ i z = 0) → P = 0

end Dilation

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology

open Set

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {X Y κ ι : Type*} [Fintype κ]

/-- **Proposition `prop:glue` (a).** Let `H` be a conservation law of the block `F` on `U`. Then
`θ ↦ H(θ₁)` is a conservation law of the composition on `{θ : θ₁ ∈ U}`. The hypotheses: at an
admissible input of the composition the block receives an admissible input, the block is
differentiable in its parameter at its admissible inputs, and the rest of the network is
differentiable in the output of the block. By the chain rule the derivative of an output in the
direction `(∇H(θ₁), 0)` is a linear combination of the numbers
`⟨∇H(θ₁), ∇_{θ₁} F^j_{θ₁}(y)⟩ = 0`. -/
theorem isLaw_comp {F : Family E₁ Y κ} {y : E₂ → X → Y} {Ψ : E₂ → X → (κ → ℝ) → ι → ℝ}
    {dom : WithLp 2 (E₁ × E₂) → Set X}
    (hdom : ∀ θ, ∀ x ∈ dom θ, y θ.snd x ∈ F.dom θ.fst)
    (hF : ∀ θ₁ z, z ∈ F.dom θ₁ → ∀ j, DifferentiableAt ℝ (fun θ₁' => F.f θ₁' z j) θ₁)
    (hΨ : ∀ θ₂ x z i, DifferentiableAt ℝ (fun z' => Ψ θ₂ x z' i) z)
    {U : Set E₁} {H : E₁ → ℝ} (hH : F.IsLaw U H) :
    (comp F y Ψ dom).IsLaw {θ | θ.fst ∈ U} (fun θ => H θ.fst) := sorry

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology Matrix

open Set

variable {p q r : ℕ} {κ : Type*} [Fintype κ]

/-- The parameter space `ℝ^{p q} ⊕ ℝ^{q r} ⊕ ℝ^κ` of the pairs of matrices `(A, B)` and the
further coordinates. -/
abbrev LinParam (p q r : ℕ) (κ : Type*) : Type _ :=
  EuclideanSpace ℝ ((Fin p × Fin q) ⊕ ((Fin q × Fin r) ⊕ κ))

/-- The matrix `A` of a parameter. -/
def matA (θ : LinParam p q r κ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => θ (Sum.inl (i, j))

/-- The matrix `B` of a parameter. -/
def matB (θ : LinParam p q r κ) : Matrix (Fin q) (Fin r) ℝ :=
  Matrix.of fun j k => θ (Sum.inr (Sum.inl (j, k)))

/-- The further coordinates `ϑ` of a parameter. -/
def rest (θ : LinParam p q r κ) : κ → ℝ := fun c => θ (Sum.inr (Sum.inr c))

/-- The function `(AᵀA - BBᵀ)_{jl}`. -/
def balance (j l : Fin q) (θ : LinParam p q r κ) : ℝ :=
  ((matA θ)ᵀ * matA θ - matB θ * (matB θ)ᵀ) j l

/-- **Proposition `prop:glue` (b).** Let a family depend on the matrices `A` (of size `p × q`)
and `B` (of size `q × r`) only through the product `AB`, as for two consecutive linear layers
`u ↦ uA ↦ uAB`. Then every entry of `AᵀA - BBᵀ` is a conservation law on the whole parameter
space. The gradient of `(AᵀA - BBᵀ)_{jl}` is `(A S, -S B, 0)` with the symmetric matrix
`S = E_{jl} + E_{lj}`, and along this vector `AB` changes only to second order. -/
theorem isLaw_balance {X ι : Type*} (F : Family (LinParam p q r κ) X ι)
    (hF : ∀ θ θ' x, matA θ * matB θ = matA θ' * matB θ' → rest θ = rest θ' →
      F.f θ x = F.f θ' x)
    (j l : Fin q) : F.IsLaw univ (balance j l) := sorry

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open Graph

open scoped Topology Classical

open Finset

variable {V : Type*} [Fintype V] (G : Graph V)

/-- A vertex of the *first layer*: it has an input antecedent. -/
def IsFirst (v : V) : Prop := ∃ a, G.adj a v ∧ G.IsInput a

variable {G} {r : ℕ} {hr : 0 < r}

/-- The input part `∑_{a input} w_{av} y_a` of the pre-activation of `v`. -/
noncomputable def inPart (η : G.Param) (y : G.Input → ℝ) (v : V) : ℝ :=
  ∑ a : G.Input, weight η a.1 v * y a

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open Graph

open scoped RealInnerProductSpace Gradient Topology Classical

open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]

variable (G ιA) in
/-- The parameter space `θ = (α, η)` of the composition. -/
abbrev CParam : Type _ := EuclideanSpace ℝ (ιA ⊕ G.Index)

/-- The front part `α` of a parameter, as a linear map. -/
noncomputable def cAlphaₗ : CParam G ιA →ₗ[ℝ] EuclideanSpace ℝ ιA where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inl i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The tail part `η` of a parameter, as a linear map. -/
noncomputable def cEtaₗ : CParam G ιA →ₗ[ℝ] G.Param where
  toFun θ := WithLp.toLp 2 fun i => θ (Sum.inr i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The front part `α` of a parameter. -/
noncomputable def cAlpha : CParam G ιA →L[ℝ] EuclideanSpace ℝ ιA :=
  LinearMap.toContinuousLinearMap cAlphaₗ

/-- The tail part `η` of a parameter. -/
noncomputable def cEta : CParam G ιA →L[ℝ] G.Param := LinearMap.toContinuousLinearMap cEtaₗ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (G) in
/-- **The composition** `x ↦ G_η(h(α, x))` of the front `h` and the network `G`, with all
inputs admissible (the activation has no kinks). -/
noncomputable def compFamily (σ : ℝ → ℝ) (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X G.Output where
  f θ x o := G.pre σ (cEta θ) (h (cAlpha θ) x) o
  dom _ := univ

variable (G) in
/-- **The truncated network** `x ↦ B h(α, x) + b`: the pre-activations of the first layer of
`G`, `∑_{a input} w_{av} h_a(α, x) + b_v`, for the vertices `v` with an input antecedent. -/
noncomputable def truncFamily (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) :
    Family (CParam G ιA) X {v // IsFirst G v} where
  f θ x v := inPart (cEta θ) (h (cAlpha θ) x) v.1 + bias (cEta θ) v.1
  dom _ := univ

variable (G ιA) in
/-- The parameter directions whose entries at the later layers vanish: zero weights on the
edges out of non-inputs, and zero biases at the vertices outside the first layer. -/
def later : Submodule ℝ (CParam G ιA) where
  carrier := {dθ | (∀ a v, ¬ G.IsInput a → weight (cEta dθ) a v = 0) ∧
    ∀ v, ¬ IsFirst G v → bias (cEta dθ) v = 0}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun a v ha => ?_, fun v hv => ?_⟩
    · rw [map_add, weight_add, hx1 a v ha, hy1 a v ha, add_zero]
    · rw [map_add, bias_add, hx2 v hv, hy2 v hv, add_zero]
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨fun a v ha => ?_, fun v hv => ?_⟩
    · rw [map_smul, weight_smul, hx1 a v ha, mul_zero]
    · rw [map_smul, bias_smul, hx2 v hv, mul_zero]

end Blocks

end ConservationLaws

namespace ConservationLaws

namespace Blocks

open Graph Module

open scoped RealInnerProductSpace Gradient Topology Classical

open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Proposition `prop:glue` (c), the kernel.** Let `σ` be real analytic on `ℝ` with `1, σ, σ'`
linearly independent over the polynomials, let the front `h(α, x)` be real analytic in
`(α, x) ∈ ℝ^a × X`, and let the tail be a network on any directed acyclic graph `G`, with any
set of biased vertices. Assume that there is `α₀` such that `h(α₀, ·)` is not constant and every
vertex of the first layer has an input antecedent `a` with `h_a(α₀, ·)` not constant. Then for
generic `θ = (α, η)`, namely outside of the zero set of a real-analytic function `g ≢ 0`,
the kernel of the composition is the kernel of the truncated network `x ↦ B h(α, x) + b`,
extended by zero to the later layers:
`N(θ) = N^tr(θ) ⊓ later`. -/
theorem kernel_compFamily_generic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hind : Dilation.Indep3 σ) {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α₀, (∃ a x x', h α₀ x a ≠ h α₀ x' a) ∧
      ∀ v, IsFirst G v → ∃ a : G.Input, G.adj a.1 v ∧ ∃ x x', h α₀ x a ≠ h α₀ x' a) :
    ∃ g : CParam G ιA → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (compFamily G σ h).kernel θ = (truncFamily G h).kernel θ ⊓ later G ιA := sorry

/-- **Proposition `prop:glue` (c), the kernel, for a fully connected tail.** For the architecture
`(d_0, …, d_h)` with positive widths, with biases (`wb = True`) or without (`wb = False`), and a
real-analytic front `h(α, x)` which is not constant in `x` for some `α`: for generic `θ`,
`N(θ) = N^tr(θ) ⊓ later`. -/
theorem kernel_compFamily_layered_generic {hl : ℕ} {d : Fin (hl + 1) → ℕ} (hd : ∀ ℓ, 0 < d ℓ)
    {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hind : Dilation.Indep3 σ)
    {h : EuclideanSpace ℝ ιA → X → (layered d wb).Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α x x', h α x ≠ h α x') :
    ∃ g : CParam (layered d wb) ιA → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (compFamily (layered d wb) σ h).kernel θ
        = (truncFamily (layered d wb) h).kernel θ ⊓ later (layered d wb) ιA := sorry

/-- **Proposition `prop:glue` (c), the laws.** Under the hypotheses of
`kernel_compFamily_generic`, let `H` be a conservation law of the composition on an open set
`U`. Then at every `θ ∈ U` the gradient of `H` has zero entries at the later layers (the weights
out of non-inputs and the biases off the first layer), and `H` is a conservation law of the
truncated network `x ↦ B h(α, x) + b` on `U`. -/
theorem IsLaw.of_compFamily {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hind : Dilation.Indep3 σ) {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (hnc : ∃ α₀, (∃ a x x', h α₀ x a ≠ h α₀ x' a) ∧
      ∀ v, IsFirst G v → ∃ a : G.Input, G.adj a.1 v ∧ ∃ x x', h α₀ x a ≠ h α₀ x' a)
    {U : Set (CParam G ιA)} {H : CParam G ιA → ℝ} (hH : (compFamily G σ h).IsLaw U H) :
    (∀ θ ∈ U, ∇ H θ ∈ later G ιA) ∧ (truncFamily G h).IsLaw U H := sorry

end Blocks

end ConservationLaws
