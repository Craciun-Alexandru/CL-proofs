/-
Trusted definitions: convolutional networks with kernels and biases shared over the positions,
per-channel linear maps between the levels, the forward pass and the network as a family.
Source: ConservationLaws/Conv/Model.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.Family

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

/-- **A convolutional architecture** with `L` hidden levels (`L + 1` weight layers): the number
`C n` of channels and the finite type `S n` of positions of level `n`, the finite type `T n` of
the kernel offsets of the weight layer `n`, and for every channel `d'` of level `n` the linear
map `A n d' : ℝ^{S n} → ℝ^{S (n+1) × T n}` which presents the activations of the channel `d'` to
the kernel. -/
structure Arch where
  /-- The number of hidden levels. -/
  L : ℕ
  /-- The number of channels of each level. -/
  C : ℕ → ℕ
  /-- The positions of each level. -/
  S : ℕ → Type
  /-- The kernel offsets of each weight layer. -/
  T : ℕ → Type
  [instS : ∀ n, Fintype (S n)]
  [instT : ∀ n, Fintype (T n)]
  /-- The per-channel linear map between level `n` and the kernel of the weight layer `n`. -/
  A : (n : ℕ) → Fin (C n) → (S n → ℝ) →ₗ[ℝ] (S (n + 1) × T n → ℝ)

attribute [instance] Arch.instS Arch.instT

namespace Arch

variable (N : Arch) (wb : Prop)

/-- The kernel entries `K_n[d, d', τ]`, `n ≤ L`, as a type. -/
abbrev WIdx : Type := Σ n : Fin (N.L + 1), Fin (N.C (n + 1)) × Fin (N.C n) × N.T n

/-- The biases `b^{n+1}_d`, `n ≤ L`, as a type; empty for a network without biases. -/
abbrev BIdx : Type := {_i : Σ n : Fin (N.L + 1), Fin (N.C (n + 1)) // wb}

/-- The biases form a finite type, whether or not `wb` is decidable. -/
noncomputable instance (priority := high) instFintypeBIdx : Fintype (N.BIdx wb) :=
  @Subtype.fintype _ (fun _ => wb) (fun _ => Classical.propDecidable wb) inferInstance

/-- The index set of the parameters. -/
abbrev Index : Type := N.WIdx ⊕ N.BIdx wb

/-- The parameter space. -/
abbrev Param : Type := EuclideanSpace ℝ (N.Index wb)

/-- An input: one signal on the positions `S 0` for each input channel. -/
abbrev Input : Type := Fin (N.C 0) → N.S 0 → ℝ

/-- The output coordinates: a channel and a position of level `L + 1`. -/
abbrev Output : Type := Fin (N.C (N.L + 1)) × N.S (N.L + 1)

/-- The hidden channels: a channel of a level `m + 1` with `m < L`. -/
abbrev Hidden : Type := Σ m : Fin N.L, Fin (N.C (m + 1))

variable {N wb}

/-- The kernel entry `K_n[d, d', τ]`; zero if `n > L`. -/
noncomputable def kern (θ : N.Param wb) (n : ℕ) (d : Fin (N.C (n + 1))) (d' : Fin (N.C n))
    (τ : N.T n) : ℝ :=
  if h : n < N.L + 1 then θ (Sum.inl ⟨⟨n, h⟩, d, d', τ⟩) else 0

/-- The bias `b^{n+1}_d`; zero if `n > L` or if the network has no biases. -/
noncomputable def bias (θ : N.Param wb) (n : ℕ) (d : Fin (N.C (n + 1))) : ℝ :=
  if h : n < N.L + 1 ∧ wb then θ (Sum.inr ⟨⟨⟨n, h.1⟩, d⟩, h.2⟩) else 0

/-- **One layer**: `u^{n+1}_d(s) = ∑_{d'} ∑_τ K_n[d, d', τ] (A_{n,d'} a_{d'})(s, τ) + b^{n+1}_d`
for the activations `a` of level `n`. -/
noncomputable def layer (θ : N.Param wb) (n : ℕ) (a : Fin (N.C n) → N.S n → ℝ)
    (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) : ℝ :=
  ∑ d', ∑ τ, kern θ n d d' τ * N.A n d' (a d') (s, τ) + bias θ n d

/-- The activations of level `n`: the input for `n = 0`, and `σ(u^n)` for `n ≥ 1`. (At the
output level `L + 1` the value is not used.) -/
noncomputable def act (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) :
    (n : ℕ) → Fin (N.C n) → N.S n → ℝ
  | 0 => x
  | n + 1 => fun d s => σ (layer θ n (act σ θ x n) d s)

/-- The pre-activations `u^{n+1}` of level `n + 1`. -/
noncomputable def pre (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) (n : ℕ) :
    Fin (N.C (n + 1)) → N.S (n + 1) → ℝ :=
  layer θ n (act σ θ x n)

variable (N wb)

/-- The admissible inputs: no pre-activation of a hidden level lies in the set `K` (the
kinks of the activation). -/
def admissible (σ : ℝ → ℝ) (K : Set ℝ) (θ : N.Param wb) : Set N.Input :=
  {x | ∀ n < N.L, ∀ d s, pre σ θ x n d s ∉ K}

/-- **The convolutional network as a parametrized family**: `f^{(d, s)}_θ(x) = u^{L+1}_d(s)`,
with the admissible inputs. -/
noncomputable def family (σ : ℝ → ℝ) (K : Set ℝ) : Family (N.Param wb) N.Input N.Output where
  f := fun θ x o => pre σ θ x N.L o.1 o.2
  dom := admissible N wb σ K

variable {N wb}

end Arch

end Conv

end ConservationLaws
