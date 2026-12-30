/-
Trusted definitions for Theorem thm:conv (b), (c): the family f'_{θ'} = f_{Φ(θ')} (comap),
reading architectures (the weight layer n reads the activations at the position φ_n(s, τ) of the
level n) and their convolutional architecture toArch, and the network with a last layer shared
by all positions: its parameters SParam, the parameter embF θs of the reading architecture with
the last kernel V at every offset, the family sfamily, and its channel vectors zetaS.
Sources: ConservationLaws/Abstract.lean, ConservationLaws/Conv/ReadArch.lean,
ConservationLaws/Conv/SharedHead.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.ConvLaw

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology

open Set Filter

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (F : Family E X ι)

variable {F}

section sub

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']

/-- The family `f'_{θ'} = f_{Φ(θ')}`. -/
def comap (F : Family E X ι) (Φ : E' → E) : Family E' X ι where
  f := fun θ' => F.f (Φ θ')
  dom := fun θ' => F.dom (Φ θ')

end sub

end Family

end ConservationLaws

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

/-- **A reading architecture**: the levels `0, …, L + 1` with `C n` channels and the finite
position types `S n`, the finite offset types `T n` of the weight layers, a base position `o n`
of every level, a base offset `t0 n` of every weight layer, and the position `φ n (s, τ)` of the
level `n` which the weight layer `n` reads at the position `s` of the level `n + 1` with the
offset `τ`. -/
structure ReadArch where
  /-- The number of hidden levels. -/
  L : ℕ
  /-- The number of channels of each level. -/
  C : ℕ → ℕ
  /-- The positions of each level. -/
  S : ℕ → Type
  /-- The offsets of each weight layer. -/
  T : ℕ → Type
  [instS : ∀ n, Fintype (S n)]
  [instT : ∀ n, Fintype (T n)]
  /-- The base position of each level. -/
  o : ∀ n, S n
  /-- The base offset of each weight layer. -/
  t0 : ∀ n, T n
  /-- The position read by the weight layer `n`. -/
  φ : ∀ n, S (n + 1) × T n → S n

attribute [instance] ReadArch.instS ReadArch.instT

namespace ReadArch

variable (R : ReadArch)

/-- The map `(A a)(s, τ) = a(φ_n(s, τ))`. -/
def readMap (n : ℕ) : (R.S n → ℝ) →ₗ[ℝ] (R.S (n + 1) × R.T n → ℝ) where
  toFun a j := a (R.φ n j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The convolutional architecture of a reading architecture. -/
abbrev toArch : Arch where
  L := R.L
  C := R.C
  S := R.S
  T := R.T
  A n _ := R.readMap n

variable {R}

variable {wb : Prop}

variable (σ : ℝ → ℝ)

variable {σ}

end ReadArch

end Conv

end ConservationLaws

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset Module

namespace ReadArch

variable (R : ReadArch) (wb : Prop)

/-- The kernel entries of the shared network: those of the hidden weight layers, and one matrix
`V` for the last weight layer. -/
abbrev SWIdx : Type :=
  (Σ n : Fin R.L, Fin (R.C (n + 1)) × Fin (R.C n) × R.T n) ⊕ (Fin (R.C (R.L + 1)) × Fin (R.C R.L))

/-- The parameters of the shared network. -/
abbrev SParam : Type := EuclideanSpace ℝ (R.SWIdx ⊕ R.toArch.BIdx wb)

variable {R wb}

/-- The shared last kernel, read with natural-number indices. -/
noncomputable def lastN (θs : R.SParam wb) (k j : ℕ) : ℝ :=
  if h : k < R.C (R.L + 1) ∧ j < R.C R.L then θs (Sum.inl (Sum.inr (⟨k, h.1⟩, ⟨j, h.2⟩))) else 0

/-- **The parameter of the reading architecture of a shared network**: the last kernel is `V`
at every offset. -/
noncomputable def embF (θs : R.SParam wb) : R.toArch.Param wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl ⟨n, d, d', τ⟩ =>
      if h : n.val < R.L then θs (Sum.inl (Sum.inl ⟨⟨n.val, h⟩, d, d', τ⟩))
      else lastN θs d.val d'.val
    | Sum.inr b => θs (Sum.inr b)

/-- The restriction to the shared parameters: the last kernel at the base offset. -/
noncomputable def res (θ : R.toArch.Param wb) : R.SParam wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl (Sum.inl ⟨n, d, d', τ⟩) => θ (Sum.inl ⟨⟨n.val, Nat.lt_succ_of_lt n.isLt⟩, d, d', τ⟩)
    | Sum.inl (Sum.inr (d, d')) => θ (Sum.inl ⟨⟨R.L, Nat.lt_succ_self R.L⟩, d, d', R.t0 R.L⟩)
    | Sum.inr b => θ (Sum.inr b)

variable (σ : ℝ → ℝ)

variable (R wb) in
/-- **The convolutional network with a shared last layer** `f_i = c_i + ∑_{c, π} V_{ic} a^L_c(π)`,
as a family on its own parameter space. -/
noncomputable def sfamily : Family (R.SParam wb) R.toArch.Input R.toArch.Output :=
  (R.toArch.family wb σ ∅).comap embF

variable {σ}

/-- **The channel vectors of the shared network**: the restriction of `ζ_{m,c}(embF θs)`
(`(p, q, r) = (0, 1, γ)`). Its entries are `1` at the bias of the channel and `-γ` times the
outgoing kernel (for the last hidden level: `-γ V[·, c]`). -/
noncomputable def zetaS (γ : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) : R.SParam wb :=
  res (Arch.zeta 0 1 γ h.1.1 h.2 (embF θs))

variable {c γ : ℝ}

end ReadArch

end Conv

end ConservationLaws
