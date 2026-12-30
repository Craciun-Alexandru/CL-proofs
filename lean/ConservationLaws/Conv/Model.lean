/-
Convolutional networks with weights shared over positions.
Paper: the setting of Proposition `prop:shared`.

A network has the levels `0, 1, …, L + 1`: level `0` is the input, the levels `1, …, L` are
hidden and level `L + 1` is the output. Level `n` has the channels `Fin (C n)` and a finite
type `S n` of positions. The weight layer `n` (`n ≤ L`) goes from level `n` to level `n + 1`:
the pre-activations of level `n + 1` are
`u^{n+1}_d(s) = ∑_{d'} ∑_τ K_n[d, d', τ] (A_{n,d'} a^n_{d'})(s, τ) + b^{n+1}_d`,
where `A_{n,d'} : ℝ^{S n} → ℝ^{S (n+1) × T n}` is a fixed real-linear map acting on the channel
`d'` alone. For a plain convolution `(A a)(s, τ) = a(s + τ)`, or `0` outside the range (zero
padding); average pooling, striding and padding by zeros before the convolution are
compositions with further linear maps of the same kind (`conv1d`, `avgPool1d` below). The
activations are `a^0 = x` and `a^n = σ(u^n)` for the hidden levels; the output is `u^{L+1}`.
The kernel `K_n` and the bias `b^{n+1}` are shared by all positions.
-/
import ConservationLaws.Abstract
import ConservationLaws.Euclidean
import ConservationLaws.ForMathlib.FinitePiCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.unusedSectionVars false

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

theorem kern_add_smul (θ ζ : N.Param wb) (t : ℝ) (n : ℕ) (d : Fin (N.C (n + 1)))
    (d' : Fin (N.C n)) (τ : N.T n) :
    kern (θ + t • ζ) n d d' τ = kern θ n d d' τ + t * kern ζ n d d' τ := by
  unfold kern
  split_ifs <;> simp

theorem bias_add_smul (θ ζ : N.Param wb) (t : ℝ) (n : ℕ) (d : Fin (N.C (n + 1))) :
    bias (θ + t • ζ) n d = bias θ n d + t * bias ζ n d := by
  unfold bias
  split_ifs <;> simp

theorem bias_of_not (θ : N.Param wb) (hwb : ¬ wb) (n : ℕ) (d : Fin (N.C (n + 1))) :
    bias θ n d = 0 := by
  simp [bias, hwb]

theorem differentiableAt_kern (n : ℕ) (d : Fin (N.C (n + 1))) (d' : Fin (N.C n)) (τ : N.T n)
    (θ : N.Param wb) : DifferentiableAt ℝ (fun θ : N.Param wb => kern θ n d d' τ) θ := by
  by_cases h : n < N.L + 1
  · simp only [kern, h, ↓reduceDIte]
    exact differentiableAt_coord _ θ
  · simp only [kern, h, ↓reduceDIte]
    exact differentiableAt_const _

theorem differentiableAt_bias (n : ℕ) (d : Fin (N.C (n + 1))) (θ : N.Param wb) :
    DifferentiableAt ℝ (fun θ : N.Param wb => bias θ n d) θ := by
  by_cases h : n < N.L + 1 ∧ wb
  · simp only [bias, h, and_self, ↓reduceDIte]
    exact differentiableAt_coord _ θ
  · simp only [bias, h, ↓reduceDIte]
    exact differentiableAt_const _

/-! ### The forward pass -/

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

theorem act_zero (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) : act σ θ x 0 = x := rfl

theorem act_succ (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) (n : ℕ) (d : Fin (N.C (n + 1)))
    (s : N.S (n + 1)) : act σ θ x (n + 1) d s = σ (pre σ θ x n d s) := rfl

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

/-- At an admissible input, every pre-activation up to the output is differentiable in the
parameter. `K` is any set outside of which `σ` is differentiable. -/
theorem differentiableAt_pre {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (n : ℕ) (hn : n ≤ N.L) (d : Fin (N.C (n + 1)))
    (s : N.S (n + 1)) :
    DifferentiableAt ℝ (fun θ' : N.Param wb => pre σ θ' x n d s) θ := by
  have hlayer : ∀ n, (∀ d' s', DifferentiableAt ℝ (fun θ' : N.Param wb => act σ θ' x n d' s') θ)
      → ∀ d s, DifferentiableAt ℝ (fun θ' : N.Param wb => pre σ θ' x n d s) θ := by
    intro n hact d s
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun d' _ =>
      DifferentiableAt.fun_sum fun τ _ => (differentiableAt_kern n d d' τ θ).mul ?_)
      (differentiableAt_bias n d θ)
    exact LinearMap.differentiableAt_comp_apply (N.A n d') (hact d') (s, τ)
  induction n with
  | zero =>
    exact hlayer 0 (fun d' s' => differentiableAt_const _) d s
  | succ k ih =>
    refine hlayer (k + 1) (fun d' s' => ?_) d s
    simp only [act_succ]
    exact (hK _ (hx k (by omega) d' s')).comp θ (ih (by omega) d' s')

end Arch

/-! ### A sanity instance: one-dimensional convolution with stride, zero padding and average
pooling -/

/-- **One-dimensional convolution** with `k` taps, stride `st` and zero padding `pad`, from a
signal of length `M` to an output of length `M'`: `(A a)(s, τ) = a(st·s + τ - pad)`, and `0`
if this index lies outside `[0, M)`. -/
noncomputable def conv1d (M M' k st pad : ℕ) : (Fin M → ℝ) →ₗ[ℝ] (Fin M' × Fin k → ℝ) where
  toFun a := fun j =>
    if h : pad ≤ st * j.1 + j.2 ∧ st * j.1 + j.2 - pad < M then a ⟨st * j.1 + j.2 - pad, h.2⟩
    else 0
  map_add' a b := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- **Average pooling** over windows of width `w` with stride `w`, from length `M` to length
`M'`: `(P a)(s) = (1/w) ∑_{j < w} a(w s + j)`, the terms outside `[0, M)` being `0`. -/
noncomputable def avgPool1d (M M' w : ℕ) : (Fin M → ℝ) →ₗ[ℝ] (Fin M' → ℝ) where
  toFun a := fun s => (w : ℝ)⁻¹ * ∑ j : Fin w,
    if h : w * s.1 + j.1 < M then a ⟨w * s.1 + j.1, h⟩ else 0
  map_add' a b := by
    funext s
    simp only [Pi.add_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c a := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- A one-dimensional convolutional network with `L` hidden levels of `W` channels each,
signals of length `M` at every level, and in every weight layer the convolution with `k` taps,
stride `1` and zero padding `k / 2`. -/
noncomputable def conv1dArch (L W M k : ℕ) : Arch where
  L := L
  C := fun _ => W
  S := fun _ => Fin M
  T := fun _ => Fin k
  A := fun _ _ => conv1d M M k 1 (k / 2)

/-- A one-dimensional network whose level `n` has length `M n`, in which the weight layer `n`
first average-pools the channel with window `w n` (to the length `M n / w n`) and then applies a
convolution with `k n` taps, stride `st n` and zero padding `pad n`. -/
noncomputable def poolConv1dArch (L : ℕ) (C M k w st pad : ℕ → ℕ) : Arch where
  L := L
  C := C
  S := fun n => Fin (M n)
  T := fun n => Fin (k n)
  A := fun n _ =>
    (conv1d (M n / w n) (M (n + 1)) (k n) (st n) (pad n)).comp (avgPool1d (M n) (M n / w n) (w n))

/-- **A fully connected layer** is a weight layer of the same kind: one output position, and
one kernel offset for every input position, `(A a)(*, τ) = a(τ)`. So a convolutional network
with a fully connected head is an instance as well. -/
def dense (S : Type) : (S → ℝ) →ₗ[ℝ] (Unit × S → ℝ) where
  toFun a := fun j => a j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Conv

end ConservationLaws
