/-
Convolutional networks whose layers read the activations at shifted positions.
Paper: Theorem `thm:conv`, the setting of parts (b) and (c).

A *reading architecture* is a convolutional architecture (`Conv.Arch`) in which every
per-channel map reads the activations at one position: `(A a)(s, τ) = a(φ_n(s, τ))`. For a
convolution with stride `ρ` and window `J`, `φ_n(π, j) = ρ π + j`; a last layer with separate
weights for all positions is the case of a single output position and the window of all
positions (`Conv/Box.lean`). Each level has a base position `0` and each window a base offset
`0`. The proof of Theorem `thm:conv` uses three properties (`ReadArch.Good`):

* `φ_n(0, 0) = 0`;
* `φ_n(s, τ) = 0` only for `s = 0` and `τ = 0`, so the base position of a level reads the base
  position of the level below only through the base offset, and the other positions never read
  it;
* the positions `ψ_n(φ_n(0, τ))` of the input read *straight down* (through the base offsets)
  from the positions `φ_n(0, τ)` are distinct for distinct `τ`.

This file contains the forward pass of such a network, the derivative of the forward pass along
a line in the parameter space (`dact`, `dpre`, `hasDerivAt_pre_line'`), the fact that the
positions other than the base position do not depend on the input at the base position
(`act_congr_off`), and the analyticity of the network in the parameters.
-/
import ConservationLaws.Conv.ChannelLaw
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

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

/-- The position of the input read straight down, through the base offsets, from the position
`s` of the level `n`: `ψ_0 = id`, `ψ_{n+1}(s) = ψ_n(φ_n(s, 0))`. -/
def ψ : (n : ℕ) → R.S n → R.S 0
  | 0 => id
  | n + 1 => fun s => ψ n (R.φ n (s, R.t0 n))

/-- The three properties of a reading architecture used in the proof of Theorem `thm:conv`. -/
structure Good : Prop where
  φ_base : ∀ n, R.φ n (R.o (n + 1), R.t0 n) = R.o n
  eq_base : ∀ n s τ, R.φ n (s, τ) = R.o n → s = R.o (n + 1) ∧ τ = R.t0 n
  inj : ∀ n, Function.Injective fun τ => R.ψ n (R.φ n (R.o (n + 1), τ))

variable {R}

theorem Good.ψ_base (hR : R.Good) : ∀ n, R.ψ n (R.o n) = R.o 0
  | 0 => rfl
  | n + 1 => by
    show R.ψ n (R.φ n (R.o (n + 1), R.t0 n)) = R.o 0
    rw [hR.φ_base]
    exact hR.ψ_base n

theorem Good.φ_ne (hR : R.Good) {n : ℕ} {s : R.S (n + 1)} (hs : s ≠ R.o (n + 1)) (τ : R.T n) :
    R.φ n (s, τ) ≠ R.o n := fun h => hs (hR.eq_base n s τ h).1

theorem Good.φ_base_ne (hR : R.Good) {n : ℕ} {τ : R.T n} (hτ : τ ≠ R.t0 n) :
    R.φ n (R.o (n + 1), τ) ≠ R.o n := fun h => hτ (hR.eq_base n _ τ h).2

/-! ### The forward pass -/

variable {wb : Prop}

theorem pre_eq (σ : ℝ → ℝ) (θ : R.toArch.Param wb) (x : R.toArch.Input) (n : ℕ)
    (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    Arch.pre σ θ x n d s
      = ∑ d' : Fin (R.C n), ∑ τ : R.T n,
          Arch.kern θ n d d' τ * Arch.act σ θ x n d' (R.φ n (s, τ)) + Arch.bias θ n d := rfl

theorem act_succ' (σ : ℝ → ℝ) (θ : R.toArch.Param wb) (x : R.toArch.Input) (n : ℕ)
    (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    Arch.act σ θ x (n + 1) d s = σ (Arch.pre σ θ x n d s) := rfl

/-- **The activations at a position other than the base position do not depend on the input
at the base position**, at every parameter. -/
theorem act_congr_off (hR : R.Good) (σ : ℝ → ℝ) (θ : R.toArch.Param wb)
    {x x' : R.toArch.Input} (hx : ∀ c (q : R.S 0), q ≠ R.o 0 → x c q = x' c q) :
    ∀ n d (s : R.S n), s ≠ R.o n → Arch.act σ θ x n d s = Arch.act σ θ x' n d s
  | 0, d, s, hs => hx d s hs
  | n + 1, d, s, hs => by
    rw [act_succ', act_succ', pre_eq, pre_eq]
    congr 2
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [act_congr_off hR σ θ hx n d' _ (hR.φ_ne hs τ)]

theorem pre_congr_off (hR : R.Good) (σ : ℝ → ℝ) (θ : R.toArch.Param wb)
    {x x' : R.toArch.Input} (hx : ∀ c (q : R.S 0), q ≠ R.o 0 → x c q = x' c q) (n : ℕ) (d)
    {s : R.S (n + 1)} (hs : s ≠ R.o (n + 1)) :
    Arch.pre σ θ x n d s = Arch.pre σ θ x' n d s := by
  rw [pre_eq, pre_eq]
  congr 1
  refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [act_congr_off hR σ θ hx n d' _ (hR.φ_ne hs τ)]

/-! ### The derivative along a line -/

variable (σ : ℝ → ℝ)

/-- **The derivative of the activations along the line `t ↦ θ + t θ'`**, at `t = 0`:
`0` at the input, `σ'(u) u̇` at the hidden levels. -/
noncomputable def dact (θ θ' : R.toArch.Param wb) (x : R.toArch.Input) :
    (n : ℕ) → Fin (R.C n) → R.S n → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun d s => deriv σ (Arch.pre σ θ x n d s) *
      (∑ d' : Fin (R.C n), ∑ τ : R.T n,
        (Arch.kern θ' n d d' τ * Arch.act σ θ x n d' (R.φ n (s, τ))
          + Arch.kern θ n d d' τ * dact θ θ' x n d' (R.φ n (s, τ))) + Arch.bias θ' n d)

/-- **The derivative of the pre-activations along the line `t ↦ θ + t θ'`**:
`u̇ = ∑ (K̇ a + K ȧ) + ḃ`. -/
noncomputable def dpre (θ θ' : R.toArch.Param wb) (x : R.toArch.Input) (n : ℕ)
    (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) : ℝ :=
  ∑ d' : Fin (R.C n), ∑ τ : R.T n,
    (Arch.kern θ' n d d' τ * Arch.act σ θ x n d' (R.φ n (s, τ))
      + Arch.kern θ n d d' τ * dact σ θ θ' x n d' (R.φ n (s, τ))) + Arch.bias θ' n d

theorem dact_succ (θ θ' : R.toArch.Param wb) (x : R.toArch.Input) (n : ℕ)
    (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    dact σ θ θ' x (n + 1) d s = deriv σ (Arch.pre σ θ x n d s) * dpre σ θ θ' x n d s := rfl

theorem dact_zero (θ θ' : R.toArch.Param wb) (x : R.toArch.Input) (d : Fin (R.C 0))
    (s : R.S 0) : dact σ θ θ' x 0 d s = 0 := rfl

variable {σ}

theorem hasDerivAt_pre_of_act {θ θ' : R.toArch.Param wb} {x : R.toArch.Input} {n : ℕ}
    (hact : ∀ d' s', HasDerivAt (fun t : ℝ => Arch.act σ (θ + t • θ') x n d' s')
      (dact σ θ θ' x n d' s') 0) (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    HasDerivAt (fun t : ℝ => Arch.pre σ (θ + t • θ') x n d s) (dpre σ θ θ' x n d s) 0 := by
  have hk : ∀ d' τ, HasDerivAt (fun t : ℝ => Arch.kern (θ + t • θ') n d d' τ)
      (Arch.kern θ' n d d' τ) 0 := by
    intro d' τ
    simp only [Arch.kern_add_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Arch.kern θ' n d d' τ)).const_add
      (Arch.kern θ n d d' τ)
  have hb : HasDerivAt (fun t : ℝ => Arch.bias (θ + t • θ') n d) (Arch.bias θ' n d) 0 := by
    simp only [Arch.bias_add_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Arch.bias θ' n d)).const_add
      (Arch.bias θ n d)
  have hsum := (HasDerivAt.fun_sum fun d' (_ : d' ∈ (univ : Finset (Fin (R.C n)))) =>
    HasDerivAt.fun_sum fun τ (_ : τ ∈ (univ : Finset (R.T n))) =>
      (hk d' τ).mul (hact d' (R.φ n (s, τ)))).add hb
  have e : (fun t : ℝ => Arch.pre σ (θ + t • θ') x n d s) = fun t : ℝ =>
      (∑ d' : Fin (R.C n), ∑ τ : R.T n, Arch.kern (θ + t • θ') n d d' τ
        * Arch.act σ (θ + t • θ') x n d' (R.φ n (s, τ))) + Arch.bias (θ + t • θ') n d :=
    funext fun t => pre_eq σ _ x n d s
  rw [e]
  convert hsum using 1
  simp only [zero_smul, add_zero, dpre]

/-- **The derivative along a line**, for a differentiable `σ`: `t ↦ a^n_d(s)(θ + t θ')` has the
derivative `dact` at `t = 0`. -/
theorem hasDerivAt_act_line (hσ : Differentiable ℝ σ) (θ θ' : R.toArch.Param wb)
    (x : R.toArch.Input) : ∀ n d s, HasDerivAt (fun t : ℝ => Arch.act σ (θ + t • θ') x n d s)
      (dact σ θ θ' x n d s) 0
  | 0, d, s => by
    show HasDerivAt (fun _ : ℝ => x d s) 0 0
    exact hasDerivAt_const _ _
  | n + 1, d, s => by
    have hp := hasDerivAt_pre_of_act (hasDerivAt_act_line hσ θ θ' x n) d s
    have h := (hσ (Arch.pre σ θ x n d s)).hasDerivAt.comp_of_eq 0 hp (by simp)
    exact h

theorem hasDerivAt_pre_line' (hσ : Differentiable ℝ σ) (θ θ' : R.toArch.Param wb)
    (x : R.toArch.Input) (n : ℕ) (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    HasDerivAt (fun t : ℝ => Arch.pre σ (θ + t • θ') x n d s) (dpre σ θ θ' x n d s) 0 :=
  hasDerivAt_pre_of_act (hasDerivAt_act_line hσ θ θ' x n) d s

/-- **The pairing with the gradient of an output** is the derivative `dpre` of the last level. -/
theorem inner_field (hσ : Differentiable ℝ σ) (θ θ' : R.toArch.Param wb) (x : R.toArch.Input)
    (o : R.toArch.Output) :
    ⟪θ', (R.toArch.family wb σ ∅).field θ x o⟫ = dpre σ θ θ' x R.L o.1 o.2 :=
  inner_gradient_eq_of_hasDerivAt_line
    (Arch.differentiableAt_pre (fun z _ => hσ z) (fun _ _ _ _ => Set.notMem_empty _) R.L le_rfl
      o.1 o.2)
    (hasDerivAt_pre_line' hσ θ θ' x R.L o.1 o.2)

/-- `θ' ∈ N(θ)` means that the derivatives of all outputs along `θ'` vanish, at all inputs. -/
theorem mem_kernel_iff_dpre (hσ : Differentiable ℝ σ) {θ θ' : R.toArch.Param wb} :
    θ' ∈ (R.toArch.family wb σ ∅).kernel θ ↔
      ∀ x (d : Fin (R.C (R.L + 1))) (s : R.S (R.L + 1)), dpre σ θ θ' x R.L d s = 0 := by
  constructor
  · intro h x d s
    rw [← inner_field hσ θ θ' x (d, s)]
    exact h x (fun _ _ _ _ => Set.notMem_empty _) (d, s)
  · intro h x _ o
    rw [inner_field hσ]
    exact h x o.1 o.2

/-- The derivatives at a position other than the base position do not depend on the input at
the base position. -/
theorem dact_congr_off (hR : R.Good) (θ θ' : R.toArch.Param wb) {x x' : R.toArch.Input}
    (hx : ∀ c (q : R.S 0), q ≠ R.o 0 → x c q = x' c q) :
    ∀ n d (s : R.S n), s ≠ R.o n → dact σ θ θ' x n d s = dact σ θ θ' x' n d s
  | 0, _, _, _ => rfl
  | n + 1, d, s, hs => by
    rw [dact_succ, dact_succ, pre_congr_off hR σ θ hx n d hs, dpre, dpre]
    congr 2
    refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [act_congr_off hR σ θ hx n d' _ (hR.φ_ne hs τ),
      dact_congr_off hR θ θ' hx n d' _ (hR.φ_ne hs τ)]

/-- If the variation `θ'` vanishes on the weight layers below `n`, the activations of the level
`n` do not move. -/
theorem dact_eq_zero_of (θ θ' : R.toArch.Param wb) (x : R.toArch.Input) :
    ∀ n, (∀ m < n, (∀ d d' τ, Arch.kern θ' m d d' τ = 0) ∧ ∀ d, Arch.bias θ' m d = 0) →
      ∀ d s, dact σ θ θ' x n d s = 0
  | 0, _, _, _ => rfl
  | n + 1, h, d, s => by
    rw [dact_succ]
    have hd : dpre σ θ θ' x n d s = 0 := by
      have ih := dact_eq_zero_of θ θ' x n (fun m hm => h m (by omega))
      simp [dpre, (h n (by omega)).1 d, (h n (by omega)).2 d, ih]
    rw [hd, mul_zero]

/-! ### Analyticity in the parameters -/

theorem analyticAt_kern (n : ℕ) (d : Fin (R.C (n + 1))) (d' : Fin (R.C n)) (τ : R.T n)
    (θ₀ : R.toArch.Param wb) :
    AnalyticAt ℝ (fun θ : R.toArch.Param wb => Arch.kern θ n d d' τ) θ₀ := by
  by_cases h : n < R.L + 1
  · have e : (fun θ : R.toArch.Param wb => Arch.kern θ n d d' τ)
        = fun θ : R.toArch.Param wb => θ (Sum.inl ⟨⟨n, h⟩, d, d', τ⟩) := by
      funext θ; simp [Arch.kern, h]
    rw [e]
    exact (EuclideanSpace.proj (Sum.inl ⟨⟨n, h⟩, d, d', τ⟩ : R.toArch.Index wb) :
      R.toArch.Param wb →L[ℝ] ℝ).analyticAt θ₀
  · have e : (fun θ : R.toArch.Param wb => Arch.kern θ n d d' τ) = fun _ => 0 := by
      funext θ; simp [Arch.kern, h]
    rw [e]
    exact analyticAt_const

theorem analyticAt_bias (n : ℕ) (d : Fin (R.C (n + 1))) (θ₀ : R.toArch.Param wb) :
    AnalyticAt ℝ (fun θ : R.toArch.Param wb => Arch.bias θ n d) θ₀ := by
  by_cases h : n < R.L + 1 ∧ wb
  · have e : (fun θ : R.toArch.Param wb => Arch.bias θ n d)
        = fun θ : R.toArch.Param wb => θ (Sum.inr ⟨⟨⟨n, h.1⟩, d⟩, h.2⟩) := by
      funext θ; simp [Arch.bias, h]
    rw [e]
    exact (EuclideanSpace.proj (Sum.inr ⟨⟨⟨n, h.1⟩, d⟩, h.2⟩ : R.toArch.Index wb) :
      R.toArch.Param wb →L[ℝ] ℝ).analyticAt θ₀
  · have e : (fun θ : R.toArch.Param wb => Arch.bias θ n d) = fun _ => 0 := by
      funext θ; exact dif_neg h
    rw [e]
    exact analyticAt_const

theorem analyticAt_act (hσ : AnalyticOnNhd ℝ σ Set.univ) (x : R.toArch.Input)
    (θ₀ : R.toArch.Param wb) :
    ∀ n d s, AnalyticAt ℝ (fun θ : R.toArch.Param wb => Arch.act σ θ x n d s) θ₀
  | 0, d, s => analyticAt_const
  | n + 1, d, s => by
    have hp : AnalyticAt ℝ (fun θ : R.toArch.Param wb => Arch.pre σ θ x n d s) θ₀ := by
      have e : (fun θ : R.toArch.Param wb => Arch.pre σ θ x n d s) = fun θ =>
          (∑ d' : Fin (R.C n), ∑ τ : R.T n,
            Arch.kern θ n d d' τ * Arch.act σ θ x n d' (R.φ n (s, τ))) + Arch.bias θ n d :=
        funext fun θ => pre_eq σ θ x n d s
      rw [e]
      refine (Finset.analyticAt_fun_sum _ fun d' _ => Finset.analyticAt_fun_sum _ fun τ _ =>
        (analyticAt_kern n d d' τ θ₀).fun_mul (analyticAt_act hσ x θ₀ n d' _)).fun_add
        (analyticAt_bias n d θ₀)
    exact (hσ _ (Set.mem_univ _)).comp hp

theorem analyticAt_pre (hσ : AnalyticOnNhd ℝ σ Set.univ) (x : R.toArch.Input)
    (θ₀ : R.toArch.Param wb) (n : ℕ) (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    AnalyticAt ℝ (fun θ : R.toArch.Param wb => Arch.pre σ θ x n d s) θ₀ := by
  have e : (fun θ : R.toArch.Param wb => Arch.pre σ θ x n d s) = fun θ =>
      (∑ d' : Fin (R.C n), ∑ τ : R.T n,
        Arch.kern θ n d d' τ * Arch.act σ θ x n d' (R.φ n (s, τ))) + Arch.bias θ n d :=
    funext fun θ => pre_eq σ θ x n d s
  rw [e]
  exact (Finset.analyticAt_fun_sum _ fun d' _ => Finset.analyticAt_fun_sum _ fun τ _ =>
    (analyticAt_kern n d d' τ θ₀).fun_mul (analyticAt_act hσ x θ₀ n d' _)).fun_add
    (analyticAt_bias n d θ₀)

/-- For a real-analytic `σ`, the vectors `∇_θ f^o_θ(x)` are analytic in `θ`. -/
theorem analyticOnNhd_field (hσ : AnalyticOnNhd ℝ σ Set.univ) (x : R.toArch.Input)
    (o : R.toArch.Output) :
    AnalyticOnNhd ℝ (fun θ => (R.toArch.family wb σ ∅).field θ x o) Set.univ :=
  analyticOnNhd_gradient fun θ _ => analyticAt_pre hσ x θ R.L o.1 o.2

end ReadArch

end Conv

end ConservationLaws
