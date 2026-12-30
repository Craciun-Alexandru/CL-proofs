/-
Theorem `thm:conv` (b), (c) for the convolutional networks of the paper: no padding, any
strides, windows containing the offset `0`, any positive numbers of channels.

Positions are vectors `π ∈ ℕ^k`. The input positions form the box `{π : π_i < M_i}`. The weight
layer `n ≤ L` has the stride `ρ_n ≥ 1` and the finite window `J_n ⊆ ℕ^k` with `0 ∈ J_n`, and the
positions of the level `n + 1` are the `π` at which the window fits into the preceding level:
`ρ_n π + j` is a position of the level `n` for every `j ∈ J_n` (`ConvBox.P`). The weight layer
`n` reads the activations at `ρ_n π + j`. The last weight layer `L` may have any window; the
last layer *with separate weights for all positions* of the paper is the case in which `J_L`
is the whole box of the level `L`: then `0` is the only position of the level `L + 1`, and the
outputs are `∑_{c, π} V_{ic}(π) a^L_c(π) + c_i` with `V(π) = K_L[·, ·, π]`. The levels beyond
`L + 1` are not used; they are given the window `{0}` and the stride `1`.

The hypothesis on the boxes: every window `J_n` lies in the box of the level `n`
(equivalently, the position `0` exists at every level, that is, all boxes are nonempty).

* `ConvBox.P`, `ConvBox.toReadArch`, `ConvBox.good`: the reading architecture, and the properties
  `φ_n(0, 0) = 0`, `φ_n(s, τ) = 0 ⇒ s = 0, τ = 0`, and `ψ_n(φ_n(0, τ)) = (ρ_0 ⋯ ρ_{n-1}) τ`
  injective.
* `ConvBox.kernel_eq_bot_generic_indep3`, `ConvBox.kernel_eq_bot_generic_rat`,
  `ConvBox.kernel_eq_span_generic_exp`, `ConvBox.kernel_eq_bot_generic_exp`,
  `ConvBox.IsLaw.exists_eq_comp_Lambda_exp`.
-/
import ConservationLaws.Conv.KernelExp
import ConservationLaws.Conv.KernelRat
import ConservationLaws.Conv.SharedHead

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped Classical
open Finset

/-- **A convolutional network without padding**: `k` spatial dimensions, `L` hidden levels,
`C n` channels at the level `n`, the input box `{π : π_i < M_i}`, and for every weight layer
`n ≤ L` a stride `ρ n ≥ 1` and a finite window `J n ∋ 0` of offsets in `ℕ^k`. -/
structure ConvBox where
  /-- The number of spatial dimensions. -/
  k : ℕ
  /-- The number of hidden levels. -/
  L : ℕ
  /-- The number of channels of each level. -/
  C : ℕ → ℕ
  /-- The size of the input box. -/
  M : Fin k → ℕ
  /-- The strides. -/
  ρ : ℕ → ℕ
  /-- The windows. -/
  J : ℕ → Finset (Fin k → ℕ)
  ρ_pos : ∀ n ≤ L, 0 < ρ n
  zero_mem : ∀ n ≤ L, (0 : Fin k → ℕ) ∈ J n

namespace ConvBox

variable (B : ConvBox)

/-- The stride used at the level `n` (`1` beyond the last weight layer). -/
def ρ' (n : ℕ) : ℕ := if n ≤ B.L then B.ρ n else 1

/-- The window used at the level `n` (`{0}` beyond the last weight layer). -/
def J' (n : ℕ) : Finset (Fin B.k → ℕ) := if n ≤ B.L then B.J n else {0}

theorem ρ'_pos (n : ℕ) : 0 < B.ρ' n := by
  unfold ρ'; split_ifs with h
  · exact B.ρ_pos n h
  · exact one_pos

theorem zero_mem' (n : ℕ) : (0 : Fin B.k → ℕ) ∈ B.J' n := by
  unfold J'; split_ifs with h
  · exact B.zero_mem n h
  · exact Finset.mem_singleton_self _

/-- **The positions of the level `n`**: the input box for `n = 0`, and the `π` at which the
window fits, `ρ_n π + j ∈ P_n` for all `j ∈ J_n`, for `n + 1`. -/
def P : ℕ → Set (Fin B.k → ℕ)
  | 0 => {π | ∀ i, π i < B.M i}
  | n + 1 => {π | ∀ j ∈ B.J' n, B.ρ' n • π + j ∈ P n}

theorem P_subset : ∀ n, B.P n ⊆ B.P 0
  | 0 => le_rfl
  | n + 1 => fun π hπ i => by
    have h := P_subset n (hπ 0 (B.zero_mem' n)) i
    simp only [add_zero, Pi.smul_apply, smul_eq_mul] at h
    have := B.ρ'_pos n
    calc π i ≤ B.ρ' n * π i := Nat.le_mul_of_pos_left _ this
      _ < B.M i := h

theorem finite_P (n : ℕ) : (B.P n).Finite := by
  refine Set.Finite.subset ?_ (B.P_subset n)
  have : B.P 0 = Set.pi Set.univ fun i => Set.Iio (B.M i) := by
    ext π; simp [P]
  rw [this]
  exact Set.Finite.pi fun i => Set.finite_Iio _

noncomputable instance (n : ℕ) : Fintype (B.P n) := (B.finite_P n).fintype

/-- The boxes are nonempty if every window lies in the box of its level. -/
theorem zero_mem_P (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) : ∀ n, (0 : Fin B.k → ℕ) ∈ B.P n
  | 0 => by
    have := hfit 0 (Nat.zero_le _) 0 (B.zero_mem 0 (Nat.zero_le _))
    exact this
  | n + 1 => fun j hj => by
    simp only [smul_zero, zero_add]
    unfold J' at hj
    split_ifs at hj with h
    · exact hfit n h j hj
    · rw [Finset.mem_singleton.mp hj]; exact zero_mem_P hfit n

/-- **The reading architecture of a convolutional network without padding**: the positions
`P n`, the offsets `J' n`, the base position and offset `0`, and `φ_n(π, j) = ρ_n π + j`. -/
noncomputable def toReadArch (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) : ReadArch where
  L := B.L
  C := B.C
  S n := B.P n
  T n := {j // j ∈ B.J' n}
  o n := ⟨0, B.zero_mem_P hfit n⟩
  t0 n := ⟨0, B.zero_mem' n⟩
  φ n p := ⟨B.ρ' n • p.1.1 + p.2.1, p.1.2 p.2.1 p.2.2⟩

variable {B}

theorem ψ_val (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∀ n (s : (B.toReadArch hfit).S n),
      ((B.toReadArch hfit).ψ n s).1 = (∏ m ∈ range n, B.ρ' m) • s.1
  | 0, s => by simp [ReadArch.ψ]
  | n + 1, s => by
    show ((B.toReadArch hfit).ψ n ((B.toReadArch hfit).φ n (s, (B.toReadArch hfit).t0 n))).1 = _
    rw [ψ_val hfit n, prod_range_succ]
    simp [toReadArch, mul_smul, mul_comm]

/-- **The three properties of the proof** hold for every convolutional network without padding
whose windows lie in the boxes. -/
theorem good (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) : (B.toReadArch hfit).Good where
  φ_base n := by
    apply Subtype.ext
    simp [toReadArch]
  eq_base n s τ h := by
    have h' : B.ρ' n • s.1 + τ.1 = 0 := congrArg Subtype.val h
    have hpos := B.ρ'_pos n
    have h1 : ∀ i, B.ρ' n * s.1 i + τ.1 i = 0 := fun i => by
      have := congrFun h' i
      simpa using this
    refine ⟨Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
    · have := h1 i
      have : B.ρ' n * s.1 i = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    · have := h1 i
      show τ.1 i = 0
      omega
  inj n τ τ' h := by
    have h' := congrArg Subtype.val h
    simp only [ψ_val hfit] at h'
    have hp : 0 < ∏ m ∈ range n, B.ρ' m := prod_pos fun m _ => B.ρ'_pos m
    apply Subtype.ext
    funext i
    have := congrFun h' i
    simp [toReadArch] at this
    rcases this with h1 | h1
    · exact h1
    · omega

/-! ### Theorem `thm:conv` (b), (c) for convolutional networks without padding -/

variable {wb : Prop} {σ : ℝ → ℝ}

/-- **Theorem `thm:conv` (b), `1, σ, σ'` independent over the polynomials.** For a convolutional
network without padding with positive numbers of channels whose windows lie in the boxes, with
or without biases: there is a real-analytic `g ≢ 0` on the parameter space with `N(θ) = 0`
wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 → ((B.toReadArch hfit).toArch.family wb σ ∅).kernel θ = ⊥ :=
  ReadArch.kernel_eq_bot_generic_indep3 hσ hind hC (good hfit)

/-- **Theorem `thm:conv` (b), `σ` rational without real poles and not a polynomial.** -/
theorem kernel_eq_bot_generic_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 → ((B.toReadArch hfit).toArch.family wb σ ∅).kernel θ = ⊥ :=
  ReadArch.kernel_eq_bot_generic_rat hr hp hC (good hfit)

/-- **No conservation laws** in case (b): every conservation law on a connected open set is
constant. -/
theorem IsLaw.eq_of_indep3_or_rat
    (hσ : (AnalyticOnNhd ℝ σ Set.univ ∧ Dilation.Indep3 σ) ∨
      (AnalyticStatement.IsRat σ ∧ ¬ AnalyticStatement.IsPoly σ))
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    {U : Set ((B.toReadArch hfit).toArch.Param wb)} {H : (B.toReadArch hfit).toArch.Param wb → ℝ}
    (hH : ((B.toReadArch hfit).toArch.family wb σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {θ θ' : (B.toReadArch hfit).toArch.Param wb} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ReadArch.IsLaw.eq_of_indep3 h1 h2 hC (good hfit) hH hconn hθ hθ'
  · exact ReadArch.IsLaw.eq_of_rat h1 h2 hC (good hfit) hH hconn hθ hθ'

variable {c γ : ℝ}

/-- **Theorem `thm:conv` (c), with biases.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`: there is a
real-analytic `g ≢ 0` on the parameter space such that wherever `g(θ) ≠ 0`, `N(θ)` is spanned by
the vectors `ζ_{m,c}(θ)` of the channel laws of the hidden channels, and its dimension is the
number of hidden channels. -/
theorem kernel_eq_span_generic_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param True → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
        ((B.toReadArch hfit).toArch.family True (fun z => c * Real.exp (γ * z)) ∅).kernel θ
            = Submodule.span ℝ (Set.range fun h : (B.toReadArch hfit).toArch.Hidden =>
              Arch.zeta 0 1 γ h.1.1 h.2 θ) ∧
          Module.finrank ℝ (((B.toReadArch hfit).toArch.family True
            (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card (B.toReadArch hfit).toArch.Hidden :=
  ReadArch.kernel_eq_span_generic_exp hc hγ hC (good hfit)

/-- **Theorem `thm:conv` (c), without biases.** -/
theorem kernel_eq_bot_generic_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
        ((B.toReadArch hfit).toArch.family False (fun z => c * Real.exp (γ * z)) ∅).kernel θ
          = ⊥ :=
  ReadArch.kernel_eq_bot_generic_exp hc hγ hC (good hfit)

/-- **The channel laws are complete** (Theorem `thm:conv` (c) with biases). -/
theorem IsLaw.exists_eq_comp_Lambda_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    {U : Set ((B.toReadArch hfit).toArch.Param True)}
    {H : (B.toReadArch hfit).toArch.Param True → ℝ}
    (hH : ((B.toReadArch hfit).toArch.family True (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H)
    {θ₀ : (B.toReadArch hfit).toArch.Param True} (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ nhds θ₀, ∃ W : Set ((B.toReadArch hfit).toArch.Hidden → ℝ), IsOpen W ∧
      ∃ Ψ : ((B.toReadArch hfit).toArch.Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2 θ)
            ∈ W ∧
          H θ = Ψ fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2 θ :=
  ReadArch.IsLaw.exists_eq_comp_Lambda_exp hc hγ hC (good hfit) hH hθ₀

/-! ### A last layer with weights shared by all positions -/

/-- **Theorem `thm:conv` (b), shared last layer, `1, σ, σ'` independent over the polynomials.** -/
theorem kernel_eq_bot_generic_shared_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (ReadArch.sfamily (B.toReadArch hfit) wb σ).kernel θs = ⊥ :=
  ReadArch.kernel_eq_bot_generic_shared_indep3 hσ hind hC (good hfit)

/-- **Theorem `thm:conv` (b), shared last layer, `σ` rational without real poles and not a
polynomial.** -/
theorem kernel_eq_bot_generic_shared_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (ReadArch.sfamily (B.toReadArch hfit) wb σ).kernel θs = ⊥ :=
  ReadArch.kernel_eq_bot_generic_shared_rat hr hp hC (good hfit)

/-- **Theorem `thm:conv` (c), shared last layer, with biases.** -/
theorem kernel_eq_span_generic_shared_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θs, g θs ≠ 0) ∧ ∀ θs, g θs ≠ 0 →
        (ReadArch.sfamily (B.toReadArch hfit) True (fun z => c * Real.exp (γ * z))).kernel θs
            = Submodule.span ℝ (Set.range fun h : (B.toReadArch hfit).toArch.Hidden =>
              ReadArch.zetaS γ h θs) ∧
          Module.finrank ℝ ((ReadArch.sfamily (B.toReadArch hfit) True
            (fun z => c * Real.exp (γ * z))).kernel θs)
            = Fintype.card (B.toReadArch hfit).toArch.Hidden :=
  ReadArch.kernel_eq_span_generic_shared_exp hc hγ hC (good hfit)

/-- **Theorem `thm:conv` (c), shared last layer, without biases.** -/
theorem kernel_eq_bot_generic_shared_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θs, g θs ≠ 0) ∧ ∀ θs, g θs ≠ 0 →
        (ReadArch.sfamily (B.toReadArch hfit) False (fun z => c * Real.exp (γ * z))).kernel θs
          = ⊥ :=
  ReadArch.kernel_eq_bot_generic_shared_exp hc hγ hC (good hfit)

end ConvBox

end Conv

end ConservationLaws
