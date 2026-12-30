/-
Challenge: Theorem thm:conv (b), (c): convolutional networks without padding (ConvBox, copied
below): k spatial dimensions, the input box {π : π_i < M_i}, strides ρ_n ≥ 1 and finite windows
J_n ∋ 0 of offsets in ℕ^k; the positions P n of the level n + 1 are those at which the window fits
into the level n, and the network is the reading architecture toReadArch with
φ_n(π, j) = ρ_n π + j (the last layer with separate weights for all positions is the case in
which J_L is the box of the level L). All channel numbers are positive and every window lies in
the box of its level. (b) If 1, σ, σ' are linearly independent over the polynomials (Indep3,
copied below) for analytic σ, or σ is rational without real poles and not a polynomial (IsRat,
IsPoly, copied below), with or without biases: N(θ) = 0 off the zero set of a real-analytic
function which is not identically zero, and every conservation law on a connected open set is
constant. (c) For σ(z) = c e^{γ z}, c, γ ≠ 0: with biases N(θ) is spanned by the vectors ζ_{m,c}
of the hidden channels at a generic parameter, its dimension is the number of hidden channels,
and every law is locally a C¹ function of the laws Λ_{m,c}; without biases N(θ) = 0 at a
generic parameter. The same statements of (b) and (c) about N(θ) hold for the network whose last
layer has weights shared by all positions (sfamily). The theorems zero_mem', finite_P and
zero_mem_P are stated here because the definitions toReadArch and the instance of a finite type
on P n refer to their proofs.
Solutions: ConservationLaws.Conv.ConvBox.kernel_eq_bot_generic_indep3,
kernel_eq_bot_generic_rat, IsLaw.eq_of_indep3_or_rat, kernel_eq_span_generic_exp,
kernel_eq_bot_generic_exp, IsLaw.exists_eq_comp_Lambda_exp,
kernel_eq_bot_generic_shared_indep3, kernel_eq_bot_generic_shared_rat,
kernel_eq_span_generic_shared_exp, kernel_eq_bot_generic_shared_exp
(ConservationLaws/Conv/Box.lean).
-/
import ComparatorChallenges.Defs.ConvBox
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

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

open scoped Classical Topology

open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

/-- `σ` is a rational function without real poles. -/
def IsRat (σ : ℝ → ℝ) : Prop :=
  ∃ P Q : Polynomial ℝ, (∀ z : ℝ, Q.eval z ≠ 0) ∧ σ = fun z => P.eval z / Q.eval z

end AnalyticStatement

end ConservationLaws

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

theorem zero_mem' (n : ℕ) : (0 : Fin B.k → ℕ) ∈ B.J' n := sorry

/-- **The positions of the level `n`**: the input box for `n = 0`, and the `π` at which the
window fits, `ρ_n π + j ∈ P_n` for all `j ∈ J_n`, for `n + 1`. -/
def P : ℕ → Set (Fin B.k → ℕ)
  | 0 => {π | ∀ i, π i < B.M i}
  | n + 1 => {π | ∀ j ∈ B.J' n, B.ρ' n • π + j ∈ P n}

theorem finite_P (n : ℕ) : (B.P n).Finite := sorry

noncomputable instance (n : ℕ) : Fintype (B.P n) := (B.finite_P n).fintype

/-- The boxes are nonempty if every window lies in the box of its level. -/
theorem zero_mem_P (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) : ∀ n, (0 : Fin B.k → ℕ) ∈ B.P n := sorry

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
        ∀ θ, g θ ≠ 0 → ((B.toReadArch hfit).toArch.family wb σ ∅).kernel θ = ⊥ := sorry

/-- **Theorem `thm:conv` (b), `σ` rational without real poles and not a polynomial.** -/
theorem kernel_eq_bot_generic_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 → ((B.toReadArch hfit).toArch.family wb σ ∅).kernel θ = ⊥ := sorry

/-- **No conservation laws** in case (b): every conservation law on a connected open set is
constant. -/
theorem IsLaw.eq_of_indep3_or_rat
    (hσ : (AnalyticOnNhd ℝ σ Set.univ ∧ Dilation.Indep3 σ) ∨
      (AnalyticStatement.IsRat σ ∧ ¬ AnalyticStatement.IsPoly σ))
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    {U : Set ((B.toReadArch hfit).toArch.Param wb)} {H : (B.toReadArch hfit).toArch.Param wb → ℝ}
    (hH : ((B.toReadArch hfit).toArch.family wb σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {θ θ' : (B.toReadArch hfit).toArch.Param wb} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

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
            = Fintype.card (B.toReadArch hfit).toArch.Hidden := sorry

/-- **Theorem `thm:conv` (c), without biases.** -/
theorem kernel_eq_bot_generic_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).toArch.Param False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
        ((B.toReadArch hfit).toArch.family False (fun z => c * Real.exp (γ * z)) ∅).kernel θ
          = ⊥ := sorry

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
          H θ = Ψ fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2 θ := sorry

/-- **Theorem `thm:conv` (b), shared last layer, `1, σ, σ'` independent over the polynomials.** -/
theorem kernel_eq_bot_generic_shared_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (ReadArch.sfamily (B.toReadArch hfit) wb σ).kernel θs = ⊥ := sorry

/-- **Theorem `thm:conv` (b), shared last layer, `σ` rational without real poles and not a
polynomial.** -/
theorem kernel_eq_bot_generic_shared_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ B.L + 1, 0 < B.C n)
    (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (ReadArch.sfamily (B.toReadArch hfit) wb σ).kernel θs = ⊥ := sorry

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
            = Fintype.card (B.toReadArch hfit).toArch.Hidden := sorry

/-- **Theorem `thm:conv` (c), shared last layer, without biases.** -/
theorem kernel_eq_bot_generic_shared_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧
      (∃ θs, g θs ≠ 0) ∧ ∀ θs, g θs ≠ 0 →
        (ReadArch.sfamily (B.toReadArch hfit) False (fun z => c * Real.exp (γ * z))).kernel θs
          = ⊥ := sorry

end ConvBox

end Conv

end ConservationLaws
