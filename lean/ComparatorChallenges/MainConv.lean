/-
Challenge: Theorem thm:conv of the main text, in the paper's form: convolutional networks
without padding (ConvBox, copied below; the reading architecture toReadArch and its
convolutional architecture are in Defs/ConvBox.lean), σ real-analytic and not affine, positive
channel numbers, windows inside the boxes of their levels. For the last layer on all positions
(conv_allPositions; the last weight layer has the window J_L, the box of the level L for a
linear layer with separate weights for all positions), after pooling with a factor κ ≠ 0
(conv_pool) and after global average pooling, κ = 1/N (conv_avgPool, with the last window the
box of the level L and the formula of the output): (a) with (H), resp. (H₀) without biases, the
channel laws (Arch.Lambda, resp. LambdaP) are laws on the whole parameter space and independent
off the zero set of a real-analytic function which is not identically zero; (b) if 1, σ, σ' are
linearly independent over the rational functions (IndepRatFun, copied below), or σ is rational
(IsRationalFun, copied below) and not a polynomial (IsPoly, copied below), every law on a
preconnected set is constant, with and without biases; (c) for σ = c e^{γ z}, c, γ ≠ 0, with
biases the channel laws of every triple of (H) are complete near every θ₀ off the zero set of a
real-analytic function which is not identically zero (CompleteNear), and without biases every
law on a preconnected set is constant. The theorems zero_mem', finite_P and zero_mem_P are
stated here because the definitions toReadArch and the instance of a finite type on P n refer to
their proofs.
Solutions: ConservationLaws.MainText.Cnn.conv_allPositions, conv_pool, conv_avgPool
(ConservationLaws/MainText/Conv.lean).
-/
import ComparatorChallenges.Defs.ConvBox
import ComparatorChallenges.Defs.ConvPool
import ComparatorChallenges.Defs.MainText
import ComparatorChallenges.Defs.PropertyH
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ConservationLaws

open scoped Classical Topology

open Module

namespace AnalyticStatement

/-- `σ` is a polynomial function. -/
def IsPoly (σ : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, σ = fun z => P.eval z

end AnalyticStatement

end ConservationLaws

namespace ConservationLaws

namespace MainText

open Polynomial Filter Set

open scoped Topology

/-- **`1, σ, σ'` are linearly independent over the rational functions**: if rational functions
`P_0/Q_0, P_1/Q_1, P_2/Q_2` (with `Q_i ≠ 0`) satisfy
`P_0/Q_0 + (P_1/Q_1) σ + (P_2/Q_2) σ' = 0` at every real `z` at which no `Q_i` vanishes, then
`P_0 = P_1 = P_2 = 0`. -/
def IndepRatFun (σ : ℝ → ℝ) : Prop :=
  ∀ P Q : Fin 3 → ℝ[X], (∀ i, Q i ≠ 0) →
    (∀ z : ℝ, (∀ i, (Q i).eval z ≠ 0) →
      (P 0).eval z / (Q 0).eval z + (P 1).eval z / (Q 1).eval z * σ z
        + (P 2).eval z / (Q 2).eval z * deriv σ z = 0) →
    ∀ i, P i = 0

end MainText

end ConservationLaws

namespace ConservationLaws

namespace MainText

open Polynomial Set

/-- **`σ` is a rational function**: `σ(z) = P(z)/Q(z)` with polynomials `P` and `Q ≠ 0` at every
real `z` at which `Q` does not vanish. -/
def IsRationalFun (σ : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], Q ≠ 0 ∧ ∀ z : ℝ, Q.eval z ≠ 0 → σ z = P.eval z / Q.eval z

end MainText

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

variable {c γ : ℝ}

end ConvBox

end Conv

end ConservationLaws

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped RealInnerProductSpace Gradient Topology Classical

open Set Finset Module ConservationLaws.Conv ConservationLaws.Conv.ReadArch

variable {σ : ℝ → ℝ}

/-- **Theorem `thm:conv`, last layer on all positions.** Let `σ` be real-analytic and not
affine, and consider a convolutional network without padding with `L` hidden levels of positive
channel numbers, any strides, windows (kernel sizes) and spatial dimension, whose windows lie in
the boxes of their levels, followed by a linear layer (`J_L`: on all positions of the level `L`
for the box of the level `L`).
* **(a)** If `σ` has property (H) for `(p, q, r)`, the channel law
  `p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²` of every hidden channel `c` is a conservation
  law, and the channel laws are independent off the zero set of a real-analytic `g ≢ 0`.
  Without biases the same holds under (H₀) (`q = 0`).
* **(b)** If `1, σ, σ'` are linearly independent over the rational functions, or `σ` is rational
  and not a polynomial, every conservation law on a connected open set is constant, with and
  without biases.
* **(c)** If `σ(z) = c e^{γ z}` with `c, γ ≠ 0`, then with biases the channel laws (for every
  triple of property (H)) are complete near every parameter off the zero set of a real-analytic
  `g ≢ 0`, and without biases every conservation law on a connected open set is constant. -/
theorem conv_allPositions (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        ((B.toReadArch hfit).toArch.family True σ ∅).IsLaw univ (Arch.Lambda p q r h.1.1 h.2)) ∧
      ∃ g : (B.toReadArch hfit).toArch.Param True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (Arch.Lambda p q r h.1.1 h.2) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        ((B.toReadArch hfit).toArch.family False σ ∅).IsLaw univ (Arch.Lambda p 0 r h.1.1 h.2)) ∧
      ∃ g : (B.toReadArch hfit).toArch.Param False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (Arch.Lambda p 0 r h.1.1 h.2) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).toArch.Param wb))
        (H : (B.toReadArch hfit).toArch.Param wb → ℝ),
        ((B.toReadArch hfit).toArch.family wb σ ∅).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).toArch.Param True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear ((B.toReadArch hfit).toArch.family True σ ∅)
            (fun h : (B.toReadArch hfit).toArch.Hidden => Arch.Lambda p q r h.1.1 h.2) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).toArch.Param False))
        (H : (B.toReadArch hfit).toArch.Param False → ℝ),
        ((B.toReadArch hfit).toArch.family False σ ∅).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := sorry

/-- **Theorem `thm:conv`, last layer after pooling with a factor `κ ≠ 0`** (`κ = 1/N`: global
average pooling; `κ = 1`: sum pooling). Hypotheses as in `conv_allPositions`; the channel laws
`LambdaP p q r` are the same for every `κ`, with `K^out_c = V[:, c]` for the channels of the
last hidden level. -/
theorem conv_pool (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    {κ : ℝ} (hκ : κ ≠ 0) :
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) True σ κ).IsLaw univ (LambdaP p q r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p q r h) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) False σ κ).IsLaw univ (LambdaP p 0 r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p 0 r h) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).SParam wb))
        (H : (B.toReadArch hfit).SParam wb → ℝ),
        (poolFamily (B.toReadArch hfit) wb σ κ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear (poolFamily (B.toReadArch hfit) True σ κ)
            (fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP p q r h) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).SParam False))
        (H : (B.toReadArch hfit).SParam False → ℝ),
        (poolFamily (B.toReadArch hfit) False σ κ).IsLaw Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := sorry

/-- **Theorem `thm:conv`, last layer after global average pooling.** Let `σ` be real-analytic
and not affine, and consider a convolutional network without padding with `L` hidden levels of
positive channel numbers, any strides, windows and spatial dimension, whose windows lie in the
boxes of their levels, and whose last weight layer is the linear layer after global average
pooling over the `N` positions of the level `L` (the last window is the box of the level `L`;
first conjunct: `f_i = ∑_c V_{ic} (1/N) ∑_π a^L_c(π) + b_i`). Then (a), (b), (c) hold as in
`conv_allPositions`, with the channel laws `LambdaP p q r`
(`p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²`, `K^out_c = V[:, c]` on the last hidden
level). -/
theorem conv_avgPool (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (B : ConvBox)
    (hC : ∀ n ≤ B.L + 1, 0 < B.C n) (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) :
    (∀ (wb : Prop) (θ : (B.toReadArch hfit).SParam wb) (x : (B.toReadArch hfit).toArch.Input)
        (o : (B.toReadArch hfit).toArch.Output),
      (poolFamily (B.toReadArch hfit) wb σ (Fintype.card (B.P B.L) : ℝ)⁻¹).f θ x o
        = ∑ c : Fin (B.C B.L), θ (Sum.inl (Sum.inr (o.1, c)))
            * ((Fintype.card (B.P B.L) : ℝ)⁻¹ * ∑ π : B.P B.L, Arch.act σ (embF θ) x B.L c π)
          + Arch.bias (embF θ) B.L o.1) ∧
    (∀ p q r : ℝ, PropertyH σ p q r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) True σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          univ (LambdaP p q r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p q r h) θ) ∧
    (∀ p r : ℝ, PropertyH σ p 0 r →
      (∀ h : (B.toReadArch hfit).toArch.Hidden,
        (poolFamily (B.toReadArch hfit) False σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          univ (LambdaP p 0 r h)) ∧
      ∃ g : (B.toReadArch hfit).SParam False → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ, g θ ≠ 0 →
          LinearIndependent ℝ fun h : (B.toReadArch hfit).toArch.Hidden =>
            ∇ (LambdaP p 0 r h) θ) ∧
    (IndepRatFun σ ∨ (IsRationalFun σ ∧ ¬ AnalyticStatement.IsPoly σ) →
      ∀ (wb : Prop) (Ω : Set ((B.toReadArch hfit).SParam wb))
        (H : (B.toReadArch hfit).SParam wb → ℝ),
        (poolFamily (B.toReadArch hfit) wb σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') ∧
    (∀ c γ : ℝ, c ≠ 0 → γ ≠ 0 → σ = (fun z => c * Real.exp (γ * z)) →
      (∃ g : (B.toReadArch hfit).SParam True → ℝ, AnalyticOnNhd ℝ g univ ∧
        (∃ θ, g θ ≠ 0) ∧ ∀ θ₀, g θ₀ ≠ 0 → ∀ p q r : ℝ, PropertyH σ p q r →
          CompleteNear (poolFamily (B.toReadArch hfit) True σ (Fintype.card (B.P B.L) : ℝ)⁻¹)
            (fun h : (B.toReadArch hfit).toArch.Hidden => LambdaP p q r h) θ₀) ∧
      ∀ (Ω : Set ((B.toReadArch hfit).SParam False))
        (H : (B.toReadArch hfit).SParam False → ℝ),
        (poolFamily (B.toReadArch hfit) False σ (Fintype.card (B.P B.L) : ℝ)⁻¹).IsLaw
          Ω H → IsPreconnected Ω →
        ∀ θ ∈ Ω, ∀ θ' ∈ Ω, H θ = H θ') := sorry

end Cnn

end MainText

end ConservationLaws
