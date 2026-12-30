/-
Challenge: Theorem app-thm:kernel (d): σ rational without real poles and not a polynomial
(IsRat, IsPoly, copied below); for every layered network (d_0, …, d_h), h ≥ 1, with or without
biases, N(θ) = 0 for generic θ. The statement is given twice: kernel_eq_bot_generic_rat_poles is
proved by the paper's proof by poles, kernel_eq_bot_generic_rat by another argument.
Solutions: ConservationLaws.layered.kernel_eq_bot_generic_rat_poles
(ConservationLaws/Kernel/PolesMain.lean), ConservationLaws.layered.kernel_eq_bot_generic_rat
(ConservationLaws/Kernel/Rational.lean).
-/
import ComparatorChallenges.Defs.Network
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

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

open scoped RealInnerProductSpace Topology Classical

open Finset Module

namespace layered

variable {h : ℕ}

/-- **Theorem `app-thm:kernel` (d).** Let `σ` be rational without real poles and not a
polynomial. For every layered network `(d_0, …, d_h)` with `h ≥ 1`, with biases (`wb = True`)
or without (`wb = False`), `N(θ) = 0` for generic `θ`: there is a real-analytic `g ≢ 0` on the
parameter space with `N(θ) = 0` wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_rat {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (wb : Prop) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hh : 0 < h) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥ := sorry

end layered

end ConservationLaws

namespace ConservationLaws

namespace layered

open scoped Classical

variable {h : ℕ}

/-- **Theorem `app-thm:kernel` (d), generic form, by the proof by poles.** Let `σ` be rational
without real poles and not a polynomial. For every layered network `(d_0, …, d_h)` with
`h ≥ 1`, with biases (`wb = True`) or without (`wb = False`), `N(θ) = 0` for generic `θ`: there
is a real-analytic `g ≢ 0` on the parameter space with `N(θ) = 0` wherever `g(θ) ≠ 0`. The same
statement as `layered.kernel_eq_bot_generic_rat`. -/
theorem kernel_eq_bot_generic_rat_poles {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (wb : Prop) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hh : 0 < h) :
    ∃ g : (layered d wb).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥ := sorry

end layered

end ConservationLaws
