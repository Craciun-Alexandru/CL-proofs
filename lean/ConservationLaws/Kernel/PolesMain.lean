/-
Theorem `app-thm:kernel` (d) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`) in its
generic form, from the proof by poles of `Kernel/PolesKernel.lean`.
-/
import ConservationLaws.Kernel.PolesKernel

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
      ∀ θ, g θ ≠ 0 → ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot_rat_poles hr hp wb d hd hh
  obtain ⟨g, hg, hg0, hgk⟩ := (layered d wb).exists_analytic_kernel_eq_bot D.analytic h0
  exact ⟨g, hg, ⟨θ₀, hg0⟩, hgk⟩

end layered

end ConservationLaws
