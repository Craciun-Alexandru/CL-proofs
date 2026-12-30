/-
Part (A) of Theorem `app-thm:monomial` (Theorem `thm:monomial` of the main text): the count for
monomial activations without biases.

Paper: Section `app-m-sec:proof` (sections/appendix/e-monomial-proof.tex) and Theorem
`app-thm:monomial` (sections/appendix/d-monomial.tex).

For the architecture `(d_0, …, d_{h-1}, 1)` with `h ≥ 2` and `d_0, …, d_{h-1} ≥ 2`, without
biases, and `σ(z) = z^r` with an integer `r ≥ 2`:

* `layered.exists_le_lieRank_monomial`: `K(θ) ≥ D - S` at some parameter;
* `layered.monomial_partA`: `K(θ) = D - S` for all `θ` outside of the zero set of a real-analytic
  function which is not identically zero. This is part (A).

The statement "every conservation law is locally a function of the balances" follows from this
by the counting theorem `app-thm:MGP` (Frobenius): `layered.monomial_partA_balances` in
`BalanceCount.lean`.
-/
import ConservationLaws.Limit
import ConservationLaws.InputReduction

namespace ConservationLaws

open scoped Classical
open Module Set

namespace layered

variable {h : ℕ}

/-- The lower bound `K(θ) ≥ D - S` at one parameter, for input dimension two. -/
theorem exists_le_lieRank_two (s : ℕ) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ) (h0 : d 0 = 2)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have key : ∀ d' : Fin (h + 1) → ℕ,
      d' = Limit.bd h (fun k => if hk : k < h + 1 then d ⟨k, hk⟩ - 2 else 0) →
      ∃ θ : (layered d' False).Param,
        finrank ℝ (layered d' False).Param
          ≤ ((layered d' False).family (fun z => z ^ (s + 2)) ∅).lieRank θ
            + Fintype.card (layered d' False).Hidden := by
    rintro _ rfl
    exact Limit.exists_le_lieRank s hh _
  refine key d (funext fun ℓ => ?_)
  unfold Limit.bd
  by_cases h1 : ℓ.val = h
  · have : ℓ = Fin.last h := Fin.ext h1
    simp [this, hlast]
  · by_cases h2 : ℓ.val = 0
    · have : ℓ = 0 := Fin.ext h2
      simp [this, h0]
      omega
    · have := hd ℓ (by have := ℓ.isLt; omega)
      simp only [h1, h2, ↓reduceIte, ℓ.isLt, ↓reduceDIte, Fin.eta]
      omega

/-- **The lower bound of part (A)** (Section `app-m-sec:proof`): for `d_0, …, d_{h-1} ≥ 2`,
`d_h = 1` and `σ(z) = z^r`, `r ≥ 2`, there is a parameter with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_monomial {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hpos : ∀ ℓ, 0 < d ℓ := by
    intro ℓ
    by_cases h1 : ℓ.val < h
    · have := hd ℓ h1; omega
    · have : ℓ = Fin.last h := Fin.ext (by have := ℓ.isLt; simp [Fin.last]; omega)
      rw [this, hlast]; exact one_pos
  have h0lt : (0 : Fin (h + 1)).val < h := by simp; omega
  have hne : (Fin.last h) ≠ (0 : Fin (h + 1)) := by
    intro e; have := congrArg Fin.val e; simp [Fin.last] at this; omega
  obtain ⟨θ', hθ'⟩ := exists_le_lieRank_two s hh (Function.update d 0 2) (by simp)
    (by rw [Function.update_of_ne hne]; exact hlast)
    (fun ℓ hℓ => by
      by_cases e : ℓ = 0
      · simp [e]
      · rw [Function.update_of_ne e]; exact hd ℓ hℓ)
  exact exists_le_lieRank_of_two_inputs d hpos (hd 0 h0lt) (by omega) θ' hθ'

/-- Part (A) of Theorem `app-thm:monomial` with its lower bound as a hypothesis: if
`K(θ₀) ≥ D - S` at one parameter `θ₀` of `layered d False`, then there is a real-analytic
function `g` on the parameter space, not identically zero, such that `K(θ) + S = D` for every
`θ` with `g(θ) ≠ 0`. -/
theorem monomial_partA_of_le {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hlow : ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := hlow
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  have := hgK θ hθ
  omega

/-- **Theorem `app-thm:monomial`, part (A)** (first statement of Theorem `thm:monomial` for
`d_{h-1} ≥ 2`, `d_h = 1`). Let `σ(z) = z^r` with an integer `r ≥ 2`, and let
`d = (d_0, …, d_{h-1}, 1)` with `h ≥ 2` and `d_0, …, d_{h-1} ≥ 2`, without biases. Then there is
a real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. Moreover `K(θ) + S ≤ D` at every `θ`. -/
theorem monomial_partA {r : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param :=
  monomial_partA_of_le hr d (exists_le_lieRank_monomial hr hh d hlast hd)

end layered

end ConservationLaws
