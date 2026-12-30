/-
Proposition `prop:classH` (Activations) of the main text, in the paper's form.

The classification itself is `analytic_propertyH_iff` (`ClassH.lean`); here the two sentences of
the proposition are stated for a nonconstant real-analytic `σ`, and the second one (property (H₀))
is derived from the first.
-/
import ConservationLaws.ClassH

namespace ConservationLaws.MainText.FC

open Set

/-- For every `c` and `n ≥ 1`, the monomial `c z^n` satisfies `(p z + q) σ' = r σ` with
`(p, q, r) = (1, 0, n)`. -/
theorem propertyH₀_const_mul_pow {c : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    PropertyH (fun z : ℝ => c * z ^ n) 1 0 n := by
  simpa using propertyH_pow c 0 (n := n) (by omega)

/-- **Proposition `prop:classH`**, first sentence. A nonconstant real-analytic function has
property (H) if and only if it equals `c (z - z₀)^n` with an integer `n ≥ 1`, or `c e^{γ z}`,
where `c, γ ≠ 0`. -/
theorem propertyH_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) :
    (∃ p q r : ℝ, PropertyH σ p q r) ↔
      (∃ (c z₀ : ℝ) (n : ℕ), c ≠ 0 ∧ 1 ≤ n ∧ σ = fun z => c * (z - z₀) ^ n) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := by
  have h0 : σ ≠ 0 := fun h => hc ⟨0, h⟩
  rw [analytic_propertyH_iff hσ h0]
  simp only [Nat.one_le_iff_ne_zero]

/-- **Proposition `prop:classH`**, second sentence. A nonconstant real-analytic function has
property (H₀) if and only if it is a monomial `c z^n` with `c ≠ 0` and an integer `n ≥ 1`. -/
theorem propertyH₀_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c : ℝ, σ = fun _ => c) :
    (∃ p r : ℝ, PropertyH σ p 0 r) ↔ ∃ (c : ℝ) (n : ℕ), c ≠ 0 ∧ 1 ≤ n ∧ σ = fun z => c * z ^ n := by
  constructor
  · rintro ⟨p, r, hH⟩
    -- the equation at `z = 0` gives `r σ(0) = 0`, so `σ(0) = 0`
    have hz : σ 0 = 0 := by
      have := hH.eqn 0 (hσ 0 (mem_univ 0)).differentiableAt
      simp only [mul_zero, zero_add, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hH.r_ne
    rcases (propertyH_iff hσ hc).mp ⟨p, 0, r, hH⟩ with ⟨c, z₀, n, hc0, hn, rfl⟩ |
      ⟨c, γ, hc0, -, rfl⟩
    · have hz₀ : z₀ = 0 := by
        have : c * (0 - z₀) ^ n = 0 := hz
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hc0
        · simpa using pow_eq_zero_iff (n := n) (by omega) |>.mp h
      subst hz₀
      exact ⟨c, n, hc0, hn, by simp⟩
    · exact absurd (by simpa using hz) hc0
  · rintro ⟨c, n, -, hn, rfl⟩
    exact ⟨1, n, propertyH₀_const_mul_pow n hn⟩

end ConservationLaws.MainText.FC
