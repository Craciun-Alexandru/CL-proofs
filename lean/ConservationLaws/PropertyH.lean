/-
Property (H) of an activation function.
Paper: Definition `def:H` and the easy direction of Proposition `prop:classH`
(sections/results.tex), Appendix B (sections/appendix/b-property-h.tex).
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace ConservationLaws

/-- **Property (H)** (Definition `def:H`): `(p z + q) σ'(z) = r σ(z)` with
`(p, q) ≠ (0, 0)` and `r ≠ 0`, at every point where `σ` is differentiable.
The paper asks for the equation outside the finite set of kinks of `σ`; here it is
asked wherever `σ` is differentiable. -/
structure PropertyH (σ : ℝ → ℝ) (p q r : ℝ) : Prop where
  pq_ne : p ≠ 0 ∨ q ≠ 0
  r_ne : r ≠ 0
  eqn : ∀ z : ℝ, DifferentiableAt ℝ σ z → (p * z + q) * deriv σ z = r * σ z

/-- **Property (H₀)**: property (H) with `q = 0` (Euler's equation). -/
abbrev PropertyH₀ (σ : ℝ → ℝ) (p r : ℝ) : Prop := PropertyH σ p 0 r

/-- The exponential `c e^{γ z}`, `γ ≠ 0`, has property (H) with `(p, q, r) = (0, 1, γ)`. -/
theorem propertyH_exp (c : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    PropertyH (fun z => c * Real.exp (γ * z)) 0 1 γ where
  pq_ne := Or.inr one_ne_zero
  r_ne := hγ
  eqn := by
    intro z _
    have h : HasDerivAt (fun z => c * Real.exp (γ * z))
        (c * (Real.exp (γ * z) * (γ * 1))) z :=
      (((hasDerivAt_id z).const_mul γ).exp).const_mul c
    rw [h.deriv]
    ring

/-- The power about a point `c (z - z₀)^n`, `n ≥ 1`, has property (H) with
`(p, q, r) = (1, -z₀, n)`. -/
theorem propertyH_pow (c z₀ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    PropertyH (fun z => c * (z - z₀) ^ n) 1 (-z₀) n where
  pq_ne := Or.inl one_ne_zero
  r_ne := Nat.cast_ne_zero.mpr hn
  eqn := by
    intro z _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : HasDerivAt (fun z => c * (z - z₀) ^ (m + 1))
        (c * ((m + 1 : ℕ) * (z - z₀) ^ m * 1)) z := by
      simpa using ((((hasDerivAt_id z).sub_const z₀).pow (m + 1)).const_mul c)
    rw [h.deriv]
    push_cast
    ring

/-- The monomial `z^n`, `n ≥ 1`, has property (H₀) with `(p, r) = (1, n)`. -/
theorem propertyH₀_monomial {n : ℕ} (hn : n ≠ 0) :
    PropertyH₀ (fun z : ℝ => z ^ n) 1 n := by
  have h := propertyH_pow 1 0 hn
  simpa [PropertyH₀] using h

end ConservationLaws
