/-
Equation `app-m-eq:two-terms` of Appendix `app-sec:cases`: the activations have the form
`a^ℓ = a^ℓ_0 + a^ℓ_e δ^e + O(δ^{e+1})`, and if `d_ℓ ≥ 2` and `d_{i-1} ≥ 2` for all homogeneous layers
`i ≤ ℓ`, then `a^ℓ_0` and `a^ℓ_e` are linearly independent for generic `θ`. Genericity is the
nonvanishing of the Gram determinant of the two vectors, a polynomial in `θ`.
-/
import ConservationLaws.Unified.MainS

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.MonoTwoTerms

open MvPolynomial Unified

section abstract

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Two vectors are linearly independent if and only if their Gram determinant is not zero. -/
theorem linearIndependent_pair_iff_gram {κ : Type*} [Fintype κ] (f g : κ → ℝ) :
    LinearIndependent ℝ ![f, g] ↔
      (∑ a, f a ^ 2) * (∑ a, g a ^ 2) - (∑ a, f a * g a) ^ 2 ≠ 0 := by
  have h := Unified.linearIndependent_row_iff_det_ne_zero (Matrix.of ![f, g])
  have e : (Matrix.of ![f, g]).row = ![f, g] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> intro hne heq <;> apply hne <;> rw [← heq] <;>
    simp only [pow_two, mul_comm (g _) (f _)]

/-- If the first two terms `a_0`, `a_e` of the activations of a feature system are linearly
independent at one parameter, then they are so off the zero set of a nonzero polynomial. -/
theorem twoTerms_generic (𝔞 : FeatSys ι 𝒳 n) (e : ℕ) (x : 𝒳)
    (h : ∃ θ, LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ]) :
    ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧
      ∀ θ, eval θ P ≠ 0 → LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ] := by
  let c0 : Fin n → MvPolynomial ι ℝ := fun k => (𝔞.a x k).coeff 0
  let ce : Fin n → MvPolynomial ι ℝ := fun k => (𝔞.a x k).coeff e
  let P : MvPolynomial ι ℝ :=
    (∑ k, c0 k ^ 2) * (∑ k, ce k ^ 2) - (∑ k, c0 k * ce k) ^ 2
  have hP : ∀ θ, eval θ P = (∑ k, 𝔞.A0 x θ k ^ 2) * (∑ k, 𝔞.Ae e x θ k ^ 2)
      - (∑ k, 𝔞.A0 x θ k * 𝔞.Ae e x θ k) ^ 2 := by
    intro θ
    simp only [P, c0, ce, map_sub, map_mul, map_sum, map_pow, FeatSys.A0, FeatSys.Ae]
  obtain ⟨θ₀, hθ₀⟩ := h
  refine ⟨P, fun h0 => ?_, fun θ hθ => (linearIndependent_pair_iff_gram _ _).2 (hP θ ▸ hθ)⟩
  have := (linearIndependent_pair_iff_gram _ _).1 hθ₀
  rw [← hP θ₀, h0, map_zero] at this
  exact this rfl

end abstract

/-- **Equation `app-m-eq:two-terms`, case (M).** For `σ(z) = z^r`, `r ≥ 2`, and widths
`d_0, …, d_ℓ ≥ 2`, at the input `x = (1 + kδ)_k` the activations of layer `ℓ` satisfy
`a^ℓ = a^ℓ_0 + a^ℓ_1 δ + O(δ^2)` (here `e = 1`), and there is a nonzero polynomial `P` in the
parameters such that `a^ℓ_0` and `a^ℓ_1` are linearly independent wherever `P ≠ 0`. -/
theorem twoTerms_towerM {d : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r) (ℓ : ℕ) (hd : ∀ i ≤ ℓ, 2 ≤ d i) :
    ∃ P : MvPolynomial (towerIdx d ℓ) ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 →
      LinearIndependent ℝ ![(towerM d r ℓ).A0 (inputSys.linInput (d 0)) θ,
        (towerM d r ℓ).Ae 1 (inputSys.linInput (d 0)) θ] :=
  twoTerms_generic _ _ _ (towerM_good (N := r) hr le_rfl ℓ hd).twoTerms

/-- **Equation `app-m-eq:two-terms`, case (S).** Let `σ = s` be a polynomial of degree `r ≥ 2`
with second largest exponent `p` (`s_p ≠ 0`, `s_i = 0` for `p < i < r`), `e = r - p`, and let the
widths `d_1, …, d_{ℓ+1}` of the first `ℓ + 1` hidden layers (here `d 0, …, d ℓ`) be at least `2`.
Then the activations of the hidden layer `ℓ + 1` satisfy `a = a_0 + a_e δ^e + O(δ^{e+1})`, and
there is a nonzero polynomial `P` in the parameters such that `a_0` and `a_e` are linearly
independent wherever `P ≠ 0`. -/
theorem twoTerms_towerS {s : Polynomial ℝ} {d : ℕ → ℕ} {p : ℕ} (hr : 2 ≤ s.natDegree)
    (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (ℓ : ℕ) (hd : ∀ i ≤ ℓ, 2 ≤ d i) :
    (∀ k j, 0 < j → j < s.natDegree - p → ((towerS s d ℓ).a () k).coeff j = 0) ∧
    ∃ P : MvPolynomial (towerIdxS d ℓ) ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 →
      LinearIndependent ℝ ![(towerS s d ℓ).A0 () θ, (towerS s d ℓ).Ae (s.natDegree - p) () θ] := by
  have hG := towerS_good (N := (s.natDegree - 1) * (s.natDegree - p) + 1) hr hp hsp hgap
    (Nat.lt_succ_self _) ℓ hd
  exact ⟨fun k j hj hje => hG.zeroBelow () k j hj hje, twoTerms_generic _ _ _ hG.twoTerms⟩

end ConservationLaws.Appendix.MonoTwoTerms
