/-
The algebra of the splitting at a layer of width one.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "Splitting at a layer of width one".

Let `σ = s` be a real polynomial of degree `r ≥ 2`. At a fixed parameter `θ = (ϑ, s)` the equation
of a law reads, with `z = z_ϑ(x)`,
`F'(σ(z); s) σ'(z) ⟨π, ∇_ϑ z_ϑ(x)⟩ + ⟨ν, ∇_s F(σ(z); s)⟩ = 0`.
Here everything is a polynomial: `Z = z_ϑ` and `P = ⟨π, ∇_ϑ z_ϑ⟩` in `x`, `B = F'(·; s)` and
`Q = ⟨ν, ∇_s F(·; s)⟩` in `ξ`. This file proves the algebraic part of the paragraph for such
polynomials.

* `Polynomial.eq_of_comp_eq_comp`: composition with a nonconstant polynomial is injective.
* `Polynomial.exists_affine_of_split`: if `Z` is not constant, `deg P ≤ deg Z` and `B ≠ 0`, then
  `P = α + β Z`, `(α + β X) σ' = γ σ + γ'` and `Q = -(γ X + γ') B`.
* `Polynomial.eq_zero_of_split_of_zero`: if `α = β = 0`, then `P = 0` and `Q = 0`.
* `Polynomial.eq_shift_of_split`: if `(α, β) ≠ 0`, then `β ≠ 0`, `σ = a (X - z₀)^r + c` with
  `z₀ = -α/β`, and the two equations `pt-ab`: `P = β (Z - z₀)` and `Q = -r β (X - c) B`.
* `Polynomial.ExpClass`: the exponents of a polynomial lie in one class modulo `r`, with its
  closure properties. `Polynomial.eq_zero_of_expClass`: the step "the coefficient of `ξ^{M-1}`"
  of the case `z₀ = 0`, in the form used here: if `Q` has only exponents `≡ 0` and `B` only
  exponents `≡ r - 1` modulo `r ≥ 2`, then `Q = -(γ X + γ') B` forces `γ' = 0` or `B = 0`.
-/
import ConservationLaws.ForMathlib.RatComp
import Mathlib.Data.Real.Basic

namespace Polynomial

open scoped Polynomial

/-- Composition with a nonconstant polynomial is injective. -/
theorem eq_of_comp_eq_comp {K : Type*} [Field K] {p q z : K[X]} (hz : 0 < z.natDegree)
    (h : p.comp z = q.comp z) : p = q := by
  have h0 : (p - q).comp z = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.mp h0 with h1 | ⟨-, h2⟩
  · exact sub_eq_zero.mp h1
  · rw [h2, natDegree_C] at hz
    exact absurd hz (lt_irrefl 0)

/-- **The algebra of the splitting** (paragraph "Splitting at a layer of width one"). Let `s`
have degree `r ≥ 2`, let `Z` be nonconstant, `deg P ≤ deg Z` and `B ≠ 0`, and let
`σ'(Z) B(σ(Z)) P + Q(σ(Z)) = 0`. Then `P = α + β Z` ("the polynomial `⟨π, ∇_ϑ z_ϑ(x)⟩` is a
rational function of `z_ϑ(x)` without poles of degree at most `deg z_ϑ`"), and
`(α + β X) σ' = γ σ + γ'` with `Q = -(γ X + γ') B`. -/
theorem exists_affine_of_split {s Z P B Q : ℝ[X]} (hs : 2 ≤ s.natDegree) (hZ : 0 < Z.natDegree)
    (hPZ : P.natDegree ≤ Z.natDegree) (hB : B ≠ 0)
    (h : (derivative s).comp Z * B.comp (s.comp Z) * P + Q.comp (s.comp Z) = 0) :
    ∃ α β : ℝ, P = C α + C β * Z ∧ ∃ γ γ' : ℝ,
      (C α + C β * X) * derivative s = C γ * s + C γ' ∧ Q = -(B * (C γ * X + C γ')) := by
  have hs0 : 0 < s.natDegree := by omega
  -- `P` is a rational function of `Z` without poles, of degree at most `deg Z`
  have hBs : (derivative s * B.comp s) ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro hd
      have := natDegree_eq_zero_of_derivative_eq_zero hd
      omega
    · intro hc
      rcases comp_eq_zero_iff.mp hc with h1 | ⟨-, h2⟩
      · exact hB h1
      · rw [h2, natDegree_C] at hs0; exact lt_irrefl 0 hs0
  have hP : P * (derivative s * B.comp s).comp Z = (-Q.comp s).comp Z := by
    rw [mul_comp, comp_assoc, neg_comp, comp_assoc]
    linear_combination h
  obtain ⟨α, β, hαβ⟩ := exists_eq_C_add_C_mul_of_mul_comp_eq_comp hBs hZ hP hPZ
  refine ⟨α, β, hαβ, ?_⟩
  -- `(α + β X) σ' B(σ) = -Q(σ)`
  have h2 : ((C α + C β * X) * derivative s * B.comp s).comp Z = (-Q.comp s).comp Z := by
    rw [mul_assoc, mul_comp, add_comp, C_comp, mul_comp, C_comp, X_comp, ← hαβ]
    exact hP
  have h3 := eq_of_comp_eq_comp hZ h2
  have h4 : ((C α + C β * X) * derivative s) * B.comp s = (-Q).comp s := by
    rw [neg_comp]; exact h3
  obtain ⟨R, hR⟩ := exists_eq_comp_of_mul_comp_eq_comp hB hs0 h4
  have hdeg : (R.comp s).natDegree ≤ s.natDegree := by
    rw [← hR]
    refine (natDegree_mul_le).trans ?_
    have h5 : (C α + C β * X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; omega
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    have h6 : (derivative s).natDegree ≤ s.natDegree - 1 := natDegree_derivative_le s
    omega
  have hR2 := comp_eq_of_natDegree_comp_le hs0 hdeg
  refine ⟨R.coeff 1, R.coeff 0, by rw [hR, hR2]; ring, ?_⟩
  have hR3 : R = C (R.coeff 1) * X + C (R.coeff 0) := by
    refine eq_of_comp_eq_comp hs0 ?_
    rw [hR2, add_comp, mul_comp, C_comp, C_comp, X_comp]; ring
  have h7 : (R * B).comp s = (-Q).comp s := by rw [mul_comp, ← hR, h4]
  have h8 := eq_of_comp_eq_comp hs0 h7
  rw [← hR3]
  linear_combination h8

/-- **The case `α = β = 0`**: then `P = 0` and `Q = 0`. -/
theorem eq_zero_of_split_of_zero {s Z P B Q : ℝ[X]} (hs : 1 ≤ s.natDegree) {γ γ' : ℝ}
    (hP : P = C 0 + C 0 * Z) (hγ : (C 0 + C 0 * X) * derivative s = C γ * s + C γ')
    (hQ : Q = -(B * (C γ * X + C γ'))) : P = 0 ∧ Q = 0 := by
  refine ⟨by rw [hP]; simp, ?_⟩
  simp only [map_zero, zero_mul, add_zero] at hγ
  have hlc : s.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]; rintro rfl; simp at hs
  have h1 := congrArg (fun p => p.coeff s.natDegree) hγ
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_C, Nat.pos_iff_ne_zero.mp hs,
    ↓reduceIte, add_zero] at h1
  have hγ0 : γ = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hlc
  have h2 := congrArg (fun p => p.coeff 0) hγ
  simp only [coeff_zero, coeff_add, coeff_C_mul, coeff_C, ↓reduceIte, hγ0, zero_mul,
    zero_add] at h2
  rw [hQ, hγ0, ← h2]
  simp

/-- **The case `(α, β) ≠ 0`** (the two equations `pt-ab`): then `β ≠ 0`, `σ = a (X - z₀)^r + c`
with `z₀ = -α/β`, `a` the leading coefficient and `c = σ(z₀)`, and
`P = β (Z - z₀)`, `Q = -r β (X - c) B`. -/
theorem eq_shift_of_split {s Z P B Q : ℝ[X]} (hs : 2 ≤ s.natDegree) {α β γ γ' : ℝ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hP : P = C α + C β * Z)
    (hγ : (C α + C β * X) * derivative s = C γ * s + C γ')
    (hQ : Q = -(B * (C γ * X + C γ'))) :
    β ≠ 0 ∧ s = C s.leadingCoeff * (X - C (-α / β)) ^ s.natDegree + C (s.eval (-α / β)) ∧
      P = C β * (Z - C (-α / β)) ∧
      Q = -(C ((s.natDegree : ℝ) * β) * (X - C (s.eval (-α / β))) * B) := by
  obtain ⟨hβ, hγr, hshape, hγ'⟩ := eq_shifted_pow_of_affine_mul_derivative rfl hs hαβ hγ
  refine ⟨hβ, hshape, ?_, ?_⟩
  · rw [hP, mul_sub, ← C_mul, mul_div_cancel₀ _ hβ]
    simp only [map_neg]; ring
  · rw [hQ, hγ', hγr]
    simp only [map_mul, map_neg, map_natCast, C_mul]
    ring

/-! ### Exponents in one class modulo `r` -/

/-- All exponents of `P` with a nonzero coefficient are `≡ j` modulo `r`. -/
def ExpClass (r j : ℕ) (P : ℝ[X]) : Prop := ∀ n, P.coeff n ≠ 0 → n % r = j % r

namespace ExpClass

variable {r j k : ℕ} {P P' : ℝ[X]}

theorem zero : ExpClass r j 0 := fun n hn => absurd (coeff_zero n) hn

theorem C' (a : ℝ) : ExpClass r 0 (C a) := by
  intro n hn
  rw [coeff_C] at hn
  split_ifs at hn with h
  · rw [h]
  · exact absurd rfl hn

theorem X' : ExpClass r 1 (X : ℝ[X]) := by
  intro n hn
  rw [coeff_X] at hn
  split_ifs at hn with h
  · rw [h]
  · exact absurd rfl hn

theorem add (hP : ExpClass r j P) (hP' : ExpClass r j P') : ExpClass r j (P + P') := by
  intro n hn
  rw [coeff_add] at hn
  by_cases h : P.coeff n = 0
  · rw [h, zero_add] at hn; exact hP' n hn
  · exact hP n h

theorem C_mul (a : ℝ) (hP : ExpClass r j P) : ExpClass r j (C a * P) := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact hP n (right_ne_zero_of_mul hn)

theorem mul (hP : ExpClass r j P) (hP' : ExpClass r k P') : ExpClass r (j + k) (P * P') := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [Finset.mem_antidiagonal] at hab
  have ha := hP a (left_ne_zero_of_mul hne)
  have hb := hP' b (right_ne_zero_of_mul hne)
  rw [← hab, Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ℝ[X]} (hf : ∀ i ∈ S, ExpClass r j (f i)) :
    ExpClass r j (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self i S))
      (ih fun i' h' => hf i' (Finset.mem_insert_of_mem h'))

theorem pow (hP : ExpClass r j P) (m : ℕ) : ExpClass r (j * m) (P ^ m) := by
  induction m with
  | zero => rw [pow_zero, ← C_1, mul_zero]; exact C' 1
  | succ m ih => rw [pow_succ, mul_add, mul_one]; exact ih.mul hP

theorem congr (hP : ExpClass r j P) (hjk : j % r = k % r) : ExpClass r k P := fun n hn => by
  rw [hP n hn, hjk]

/-- `a P^r + c` has only exponents `≡ 0` modulo `r`. -/
theorem shiftPow_comp (a c : ℝ) (hP : ExpClass r j P) :
    ExpClass r 0 ((C a * X ^ r + C c).comp P) := by
  rw [add_comp, mul_comp, C_comp, C_comp, X_pow_comp]
  refine add (C_mul a ((hP.pow r).congr ?_)) (C' c)
  simp

/-- `(a X^r + c)'(P) = r a P^{r-1}` has only exponents `≡ (r - 1) j` modulo `r`. -/
theorem derivative_shiftPow_comp (a c : ℝ) (hP : ExpClass r j P) :
    ExpClass r (j * (r - 1)) ((derivative (C a * X ^ r + C c)).comp P) := by
  rw [derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow, mul_comp, C_comp,
    X_pow_comp]
  exact C_mul _ (hP.pow (r - 1))

end ExpClass

/-- **The case `z₀ = 0`** ("the coefficient of `ξ^{M-1}`"), in the form used here: if `Q` has only
exponents `≡ 0` and `B` only exponents `≡ r - 1` modulo `r ≥ 2`, and `Q = -(γ X + γ') B`, then
`γ' = 0` or `B = 0`. -/
theorem eq_zero_of_expClass {r : ℕ} (hr : 2 ≤ r) {B Q : ℝ[X]} {γ γ' : ℝ}
    (hQ : ExpClass r 0 Q) (hB : ExpClass r (r - 1) B) (h : Q = -(B * (C γ * X + C γ'))) :
    γ' = 0 ∨ B = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hγ', hB0⟩ := hne
  obtain ⟨n, hn⟩ : ∃ n, B.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hB0 (Polynomial.ext fun n => by rw [hall n, coeff_zero])
  have hnr := hB n hn
  have hrr : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
  rw [hrr] at hnr
  -- the coefficient of `X^n` of `Q` vanishes
  have hQn : Q.coeff n = 0 := by
    by_contra hq
    have := hQ n hq
    rw [hnr, Nat.zero_mod] at this
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
    have : n % r ≤ n := Nat.mod_le n r
    omega⟩
  have hBm : B.coeff m = 0 := by
    by_contra hb
    have h1 := hB m hb
    rw [hrr] at h1
    have h2 : (m + 1) % r = (m % r + 1 % r) % r := Nat.add_mod m 1 r
    rw [h1, Nat.one_mod_eq_one.mpr (by omega), Nat.sub_add_cancel (by omega), Nat.mod_self] at h2
    omega
  have h3 : Q.coeff (m + 1) = -(γ * B.coeff m + γ' * B.coeff (m + 1)) := by
    rw [h, coeff_neg, mul_add, coeff_add, mul_comm B (C γ * X), mul_assoc, coeff_C_mul,
      coeff_X_mul, mul_comm B (C γ'), coeff_C_mul]
  rw [hQn, hBm, mul_zero, zero_add] at h3
  exact mul_ne_zero hγ' hn (by linarith)

end Polynomial
