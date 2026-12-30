/-
The examples after Proposition `app-prop:polyres`.
Paper: sections/appendix/g-other.tex, "So there is no nonconstant law for `z² + z`, `z² + 1`,
`z³ + z²`, `ReLU + 1`, `ReLU + z²` ... under the hypotheses of Proposition `app-prop:polyres`":
the network `(d_0, m, 1)` without biases, `d_0 ≥ 2`.

Each activation is a sum of two continuous positively homogeneous functions of distinct degrees,
the first of which is a monomial `z^n` with `n ≥ 2` or ReLU (a non-polynomial function of class
(P) about `0`). For the three polynomials the laws are tested at every input (the paper's
definition); for the two activations with ReLU they are tested at the inputs at which no
pre-activation vanishes (the kink set `{0}`).
-/
import ConservationLaws.PolyRes.Main
import ConservationLaws.Appendix.TwoCountInstances

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace PolyResExamples

open scoped Classical
open Set ConservationLaws.Appendix.ExamplesH ConservationLaws.Appendix.TwoCountInstances

variable {d : Fin 3 → ℕ}

theorem isPosHomogeneous_monomial (c : ℝ) (n : ℕ) :
    IsPosHomogeneous (fun z => c * z ^ n) (n : ℝ) := fun t _ z => by
  show c * (t * z) ^ n = t ^ (n : ℝ) * (c * z ^ n)
  rw [Real.rpow_natCast, mul_pow]; ring

theorem isPosHomogeneous_one : IsPosHomogeneous (fun _ => (1 : ℝ)) 0 := fun t _ _ => by
  rw [Real.rpow_zero, one_mul]

theorem isPosHomogeneous_relu : IsPosHomogeneous relu 1 := fun t ht z => by
  rw [Real.rpow_one, relu, relu, mul_max_of_nonneg z 0 ht.le, mul_zero]

theorem continuous_relu : Continuous relu := continuous_id.max continuous_const

theorem relu_ne_zero : relu ≠ 0 := fun h => by
  have := congrFun h 1
  simp [relu] at this

theorem monomial_ne_zero {c : ℝ} (hc : c ≠ 0) (n : ℕ) : (fun z : ℝ => c * z ^ n) ≠ 0 :=
  fun h => by
    have := congrFun h 1
    simp [hc] at this

/-- Proposition `app-prop:polyres` for `σ = σ₁ + σ₂` whose first summand is distinguished. -/
theorem polyres_pair (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {σ₁ σ₂ : ℝ → ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h₁ : IsPosHomogeneous σ₁ r₁) (h₂ : IsPosHomogeneous σ₂ r₂)
    (hc₁ : Continuous σ₁) (hc₂ : Continuous σ₂) (hn₁ : σ₁ ≠ 0) (hn₂ : σ₂ ≠ 0)
    (hdist : (∃ (c : ℝ) (n : ℕ), 2 ≤ n ∧ σ₁ = fun z => c * z ^ n) ∨
      (∃ cp cm : ℝ, σ₁ = powerAbout cp cm 0 r₁ ∧ 0 < r₁ ∧ TwoCount.ClassPNonPoly cp cm r₁))
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => σ₁ z + σ₂ z) {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  refine PolyRes.polyres (s := 2) (σs := ![σ₁, σ₂]) (r := ![r₁, r₂]) hd hout h0 le_rfl ?_ ?_ ?_
    ?_ ?_ (fun z => by simp [Fin.sum_univ_two]) ⟨0, by simpa using hdist⟩ hconn hH hθ hθ'
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij) hr
    · exact absurd (by simpa using hij.symm) hr
    · rfl
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa

/-- **No law for `z² + z`** in the network `(d_0, m, 1)` without biases, `d_0 ≥ 2`. -/
theorem noLaw_sq_add_id (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => z ^ 2 + z) ∅).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hH' := PolyRes.isLaw_zero_of_isLaw_empty hH
  have e : (fun z : ℝ => z ^ 2 + z) = fun z => (fun z => 1 * z ^ 2) z + (fun z => 1 * z ^ 1) z := by
    funext z; ring
  rw [e] at hH'
  exact polyres_pair (r₁ := 2) (r₂ := 1) hd hout h0 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast isPosHomogeneous_monomial 1 2)
    (by exact_mod_cast isPosHomogeneous_monomial 1 1) (by fun_prop) (by fun_prop)
    (monomial_ne_zero one_ne_zero 2) (monomial_ne_zero one_ne_zero 1)
    (Or.inl ⟨1, 2, le_rfl, rfl⟩) hconn hH' hθ hθ'

/-- **No law for `z² + 1`** in the network `(d_0, m, 1)` without biases, `d_0 ≥ 2`. -/
theorem noLaw_sq_add_one (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => z ^ 2 + 1) ∅).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hH' := PolyRes.isLaw_zero_of_isLaw_empty hH
  have e : (fun z : ℝ => z ^ 2 + 1) = fun z => (fun z => 1 * z ^ 2) z + (fun _ => (1 : ℝ)) z := by
    funext z; ring
  rw [e] at hH'
  exact polyres_pair (r₁ := 2) (r₂ := 0) hd hout h0 (by norm_num) (by norm_num) le_rfl
    (by exact_mod_cast isPosHomogeneous_monomial 1 2) isPosHomogeneous_one
    (by fun_prop) continuous_const
    (monomial_ne_zero one_ne_zero 2) (fun h => one_ne_zero (congrFun h 0))
    (Or.inl ⟨1, 2, le_rfl, rfl⟩) hconn hH' hθ hθ'

/-- **No law for `z³ + z²`** in the network `(d_0, m, 1)` without biases, `d_0 ≥ 2`. -/
theorem noLaw_cube_add_sq (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => z ^ 3 + z ^ 2) ∅).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hH' := PolyRes.isLaw_zero_of_isLaw_empty hH
  have e : (fun z : ℝ => z ^ 3 + z ^ 2) =
      fun z => (fun z => 1 * z ^ 3) z + (fun z => 1 * z ^ 2) z := by
    funext z; ring
  rw [e] at hH'
  exact polyres_pair (r₁ := 3) (r₂ := 2) hd hout h0 (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast isPosHomogeneous_monomial 1 3)
    (by exact_mod_cast isPosHomogeneous_monomial 1 2) (by fun_prop) (by fun_prop)
    (monomial_ne_zero one_ne_zero 3) (monomial_ne_zero one_ne_zero 2)
    (Or.inl ⟨1, 3, by norm_num, rfl⟩) hconn hH' hθ hθ'

/-- **No law for `ReLU + 1`** in the network `(d_0, m, 1)` without biases, `d_0 ≥ 2` (laws
tested at the inputs at which no pre-activation vanishes). -/
theorem noLaw_relu_add_one (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => relu z + 1) {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  polyres_pair (σ₂ := fun _ => 1) hd hout h0 one_ne_zero zero_le_one le_rfl
    isPosHomogeneous_relu isPosHomogeneous_one continuous_relu continuous_const relu_ne_zero
    (fun h => one_ne_zero (congrFun h 0))
    (Or.inr ⟨1, 0, relu_eq, one_pos, classPNonPoly_relu⟩) hconn hH hθ hθ'

/-- **No law for `ReLU + z²`** in the network `(d_0, m, 1)` without biases, `d_0 ≥ 2` (laws
tested at the inputs at which no pre-activation vanishes). -/
theorem noLaw_relu_add_sq (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ}
    (hH : ((layered d False).family (fun z => relu z + z ^ 2) {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have e : (fun z : ℝ => relu z + z ^ 2) = fun z => relu z + (fun z => 1 * z ^ 2) z := by
    funext z; ring
  rw [e] at hH
  exact polyres_pair (r₁ := 1) (r₂ := 2) hd hout h0 (by norm_num) zero_le_one (by norm_num)
    isPosHomogeneous_relu (by exact_mod_cast isPosHomogeneous_monomial 1 2) continuous_relu
    (by fun_prop) relu_ne_zero (monomial_ne_zero one_ne_zero 2)
    (Or.inr ⟨1, 0, relu_eq, one_pos, classPNonPoly_relu⟩) hconn hH hθ hθ'

end PolyResExamples

end Appendix

end ConservationLaws
