/-
Coefficients of a polynomial in `δ` from its values: the coefficient fields of a function with
values in power series are linear combinations, with constant coefficients, of the gradients of
its evaluations at real values of `δ`.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

* `PS.evalReal θ t`: the evaluation of `g ∈ PS ι` at the parameter `θ` and at `δ = t`.
* `exists_coeff_eq_sum_eval`: the coefficient `j` of a polynomial of degree `≤ M` is a fixed
  linear combination of its values at the points `0, 1, …, M` (the Vandermonde matrix of these
  points is invertible).
* `coeffFam_eq_sum`: the coefficient field `∇_θ (g_x)_j` is a linear combination, with
  coefficients independent of `θ`, of the gradients of the polynomials `g_x(δ = t_s)`.
-/
import ConservationLaws.Unified.FeatSys
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

/-! ### Evaluation at a real value of `δ` -/

section evalReal

variable {ι : Type*}

/-- The evaluation of a function of the parameter with values in power series at the parameter
`θ` and at the real value `δ = t`. -/
noncomputable def PS.evalReal (θ : ι → ℝ) (t : ℝ) : PS ι →+* ℝ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval θ) t

theorem PS.evalReal_apply (θ : ι → ℝ) (t : ℝ) (g : PS ι) :
    PS.evalReal θ t g = g.eval₂ (MvPolynomial.eval θ) t := rfl

@[simp] theorem PS.evalReal_var (θ : ι → ℝ) (t : ℝ) (i : ι) : PS.evalReal θ t (PS.var i) = θ i := by
  simp [PS.evalReal_apply, PS.var]

theorem PS.evalReal_lift {ι' : Type*} (e : ι → ι') (θ : ι' → ℝ) (t : ℝ) (g : PS ι) :
    PS.evalReal θ t (PS.lift e g) = PS.evalReal (θ ∘ e) t g := by
  rw [PS.evalReal_apply, PS.evalReal_apply, PS.lift, Polynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun p => ?_
  exact eval_rename _ _ _

/-- Evaluating at `δ = t` first (a polynomial in the parameters) and then at `θ`. -/
theorem PS.eval_eval_C (θ : ι → ℝ) (t : ℝ) (g : PS ι) :
    MvPolynomial.eval θ (g.eval (C t)) = PS.evalReal θ t g := by
  rw [Polynomial.eval, Polynomial.hom_eval₂, PS.evalReal_apply]
  simp

end evalReal

/-! ### Coefficients from values -/

/-- **The coefficient `j` of a polynomial from its values.** For a polynomial `g` over an
`ℝ`-algebra and an index `j` there are real points `t_0, …, t_M` and real numbers
`a_0, …, a_M` with `g_j = ∑_s a_s g(t_s)`. -/
theorem exists_coeff_eq_sum_eval {R : Type*} [CommRing R] [Algebra ℝ R] (g : Polynomial R)
    (j : ℕ) :
    ∃ (M : ℕ) (t a : Fin (M + 1) → ℝ),
      g.coeff j = ∑ s, a s • g.eval (algebraMap ℝ R (t s)) := by
  classical
  set M := g.natDegree + j
  let t : Fin (M + 1) → ℝ := fun s => (s : ℕ)
  have ht : Function.Injective t := fun s s' h => Fin.ext (Nat.cast_injective (R := ℝ) h)
  let V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.vandermonde t
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ht)
  have hAV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hj : j < M + 1 := by omega
  refine ⟨M, t, fun s => V⁻¹ ⟨j, hj⟩ s, ?_⟩
  have hval : ∀ s, g.eval (algebraMap ℝ R (t s))
      = ∑ k : Fin (M + 1), V s k • g.coeff k := by
    intro s
    rw [Polynomial.eval_eq_sum_range' (n := M + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, ← map_pow, mul_comm]
    simp [V, Matrix.vandermonde_apply]
  simp_rw [hval, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hk : ∀ k : Fin (M + 1), ∑ s, V⁻¹ ⟨j, hj⟩ s * V s k = if k = ⟨j, hj⟩ then 1 else 0 := by
    intro k
    have := congrFun (congrFun hAV ⟨j, hj⟩) k
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply]
    simp [eq_comm]
  simp_rw [hk, ite_smul, one_smul, zero_smul]
  simp

section coeffFam

variable {σ : Type*} [Fintype σ]

/-- **The coefficient fields as combinations of gradients at real values of `δ`.** For
`g : 𝒳 → PS σ`, an input `x` and `j < N` there are real points `t_s` and real numbers `a_s` with
`∇_θ (g_x)_j (θ) = ∑_s a_s ∇_θ (g_x(δ = t_s)) (θ)` for all `θ`. -/
theorem coeffFam_eq_sum {𝒳 : Type*} (N : ℕ) (g : 𝒳 → PS σ) (k : 𝒳 × Fin N) :
    ∃ (M : ℕ) (t a : Fin (M + 1) → ℝ),
      coeffFam N g k = ∑ s, a s • polyEval (fun i => pderiv i ((g k.1).eval (C (t s)))) := by
  obtain ⟨M, t, a, h⟩ := exists_coeff_eq_sum_eval (g k.1) k.2
  refine ⟨M, t, a, ?_⟩
  funext θ i
  simp only [coeffFam, gradCoeff, polyEval_apply, h, map_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, MvPolynomial.algebraMap_eq, Derivation.map_smul,
    MvPolynomial.smul_eval]

end coeffFam

end Unified

end ConservationLaws
