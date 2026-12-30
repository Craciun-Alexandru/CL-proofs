/-
Linear independence of `1, σ, σ'` over the rational functions, the hypothesis of
Theorem `thm:conv` (b) and Proposition `prop:glue` (sections/results.tex).

* `IndepRatFun σ`: if `r_0 + r_1 σ + r_2 σ' = 0` for rational functions `r_i = P_i / Q_i`
  (`Q_i ≠ 0`) at every real `z` at which no denominator vanishes, then every `r_i` is zero.
* `indepRatFun_iff_indep3`: for real-analytic `σ` this is the library's `Dilation.Indep3 σ`,
  independence over the polynomials of the germs at `0`. One direction clears denominators (the
  denominators vanish at finitely many points, and a continuous function vanishing off a finite
  set vanishes); the other extends a relation near `0` to the whole line by analyticity.
-/
import ConservationLaws.Dilation.Scales
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Algebra.Module.Cardinality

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

theorem sum_f3 (σ : ℝ → ℝ) (c : Fin 3 → ℝ) (z : ℝ) :
    ∑ i, c i * Dilation.f3 σ i z = c 0 + c 1 * σ z + c 2 * deriv σ z := by
  simp [Fin.sum_univ_three, Dilation.f3]

/-- For real-analytic `σ`, independence of `1, σ, σ'` over the rational functions is
`Dilation.Indep3 σ`, independence over the polynomials of the germs at `0`. -/
theorem indepRatFun_iff_indep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) :
    IndepRatFun σ ↔ Dilation.Indep3 σ := by
  have han : ∀ c : Fin 3 → ℝ[X], AnalyticOnNhd ℝ
      (fun z => ∑ i, (c i).eval z * Dilation.f3 σ i z) univ := by
    intro c z _
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have h1 : AnalyticAt ℝ (fun z => (c i).eval z) z :=
      AnalyticOnNhd.eval_polynomial (c i) z (mem_univ z)
    have h2 : AnalyticAt ℝ (Dilation.f3 σ i) z := by
      fin_cases i
      · exact analyticAt_const
      · exact hσ z (mem_univ _)
      · exact (hσ z (mem_univ _)).deriv
    exact h1.mul h2
  constructor
  · intro h P hP
    have hzero : EqOn (fun z => ∑ i, (P i).eval z * Dilation.f3 σ i z) 0 univ :=
      (han P).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hP
    funext i
    refine h P (fun _ => 1) (fun _ => one_ne_zero) (fun z _ => ?_) i
    have := hzero (mem_univ z)
    simp only [Pi.zero_apply, sum_f3] at this
    simpa using this
  · intro h P Q hQ hrel
    -- clear denominators: multiply the `i`-th coefficient by the other two denominators
    let D : Fin 3 → ℝ[X] := fun i => ∏ j ∈ Finset.univ.erase i, Q j
    have hD : ∀ i, D i ≠ 0 := fun i =>
      Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
    let c : Fin 3 → ℝ[X] := fun i => P i * D i
    let F : ℝ → ℝ := fun z => ∑ i, (c i).eval z * Dilation.f3 σ i z
    have hFc : Continuous F := continuousOn_univ.mp (han c).continuousOn
    have hfin : {z : ℝ | ∃ i, (Q i).IsRoot z}.Finite := by
      have : {z : ℝ | ∃ i, (Q i).IsRoot z} = ⋃ i, {z | (Q i).IsRoot z} := by
        ext z; simp
      rw [this]
      exact finite_iUnion fun i => Polynomial.finite_setOfPred_isRoot (hQ i)
    have hdense : Dense {z : ℝ | ∃ i, (Q i).IsRoot z}ᶜ := hfin.countable.dense_compl ℝ
    have hF0 : F = 0 := by
      refine hFc.ext_on hdense continuous_const fun z hz => ?_
      have hz' : ∀ i, (Q i).eval z ≠ 0 := fun i hi => hz ⟨i, hi⟩
      have hr := hrel z hz'
      have hprod : ∏ j, (Q j).eval z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hz' j
      have hDe : ∀ i, (D i).eval z * (Q i).eval z = ∏ j, (Q j).eval z := by
        intro i
        simp only [D, Polynomial.eval_prod]
        exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
      have key : F z = (∏ j, (Q j).eval z) *
          ((P 0).eval z / (Q 0).eval z + (P 1).eval z / (Q 1).eval z * σ z
            + (P 2).eval z / (Q 2).eval z * deriv σ z) := by
        have e : ∀ i, (c i).eval z = (∏ j, (Q j).eval z) * ((P i).eval z / (Q i).eval z) := by
          intro i
          simp only [c, Polynomial.eval_mul]
          rw [← hDe i]
          field_simp [hz' i]
        simp only [F, sum_f3, e]
        ring
      simp [key, hr]
    have hc := h c (Eventually.of_forall fun z => by
      have := congrFun hF0 z
      simpa [F] using this)
    intro i
    have hci := congrFun hc i
    simp only [c, Pi.zero_apply, mul_eq_zero] at hci
    exact hci.resolve_right (hD i)

end MainText

end ConservationLaws
