/-
Lemma `na-lem:sep` (Separation) of Appendix `sec:appendix-nolaw`
(sections/appendix/c-no-laws.tex), for one row, in the form used in the proof of Theorem
`app-thm:kernel`.

Setting: functions on an interval `[a, b]` (`Dilation.An`), a nonconstant `g` and a
finite-dimensional space `V` of functions analytic near `[a, b]`. For all `s ≠ 0` near `0`, a
relation `α σ(s g) + y σ'(s g) + v = 0` with `α, y, v ∈ V` has the following consequences.

* `sepRow_indep3`: if `1, σ, σ'` are independent over the polynomials, then `α = y = v = 0`.
* `sepRow_ratDeriv`: if `σ'` is rational (and `σ` is not), then `α = 0`.
* `sepRow_rel`: in case `(na-eq:R)`, written as `P₂ σ' + P₁ σ + P₀ = 0` with `P₁ ≠ 0`
  (`R = -P₂/P₁`, `q = -P₀/P₁`), `y P₁(s g) = α P₂(s g)` and `v P₁(s g) = α P₀(s g)`, that is
  `y = -α R(s g)` and `v = -α q(s g)` after division by `P₁(s g)`.
* `sepRow_exp`: case (b) of `app-thm:kernel`, `σ = c e^{γ z}`: `α + γ y = 0` and `v = 0`.
* `sepRow_power`, `sepRow_power_abs`: the use of Lemma `an-dil` in case (c) of
  `app-thm:kernel`, with the functions `1` and `(1 + z)^{r - 1}`, `r` not an integer.

All cases are derived from Lemma `an-dil` (`dilation_sub`) for two functions `1, f`
(`sep_one`), as in the paper: the relation is multiplied by a polynomial in `s g`, and the new
coefficients lie in the span of the spaces `g^k V`, which does not depend on `s`. In case
`(na-eq:R)` the relation is multiplied by `P₁(s g)` and the functions `1, σ'` are used, so
that no division by a polynomial in `s g` is needed.
-/
import ConservationLaws.Dilation.RatRel
import ConservationLaws.Dilation.GenericScale
import ConservationLaws.ForMathlib.RpowIndep
import ConservationLaws.Power.BranchStep

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Finset Polynomial Filter Module

/-- `1` and `f` are linearly independent over the polynomials near `0`, that is, `f` does not
agree with a rational function near `0`. -/
def IndepOne (f : ℝ → ℝ) : Prop :=
  ∀ P0 P1 : ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), P0.eval z + P1.eval z * f z = 0) → P0 = 0 ∧ P1 = 0

theorem indepOne_of_indep2 {σ : ℝ → ℝ} (h : Indep2 σ) : IndepOne σ := by
  intro P0 P1 hP
  have h2 := h ![P0, P1] (by
    filter_upwards [hP] with z hz
    simpa [Fin.sum_univ_two, f2] using hz)
  exact ⟨by simpa using congrFun h2 0, by simpa using congrFun h2 1⟩

theorem indep2_of_indepOne {σ : ℝ → ℝ} (h : IndepOne σ) : Indep2 σ := by
  intro P hP
  obtain ⟨h0, h1⟩ := h (P 0) (P 1) (by
    filter_upwards [hP] with z hz
    simpa [Fin.sum_univ_two, f2] using hz)
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Lemma `an-dil` for the two functions `1, f`. -/
theorem sep_one {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hind : IndepOne f) {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ w0 ∈ E, ∀ w1 ∈ E,
      (∀ x ∈ Set.Icc a b, w0 x + w1 x * f (s * g x) = 0) →
      ∀ x ∈ Set.Icc a b, w0 x = 0 ∧ w1 x = 0 := by
  have hf' : ∀ i, AnalyticAt ℝ ((![fun _ => (1 : ℝ), f] : Fin 2 → ℝ → ℝ) i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact hf
  have hfi : ∀ P : Fin 2 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ),
      ∑ i, (P i).eval z * (![fun _ => (1 : ℝ), f] : Fin 2 → ℝ → ℝ) i z = 0) → P = 0 := by
    intro P hP
    obtain ⟨h0, h1⟩ := hind (P 0) (P 1) (by
      filter_upwards [hP] with z hz
      simpa [Fin.sum_univ_two] using hz)
    funext i
    fin_cases i
    · exact h0
    · exact h1
  filter_upwards [dilation_sub hab hf' hfi hg hgc E hE] with s hs w0 hw0 w1 hw1 hrel x hx
  have h := hs ![w0, w1] (fun i => by fin_cases i <;> simpa)
    (fun x hx => by simpa [Fin.sum_univ_two] using hrel x hx)
  exact ⟨by simpa using h 0 x hx, by simpa using h 1 x hx⟩

variable {σ : ℝ → ℝ} {a b : ℝ} {g : ℝ → ℝ}

/-- **Lemma `na-lem:sep`, first case.** If `1, σ, σ'` are independent over the polynomials,
then for all `s ≠ 0` near `0` a relation `α σ(s g) + y σ'(s g) + v = 0` on `[a, b]` with
`α, y, v ∈ V` forces `α = y = v = 0`. -/
theorem sepRow_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep3 σ) (hab : a < b)
    (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, α x = 0 ∧ y x = 0 ∧ v x = 0 := by
  filter_upwards [dilation_sub hab (analyticAt_f3 hσ) hind hg hgc V hV]
    with s hs α hα y hy v hv hrel x hx
  have h := hs ![v, α, y] (fun i => by fin_cases i <;> simpa) (fun x hx => by
    have h1 := hrel x hx
    simp only [Fin.sum_univ_three, f3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    linarith)
  exact ⟨by simpa using h 1 x hx, by simpa using h 2 x hx, by simpa using h 0 x hx⟩

/-- **Lemma `na-lem:sep`, second case.** Let `σ` be not rational with `σ' = P/Q` rational,
`Q` without real zeros. Then for all `s ≠ 0` near `0` a relation
`α σ(s g) + y σ'(s g) + v = 0` on `[a, b]` with `α, y, v ∈ V` forces `α = 0`. -/
theorem sepRow_ratDeriv (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : Indep2 σ) {P Q : ℝ[X]}
    (hQ : ∀ z : ℝ, Q.eval z ≠ 0) (hd : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z) (hab : a < b)
    (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, α x = 0 := by
  set D := max P.natDegree Q.natDegree
  have hPD : ∀ s, (scl P s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_left _ _)
  have hQD : ∀ s, (scl Q s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_right _ _)
  filter_upwards [sep_one (hσ 0 (Set.mem_univ _)) (indepOne_of_indep2 hrat) hab hg hgc
    (powSpace g V D) (powSpace_le_An hg hV D)] with s hs α hα y hy v hv hrel x hx
  have h0 : (fun x => (scl P s).eval (g x) * y x + (scl Q s).eval (g x) * v x)
      ∈ powSpace g V D := by
    show (fun x => (scl P s).eval (g x) * y x) + (fun x => (scl Q s).eval (g x) * v x) ∈ _
    exact Submodule.add_mem _ (eval_mul_mem_powSpace _ (hPD s) hy)
      (eval_mul_mem_powSpace _ (hQD s) hv)
  have h1 : (fun x => (scl Q s).eval (g x) * α x) ∈ powSpace g V D :=
    eval_mul_mem_powSpace _ (hQD s) hα
  have h := hs _ h0 _ h1 (fun x hx => by
    have hr := hrel x hx
    rw [hd] at hr
    have hq := hQ (s * g x)
    have e : y x * (P.eval (s * g x) / Q.eval (s * g x)) * Q.eval (s * g x)
        = y x * P.eval (s * g x) := by
      rw [mul_assoc, div_mul_cancel₀ _ hq]
    simp only [eval_scl]
    linear_combination (Q.eval (s * g x)) * hr - e)
  have h2 := (h x hx).2
  simp only [eval_scl] at h2
  exact (mul_eq_zero.mp h2).resolve_left (hQ _)

/-- If `σ` is not rational and satisfies `P₂ σ' + P₁ σ + P₀ = 0` with `P₁ ≠ 0`, then `σ'` is not
rational. -/
theorem indepOne_deriv_of_rel (hrat : IndepOne σ) {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0) :
    IndepOne (deriv σ) := by
  intro A0 A1 hA
  have h := hrat (A1 * P0 - A0 * P2) (A1 * P1) (by
    filter_upwards [hA] with z hz
    have hr := hrel z
    simp only [eval_sub, eval_mul]
    linear_combination A1.eval z * hr - P2.eval z * hz)
  have hA1 : A1 = 0 := (mul_eq_zero.mp h.2).resolve_right hP1
  refine ⟨?_, hA1⟩
  have h' := hrat A0 0 (by
    filter_upwards [hA] with z hz
    simpa [hA1] using hz)
  exact h'.1

/-- **Lemma `na-lem:sep`, third case.** Let `σ` be not rational with a relation
`P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0` (equation `(na-eq:R)` with `R = -P₂/P₁`, `q = -P₀/P₁`).
Then for all `s ≠ 0` near `0` a relation `α σ(s g) + y σ'(s g) + v = 0` on `[a, b]` with
`α, y, v ∈ V` gives `y P₁(s g) = α P₂(s g)` and `v P₁(s g) = α P₀(s g)`, that is
`y = -α R(s g)` and `v = -α q(s g)`. -/
theorem sepRow_rel (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : Indep2 σ) {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hab : a < b) (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, y x * P1.eval (s * g x) = α x * P2.eval (s * g x) ∧
        v x * P1.eval (s * g x) = α x * P0.eval (s * g x) := by
  set D := max P0.natDegree (max P1.natDegree P2.natDegree)
  have h0D : ∀ s, (scl P0 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_left _ _)
  have h1D : ∀ s, (scl P1 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2D : ∀ s, (scl P2 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [sep_one (hσ 0 (Set.mem_univ _)).deriv
    (indepOne_deriv_of_rel (indepOne_of_indep2 hrat) hrel hP1) hab hg hgc
    (powSpace g V D) (powSpace_le_An hg hV D)] with s hs α hα y hy v hv hrelα x hx
  have h0 : (fun x => (scl P1 s).eval (g x) * v x - (scl P0 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl P1 s).eval (g x) * v x) - (fun x => (scl P0 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hv)
      (eval_mul_mem_powSpace _ (h0D s) hα)
  have h1 : (fun x => (scl P1 s).eval (g x) * y x - (scl P2 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl P1 s).eval (g x) * y x) - (fun x => (scl P2 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hy)
      (eval_mul_mem_powSpace _ (h2D s) hα)
  have h := hs _ h0 _ h1 (fun x hx => by
    have hr := hrelα x hx
    have hR := hrel (s * g x)
    simp only [eval_scl]
    linear_combination (P1.eval (s * g x)) * hr - α x * hR)
  obtain ⟨k0, k1⟩ := h x hx
  simp only [eval_scl] at k0 k1
  constructor <;> linarith

/-- `1, σ` are independent over the polynomials if `σ` is transcendental (`RelCore.htr`). -/
theorem indep2_of_htr
    (htr : ∀ (N : ℕ) (p : Fin (N + 1) → ℝ[X]),
      (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0) : Indep2 σ := by
  intro P hP
  refine htr 1 P ?_
  filter_upwards [hP] with z hz
  simpa [Fin.sum_univ_two, f2] using hz

/-- **Lemma `na-lem:sep`, second case**, for the data `RatDerivData` of the library. -/
theorem sepRow_ratDerivData (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatDerivData σ)
    (hab : a < b) (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, α x = 0 :=
  sepRow_ratDeriv hσ (indep2_of_htr A.htr) A.hQ A.hd hab hg hgc V hV

/-- **Lemma `na-lem:sep`, third case**, for the data `RelCore` of the library. -/
theorem sepRow_relCore (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RelCore σ)
    (hab : a < b) (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, y x * A.P1.eval (s * g x) = α x * A.P2.eval (s * g x) ∧
        v x * A.P1.eval (s * g x) = α x * A.P0.eval (s * g x) :=
  sepRow_rel hσ (indep2_of_htr A.htr) A.hrel A.hP1 hab hg hgc V hV

/-- **Lemma `na-lem:sep` for `σ = c e^{γ z}`** (case (b) of Theorem `app-thm:kernel`, `R = 1/γ`,
`q = 0`): a relation `α σ(s g) + y σ'(s g) + v = 0` gives `α + γ y = 0` and `v = 0`. -/
theorem sepRow_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) (hab : a < b)
    (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Set.Icc a b, α x * (c * Real.exp (γ * (s * g x)))
        + y x * deriv (fun z => c * Real.exp (γ * z)) (s * g x) + v x = 0) →
      ∀ x ∈ Set.Icc a b, α x + γ * y x = 0 ∧ v x = 0 := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hd : ∀ z, deriv σ z = γ * σ z := fun z => by
    have h1 : HasDerivAt σ (c * (Real.exp (γ * z) * (γ * 1))) z :=
      (((hasDerivAt_id z).const_mul γ).exp).const_mul c
    rw [h1.deriv]
    simp only [hσdef]
    ring
  have hσ : AnalyticOnNhd ℝ σ Set.univ := by
    intro z _
    exact analyticAt_const.mul (AnalyticAt.comp (g := Real.exp) (f := fun z => γ * z)
      analyticAt_rexp (analyticAt_const.mul analyticAt_id))
  have hrat : Indep2 σ := by
    have h := indep2_polyExp 0 hc hγ
    have e : (fun z : ℝ => (0 : ℝ[X]).eval z + c * Real.exp (γ * z)) = σ := by
      funext z
      simp [hσdef]
    rwa [e] at h
  have hrel : ∀ z : ℝ, (1 : ℝ[X]).eval z * deriv σ z + (C (-γ)).eval z * σ z
      + (0 : ℝ[X]).eval z = 0 := fun z => by
    rw [hd]
    simp
  filter_upwards [sepRow_rel hσ hrat hrel (by simpa using hγ) hab hg hgc V hV]
    with s hs α hα y hy v hv hrelα x hx
  obtain ⟨k1, k2⟩ := hs α hα y hy v hv hrelα x hx
  simp only [eval_C, eval_one, eval_zero, mul_zero, mul_one] at k1 k2
  refine ⟨by linarith, ?_⟩
  have : v x * γ = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right hγ

/-! ### The power case -/

/-- `1` and `(1 + z)^ρ` are independent over the polynomials if `ρ` is not an integer. -/
theorem indepOne_one_add_rpow {ρ : ℝ} (hρ : ∀ n : ℤ, ρ ≠ n) :
    IndepOne fun z => (1 + z) ^ ρ := by
  intro P0 P1 hP
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  set δ := min ε 1 with hδ
  have hδ0 : 0 < δ := lt_min hε one_pos
  set Q0 := P0.comp (X - C 1)
  set Q1 := P1.comp (X - C 1)
  set N := max Q0.natDegree Q1.natDegree + 1
  have hN0 : Q0.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hN1 : Q1.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  set U : Set ℝ := Set.Ioo (1 - δ) (1 + δ)
  have hU0 : U ⊆ Set.Ioi 0 := fun t ht => by
    have : δ ≤ 1 := min_le_right _ _
    simp only [U, Set.mem_Ioo] at ht
    show 0 < t
    linarith [ht.1]
  have hUne : U.Nonempty := ⟨1, by simp only [U, Set.mem_Ioo]; constructor <;> linarith⟩
  let e : ℕ ⊕ ℕ → ℝ := Sum.elim (fun j => (j : ℝ)) (fun j => (j : ℝ) + ρ)
  let c : ℕ ⊕ ℕ → ℝ := Sum.elim (fun j => Q0.coeff j) (fun j => Q1.coeff j)
  have he : Set.InjOn e ↑((range N).disjSum (range N)) := by
    rintro (i | i) - (j | j) - hij
    · simp only [e, Sum.elim_inl, Nat.cast_inj] at hij
      rw [hij]
    · exfalso
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hij
      exact hρ ((i : ℤ) - j) (by push_cast; linarith)
    · exfalso
      simp only [e, Sum.elim_inl, Sum.elim_inr] at hij
      exact hρ ((j : ℤ) - i) (by push_cast; linarith)
    · simp only [e, Sum.elim_inr, add_left_inj, Nat.cast_inj] at hij
      rw [hij]
  have hsum : ∀ t ∈ U, ∑ i ∈ (range N).disjSum (range N), c i * t ^ e i = 0 := by
    intro t ht
    have htp : 0 < t := hU0 ht
    have hz : dist (t - 1) 0 < ε := by
      simp only [U, Set.mem_Ioo] at ht
      rw [Real.dist_eq, sub_zero, abs_lt]
      have : δ ≤ ε := min_le_left _ _
      constructor <;> linarith
    have h := hball hz
    simp only [add_sub_cancel] at h
    rw [Finset.sum_disjSum]
    simp only [c, e, Sum.elim_inl, Sum.elim_inr, Real.rpow_natCast]
    have e0 : P0.eval (t - 1) = ∑ j ∈ range N, Q0.coeff j * t ^ j := by
      rw [← eval_eq_sum_range' hN0]
      simp [Q0]
    have e1 : P1.eval (t - 1) * t ^ ρ = ∑ j ∈ range N, Q1.coeff j * t ^ ((j : ℝ) + ρ) := by
      have : P1.eval (t - 1) = ∑ j ∈ range N, Q1.coeff j * t ^ j := by
        rw [← eval_eq_sum_range' hN1]
        simp [Q1]
      rw [this, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_add htp, Real.rpow_natCast]
      ring
    rw [← e0, ← e1]
    exact h
  have hc := Real.eq_zero_of_sum_mul_rpow_eq_zero _ e c he (isOpen_Ioo) hU0 hUne hsum
  have hQ : ∀ (Q : ℝ[X]), Q.natDegree < N → (∀ j < N, Q.coeff j = 0) → Q = 0 := by
    intro Q hQN hQc
    ext j
    rcases lt_or_ge j N with hj | hj
    · simpa using hQc j hj
    · simpa using coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hQN hj)
  have hQ0 : Q0 = 0 := hQ Q0 hN0 fun j hj =>
    hc (Sum.inl j) (Finset.inl_mem_disjSum.mpr (mem_range.mpr hj))
  have hQ1 : Q1 = 0 := hQ Q1 hN1 fun j hj =>
    hc (Sum.inr j) (Finset.inr_mem_disjSum.mpr (mem_range.mpr hj))
  have hback : ∀ P : ℝ[X], P.comp (X - C 1) = 0 → P = 0 := by
    intro P hP
    refine Polynomial.funext fun z => ?_
    have h := congrArg (eval (z + 1)) hP
    simpa using h
  exact ⟨hback P0 hQ0, hback P1 hQ1⟩

/-- **Lemma `an-dil` for the functions `1` and `(1 + z)^{r - 1}`**, `r` not an integer, as used
in case (c) of the proof of Theorem `app-thm:kernel`: for all `s ≠ 0` near `0`, a relation
`η (1 + s g)^{r - 1} + w = 0` on `[a, b]` with `η, w ∈ V` forces `η = w = 0`. -/
theorem sepRow_power {r : ℝ} (hr : ∀ n : ℤ, r ≠ n) (hab : a < b)
    (hg : g ∈ An (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ η ∈ V, ∀ w ∈ V,
      (∀ x ∈ Set.Icc a b, η x * (1 + s * g x) ^ (r - 1) + w x = 0) →
      ∀ x ∈ Set.Icc a b, η x = 0 ∧ w x = 0 := by
  have hρ : ∀ n : ℤ, r - 1 ≠ n := fun n h => hr (n + 1) (by push_cast; linarith)
  have hf : AnalyticAt ℝ (fun z : ℝ => (1 + z) ^ (r - 1)) 0 :=
    AnalyticAt.rpow_const_of_pos (analyticAt_const.add analyticAt_id) (by norm_num)
  filter_upwards [sep_one hf (indepOne_one_add_rpow hρ) hab hg hgc V hV]
    with s hs η hη w hw hrel x hx
  have h := hs w hw η hη (fun x hx => by linarith [hrel x hx]) x hx
  exact ⟨h.2, h.1⟩

/-- `|u|^ρ` is analytic near `[a, b]` if `u` is analytic near `[a, b]` without zeros there. -/
theorem abs_rpow_mem_An {u : ℝ → ℝ} (hu : u ∈ An (Set.Icc a b))
    (hu0 : ∀ x ∈ Set.Icc a b, u x ≠ 0) (ρ : ℝ) : (fun x => |u x| ^ ρ) ∈ An (Set.Icc a b) := by
  intro x hx
  have habs : AnalyticAt ℝ (fun y => |u y|) x := by
    rcases lt_or_gt_of_ne (hu0 x hx) with hneg | hpos
    · have hev : ∀ᶠ y in 𝓝 x, u y < 0 :=
        (hu x hx).continuousAt.eventually (gt_mem_nhds hneg)
      refine ((hu x hx).neg).congr ?_
      filter_upwards [hev] with y hy
      simp [abs_of_neg hy]
    · have hev : ∀ᶠ y in 𝓝 x, 0 < u y :=
        (hu x hx).continuousAt.eventually (lt_mem_nhds hpos)
      refine (hu x hx).congr ?_
      filter_upwards [hev] with y hy
      simp [abs_of_pos hy]
  exact AnalyticAt.rpow_const_of_pos habs (abs_pos.mpr (hu0 x hx))

/-- **The separation step of case (c) of Theorem `app-thm:kernel`.** Let `u, u'` be analytic
near `[a, b]`, `u` without zeros there and `g = u'/u` not constant, and let `r` be not an
integer. For all `s ≠ 0` near `0`, if `η ∈ V` and `η |u + s u'|^{r - 1} ∈ W`, then `η = 0`. In
the paper, `u` is the pre-activation of the row `ϱ` and `u + s u'` that of the row `ϱ + s ϱ'`;
Lemma `an-dil` is applied to the functions `1, (1 + z)^{r - 1}` and the space
`W + |u|^{r - 1} V`. -/
theorem sepRow_power_abs {r : ℝ} (hr : ∀ n : ℤ, r ≠ n) (hab : a < b) {u u' : ℝ → ℝ}
    (hu : u ∈ An (Set.Icc a b)) (hu' : u' ∈ An (Set.Icc a b))
    (hu0 : ∀ x ∈ Set.Icc a b, u x ≠ 0)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, u' x / u x = c)
    (V W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] [Module.Finite ℝ W]
    (hV : V ≤ An (Set.Icc a b)) (hW : W ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ η ∈ V,
      (∃ w ∈ W, ∀ x ∈ Set.Icc a b, η x * |u x + s * u' x| ^ (r - 1) = w x) →
      ∀ x ∈ Set.Icc a b, η x = 0 := by
  set g : ℝ → ℝ := fun x => u' x / u x with hgdef
  have hg : g ∈ An (Set.Icc a b) := fun x hx => (hu' x hx).div (hu x hx) (hu0 x hx)
  set φ : ℝ → ℝ := fun x => |u x| ^ (r - 1) with hφdef
  have hφ : φ ∈ An (Set.Icc a b) := abs_rpow_mem_An hu hu0 (r - 1)
  set E : Submodule ℝ (ℝ → ℝ) := W ⊔ V.map (LinearMap.mulLeft ℝ φ) with hEdef
  have hE : E ≤ An (Set.Icc a b) := by
    refine sup_le hW ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hφ.mul (hV hv)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| * (|M| + 1) < 1 := by
    have ht : Filter.Tendsto (fun s : ℝ => |s| * (|M| + 1)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_abs).mul continuous_const).tendsto (0 : ℝ)
        (f := fun s : ℝ => |s| * (|M| + 1))
      simpa using this
    exact ht.eventually (gt_mem_nhds one_pos)
  filter_upwards [sepRow_power hr hab hg hgc E hE, nhdsWithin_le_nhds hsmall]
    with s hs hs1 η hη ⟨w, hw, hrel⟩ x hx
  have hpos : ∀ x ∈ Set.Icc a b, 0 < 1 + s * g x := by
    intro x hx
    have h1 : |s * g x| ≤ |s| * (|M| + 1) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
      have := hM x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self M]
    have h2 := neg_abs_le (s * g x)
    linarith
  have h := hs (fun x => φ x * η x)
    (Submodule.mem_sup_right ⟨η, hη, rfl⟩) (fun x => -w x)
    (Submodule.neg_mem _ (Submodule.mem_sup_left hw)) (fun x hx => by
      have hr := hrel x hx
      have e1 : u x + s * u' x = u x * (1 + s * g x) := by
        simp only [hgdef]
        field_simp [hu0 x hx]
      rw [e1, abs_mul, abs_of_pos (hpos x hx),
        Real.mul_rpow (abs_nonneg _) (hpos x hx).le] at hr
      simp only [hφdef]
      linarith) x hx
  have h1 := h.1
  have hφx : 0 < φ x := Real.rpow_pos_of_pos (abs_pos.mpr (hu0 x hx)) _
  exact (mul_eq_zero.mp h1).resolve_left hφx.ne'

end Dilation

end ConservationLaws
