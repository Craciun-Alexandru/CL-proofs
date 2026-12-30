/-
Lemma `an-dil` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), last
sentence: "For globally real-analytic data ... the evaluation-minor conclusion extends to
generic real scales by analytic continuation."

* `eventually_indep_of_one`: a finite family of functions `F β s`, analytic in the scale `s`,
  which is linearly independent on a set for one scale is linearly independent for all scales
  near any given scale, except possibly that scale itself.
* `sep_dense`: for a real-analytic `σ` which is not rational, `1` and `σ(s g)` are independent with
  coefficients in a fixed finite-dimensional space, for all `s ≠ s₁` near any `s₁`.
* `indep2_polyExp`: a polynomial plus an exponential is not rational.
-/
import ConservationLaws.Dilation.Scales
import ConservationLaws.Dilation.Points
import ConservationLaws.Dilation.Examples

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Finset Polynomial Filter Module

/-- The determinant of a matrix with analytic entries is analytic. -/
theorem analyticOnNhd_det {κ : Type*} [Fintype κ] [DecidableEq κ] (M : ℝ → Matrix κ κ ℝ)
    (hM : ∀ α β, AnalyticOnNhd ℝ (fun s => M s α β) Set.univ) :
    AnalyticOnNhd ℝ (fun s => (M s).det) Set.univ := by
  intro s _
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun p _ => ?_
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => hM _ _ s trivial)

/-- Analytic continuation in the scale: independence for one scale gives independence for
generic scales. -/
theorem eventually_indep_of_one {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Set ℝ)
    (F : κ → ℝ → ℝ → ℝ) (hF : ∀ β x, AnalyticOnNhd ℝ (fun s => F β s x) Set.univ) (s0 : ℝ)
    (h0 : ∀ c : κ → ℝ, (∀ x ∈ S, ∑ β, F β s0 x * c β = 0) → c = 0) (s1 : ℝ) :
    ∀ᶠ s in 𝓝[≠] s1, ∀ c : κ → ℝ, (∀ x ∈ S, ∑ β, F β s x * c β = 0) → c = 0 := by
  obtain ⟨pts, hpts, hdet⟩ := exists_det_ne_zero S (fun x β => F β s0 x) h0
  have hD : AnalyticOnNhd ℝ (fun s => (Matrix.of fun α β => F β s (pts α)).det) Set.univ :=
    analyticOnNhd_det (fun s => Matrix.of fun α β => F β s (pts α)) (fun α β => hF β (pts α))
  have hev : ∀ᶠ s in 𝓝[≠] s1, (Matrix.of fun α β => F β s (pts α)).det ≠ 0 := by
    rcases (hD s1 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ s1) h (Set.mem_univ s0)) hdet
    · exact h
  filter_upwards [hev] with s hs c hc
  have h1 : (Matrix.of fun α β => F β s (pts α)).mulVec c = 0 := by
    funext α
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact hc _ (hpts α)
  exact Matrix.eq_zero_of_mulVec_eq_zero hs h1

/-- The functions `1, σ`. -/
noncomputable def f2 (σ : ℝ → ℝ) : Fin 2 → ℝ → ℝ := ![fun _ => 1, σ]

/-- `1, σ` are independent over the polynomials: `σ` is not rational. -/
def Indep2 (σ : ℝ → ℝ) : Prop :=
  ∀ P : Fin 2 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f2 σ i z = 0) → P = 0

/-- **Lemma `an-dil` for generic scales**, for the functions `1, σ`. -/
theorem sep_dense {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (s1 : ℝ) :
    ∀ᶠ s in 𝓝[≠] s1, ∀ w ∈ E, ∀ v ∈ E,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, w x + v x * σ (s * g x) = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
  classical
  have hf : ∀ i, AnalyticAt ℝ (f2 σ i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact hσ 0 (Set.mem_univ _)
  obtain ⟨s0, hs0⟩ := (dilation_sub zero_lt_one hf hind hg hgc E hE).exists
  -- a basis of the restrictions to `[0, 1]`
  let ρ : E →ₗ[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ) :=
    { toFun := fun v x => (v : ℝ → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Module.finBasis ℝ (LinearMap.range ρ)
  have hb : ∀ k, ∃ e : E, ρ e = b k := fun k => (b k).2
  choose e he using hb
  have hex : ∀ v ∈ E, ∃ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = ∑ k, c k * (e k : ℝ → ℝ) x := by
    intro v hv
    refine ⟨fun k => b.repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩ k, fun x hx => ?_⟩
    have h1 := b.sum_repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun u : LinearMap.range ρ => (u : Set.Icc (0 : ℝ) 1 → ℝ) ⟨x, hx⟩) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← he] at h2
    exact h2.symm
  have hli : ∀ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ k, c k * (e k : ℝ → ℝ) x = 0) → c = 0 := by
    intro c hc
    have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← he, Submodule.coe_zero, Pi.zero_apply]
      exact hc x.1 x.2
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  have hmain := eventually_indep_of_one (Set.Icc (0 : ℝ) 1)
    (fun (β : Fin 2 × Fin (finrank ℝ (LinearMap.range ρ))) s x =>
      (e β.2 : ℝ → ℝ) x * f2 σ β.1 (s * g x))
    (fun β x => by
      obtain ⟨i, k⟩ := β
      refine analyticOnNhd_const.mul ?_
      fin_cases i
      · exact analyticOnNhd_const
      · intro s _
        exact AnalyticAt.comp (g := σ) (f := fun s => s * g x) (hσ _ (Set.mem_univ _))
          (analyticAt_id.mul analyticAt_const)) s0
    (fun c hc => by
      have h1 := hs0 (fun i => ∑ k, c (i, k) • (e k : ℝ → ℝ))
        (fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2)
        (fun x hx => by
          have h2 := hc x hx
          rw [Fintype.sum_prod_type] at h2
          refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring)
      funext β
      obtain ⟨i, k⟩ := β
      have h3 := hli (fun k => c (i, k)) (fun x hx => by
        have h4 := h1 i x hx
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h4)
      exact congrFun h3 k) s1
  filter_upwards [hmain] with s hs w hw v hv hrel
  obtain ⟨cw, hcw⟩ := hex w hw
  obtain ⟨cv, hcv⟩ := hex v hv
  have h5 := hs (fun β => if β.1 = 0 then cw β.2 else cv β.2) (fun x hx => by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h6 := hrel x hx
    rw [hcw x hx, hcv x hx] at h6
    refine Eq.trans ?_ h6
    rw [Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      show (e k : ℝ → ℝ) x * f2 σ 0 (s * g x) * (if (0 : Fin 2) = 0 then cw k else cv k) = _
      rw [if_pos rfl]
      simp only [f2, Matrix.cons_val_zero]
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      show (e k : ℝ → ℝ) x * f2 σ 1 (s * g x) * (if (1 : Fin 2) = 0 then cw k else cv k) = _
      rw [if_neg (by decide)]
      simp only [f2, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring)
  intro x hx
  rw [hcv x hx]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h7 : (if (1 : Fin 2) = 0 then cw k else cv k) = 0 := congrFun h5 (1, k)
  rw [if_neg (by decide)] at h7
  rw [h7, zero_mul]

/-- A polynomial plus an exponential is not rational. -/
theorem indep2_polyExp (p : ℝ[X]) {a μ : ℝ} (ha : a ≠ 0) (hμ : μ ≠ 0) :
    Indep2 fun z => p.eval z + a * Real.exp (μ * z) := by
  intro P hP
  have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i)
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => p.eval z + a * Real.exp (μ * z)) Set.univ := by
    refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p).add (analyticOnNhd_const.mul ?_)
    intro z _
    exact AnalyticAt.comp (g := Real.exp) (f := fun z => μ * z) analyticAt_rexp
      (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticOnNhd ℝ
      (fun z => (P 0).eval z + (P 1).eval z * (p.eval z + a * Real.exp (μ * z))) Set.univ :=
    (e 0).add ((e 1).mul hσ)
  have h0 : (fun z => (P 0).eval z + (P 1).eval z * (p.eval z + a * Real.exp (μ * z)))
      =ᶠ[𝓝 0] 0 := by
    filter_upwards [hP] with z hz
    simpa [Fin.sum_univ_two, f2] using hz
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0
  have hall' : ∀ z, (P 0 + P 1 * p).eval z + (C a * P 1).eval z * Real.exp (μ * z) = 0 := by
    intro z
    have := hall (Set.mem_univ z)
    simp only [Pi.zero_apply] at this
    simp only [eval_add, eval_mul, eval_C]
    linarith
  have hB : C a * P 1 = 0 := by
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · have h1 := exp_poly_zero (k := -μ) (by linarith) (P 0 + P 1 * p) (C a * P 1) 0
        (fun z => by
          have := hall' z
          simp only [eval_zero, zero_mul, add_zero]
          rw [show -(-μ * z) = μ * z by ring]
          exact this)
      exact h1.2.1
    · have h1 := exp_poly_zero (k := μ) hpos ((P 0 + P 1 * p).comp (-X)) ((C a * P 1).comp (-X)) 0
        (fun z => by
          have := hall' (-z)
          simp only [eval_zero, zero_mul, add_zero, eval_comp, eval_neg, eval_X]
          rw [show -(μ * z) = μ * -z by ring]
          exact this)
      have h2 := h1.2.1
      have h3 := congrArg (fun q : ℝ[X] => q.comp (-X)) h2
      simpa [Polynomial.comp_assoc] using h3
  have hP1 : P 1 = 0 := by
    rcases mul_eq_zero.mp hB with h | h
    · exact absurd (C_eq_zero.mp h) ha
    · exact h
  have hP0 : P 0 = 0 := by
    refine Polynomial.funext fun z => ?_
    have := hall (Set.mem_univ z)
    simp only [Pi.zero_apply, hP1, eval_zero, zero_mul, add_zero] at this
    simpa using this
  funext i
  fin_cases i
  · exact hP0
  · exact hP1

end Dilation

end ConservationLaws
