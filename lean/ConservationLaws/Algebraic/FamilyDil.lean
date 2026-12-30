/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients": "For generic scales any such expression in `V` must be Laurent
in `u`. Indeed write `u = s g₀` ... All finite nonzero poles of the expressions in `s g₀` move
as `1/s` and must cancel." The version for a family of numerators over one denominator.
-/
import ConservationLaws.Algebraic.Rows

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation

theorem dvd_of_dvd_scl {p q : ℝ[X]} {t : ℝ} (ht : t ≠ 0) (h : scl p t ∣ scl q t) : p ∣ q := by
  obtain ⟨r, hr⟩ := h
  have e : ∀ f : ℝ[X], scl (scl f t) t⁻¹ = f := fun f => by
    unfold scl
    rw [comp_assoc]
    simp only [mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul, comp_X]
  refine ⟨scl r t⁻¹, ?_⟩
  calc q = scl (scl q t) t⁻¹ := (e q).symm
    _ = scl (scl p t * r) t⁻¹ := by rw [hr]
    _ = scl (scl p t) t⁻¹ * scl r t⁻¹ := mul_comp _ _ _
    _ = p * scl r t⁻¹ := by rw [e]

/-- **Dilates of a family of rational functions with one denominator.** Let `Dt(0) ≠ 0` and let
`𝒩` be a set of polynomials none of which is divisible by `Dt`. Then `Nn(s u) = Dt(s u) w`
with `Nn ∈ 𝒩` and `w` in a fixed finite-dimensional space holds for finitely many scales
`s ≠ 0` only. -/
theorem finite_bad_family {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {u : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {Dt : ℝ[X]} (hev0 : Dt.eval 0 ≠ 0)
    (𝒩 : Set ℝ[X]) (hN : ∀ Nn ∈ 𝒩, ¬ Dt ∣ Nn) :
    {s : ℝ | s ≠ 0 ∧ ∃ Nn ∈ 𝒩, ∃ w ∈ W, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Nn.eval (s * u x) = Dt.eval (s * u x) * w x}.Finite := by
  by_contra hB
  have hDt0 : Dt ≠ 0 := fun h => hev0 (by rw [h, eval_zero])
  have hae0 : aeval (0 : ℂ) Dt ≠ 0 := by
    have := aeval_ofReal Dt 0
    rw [Complex.ofReal_zero] at this
    rw [this]
    exact_mod_cast hev0
  let Q : Set ℂ := Set.image2 (fun ζ ζ' => ζ' / ζ) (Dt.rootSet ℂ) (Dt.rootSet ℂ)
  have hQ : Q.Finite := (rootSet_finite Dt ℂ).image2 _ (rootSet_finite Dt ℂ)
  obtain ⟨F, hFc, hFsub, hFrel⟩ := exists_pairwise hB
    (fun t s => ((s : ℂ) / (t : ℂ)) ∉ Q) (fun t ht => by
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1
      refine (hQ.preimage (f := fun s : ℝ => (s : ℂ) / (t : ℂ))
        (Set.injOn_of_injective fun a b hab => ?_)).subset (fun s hs => not_not.mp hs)
      exact Complex.ofReal_injective ((div_left_inj₀ ht0).mp hab)) (finrank ℝ W + 1)
  have hF0 : ∀ s ∈ F, s ≠ 0 := fun s hs => (hFsub hs).1
  choose! Nn hNn w hw hweq using fun s (hs : s ∈ F) => (hFsub hs).2
  have hnli : ¬ LinearIndependent ℝ (fun i : F => (⟨w i.1, hw i.1 i.2⟩ : W)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hFc] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let term : F → ℝ[X] := fun i => C (g i) * (scl (Nn i.1) i.1 * ∏ j ∈ univ.erase i, scl Dt j.1)
  have hQp : ∑ i : F, term i = 0 := by
    refine poly_zero_of_vals hc hn one_ne_zero _ (fun x hx => ?_)
    rw [one_mul]
    have h1 : ∑ i : F, g i * w i.1 x = 0 := by
      have := congrArg (fun v : W => (v : ℝ → ℝ) x) hg
      simpa [Submodule.coe_sum, Finset.sum_apply] using this
    simp only [term, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_scl]
    have h2 : ∀ i : F, (Nn i.1).eval (i.1 * u x) * ∏ j ∈ univ.erase i, Dt.eval (j.1 * u x)
        = w i.1 x * ∏ j : F, Dt.eval (j.1 * u x) := by
      intro i
      rw [← Finset.mul_prod_erase univ (fun j : F => Dt.eval (j.1 * u x)) (mem_univ i),
        hweq i.1 i.2 x hx]
      ring
    calc ∑ i : F, g i * ((Nn i.1).eval (i.1 * u x) * ∏ j ∈ univ.erase i, Dt.eval (j.1 * u x))
        = (∑ i : F, g i * w i.1 x) * ∏ j : F, Dt.eval (j.1 * u x) := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun i _ => by rw [h2 i]; ring
      _ = 0 := by rw [h1, zero_mul]
  have hdvd : scl Dt i0.1 ∣ term i0 := by
    have h1 : term i0 = -∑ i ∈ univ.erase i0, term i := by
      have := Finset.add_sum_erase univ term (mem_univ i0)
      rw [hQp] at this
      linear_combination this
    rw [h1]
    refine (dvd_neg).mpr (Finset.dvd_sum fun i hi => ?_)
    have hi' : i0 ∈ univ.erase i := mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, mem_univ _⟩
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hi') _) _
  have hcopD : ∀ j : F, j ≠ i0 → IsCoprime (scl Dt i0.1) (scl Dt j.1) := by
    intro j hj
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).mpr fun a => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [aeval_scl] at h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h1
      exact hae0 h1
    have hi00 : (i0.1 : ℂ) ≠ 0 := by exact_mod_cast hF0 i0.1 i0.2
    have hj0 : (j.1 : ℂ) ≠ 0 := by exact_mod_cast hF0 j.1 j.2
    have m1 : (i0.1 : ℂ) * a ∈ Dt.rootSet ℂ := (mem_rootSet_of_ne hDt0).mpr h1
    have m2 : (j.1 : ℂ) * a ∈ Dt.rootSet ℂ := (mem_rootSet_of_ne hDt0).mpr h2
    rcases hFrel i0.1 i0.2 j.1 j.2 (fun h => hj (Subtype.ext h.symm)) with h3 | h3
    · apply h3
      refine ⟨_, m1, _, m2, ?_⟩
      field_simp
    · apply h3
      refine ⟨_, m2, _, m1, ?_⟩
      field_simp
  have hcop2 : IsCoprime (scl Dt i0.1) (∏ j ∈ univ.erase i0, scl Dt j.1) :=
    IsCoprime.prod_right fun j hj => hcopD j (Finset.ne_of_mem_erase hj)
  have h3 : scl Dt i0.1 ∣ scl (Nn i0.1) i0.1 := by
    have h4 : scl Dt i0.1 ∣ scl (Nn i0.1) i0.1 * ∏ j ∈ univ.erase i0, scl Dt j.1 := by
      have h5 : scl Dt i0.1 ∣ C (g i0)⁻¹ * term i0 := Dvd.dvd.mul_left hdvd _
      have e : C (g i0)⁻¹ * term i0
          = scl (Nn i0.1) i0.1 * ∏ j ∈ univ.erase i0, scl Dt j.1 := by
        simp only [term]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hi0, C_1, one_mul]
      rwa [e] at h5
    exact hcop2.dvd_of_dvd_mul_right h4
  exact hN _ (hNn i0.1 i0.2) (dvd_of_dvd_scl (hF0 i0.1 i0.2) h3)

end Alg

end ConservationLaws
