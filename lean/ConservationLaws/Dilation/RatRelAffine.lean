/-
"The remaining linear dependence" in Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex), the case of an affine `R` in `R σ' = σ - q`: if `q` is
not a polynomial, the third equation of (3), `ḃ_j + ∑_i s_i W_{ji} q(u_i) = 0`, forces
`s_i = 0` ("If `q` is not a Laurent polynomial, the `1, q(u_i)` are generically linearly
independent"). Here: `σ` transcendental over the polynomials, `P₂ σ' + P₁ σ + P₀ = 0` with
`P₂ = (a z + b) P₁`, `P₁` without real zeros, and a complex zero `ζ` of `P₁` with `P₀(ζ) ≠ 0`.
Then the tangent kernel is zero at a parameter as in `Dilation/Descent.lean`, with and without
biases.
-/
import ConservationLaws.Dilation.RatRel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- The data of the class: `R = -(a z + b)` is affine and `q = -P₀/P₁` has a pole `ζ`. -/
structure AffRelData (σ : ℝ → ℝ) extends RelCore σ where
  a : ℝ
  b : ℝ
  haff : P2 = (C a * X + C b) * P1
  hP1r : ∀ z : ℝ, P1.eval z ≠ 0
  ζ : ℂ
  hζ1 : aeval ζ P1 = 0
  hζ0 : aeval ζ P0 ≠ 0

theorem AffRelData.im_ne {σ : ℝ → ℝ} (A : AffRelData σ) : A.ζ.im ≠ 0 := by
  intro h
  have e : A.ζ = (A.ζ.re : ℂ) := Complex.ext rfl (by simp [h])
  have h1 := A.hζ1
  rw [e, aeval_ofReal] at h1
  exact A.hP1r _ (by exact_mod_cast h1)

theorem AffRelData.aff_ne {σ : ℝ → ℝ} (A : AffRelData σ) {τ : ℝ} (hτ : τ ≠ 0) {w : ℂ}
    (hw : w.im ≠ 0) : ((A.a * τ : ℝ) : ℂ) * w + ((A.b : ℝ) : ℂ) ≠ 0 := by
  intro h
  by_cases ha : A.a = 0
  · have hb : A.b ≠ 0 := by
      intro hb
      apply A.hP2
      rw [A.haff, ha, hb]
      simp
    rw [ha] at h
    simp at h
    exact hb h
  · have him := congrArg Complex.im h
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero,
      Complex.zero_im] at him
    exact mul_ne_zero (mul_ne_zero ha hτ) hw him

/-- No quotient of two scales moves the zero `ζ` of `Q` to a zero of `Q`. -/
def RatioQ (Q : ℝ[X]) (ζ : ℂ) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ k < m, ∀ k' < m, k ≠ k' → aeval ((s k' : ℂ) * (ζ / (s k : ℂ))) Q ≠ 0

theorem ratioQ_step {Q : ℝ[X]} {ζ : ℂ} (hQ0 : Q.eval 0 ≠ 0) (hζ : aeval ζ Q = 0) (m : ℕ)
    (s : ℕ → ℝ) (hs0 : ∀ k, s k ≠ 0) (hR : RatioQ Q ζ m s) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), RatioQ Q ζ (m + 1) (fun k => if k = m then t else s k) := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    have e : aeval (0 : ℂ) Q = ((Q.eval 0 : ℝ) : ℂ) := by
      have := aeval_ofReal Q 0
      simpa using this
    rw [e] at hζ
    exact hQ0 (by exact_mod_cast hζ)
  have hr1 : ∀ k < m, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), aeval ((t : ℂ) * (ζ / (s k : ℂ))) Q ≠ 0 := by
    intro k _
    have hc : Continuous (fun t : ℝ => aeval ((t : ℂ) * (ζ / (s k : ℂ))) Q) :=
      (Polynomial.continuous_aeval Q).comp (by fun_prop)
    have h0 : aeval (((0 : ℝ) : ℂ) * (ζ / (s k : ℂ))) Q ≠ 0 := by
      have e : ((0 : ℝ) : ℂ) * (ζ / (s k : ℂ)) = ((0 : ℝ) : ℂ) := by simp
      rw [e, aeval_ofReal]
      exact_mod_cast hQ0
    exact (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  have hdeg : 0 < (Q.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map]
    by_contra hcon
    have hC := eq_C_of_degree_le_zero (not_lt.mp hcon)
    have h1 := hζ
    rw [hC, aeval_C] at h1
    have h2 := hQ0
    rw [hC, eval_C] at h2
    exact h2 (by simpa using h1)
  have hr2 : ∀ k < m, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), aeval ((s k : ℂ) * (ζ / (t : ℂ))) Q ≠ 0 := by
    intro k _
    have hne : (s k : ℂ) * ζ ≠ 0 := mul_ne_zero (by exact_mod_cast hs0 k) hζ0
    have ht1 : Tendsto (fun t : ℝ => ‖(s k : ℂ) * (ζ / (t : ℂ))‖) (𝓝[≠] (0 : ℝ)) atTop := by
      have h1 : Tendsto (fun t : ℝ => ‖(s k : ℂ) * ζ‖ * ‖t⁻¹‖) (𝓝[≠] (0 : ℝ)) atTop :=
        tendsto_norm_inv_nhdsNE_zero_atTop.const_mul_atTop (norm_pos_iff.mpr hne)
      refine h1.congr fun t => ?_
      rw [← mul_div_assoc, norm_div, norm_inv, Complex.norm_real, div_eq_mul_inv]
    have ht2 := (Q.map (algebraMap ℝ ℂ)).tendsto_norm_atTop hdeg ht1
    filter_upwards [ht2.eventually_gt_atTop 0] with t ht
    intro h
    rw [aeval_def, eval₂_eq_eval_map] at h
    rw [h, norm_zero] at ht
    exact lt_irrefl _ ht
  have hr1' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ k < m, aeval ((t : ℂ) * (ζ / (s k : ℂ))) Q ≠ 0 := by
    have := (eventually_all_finset (range m)).mpr (fun k hk => hr1 k (mem_range.mp hk))
    filter_upwards [this] with t ht k hk using ht k (mem_range.mpr hk)
  have hr2' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ k < m, aeval ((s k : ℂ) * (ζ / (t : ℂ))) Q ≠ 0 := by
    have := (eventually_all_finset (range m)).mpr (fun k hk => hr2 k (mem_range.mp hk))
    filter_upwards [this] with t ht k hk using ht k (mem_range.mpr hk)
  filter_upwards [hr1', hr2'] with t h1 h2
  intro k hk k' hk' hkk'
  show aeval (((if k' = m then t else s k' : ℝ) : ℂ)
    * (ζ / ((if k = m then t else s k : ℝ) : ℂ))) Q ≠ 0
  by_cases e1 : k = m
  · have e2 : k' ≠ m := fun h => hkk' (e1.trans h.symm)
    rw [if_pos e1, if_neg e2]
    exact h2 k' (by omega)
  · by_cases e2 : k' = m
    · rw [if_neg e1, if_pos e2]
      exact h1 k (by omega)
    · rw [if_neg e1, if_neg e2]
      exact hR k (by omega) k' (by omega) hkk'

/-- **Separation for one layer** when `R` is affine and `q` has a pole: equation (3) gives
`v_k = c_k (b + a s_k g)`, and the part without `σ`, evaluated at the points `ζ/s_k`, gives
`c_k = 0`. -/
theorem sep_aff {σ : ℝ → ℝ} (A : AffRelData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (hVAn : V ≤ An (Set.Icc (0 : ℝ) 1))
    (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ}
    {s : ℕ → ℝ} (hs0 : ∀ k, s k ≠ 0) {δ : ℕ} (h0δ : A.P0.natDegree ≤ δ)
    (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    (hLI : LI1 σ g (powSpace g V ((m + 1) * δ)) m s) (hR : RatioQ A.P1 A.ζ m s)
    (hInv : Inv2 g V ((m + 1) * δ + 1)) :
    Sep σ g V m s := by
  refine ⟨hs0, fun c0 c v hv hrel => ?_⟩
  obtain ⟨F, S, hdet, h1F, hVF, hPG⟩ := hInv
  obtain ⟨x0, hx0⟩ := hdet.nonempty
  have hSI := hdet.1
  obtain ⟨he0z, ω, μ, hkey⟩ :=
    sep_core A.toRelCore h1V hs0 h0δ h1δ h2δ hLI hSI h1F hVF hPG hv hrel
  have hmδ : (m + 1) * δ = m * δ + δ := by ring
  have hsclP2 : ∀ k, scl A.P2 (s k) = (C (A.a * s k) * X + C A.b) * scl A.P1 (s k) := by
    intro k
    refine Polynomial.funext fun z => ?_
    have h := congrArg (eval (s k * z)) A.haff
    simp only [eval_mul, eval_add, eval_C, eval_X] at h
    simp only [eval_scl, eval_mul, eval_add, eval_C, eval_X]
    linear_combination h
  -- `v_k = c_k (b + a s_k g)`
  have hvform : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = c k * (A.b + A.a * s k * g x) := by
    intro k hk
    have hS : ∀ x ∈ S, v k x - c k * (A.b + A.a * s k * g x) = 0 := by
      intro x hx
      obtain ⟨hvk, hid⟩ := hkey k hk x hx
      rw [hsclP2 k, ← mul_assoc] at hid
      have h2 := mul_right_cancel₀ (scl_ne_zero A.hP1 (hs0 k)) hid
      have hω : c k * A.b = ω k x := by
        have := congrArg (fun p : ℝ[X] => p.coeff 0) h2
        simp at this
        linarith
      have hμ : c k * (A.a * s k) = μ k x := by
        have := congrArg (fun p : ℝ[X] => p.coeff 1) h2
        simp at this
        linarith
      rw [hvk, ← hω, ← hμ]
      ring
    have hu : (fun x => v k x - c k * (A.b + A.a * s k * g x)) ∈ An (Set.Icc (0 : ℝ) 1) := by
      have e : (fun x => v k x - c k * (A.b + A.a * s k * g x))
          = v k - c k • ((fun _ : ℝ => A.b) + (A.a * s k) • g) := by
        funext x
        simp
        ring
      rw [e]
      exact (An _).sub_mem (hVAn (hv k hk)) ((An _).smul_mem _
        ((An _).add_mem (fun _ _ => analyticAt_const) ((An _).smul_mem _ hg)))
    intro x hx
    have := hdet.2 _ hu hS x hx
    linarith
  -- the polynomial identity without `σ`
  have hcard : ∀ k, ((range m).erase k).card * δ ≤ m * δ := fun k =>
    Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (Finset.card_range m).le)
  have hT : C c0 * (∏ k ∈ range m, scl A.P2 (s k))
      - ∑ k ∈ range m, C (c k) * ((C (A.a * s k) * X + C A.b)
        * ((∏ j ∈ (range m).erase k, scl A.P2 (s j)) * scl A.P0 (s k))) = 0 := by
    refine const_poly_zero_of_PGS hPG h1F ⟨x0, hx0⟩ _ ?_ (fun x hx => ?_)
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_scl_le _ _ _ h2δ).trans ?_)
        rw [Finset.card_range]
        omega
      · refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 : (C (A.a * s k) * X + C A.b : ℝ[X]).natDegree ≤ 1 :=
          natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
            ((natDegree_C _).le.trans (Nat.zero_le _))
        have h2 := natDegree_mul_le (p := ∏ j ∈ (range m).erase k, scl A.P2 (s j))
          (q := scl A.P0 (s k))
        have h3 := (natDegree_prod_scl_le A.P2 s ((range m).erase k) h2δ).trans (hcard k)
        have h4 := (natDegree_scl_le A.P0 (s k)).trans h0δ
        omega
    · have h1 := he0z x (hSI hx)
      have h2 : ∑ k ∈ range m, -(((∏ j ∈ (range m).erase k, scl A.P2 (s j))
            * scl A.P0 (s k)).eval (g x) * v k x)
          = -∑ k ∈ range m, c k * ((A.a * s k * g x + A.b)
            * ((∏ j ∈ (range m).erase k, scl A.P2 (s j)) * scl A.P0 (s k)).eval (g x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hvform k (mem_range.mp hk) x (hSI hx)]
        ring
      rw [h2] at h1
      simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_add, eval_X]
      simp only [eval_mul] at h1
      linarith
  -- evaluation at `ζ / s_k`
  have hP2ζ : aeval A.ζ A.P2 = 0 := by
    rw [A.haff, map_mul, A.hζ1, mul_zero]
  have hck : ∀ k < m, c k = 0 := by
    intro k hk
    have hsk : (s k : ℂ) ≠ 0 := by exact_mod_cast hs0 k
    have himk : (A.ζ / (s k : ℂ)).im ≠ 0 := by
      rw [Complex.div_ofReal_im]
      exact div_ne_zero A.im_ne (hs0 k)
    have hQk : aeval (A.ζ / (s k : ℂ)) (scl A.P2 (s k)) = 0 := by
      rw [aeval_scl, mul_div_cancel₀ _ hsk]
      exact hP2ζ
    have hPp : aeval (A.ζ / (s k : ℂ)) (∏ i ∈ range m, scl A.P2 (s i)) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (mem_range.mpr hk) hQk
    have hΨj : ∀ j, j ≠ k →
        aeval (A.ζ / (s k : ℂ)) (∏ i ∈ (range m).erase j, scl A.P2 (s i)) = 0 := by
      intro j hjk
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, mem_range.mpr hk⟩) hQk
    have hΨk : aeval (A.ζ / (s k : ℂ)) (∏ i ∈ (range m).erase k, scl A.P2 (s i)) ≠ 0 := by
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [aeval_scl, A.haff, map_mul]
      refine mul_ne_zero ?_ (hR k hk j (mem_range.mp (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj).symm)
      have e : aeval ((s j : ℂ) * (A.ζ / (s k : ℂ))) (C A.a * X + C A.b : ℝ[X])
          = ((A.a * s j : ℝ) : ℂ) * (A.ζ / (s k : ℂ)) + ((A.b : ℝ) : ℂ) := by
        simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
        push_cast
        ring
      rw [e]
      exact A.aff_ne (hs0 j) himk
    have hP0 : aeval (A.ζ / (s k : ℂ)) (scl A.P0 (s k)) ≠ 0 := by
      rw [aeval_scl, mul_div_cancel₀ _ hsk]
      exact A.hζ0
    have h1 := congrArg (aeval (A.ζ / (s k : ℂ))) hT
    simp only [map_sub, map_mul, map_sum, map_add, aeval_C, aeval_X, hPp, mul_zero, zero_sub,
      map_zero, Complex.coe_algebraMap] at h1
    rw [Finset.sum_eq_single k (fun j _ hjk => by rw [hΨj j hjk]; simp)
      (fun hk' => absurd (mem_range.mpr hk) hk')] at h1
    have h3 := neg_eq_zero.mp h1
    rcases mul_eq_zero.mp h3 with h | h
    · exact_mod_cast h
    · have hL := A.aff_ne (hs0 k) himk
      rw [Complex.ofReal_mul] at hL
      exact absurd h (mul_ne_zero hL (mul_ne_zero hΨk hP0))
  have hvz : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0 := by
    intro k hk x hx
    rw [hvform k hk x hx, hck k hk, zero_mul]
  refine ⟨?_, hck, hvz⟩
  have hmδ' : (range m).card * δ ≤ (m + 1) * δ + 1 := by
    rw [Finset.card_range]
    omega
  have hp := const_poly_zero_of_PGS hPG h1F ⟨x0, hx0⟩
    (C c0 * ∏ k ∈ range m, scl A.P2 (s k))
    ((natDegree_C_mul_le _ _).trans ((natDegree_prod_scl_le _ _ _ h2δ).trans hmδ'))
    (fun x hx => by
      have h1 := he0z x (hSI hx)
      rw [Finset.sum_eq_zero (fun k hk => by
        rw [hvz k (mem_range.mp hk) x (hSI hx), mul_zero, neg_zero]), add_zero] at h1
      rw [eval_mul, eval_C]
      exact h1)
  exact C_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun j _ => scl_ne_zero A.hP2 (hs0 j)))

/-- **One layer** when `R` is affine and `q` has a pole. -/
theorem aff_step {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : AffRelData σ) {δ : ℕ}
    (h0δ : A.P0.natDegree ≤ δ) (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hG : Good g V) {m : ℕ} (hm : 0 < m) (N : ℕ)
    (hInv : Inv2 g V ((m + 1) * δ + 1)) :
    ∃ t : ℕ → ℝ, Sep σ g V m t ∧ Inv2 (nextLT σ (g, V) t m).1 (nextLT σ (g, V) t m).2 N := by
  obtain ⟨t, ht0, hLI, hR, hInv'⟩ := core_step hσ A.toRelCore h0δ h1δ h2δ hG hm N hInv
    (RatioQ A.P1 A.ζ) (fun k hk => by omega)
    (fun m s hs0 hR => ratioQ_step (A.hP1r 0) A.hζ1 m s hs0 hR)
  exact ⟨t, sep_aff A hG.1 hG.2.2.2.1 hG.2.2.2.2 ht0 h0δ h1δ h2δ hLI hR hInv, hInv'⟩

end Dilation

open _root_.ConservationLaws.Dilation in
/-- **Full Lie rank for a transcendental `σ` with `(a z + b) σ' + σ = -P₀/P₁` not a
polynomial** (Section `an-dilation` of `c2-analytic.tex`, equation (3) and "If `q` is not a
Laurent polynomial …"), for every architecture `(1, d_1, …, d_{h-1}, d_h)` with scalar input,
with biases (`wb = True`) or without (`wb = False`). -/
theorem AnalyticStatement.fullRankScalar_of_affRelData {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : AffRelData σ) (wb : Prop) :
    AnalyticStatement.FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  obtain ⟨s, hS⟩ := exists_seq hσ (dn_pos hd)
    (fun n p => Inv2 p.1 p.2
      ((dn d (n + 1) + 1) * (max A.P0.natDegree (max A.P1.natDegree A.P2.natDegree)) + 1))
    (inv2_zero _)
    (fun n p hp hJ => aff_step hσ A (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      hp (dn_pos hd _) _ hJ)
  exact fullRank_of_sep hσ hd hd0 (by omega) hS

end ConservationLaws
