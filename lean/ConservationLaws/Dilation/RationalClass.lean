/-
Rational activations (Section `an-retained` of `c2-analytic.tex`, "Nonpolynomial rational `σ`
without real poles"): full Lie rank, with and without biases.
-/
import ConservationLaws.Dilation.RationalSep
import ConservationLaws.Dilation.RatRelClass

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

variable {σ : ℝ → ℝ}

theorem RatData.cont_deriv (D : RatData σ) : Continuous (deriv σ) := by
  have e : deriv σ = fun z => D.N.eval z / D.B.eval z ^ 2 :=
    funext fun z => (D.hasDeriv z).deriv
  rw [e]
  exact D.N.continuous.div (D.B.continuous.pow 2) fun z => pow_ne_zero 2 (D.hB z)

/-- The identities of `key_field` at a real point. -/
theorem RatData.key_real (D : RatData σ) (P Q : ℝ[X]) (m : ℕ) (y : ℝ) (hq : Q.eval y ≠ 0) :
    (D.Qn P Q m).eval y ≠ 0 ∧
    (∀ k < m, (D.Pk P Q m k).eval y / (D.Qn P Q m).eval y
      = σ (D.sc k * P.eval y / Q.eval y)) ∧
    (∀ k < m, ∀ W : ℝ[X], (D.Wk P Q m k W).eval y / (D.Qn P Q m).eval y ^ 2
      = deriv σ (D.sc k * P.eval y / Q.eval y) * (W.eval y / Q.eval y ^ 2)) := by
  have hid : ∀ r : ℝ, algebraMap ℝ ℝ r = r := fun r => rfl
  have hq' : aeval y Q ≠ 0 := by
    rw [coe_aeval_eq_eval]
    exact hq
  obtain ⟨a1, a2, a3⟩ := D.key_field P Q m y hq' (fun k _ => by
    rw [coe_aeval_eq_eval]
    exact D.hB _)
  simp only [coe_aeval_eq_eval, hid] at a1 a2 a3
  refine ⟨a1, fun k hk => ?_, fun k hk W => ?_⟩
  · rw [a2 k hk, D.hσ]
  · rw [a3 k hk W, (D.hasDeriv _).deriv]

/-- **Separating the neurons of one layer, rational `σ`.** -/
theorem sep_rat (D : RatData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hI : RInv g V)
    (m : ℕ) : Sep σ g V m D.sc := by
  obtain ⟨hgc, hgn, P, Q, hnc, -, hY, hg, hV⟩ := hI
  refine ⟨fun k => (D.sc_pos k).ne', fun c0 c v hv hrel => ?_⟩
  have hWex : ∀ k, ∃ W : ℝ[X], k < m →
      ((∃ M : ℝ, ∀ᶠ y in atTop, |W.eval y / Q.eval y ^ 2| ≤ M) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = W.eval (yco x) / Q.eval (yco x) ^ 2) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨W, hW⟩ := hV (hv k hk)
      exact ⟨W, fun _ => hW⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose W hW using hWex
  have hXi : C c0 * D.Qn P Q m ^ 2 + ∑ k ∈ range m,
      (C (c k) * D.Pk P Q m k * D.Qn P Q m + D.Wk P Q m k (W k)) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ ((Set.Icc_infinite (zero_lt_one' ℝ)).image yco_injOn)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hQn, hPk, hWk⟩ := D.key_real P Q m (yco x) (hY x hx)
    have hrx := hrel x hx
    have hterm : ∀ k ∈ range m,
        eval (yco x) (C (c k) * D.Pk P Q m k * D.Qn P Q m + D.Wk P Q m k (W k))
        = eval (yco x) (D.Qn P Q m) ^ 2
          * (c k * σ (D.sc k * g x) + v k x * deriv σ (D.sc k * g x)) := by
      intro k hk
      have hk' := mem_range.mp hk
      have e1 := hPk k hk'
      have e2 := hWk k hk' (W k)
      rw [div_eq_iff hQn] at e1
      rw [div_eq_iff (pow_ne_zero 2 hQn)] at e2
      have hz : D.sc k * g x = D.sc k * eval (yco x) P / eval (yco x) Q := by
        rw [hg x hx, mul_div_assoc]
      rw [eval_add, eval_mul, eval_mul, eval_C, e1, e2, hz, (hW k hk').2 x hx]
      ring
    show eval (yco x) _ = 0
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_finsetSum, sum_congr rfl hterm, ← mul_sum,
      mul_comm c0, ← mul_add, hrx, mul_zero]
  have hPsi : ∀ y : ℂ, aeval y Q ≠ 0 → (∀ j < m, aeval (D.zc P Q j y) D.B ≠ 0) →
      algebraMap ℝ ℂ c0 + ∑ j ∈ range m,
        (algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2)) = 0 := by
    intro y hq hB
    obtain ⟨hQn, hPk, hWk⟩ := D.key_field P Q m y hq hB
    have h1 := congrArg (aeval y) hXi
    rw [map_add, map_mul, map_pow, aeval_C, map_sum, map_zero] at h1
    have hterm : ∀ k ∈ range m,
        aeval y (C (c k) * D.Pk P Q m k * D.Qn P Q m + D.Wk P Q m k (W k))
        = aeval y (D.Qn P Q m) ^ 2
          * (algebraMap ℝ ℂ (c k) * (aeval (D.zc P Q k y) D.A / aeval (D.zc P Q k y) D.B)
            + aeval (D.zc P Q k y) D.N / aeval (D.zc P Q k y) D.B ^ 2
              * (aeval y (W k) / aeval y Q ^ 2)) := by
      intro k hk
      have hk' := mem_range.mp hk
      have e1 := hPk k hk'
      have e2 := hWk k hk' (W k)
      rw [div_eq_iff hQn] at e1
      rw [div_eq_iff (pow_ne_zero 2 hQn)] at e2
      rw [map_add, map_mul, map_mul, aeval_C, e1, e2]
      unfold RatData.zc
      ring
    rw [sum_congr rfl hterm, ← mul_sum, mul_comm (algebraMap ℝ ℂ c0), ← mul_add] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hQn)
  have hcore : ∀ k < m, c k = 0 ∧ W k = 0 := fun k hk =>
    sep_rat_core D hgc hgn hnc hY hg hPsi hk (hW k hk).1
  have hc : ∀ k < m, c k = 0 := fun k hk => (hcore k hk).1
  have hv0 : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0 := fun k hk x hx => by
    rw [(hW k hk).2 x hx, (hcore k hk).2]
    simp
  refine ⟨?_, hc, hv0⟩
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 := hrel 0 h01
  rw [sum_eq_zero (fun k hk => by
    rw [hc k (mem_range.mp hk), hv0 k (mem_range.mp hk) 0 h01]
    ring), add_zero] at h0
  exact h0

/-- The space of the variations of the next layer: `1`, the functions `σ(t_k g)` and the
products `σ'(t_k g) v`, `v ∈ V`. -/
noncomputable def minSpace (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (t : ℕ → ℝ)
    (m : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔ ⨆ k : Fin m,
    (Submodule.span ℝ {fun x => σ (t k * g x)}
      ⊔ V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (t k * g x))))

theorem abs_div_self_le (a : ℝ) : |a / a| ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · rw [div_self h, abs_one]

/-- The poles of the next layer: its numerator and denominator have no common zero. -/
theorem nc_next (D : RatData σ) {P Q : ℝ[X]} (hnc : ∀ y : ℂ, aeval y P ≠ 0 ∨ aeval y Q ≠ 0)
    {m : ℕ} (hm : 0 < m) (y : ℂ) :
    aeval y (∑ k ∈ range m, D.Pk P Q m k) ≠ 0 ∨ aeval y (D.Qn P Q m) ≠ 0 := by
  have hB0 : D.B ≠ 0 := fun h => D.hdeg (by rw [h, natDegree_zero])
  have hPk : ∀ k, aeval y (D.Pk P Q m k) = aeval y (D.Ak P Q k)
      * aeval y Q ^ (D.B.natDegree - D.A.natDegree)
      * ∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j) := fun k => by
    rw [RatData.Pk, map_mul, map_mul, map_pow, map_prod]
  by_cases hq : aeval y Q = 0
  · have hp : aeval y P ≠ 0 := (hnc y).resolve_right (not_not.mpr hq)
    have hX : ∀ k, algebraMap ℝ ℂ (D.sc k) * aeval y P ≠ 0 := fun k =>
      mul_ne_zero (by simpa using (D.sc_pos k).ne') hp
    have hlB : algebraMap ℝ ℂ (D.B.coeff D.B.natDegree) ≠ 0 := by
      simpa using leadingCoeff_ne_zero.mpr hB0
    have hBk : ∀ k, aeval y (D.Bk P Q k) = algebraMap ℝ ℂ (D.B.coeff D.B.natDegree)
        * (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ D.B.natDegree := fun k => by
      rw [RatData.Bk, aeval_hom_root _ _ _ _ _ hq]
      simp only [map_mul, aeval_C]
    have hAk : ∀ k, aeval y (D.Ak P Q k) = algebraMap ℝ ℂ (D.A.coeff D.A.natDegree)
        * (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ D.A.natDegree := fun k => by
      rw [RatData.Ak, aeval_hom_root _ _ _ _ _ hq]
      simp only [map_mul, aeval_C]
    have hBne : ∀ k, aeval y (D.Bk P Q k) ≠ 0 := fun k => by
      rw [hBk]
      exact mul_ne_zero hlB (pow_ne_zero _ (hX k))
    by_cases hab : D.A.natDegree ≤ D.B.natDegree
    · right
      rw [RatData.Qn, map_mul, map_pow, map_prod, Nat.sub_eq_zero_of_le hab, pow_zero, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hBne j
    · left
      push Not at hab
      have hA0 : D.A ≠ 0 := fun h => by
        rw [h, natDegree_zero] at hab
        omega
      have hlA : algebraMap ℝ ℂ (D.A.coeff D.A.natDegree) ≠ 0 := by
        simpa using leadingCoeff_ne_zero.mpr hA0
      have hterm : ∀ k ∈ range m, algebraMap ℝ ℂ (D.B.coeff D.B.natDegree)
          * aeval y (D.Pk P Q m k)
          = algebraMap ℝ ℂ (D.A.coeff D.A.natDegree)
            * (∏ j ∈ range m, aeval y (D.Bk P Q j))
            * (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ (D.A.natDegree - D.B.natDegree) := by
        intro k hk
        have hpow : (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ D.A.natDegree
            = (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ (D.A.natDegree - D.B.natDegree)
              * (algebraMap ℝ ℂ (D.sc k) * aeval y P) ^ D.B.natDegree := by
          rw [← pow_add]
          congr 1
          omega
        rw [hPk, hAk, Nat.sub_eq_zero_of_le hab.le, pow_zero,
          ← Finset.mul_prod_erase (range m) (fun j => aeval y (D.Bk P Q j)) hk, hBk k, hpow]
        ring
      intro h0
      have hsum : algebraMap ℝ ℂ (D.A.coeff D.A.natDegree)
          * (∏ j ∈ range m, aeval y (D.Bk P Q j))
          * ∑ k ∈ range m, (algebraMap ℝ ℂ (D.sc k) * aeval y P)
            ^ (D.A.natDegree - D.B.natDegree) = 0 := by
        rw [mul_sum, ← sum_congr rfl hterm, ← mul_sum, ← map_sum, h0, mul_zero]
      have hs : ∑ k ∈ range m, (algebraMap ℝ ℂ (D.sc k) * aeval y P)
          ^ (D.A.natDegree - D.B.natDegree)
          = algebraMap ℝ ℂ (∑ k ∈ range m, D.sc k ^ (D.A.natDegree - D.B.natDegree))
            * aeval y P ^ (D.A.natDegree - D.B.natDegree) := by
        rw [map_sum, sum_mul]
        exact sum_congr rfl fun k _ => by rw [mul_pow, map_pow]
      have hpos : 0 < ∑ k ∈ range m, D.sc k ^ (D.A.natDegree - D.B.natDegree) :=
        sum_pos (fun k _ => pow_pos (D.sc_pos k) _) ⟨0, mem_range.mpr hm⟩
      rw [hs] at hsum
      refine mul_ne_zero (mul_ne_zero hlA (Finset.prod_ne_zero_iff.mpr fun j _ => hBne j))
        (mul_ne_zero ?_ (pow_ne_zero _ hp)) hsum
      exact (map_ne_zero (algebraMap ℝ ℂ)).mpr hpos.ne'
  · have hBk : ∀ k, aeval y (D.Bk P Q k) = aeval y Q ^ D.B.natDegree
        * aeval (D.zc P Q k y) D.B := fun k => by
      rw [RatData.Bk, aeval_hom _ le_rfl _ _ _ hq]
      simp only [map_mul, aeval_C, RatData.zc]
    have hAk : ∀ k, aeval y (D.Ak P Q k) = aeval y Q ^ D.A.natDegree
        * aeval (D.zc P Q k y) D.A := fun k => by
      rw [RatData.Ak, aeval_hom _ le_rfl _ _ _ hq]
      simp only [map_mul, aeval_C, RatData.zc]
    by_cases hall : ∀ k < m, aeval (D.zc P Q k y) D.B ≠ 0
    · exact Or.inr (D.key_field P Q m y hq hall).1
    · left
      push Not at hall
      obtain ⟨k, hk, hBz⟩ := hall
      have hzcw : ∀ j, D.zc P Q j y
          = algebraMap ℝ ℂ (D.sc j) * (aeval y P / aeval y Q) := fun j => by
        unfold RatData.zc
        rw [mul_div_assoc]
      have hk0 : aeval y (D.Bk P Q k) = 0 := by rw [hBk, hBz, mul_zero]
      rw [map_sum, Finset.sum_eq_single k]
      · rw [hPk, hAk]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) ?_) (pow_ne_zero _ hq))
          (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
        · exact (D.hnc _).resolve_right (not_not.mpr hBz)
        · rw [hBk]
          refine mul_ne_zero (pow_ne_zero _ hq) fun h => ?_
          exact D.g2 (mem_erase.mp hj).1 (aeval y P / aeval y Q) (by rw [← hzcw]; exact h)
            (by rw [← hzcw]; exact hBz)
      · intro i hi hik
        rw [hPk, Finset.prod_eq_zero (mem_erase.mpr ⟨fun h => hik h.symm, mem_range.mpr hk⟩) hk0,
          mul_zero]
      · intro h
        exact absurd (mem_range.mpr hk) h

/-- **The invariant passes to the next layer.** -/
theorem rinv_next (D : RatData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hI : RInv g V)
    {m : ℕ} (hm : 0 < m) (hsep : Sep σ g V m D.sc) :
    RInv (fun x => ∑ k ∈ range m, σ (D.sc k * g x)) (minSpace σ g V D.sc m) := by
  obtain ⟨hgc, hgn, P, Q, hnc, ⟨Mg, hMg⟩, hY, hg, hV⟩ := hI
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hQ0 : Q ≠ 0 := fun h => hY 0 h01 (by rw [h, eval_zero])
  have hσc := D.cont
  have hz : ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      D.sc k * g x = D.sc k * eval (yco x) P / eval (yco x) Q := fun k x hx => by
    rw [hg x hx, mul_div_assoc]
  -- bounds at infinity
  have hbσ : ∀ k, ∃ M : ℝ, ∀ᶠ y in atTop, |σ (D.sc k * P.eval y / Q.eval y)| ≤ M := by
    intro k
    obtain ⟨M', hM'⟩ := exists_bound_comp hσc (D.sc k * Mg)
    refine ⟨M', ?_⟩
    filter_upwards [hMg] with y hy
    refine hM' _ ?_
    rw [mul_div_assoc, abs_mul, abs_of_pos (D.sc_pos k)]
    exact mul_le_mul_of_nonneg_left hy (D.sc_pos k).le
  have hbσ' : ∀ k, ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ y in atTop, |deriv σ (D.sc k * P.eval y / Q.eval y)| ≤ M := by
    intro k
    obtain ⟨M', hM'⟩ := exists_bound_comp D.cont_deriv (D.sc k * Mg)
    refine ⟨|M'|, abs_nonneg _, ?_⟩
    filter_upwards [hMg] with y hy
    refine (hM' _ ?_).trans (le_abs_self _)
    rw [mul_div_assoc, abs_mul, abs_of_pos (D.sc_pos k)]
    exact mul_le_mul_of_nonneg_left hy (D.sc_pos k).le
  have hQev := eventually_eval_ne_zero hQ0
  refine ⟨?_, ?_, ∑ k ∈ range m, D.Pk P Q m k, D.Qn P Q m, fun y => nc_next D hnc hm y, ?_,
    fun x hx => (D.key_real P Q m (yco x) (hY x hx)).1, fun x hx => ?_, ?_⟩
  · exact continuousOn_finsetSum _ fun k _ =>
      hσc.comp_continuousOn (continuousOn_const.mul hgc)
  · rintro ⟨c, hc⟩
    have key := hsep.2 (-c) (fun _ => 1) (fun _ => 0) (fun _ _ => Submodule.zero_mem _)
      (fun x hx => by
        have h6 := hc x hx
        simp only at h6
        have e : ∑ k ∈ range m, ((fun _ : ℕ => (1 : ℝ)) k * σ (D.sc k * g x)
              + (fun _ : ℕ => (0 : ℝ → ℝ)) k x * deriv σ (D.sc k * g x)) = c := by
          rw [← h6]
          refine sum_congr rfl fun k _ => ?_
          simp only [Pi.zero_apply, zero_mul, add_zero, one_mul]
        rw [e]
        ring)
    exact one_ne_zero (key.2.1 0 hm)
  · choose Mk hMk using hbσ
    refine ⟨∑ k ∈ range m, Mk k, ?_⟩
    have hall : ∀ᶠ y in atTop, ∀ k ∈ range m, |σ (D.sc k * P.eval y / Q.eval y)| ≤ Mk k :=
      (eventually_all_finset _).mpr fun k _ => hMk k
    filter_upwards [hall, hQev] with y hy hq
    obtain ⟨hQn, hPk, -⟩ := D.key_real P Q m y hq
    rw [eval_finsetSum, sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [hPk k (mem_range.mp hk)]
    exact hy k hk
  · obtain ⟨hQn, hPk, -⟩ := D.key_real P Q m (yco x) (hY x hx)
    rw [eval_finsetSum, sum_div]
    refine sum_congr rfl fun k hk => ?_
    rw [hPk k (mem_range.mp hk), hz k x hx]
  · refine sup_le ?_ (iSup_le fun k => sup_le ?_ ?_)
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      refine ⟨D.Qn P Q m ^ 2, ⟨1, Eventually.of_forall fun y => ?_⟩, fun x hx => ?_⟩
      · rw [eval_pow]
        exact abs_div_self_le _
      · rw [eval_pow, div_self (pow_ne_zero 2 (D.key_real P Q m (yco x) (hY x hx)).1)]
    · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      obtain ⟨M, hM⟩ := hbσ k
      refine ⟨D.Pk P Q m k * D.Qn P Q m, ⟨M, ?_⟩, fun x hx => ?_⟩
      · filter_upwards [hM, hQev] with y hy hq
        obtain ⟨hQn, hPk, -⟩ := D.key_real P Q m y hq
        rw [eval_mul, pow_two, mul_div_mul_right _ _ hQn, hPk k k.2]
        exact hy
      · obtain ⟨hQn, hPk, -⟩ := D.key_real P Q m (yco x) (hY x hx)
        show σ (D.sc k * g x) = _
        rw [eval_mul, pow_two, mul_div_mul_right _ _ hQn, hPk k k.2, hz k x hx]
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨W, ⟨Mw, hMw⟩, hW⟩ := hV hv
      obtain ⟨M, hM0, hM⟩ := hbσ' k
      refine ⟨D.Wk P Q m k W, ⟨M * Mw, ?_⟩, fun x hx => ?_⟩
      · filter_upwards [hM, hMw, hQev] with y hy hw hq
        obtain ⟨hQn, -, hWk⟩ := D.key_real P Q m y hq
        rw [hWk k k.2 W, abs_mul]
        exact mul_le_mul hy hw (abs_nonneg _) hM0
      · obtain ⟨hQn, -, hWk⟩ := D.key_real P Q m (yco x) (hY x hx)
        show deriv σ (D.sc k * g x) * v x = _
        rw [hWk k k.2 W, ← hz k x hx, ← hW x hx]

/-- The invariant for the first layer: `g = x = (1 - y)/y`, variations `1, x`. -/
theorem rinv_zero :
    RInv (fun x : ℝ => x) (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}) := by
  have hyco : ∀ x ∈ Set.Icc (0 : ℝ) 1, yco x ≠ 0 := fun x hx => by
    unfold yco
    exact one_div_ne_zero (ne_of_gt (by linarith [hx.1]))
  have hx1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, x = (1 - yco x) / yco x := fun x hx => by
    have h1 : x + 1 ≠ 0 := ne_of_gt (by linarith [hx.1])
    unfold yco
    field_simp
    ring
  refine ⟨continuousOn_id, ?_, 1 - X, X, fun y => ?_, ⟨2, ?_⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    simp only at h0 h1
    linarith
  · by_cases hy : y = 0
    · left
      simp [hy]
    · right
      simpa using hy
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    simp only [eval_sub, eval_one, eval_X]
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hy0]
      linarith
    · rw [div_le_iff₀ hy0]
      linarith
  · simpa using hyco x hx
  · simp only [eval_sub, eval_one, eval_X]
    exact hx1 x hx
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · refine ⟨X ^ 2, ⟨1, Eventually.of_forall fun y => ?_⟩, fun x hx => ?_⟩
      · simp only [eval_pow, eval_X]
        exact abs_div_self_le _
      · simp only [eval_pow, eval_X]
        rw [div_self (pow_ne_zero 2 (hyco x hx))]
    · refine ⟨(1 - X) * X, ⟨2, ?_⟩, fun x hx => ?_⟩
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
        have hy0 : 0 < y := by linarith
        simp only [eval_mul, eval_sub, eval_one, eval_X]
        rw [pow_two, mul_div_mul_right _ _ hy0.ne', abs_le]
        constructor
        · rw [le_div_iff₀ hy0]
          linarith
        · rw [div_le_iff₀ hy0]
          linarith
      · simp only [eval_mul, eval_sub, eval_one, eval_X]
        rw [pow_two, mul_div_mul_right _ _ (hyco x hx)]
        exact hx1 x hx

/-- The spaces of the variations for the widths `dn` and the scales `s`. -/
noncomputable def Vr (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) : ℕ → Submodule ℝ (ℝ → ℝ)
  | 0 => Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}
  | n + 1 => minSpace σ (LT σ dn s n).1 (Vr σ dn s n) (s n) (dn (n + 1))

end Dilation

open _root_.ConservationLaws.Dilation Polynomial in
/-- **Full Lie rank for a rational activation `A/B` in lowest terms, without real poles and
not a polynomial** (Section `an-retained` of `c2-analytic.tex`, "Nonpolynomial rational `σ`
without real poles"), for every architecture `(1, d_1, …, d_{h-1}, d_h)` with scalar input,
with biases (`wb = True`) or without (`wb = False`). The tangent kernel is zero at the parameter
`Dilation.θ0` with the scales `Λ^k` in every layer. -/
theorem AnalyticStatement.fullRankScalar_of_ratData {σ : ℝ → ℝ} (D : RatData σ) (wb : Prop) :
    FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  have hinv : ∀ n, RInv (Dilation.LT σ (dn d) (fun _ => D.sc) n).1
      (Vr σ (dn d) (fun _ => D.sc) n) := by
    intro n
    induction n with
    | zero => exact rinv_zero
    | succ n ih => exact rinv_next D ih (dn_pos hd (n + 1)) (sep_rat D ih _)
  refine fullRank_of_varSpaces (Vs := Vr σ (dn d) (fun _ => D.sc)) D.analytic hd hd0
    (by omega) ⟨?_, ?_, fun n => ?_, fun n k hk => ?_, fun n k hk v hv => ?_,
      fun n => sep_rat D (hinv n) _⟩
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)
  · exact (le_sup_left : _ ≤ minSpace σ _ _ _ _) (Submodule.subset_span rfl)
  · refine (le_sup_right : _ ≤ minSpace σ _ _ _ _) ?_
    refine (le_iSup (fun k : Fin (dn d (n + 1)) =>
      (Submodule.span ℝ {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)}
        ⊔ (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
          (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)))))
      ⟨k, hk⟩) ?_
    exact le_sup_left (a := Submodule.span ℝ
      {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)})
      (Submodule.subset_span rfl)
  · refine (le_sup_right : _ ≤ minSpace σ _ _ _ _) ?_
    refine (le_iSup (fun k : Fin (dn d (n + 1)) =>
      (Submodule.span ℝ {fun x => σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)}
        ⊔ (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
          (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)))))
      ⟨k, hk⟩) ?_
    exact le_sup_right (b := (Vr σ (dn d) (fun _ => D.sc) n).map (LinearMap.mulLeft ℝ
      (fun x => deriv σ (D.sc k * (Dilation.LT σ (dn d) (fun _ => D.sc) n).1 x)))) ⟨v, hv, rfl⟩

namespace Dilation

open scoped Classical
open Polynomial Finset

/-- The data of a rational activation which is not a polynomial. -/
theorem exists_ratData {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) : Nonempty (RatData σ) := by
  obtain ⟨P, Q, hQ, rfl⟩ := hr
  have hcont : Continuous fun z : ℝ => P.eval z / Q.eval z := P.continuous.div Q.continuous hQ
  have hQ0 : Q ≠ 0 := fun h => hQ 0 (by rw [h, eval_zero])
  obtain ⟨a, b, x, y, hbez, ha, hf⟩ := ratio_normal hcont hQ0
    (fun z => mul_div_cancel₀ _ (hQ z))
  have hnc : ∀ z : ℂ, aeval z b ≠ 0 ∨ aeval z a ≠ 0 := by
    intro z
    by_contra hcon
    push Not at hcon
    have h1 := congrArg (aeval z) hbez
    simp only [map_add, map_mul, map_one, hcon.1, hcon.2, zero_mul, add_zero] at h1
    exact zero_ne_one h1
  have hdeg : a.natDegree ≠ 0 := by
    intro h0
    have hae : ∀ z, a.eval z = a.coeff 0 := fun z => by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      exact eval_C
    exact hp ⟨C (a.coeff 0)⁻¹ * b, funext fun z => by
      rw [hf z, hae, eval_mul, eval_C, div_eq_inv_mul]⟩
  have ha0 : a ≠ 0 := fun h => hdeg (by rw [h, natDegree_zero])
  have hne : a.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr ha0
  have hdeg' : 0 < (a.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map]
    exact natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg'
  obtain ⟨B₂, hB₂, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hne ζ
  have hpos : 0 < rootMultiplicity ζ (a.map (algebraMap ℝ ℂ)) :=
    (rootMultiplicity_pos hne).mpr hζ
  obtain ⟨κ', hκ⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hκ] at hB₂
  have hroot : ∀ ρ : ℂ, aeval ρ a = 0 → ρ ∈ (a.map (algebraMap ℝ ℂ)).roots.toFinset := by
    intro ρ h
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_cx]
    exact h
  obtain ⟨M, hM⟩ := (((a.map (algebraMap ℝ ℂ)).roots.toFinset
    ×ˢ (a.map (algebraMap ℝ ℂ)).roots.toFinset).image
      (fun p : ℂ × ℂ => (p.2 / p.1).re)).bddAbove
  refine ⟨⟨b, a, ha, hf, hnc, hdeg, ζ, κ', B₂, hB₂, fun h => hnd (dvd_iff_isRoot.mpr h),
    max M 1 + 1, by have := le_max_right M 1; linarith, ?_⟩⟩
  intro ρ ρ' h1 h2 lam hlam heq
  have hρ0 : ρ ≠ 0 := by
    intro h0
    have h3 : aeval (algebraMap ℝ ℂ 0) a = 0 := by
      rw [map_zero]
      rw [h0] at h1
      exact h1
    rw [aeval_algMap] at h3
    exact ha 0 ((map_eq_zero (algebraMap ℝ ℂ)).mp h3)
  have hmem : lam ∈ (((a.map (algebraMap ℝ ℂ)).roots.toFinset
      ×ˢ (a.map (algebraMap ℝ ℂ)).roots.toFinset).image
        (fun p : ℂ × ℂ => (p.2 / p.1).re) : Set ℝ) := by
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(ρ, ρ'), Finset.mem_product.mpr ⟨hroot ρ h1, hroot ρ' h2⟩, ?_⟩
    simp only [heq]
    rw [mul_div_cancel_right₀ _ hρ0]
    simp
  have h4 := hM hmem
  have h5 := le_max_left M 1
  linarith

end Dilation

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

/-- **Full Lie rank for rational activations which are not polynomials** (Section
`an-retained`, "Nonpolynomial rational `σ` without real poles"), with and without biases. -/
theorem fullRankScalar_of_rat {σ : ℝ → ℝ} (hr : IsRat σ) (hp : ¬ IsPoly σ) (wb : Prop) :
    FullRankScalar wb σ := by
  obtain ⟨D⟩ := exists_ratData hr hp
  exact fullRankScalar_of_ratData D wb

/-- **The class of the rational activations, with biases** (`an-retained`). -/
theorem ratBiased_holds : ratBiased := fun σ hr hp => fullRankScalar_of_rat hr hp True

/-- **The class of the rational activations, without biases** (`an-retained`). -/
theorem ratUnbiased_holds : ratUnbiased := fun σ hr hp => fullRankScalar_of_rat hr hp False

/-- **Theorem `an-main` with biases**, given the class statements for polynomial and
polynomial-plus-exponential activations and the case of an algebraic `σ` with `1, σ, σ'`
dependent. -/
theorem withBiases_of_three (h1 : polyBiased) (h3 : polyExpBiased) (h4 : algRemBiased) :
    withBiases :=
  withBiases_of_alg h1 ratBiased_holds h3 h4

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the remaining case of the relation `R σ' = σ - q`. -/
theorem withoutBiases_of_three (h1 : polyTwoPowers) (h2 : onePower) (h4 : algRemUnbiased) :
    withoutBiases :=
  withoutBiases_of_alg h1 h2 ratUnbiased_holds h4

end AnalyticStatement

end ConservationLaws
