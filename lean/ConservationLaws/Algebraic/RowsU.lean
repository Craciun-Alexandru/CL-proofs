/-
Section `an-minimal` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
without biases: "Without biases some `u_i^k ∈ V_ℓ`, `k ∈ ℤ ∖ {1}`, occurs generically ...
Writing `g = ∑ w_i a_i` at the selected layer, vary the `w_i`. For `k ≥ 0`, coefficient
comparison gives `a_i^k ∈ V_ℓ` ... If `k < 0` and there are two or more predecessors, this is
impossible already for `g^k` ... For one predecessor `a_i^k` again belongs to the span."

All statements are about a finite-dimensional space `V` of functions and identities on
`[0, 1]`.
-/
import ConservationLaws.Algebraic.Net
import ConservationLaws.PolyExp.Unbiased

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

/-- `y^k = r` for an integer exponent `k` (for `k < 0`: `y^{-k} r = 1`). -/
def PowEq (y : ℝ) (k : ℤ) (r : ℝ) : Prop :=
  if 0 ≤ k then y ^ k.toNat = r else y ^ (-k).toNat * r = 1

/-- The power `u^k` agrees on `[0, 1]` with an element of `V`. -/
def PowMem (V : Submodule ℝ (ℝ → ℝ)) (u : ℝ → ℝ) (k : ℤ) : Prop :=
  ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, PowEq (u x) k (v x)

theorem powMem_nonneg {V : Submodule ℝ (ℝ → ℝ)} {u : ℝ → ℝ} {k : ℤ} (hk : 0 ≤ k) :
    PowMem V u k ↔ MemI V (fun x => u x ^ k.toNat) := by
  simp only [PowMem, PowEq, if_pos hk, MemI]

theorem powMem_neg {V : Submodule ℝ (ℝ → ℝ)} {u : ℝ → ℝ} {k : ℤ} (hk : ¬ 0 ≤ k) :
    PowMem V u k ↔ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ (-k).toNat * v x = 1 := by
  simp only [PowMem, PowEq, if_neg hk]

/-- The relation `u^j = u^e v` of `Alg.dil_structure` gives the power `u^{j-e}`. -/
theorem powMem_of_dil {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) {u : ℝ → ℝ}
    (hu : u ∈ An (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {j e : ℕ}
    (h : ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ j = u x ^ e * v x) :
    PowMem V u ((j : ℤ) - e) := by
  obtain ⟨v, hv, hveq⟩ := h
  have hpow : ∀ n : ℕ, (fun x => u x ^ n) ∈ An (Set.Icc (0 : ℝ) 1) := fun n =>
    (mem_An.mp hu).pow n
  have hne : ∀ n : ℕ, ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ n = 0 := fun n h0 =>
    hn ⟨0, fun x hx => by
      by_contra hx0
      exact pow_ne_zero n hx0 (h0 x hx)⟩
  by_cases hje : e ≤ j
  · have hk : (0 : ℤ) ≤ (j : ℤ) - e := by omega
    have ht : ((j : ℤ) - e).toNat = j - e := by omega
    rw [powMem_nonneg hk, ht]
    refine ⟨v, hv, fun x hx => ?_⟩
    have := cancel_An (f := fun x => u x ^ (j - e) - v x) (g := fun x => u x ^ e)
      (Submodule.sub_mem _ (hpow _) (hV hv)) (AnalyticOnNhd.continuousOn (hpow e))
      (fun x hx => by
        have h1 := hveq x hx
        have h2 : u x ^ j = u x ^ e * u x ^ (j - e) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_sub, ← h2, h1, sub_self]) (hne e) x hx
    linarith
  · have hk : ¬ (0 : ℤ) ≤ (j : ℤ) - e := by omega
    have ht : (-((j : ℤ) - e)).toNat = e - j := by omega
    rw [powMem_neg hk, ht]
    refine ⟨v, hv, fun x hx => ?_⟩
    have := cancel_An (f := fun x => u x ^ (e - j) * v x - 1) (g := fun x => u x ^ j)
      (Submodule.sub_mem _ ((mem_An.mp (hpow _)).mul (hV hv)) analyticOnNhd_const)
      (AnalyticOnNhd.continuousOn (hpow j))
      (fun x hx => by
        have h1 := hveq x hx
        have h2 : u x ^ e = u x ^ j * u x ^ (e - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_sub, ← mul_assoc, ← h2, ← h1, mul_one, sub_self]) (hne j) x hx
    linarith

/-- If `(N/D)(su) ∈ V` for infinitely many scales and `k` is an exponent of `N/D` whenever
`N/D` is a Laurent polynomial, then `u^k ∈ V`. -/
theorem powMem_of_badS {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V]
    (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) {u : ℝ → ℝ} (hu : u ∈ An (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hD : D ≠ 0) {k : ℤ}
    (hexp : ∀ (κ : ℝ) (e : ℕ), D = C κ * X ^ e → ∃ j, N.coeff j ≠ 0 ∧ (j : ℤ) - e = k)
    (hB : (BadS V N D u).Infinite) : PowMem V u k := by
  obtain ⟨κ, e, -, hDe, hrel⟩ := dil_structure (AnalyticOnNhd.continuousOn hu) hn hcop hD hB
  obtain ⟨j, hj, hjk⟩ := hexp κ e hDe
  rw [← hjk]
  exact powMem_of_dil hV hu hn (hrel j hj)

/-- If `a^k ∉ V`, `k ≥ 1`, then `(g + τ a)^k ∉ V` for all but finitely many `τ`. -/
theorem finite_pow_tau {V : Submodule ℝ (ℝ → ℝ)} {g a : ℝ → ℝ} {K : ℕ}
    (ha : ¬ MemI V (fun x => a x ^ K)) :
    {τ : ℝ | MemI V (fun x => (g x + τ * a x) ^ K)}.Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (K + 1)
  apply ha
  have h1 := coeff_memI (V := V) (fun j x => a x ^ j * g x ^ (K - j) * (K.choose j : ℝ)) K
    (S := S) (by omega) (fun s hs => by
      obtain ⟨v, hv, h⟩ := hS hs
      refine ⟨v, hv, fun x hx => ?_⟩
      refine Eq.trans ?_ (h x hx)
      show ∑ j ∈ range (K + 1), s ^ j * (a x ^ j * g x ^ (K - j) * (K.choose j : ℝ))
        = (g x + s * a x) ^ K
      rw [add_comm (g x) (s * a x), add_pow]
      exact sum_congr rfl fun j _ => by ring) K le_rfl
  obtain ⟨v, hv, h3⟩ := h1
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [← h3 x hx]
  simp

theorem prod_mem_An {ι : Type*} (F : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ F, f i ∈ An (Set.Icc (0 : ℝ) 1)) :
    (fun x => ∏ i ∈ F, f i x) ∈ An (Set.Icc (0 : ℝ) 1) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticOnNhd_const
  | insert i F hi ih =>
    simp only [Finset.prod_insert hi]
    exact (mem_An.mp (hf i (mem_insert_self _ _))).mul
      (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A finite product of analytic functions which vanishes on `[0, 1]` has a factor which
vanishes on `[0, 1]`. -/
theorem prod_zero_An {ι : Type*} (F : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ F, f i ∈ An (Set.Icc (0 : ℝ) 1))
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∏ i ∈ F, f i x = 0) :
    ∃ i ∈ F, ∀ x ∈ Set.Icc (0 : ℝ) 1, f i x = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    have := h 0 ⟨le_rfl, zero_le_one⟩
    simp at this
  | insert i F hi ih =>
    by_cases h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, f i x = 0
    · exact ⟨i, mem_insert_self _ _, h0⟩
    · obtain ⟨j, hj, hj0⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
        (cancel_An (prod_mem_An F f fun j hj => hf j (mem_insert_of_mem hj))
          (AnalyticOnNhd.continuousOn (hf i (mem_insert_self _ _)))
          (fun x hx => by
            have := h x hx
            rwa [Finset.prod_insert hi] at this) h0)
      exact ⟨j, mem_insert_of_mem hj, hj0⟩

/-- Two analytic functions on `[0, 1]` which are not proportional have infinitely many
ratios. -/
theorem ratio_infinite {g a : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (ha : a ∈ An (Set.Icc (0 : ℝ) 1)) (ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0)
    (hprop : ¬ ∃ l : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = l * a x) :
    {z : ℝ | ∃ x ∈ Set.Icc (0 : ℝ) 1, a x ≠ 0 ∧ z = g x / a x}.Infinite := by
  intro hfin
  apply hprop
  have h1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, a x * ∏ l ∈ hfin.toFinset, (g x - l * a x) = 0 := by
    intro x hx
    by_cases hax : a x = 0
    · rw [hax, zero_mul]
    · rw [Finset.prod_eq_zero (i := g x / a x)
        (hfin.mem_toFinset.mpr ⟨x, hx, hax, rfl⟩) (by field_simp; ring), mul_zero]
  have hfa : ∀ l ∈ hfin.toFinset, (fun x => g x - l * a x) ∈ An (Set.Icc (0 : ℝ) 1) :=
    fun l _ => Submodule.sub_mem _ hg ((An _).smul_mem l ha)
  obtain ⟨l, -, hl⟩ := prod_zero_An hfin.toFinset (fun l x => g x - l * a x) hfa
    (cancel_An (prod_mem_An _ _ hfa) (AnalyticOnNhd.continuousOn ha) h1 ha0)
  exact ⟨l, fun x hx => by linarith [hl x hx]⟩

/-- If `a^{-e} ∉ V`, then `(g + τ a)^{-e} ∉ V` for all but finitely many `τ`. -/
theorem finite_negpow_tau {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {g a : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (ha : a ∈ An (Set.Icc (0 : ℝ) 1))
    (ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0) {e : ℕ} (he : 1 ≤ e)
    (hK : ¬ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, a x ^ e * v x = 1) :
    {τ : ℝ | ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, (g x + τ * a x) ^ e * v x = 1}.Finite := by
  by_cases hprop : ∃ l : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = l * a x
  · obtain ⟨l, hl⟩ := hprop
    refine Set.finite_empty.subset ?_
    rintro τ ⟨v, hv, hveq⟩
    exact hK ⟨(l + τ) ^ e • v, V.smul_mem _ hv, fun x hx => by
      have := hveq x hx
      rw [hl x hx] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← this, show l * a x + τ * a x = (l + τ) * a x by ring, mul_pow]
      ring⟩
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (finrank ℝ V + 1)
  have hS' : ∀ ρ ∈ S, ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, (g x + ρ * a x) ^ e * v x = 1 :=
    fun ρ hρ => hS (Finset.mem_coe.mpr hρ)
  choose! v hv hveq using hS'
  have hnli : ¬ LinearIndependent ℝ (fun i : S => (⟨v i.1, hv i.1 i.2⟩ : V)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hcard] at this
    omega
  obtain ⟨cf, hcf, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let Qp : ℝ[X] := ∑ i : S, C (cf i) * ∏ j ∈ univ.erase i, (X + C j.1) ^ e
  have hQ : Qp = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (ratio_infinite hg ha ha0 hprop).mono ?_
    rintro z ⟨x, hx, hax, rfl⟩
    have h1 : ∑ i : S, cf i * v i.1 x = 0 := by
      have := congrArg (fun w : V => (w : ℝ → ℝ) x) hcf
      simpa [Submodule.coe_sum, Finset.sum_apply] using this
    simp only [Set.mem_ofPred_eq, IsRoot, Qp, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_pow, eval_add, eval_X]
    have hb : ∀ j : S, (g x / a x + j.1) ^ e * (a x ^ e * v j.1 x) = 1 := by
      intro j
      rw [← hveq j.1 j.2 x hx, ← mul_assoc, ← mul_pow]
      congr 2
      field_simp
    have h2 : ∀ i : S, ∏ j ∈ univ.erase i, (g x / a x + j.1) ^ e
        = (a x ^ e * v i.1 x) * ∏ j : S, (g x / a x + j.1) ^ e := by
      intro i
      rw [← Finset.mul_prod_erase univ (fun j : S => (g x / a x + j.1) ^ e) (mem_univ i),
        ← mul_assoc, mul_comm (a x ^ e * v i.1 x), hb i, one_mul]
    calc ∑ i : S, cf i * ∏ j ∈ univ.erase i, (g x / a x + j.1) ^ e
        = a x ^ e * (∑ i : S, cf i * v i.1 x) * ∏ j : S, (g x / a x + j.1) ^ e := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact sum_congr rfl fun i _ => by rw [h2 i]; ring
      _ = 0 := by rw [h1, mul_zero, zero_mul]
  have h3 := congrArg (eval (-i0.1)) hQ
  simp only [Qp, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X,
    eval_zero] at h3
  rw [Finset.sum_eq_single i0] at h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hi0 h4
    · obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h4
      have h5 : -i0.1 + j.1 = 0 := by simpa using pow_eq_zero_iff (by omega) |>.mp hj0
      exact (Finset.ne_of_mem_erase hj) (Subtype.ext (by linarith))
  · intro i _ hne
    rw [Finset.prod_eq_zero (i := i0) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) (by
      rw [neg_add_cancel, zero_pow (by omega)]), mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- **Varying one weight of a row.** If `a^k ∉ V`, `k ≠ 0`, then `(g + τ a)^k ∉ V` for all but
finitely many `τ`. -/
theorem finite_powMem_tau {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {g a : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (ha : a ∈ An (Set.Icc (0 : ℝ) 1))
    (ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0) {k : ℤ} (hK : ¬ PowMem V a k) :
    {τ : ℝ | PowMem V (fun x => g x + τ * a x) k}.Finite := by
  by_cases hk : 0 ≤ k
  · rw [powMem_nonneg hk] at hK
    simp only [powMem_nonneg hk]
    exact finite_pow_tau hK
  · rw [powMem_neg hk] at hK
    simp only [powMem_neg hk]
    exact finite_negpow_tau hg ha ha0 (by omega) hK

/-- In the first layer without biases no scale is bad: `V_1` is spanned by `x`. -/
theorem badS_level_one0 {N D : ℝ[X]} (hna : ∀ a : ℝ, N ≠ C a * X * D) {w : ℝ} (hw : w ≠ 0) :
    BadS (Submodule.span ℝ {fun x : ℝ => x}) N D (fun x => w * x) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro s ⟨hs, v, hv, hveq⟩
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hsw : s * w ≠ 0 := mul_ne_zero hs hw
  have h1 : N.comp (C (s * w) * X) - D.comp (C (s * w) * X) * (C α * X) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => ?_
    have h2 := hveq x hx
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
    have e : s * w * x = s * (w * x) := by ring
    rw [e, h2]
    ring
  have h3 : (C (s * w) * X : ℝ[X]).comp (C (s * w)⁻¹ * X) = X := by
    simp only [mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hsw, C_1, one_mul]
  have h4 := congrArg (fun p : ℝ[X] => p.comp (C (s * w)⁻¹ * X)) (sub_eq_zero.mp h1)
  simp only [mul_comp, comp_assoc, h3, comp_X, C_comp, X_comp] at h4
  apply hna (α * (s * w)⁻¹)
  rw [h4, C_mul]
  ring

end Alg

end ConservationLaws
