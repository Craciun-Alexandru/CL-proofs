/-
Section `an-minimal` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex):
the "elementary consequence of Taylor expansion" stated after Lemma `an-dil` ("If a rational
`R` satisfies `R(sg) ∈ V` for generic `s`, then `R` is a Laurent polynomial and `g^j ∈ V` for
every exponent with nonzero coefficient. If translations are also available ... an ordinary
polynomial"), in the form used for the choice of generic rows.

All statements are about a finite-dimensional space `V` of functions and identities on
`[0, 1]`.
-/
import ConservationLaws.Dilation.RatDeriv
import ConservationLaws.Dilation.RationalPoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation

/-- `f` agrees on `[0, 1]` with an element of `V`. -/
def MemI (V : Submodule ℝ (ℝ → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = v x

theorem MemI.const_mul {V : Submodule ℝ (ℝ → ℝ)} {f : ℝ → ℝ} (h : MemI V f) (c : ℝ) :
    MemI V (fun x => c * f x) := by
  obtain ⟨v, hv, h1⟩ := h
  exact ⟨c • v, V.smul_mem c hv, fun x hx => by simp [h1 x hx]⟩

/-- **Vandermonde.** If `∑_{j ≤ K} s^j y_j` lies in `V` for more than `K` values of `s`, then
every `y_j` lies in `V`. -/
theorem coeff_memI {V : Submodule ℝ (ℝ → ℝ)} (y : ℕ → ℝ → ℝ) (K : ℕ) {S : Finset ℝ}
    (hS : K < S.card)
    (h : ∀ s ∈ S, MemI V (fun x => ∑ j ∈ range (K + 1), s ^ j * y j x))
    (j : ℕ) (hj : j ≤ K) : MemI V (y j) := by
  choose! v hv hveq using h
  have key : ∀ j' ≤ K, ∑ s ∈ S, (Lagrange.basis S id s).coeff j * s ^ j'
      = if j = j' then 1 else 0 := by
    intro j' hj'
    have h1 := Lagrange.eq_interpolate (s := S) (v := id) (f := (X : ℝ[X]) ^ j')
      (Set.injOn_id _) (by
        rw [degree_X_pow]
        exact_mod_cast lt_of_le_of_lt hj' hS)
    have h2 := congrArg (fun p : ℝ[X] => p.coeff j) h1
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X, id,
      coeff_X_pow] at h2
    rw [h2]
    exact sum_congr rfl fun s _ => mul_comm _ _
  refine ⟨∑ s ∈ S, (Lagrange.basis S id s).coeff j • v s,
    Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (hv s hs), fun x hx => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc y j x = ∑ j' ∈ range (K + 1), (if j = j' then 1 else 0) * y j' x := by
        simp [Nat.lt_succ_of_le hj]
    _ = ∑ j' ∈ range (K + 1), (∑ s ∈ S, (Lagrange.basis S id s).coeff j * s ^ j') * y j' x :=
        sum_congr rfl fun j' hj' => by rw [key j' (by have := mem_range.mp hj'; omega)]
    _ = ∑ s ∈ S, (Lagrange.basis S id s).coeff j * ∑ j' ∈ range (K + 1), s ^ j' * y j' x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun s _ => sum_congr rfl fun j' _ => by ring
    _ = ∑ s ∈ S, (Lagrange.basis S id s).coeff j * v s x :=
        sum_congr rfl fun s hs => by
          rw [show ∑ j' ∈ range (K + 1), s ^ j' * y j' x = v s x from hveq s hs x hx]

/-- If `a² ∉ V`, then `(u + τ a)² ∉ V` for all but finitely many `τ`. -/
theorem finite_sq_tau {V : Submodule ℝ (ℝ → ℝ)} {u a : ℝ → ℝ}
    (ha : ¬ MemI V (fun x => a x ^ 2)) :
    {τ : ℝ | MemI V (fun x => (u x + τ * a x) ^ 2)}.Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq 3
  apply ha
  let y : ℕ → ℝ → ℝ := fun j x =>
    if j = 0 then u x ^ 2 else if j = 1 then 2 * u x * a x else a x ^ 2
  have h1 := coeff_memI (V := V) y 2 (S := S) (by omega) (fun s hs => by
    obtain ⟨v, hv, h⟩ := hS hs
    refine ⟨v, hv, fun x hx => ?_⟩
    rw [← h x hx]
    simp only [sum_range_succ, range_one, sum_singleton, y]
    norm_num
    ring) 2 le_rfl
  simpa [y] using h1

/-- If `u² ∉ V`, then `(u + ρ)^K ∉ V` for all but finitely many `ρ`, for every `K ≥ 2`. -/
theorem finite_pow_rho {V : Submodule ℝ (ℝ → ℝ)} {u : ℝ → ℝ}
    (hu : ¬ MemI V (fun x => u x ^ 2)) {K : ℕ} (hK : 2 ≤ K) :
    {ρ : ℝ | MemI V (fun x => (u x + ρ) ^ K)}.Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (K + 1)
  apply hu
  have h1 := coeff_memI (V := V) (fun j x => u x ^ (K - j) * (K.choose j : ℝ)) K (S := S)
    (by omega) (fun s hs => by
      obtain ⟨v, hv, h⟩ := hS hs
      refine ⟨v, hv, fun x hx => ?_⟩
      refine Eq.trans ?_ (h x hx)
      show ∑ j ∈ range (K + 1), s ^ j * (u x ^ (K - j) * (K.choose j : ℝ)) = (u x + s) ^ K
      rw [add_comm (u x) s, add_pow]
      exact sum_congr rfl fun j _ => by ring) (K - 2) (by omega)
  have h2 := h1.const_mul ((K.choose (K - 2) : ℝ))⁻¹
  have hne : ((K.choose (K - 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  obtain ⟨v, hv, h3⟩ := h2
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [← h3 x hx]
  have e : K - (K - 2) = 2 := by omega
  simp only [e]
  field_simp

/-- The functions `(u + ρ)^{-e}` lie in `V` for only finitely many `ρ`. -/
theorem finite_neg {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {u : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {e : ℕ} (he : 1 ≤ e) :
    {ρ : ℝ | ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, (u x + ρ) ^ e * v x = 1}.Finite := by
  by_contra hinf
  obtain ⟨S, hS, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (finrank ℝ V + 1)
  have hS' : ∀ ρ ∈ S, ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, (u x + ρ) ^ e * v x = 1 :=
    fun ρ hρ => hS (Finset.mem_coe.mpr hρ)
  choose! v hv hveq using hS'
  have hnli : ¬ LinearIndependent ℝ (fun i : S => (⟨v i.1, hv i.1 i.2⟩ : V)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hcard] at this
    omega
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let Qp : ℝ[X] := ∑ i : S, C (g i) * ∏ j ∈ univ.erase i, (X + C j.1) ^ e
  have hQ : Qp = 0 := by
    refine poly_zero_of_vals hc hn one_ne_zero Qp (fun x hx => ?_)
    rw [one_mul]
    have h1 : ∑ i : S, g i * v i.1 x = 0 := by
      have := congrArg (fun w : V => (w : ℝ → ℝ) x) hg
      simpa [Submodule.coe_sum, Finset.sum_apply] using this
    simp only [Qp, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]
    have h2 : ∀ i : S, ∏ j ∈ univ.erase i, (u x + j.1) ^ e
        = v i.1 x * ∏ j : S, (u x + j.1) ^ e := by
      intro i
      rw [← Finset.mul_prod_erase univ (fun j : S => (u x + j.1) ^ e) (mem_univ i),
        ← mul_assoc, mul_comm (v i.1 x), hveq i.1 i.2 x hx, one_mul]
    calc ∑ i : S, g i * ∏ j ∈ univ.erase i, (u x + j.1) ^ e
        = (∑ i : S, g i * v i.1 x) * ∏ j : S, (u x + j.1) ^ e := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun i _ => by rw [h2 i]; ring
      _ = 0 := by rw [h1, zero_mul]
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

/-! ### Scaling of polynomials -/

theorem scl_isCoprime {p q : ℝ[X]} (h : IsCoprime p q) (t : ℝ) :
    IsCoprime (scl p t) (scl q t) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨scl a t, scl b t, ?_⟩
  unfold scl
  rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]

theorem natDegree_scl {p : ℝ[X]} {t : ℝ} (ht : t ≠ 0) : (scl p t).natDegree = p.natDegree := by
  unfold scl
  rw [natDegree_comp, natDegree_C_mul_X t ht, mul_one]

/-- A finite set with pairwise related elements inside an infinite set. -/
theorem exists_pairwise {B : Set ℝ} (hB : B.Infinite) (rel : ℝ → ℝ → Prop)
    (hfin : ∀ t ∈ B, {s | ¬ rel t s}.Finite) :
    ∀ k : ℕ, ∃ F : Finset ℝ, F.card = k ∧ ↑F ⊆ B ∧
      ∀ t ∈ F, ∀ s ∈ F, t ≠ s → rel t s ∨ rel s t := by
  intro k
  induction k with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨F, hc, hsub, hrel⟩ := ih
    have hbad : ((F : Set ℝ) ∪ ⋃ t ∈ F, {s | ¬ rel t s}).Finite :=
      F.finite_toSet.union (Set.Finite.biUnion F.finite_toSet fun t ht => hfin t (hsub ht))
    obtain ⟨s, hsB, hsn⟩ := (hB.sdiff hbad).nonempty
    have hsF : s ∉ F := fun h => hsn (Or.inl h)
    have hr : ∀ t ∈ F, rel t s := fun t ht => by
      by_contra h
      exact hsn (Or.inr (Set.mem_biUnion ht h))
    refine ⟨insert s F, by rw [card_insert_of_notMem hsF, hc], ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx
      · exact hsB
      · exact hsub hx
    · intro t ht s' hs' hne
      rcases mem_insert.mp ht with h1 | h1
      · rcases mem_insert.mp hs' with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · rw [h1]
          exact Or.inr (hr s' h2)
      · rcases mem_insert.mp hs' with h2 | h2
        · rw [h2]
          exact Or.inl (hr t h1)
        · exact hrel t h1 s' h2 hne

/-- **Dilates of a rational function.** If `N(su) = D(su) v_s` with `v_s ∈ V` for infinitely
many scales `s`, then `D` is a monomial and `u^j ∈ u^e V` for every exponent `j` of `N`. -/
theorem dil_structure {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {u : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hD : D ≠ 0)
    (hB : {s : ℝ | s ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      N.eval (s * u x) = D.eval (s * u x) * v x}.Infinite) :
    ∃ (κ : ℝ) (e : ℕ), κ ≠ 0 ∧ D = C κ * X ^ e ∧
      ∀ j, N.coeff j ≠ 0 → ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ j = u x ^ e * v x := by
  obtain ⟨Dt, hDeq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD 0
  rw [C_0, sub_zero] at hDeq hnd
  generalize rootMultiplicity 0 D = e at hDeq
  have hDt0 : Dt ≠ 0 := by
    rintro rfl
    exact hnd (dvd_zero _)
  have hev0 : Dt.eval 0 ≠ 0 := by
    intro h
    exact hnd (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))
  have hae0 : aeval (0 : ℂ) Dt ≠ 0 := by
    have := aeval_ofReal Dt 0
    rw [Complex.ofReal_zero] at this
    rw [this]
    exact_mod_cast hev0
  have hNDt : IsCoprime Dt N := by
    rw [hDeq] at hcop
    exact hcop.of_mul_right_right.symm
  -- the denominator is a monomial
  have hdeg : Dt.natDegree = 0 := by
    by_contra hdeg
    let Q : Set ℂ := Set.image2 (fun ζ ζ' => ζ' / ζ) (Dt.rootSet ℂ) (Dt.rootSet ℂ)
    have hQ : Q.Finite := (rootSet_finite Dt ℂ).image2 _ (rootSet_finite Dt ℂ)
    obtain ⟨F, hFc, hFsub, hFrel⟩ := exists_pairwise hB
      (fun t s => ((s : ℂ) / (t : ℂ)) ∉ Q) (fun t ht => by
        have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1
        refine (hQ.preimage (f := fun s : ℝ => (s : ℂ) / (t : ℂ))
          (Set.injOn_of_injective fun a b hab => ?_)).subset (fun s hs => not_not.mp hs)
        exact Complex.ofReal_injective ((div_left_inj₀ ht0).mp hab)) (finrank ℝ V + 1)
    choose! v hv hveq using fun s (hs : s ∈ F) => (hFsub hs).2
    have hF0 : ∀ s ∈ F, s ≠ 0 := fun s hs => (hFsub hs).1
    have hnli : ¬ LinearIndependent ℝ (fun i : F => (⟨v i.1, hv i.1 i.2⟩ : V)) := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, hFc] at this
      omega
    obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
    let term : F → ℝ[X] := fun i => C (g i) * (scl N i.1 * ∏ j ∈ univ.erase i, scl D j.1)
    have hQp : ∑ i : F, term i = 0 := by
      refine poly_zero_of_vals hc hn one_ne_zero _ (fun x hx => ?_)
      rw [one_mul]
      have h1 : ∑ i : F, g i * v i.1 x = 0 := by
        have := congrArg (fun w : V => (w : ℝ → ℝ) x) hg
        simpa [Submodule.coe_sum, Finset.sum_apply] using this
      simp only [term, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_scl]
      have h2 : ∀ i : F, N.eval (i.1 * u x) * ∏ j ∈ univ.erase i, D.eval (j.1 * u x)
          = v i.1 x * ∏ j : F, D.eval (j.1 * u x) := by
        intro i
        rw [← Finset.mul_prod_erase univ (fun j : F => D.eval (j.1 * u x)) (mem_univ i),
          hveq i.1 i.2 x hx]
        ring
      calc ∑ i : F, g i * (N.eval (i.1 * u x) * ∏ j ∈ univ.erase i, D.eval (j.1 * u x))
          = (∑ i : F, g i * v i.1 x) * ∏ j : F, D.eval (j.1 * u x) := by
            rw [Finset.sum_mul]
            exact sum_congr rfl fun i _ => by rw [h2 i]; ring
        _ = 0 := by rw [h1, zero_mul]
    have hsclD : ∀ s : ℝ, scl D s = (C s * X) ^ e * scl Dt s := by
      intro s
      rw [hDeq]
      unfold scl
      rw [mul_comp, pow_comp, X_comp]
    have hdvd : scl Dt i0.1 ∣ term i0 := by
      have h1 : term i0 = -∑ i ∈ univ.erase i0, term i := by
        have := Finset.add_sum_erase univ term (mem_univ i0)
        rw [hQp] at this
        linear_combination this
      rw [h1]
      refine (dvd_neg).mpr (Finset.dvd_sum fun i hi => ?_)
      have hi' : i0 ∈ univ.erase i := mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, mem_univ _⟩
      refine Dvd.dvd.mul_left (Dvd.dvd.mul_left ?_ _) _
      exact (Dvd.intro_left _ (hsclD i0.1).symm).trans (Finset.dvd_prod_of_mem _ hi')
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
    have hcopX : ∀ s : ℝ, s ≠ 0 → IsCoprime (scl Dt i0.1) (C s * X) := by
      intro s hs
      refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).mpr fun a => ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [aeval_scl] at h1
      have ha : a = 0 := by
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        simpa [hs'] using h2
      rw [ha, mul_zero] at h1
      exact hae0 h1
    have hcop2 : IsCoprime (scl Dt i0.1) (term i0) := by
      refine IsCoprime.mul_right ?_ (IsCoprime.mul_right (scl_isCoprime hNDt _)
        (IsCoprime.prod_right fun j hj => ?_))
      · exact ⟨0, C (g i0)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hi0, C_1]⟩
      · rw [hsclD]
        exact IsCoprime.mul_right (IsCoprime.pow_right (hcopX j.1 (hF0 j.1 j.2)))
          (hcopD j (Finset.ne_of_mem_erase hj))
    have hunit := hcop2.isUnit_of_dvd' (dvd_refl _) hdvd
    have := natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_scl (hF0 i0.1 i0.2)] at this
    exact hdeg this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, Dt = C κ := ⟨Dt.coeff 0, eq_C_of_natDegree_eq_zero hdeg⟩
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    exact hDt0 (by rw [hκ, C_0])
  refine ⟨κ, e, hκ0, by rw [hDeq, hκ, mul_comm], fun j hj => ?_⟩
  have hjK : j ≤ N.natDegree := by
    by_contra h
    exact hj (coeff_eq_zero_of_natDegree_lt (by omega))
  obtain ⟨S, hS, hcard⟩ := hB.exists_subset_card_eq (N.natDegree + 1)
  have h1 := coeff_memI (V := V.map (LinearMap.mulLeft ℝ (fun x => u x ^ e)))
    (fun j x => N.coeff j * u x ^ j) N.natDegree (S := S) (by omega) (fun s hs => by
      obtain ⟨hs0, v, hv, h⟩ := hS hs
      refine ⟨_, ⟨(κ * s ^ e) • v, V.smul_mem _ hv, rfl⟩, fun x hx => ?_⟩
      have h2 := h x hx
      rw [eval_eq_sum_range, hDeq, hκ] at h2
      simp only [eval_mul, eval_pow, eval_X, eval_C] at h2
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (h2.trans ?_)
      · ring
      · ring) j hjK
  obtain ⟨_, ⟨v, hv, rfl⟩, h2⟩ := h1
  refine ⟨(N.coeff j)⁻¹ • v, V.smul_mem _ hv, fun x hx => ?_⟩
  have h3 := h2 x hx
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
  field_simp
  linear_combination h3

/-- **The bad scales are finitely many.** For a rational function `N/D` which is not affine and
a row `u` whose powers `u^k`, `k ≥ 2`, and `u^{-e}`, `e ≥ 1`, are not in `V`, the scales `s`
with `(N/D)(su) ∈ V` are finitely many. -/
theorem finite_bad_scales {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {u : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hD : D ≠ 0) (hna : ∀ a b : ℝ, N ≠ (C a * X + C b) * D)
    (hpos : ∀ k, 2 ≤ k → k ≤ N.natDegree → ¬ MemI V (fun x => u x ^ k))
    (hneg : ∀ e, 1 ≤ e → e ≤ D.natDegree →
      ¬ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ e * v x = 1) :
    {s : ℝ | s ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      N.eval (s * u x) = D.eval (s * u x) * v x}.Finite := by
  by_contra hinf
  obtain ⟨κ, e, hκ, hDe, hrel⟩ := dil_structure hc hn hcop hD (Set.not_finite.mp hinf)
  have hDdeg : D.natDegree = e := by
    rw [hDe, natDegree_C_mul_X_pow e κ hκ]
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he
    rw [pow_zero, mul_one] at hDe
    have hN2 : 2 ≤ N.natDegree := by
      by_contra h
      have h1 : N.natDegree ≤ 1 := by omega
      apply hna (N.coeff 1 / κ) (N.coeff 0 / κ)
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
      rw [hDe, add_mul, mul_assoc, mul_comm X (C κ), ← mul_assoc, ← C_mul, ← C_mul,
        div_mul_cancel₀ _ hκ, div_mul_cancel₀ _ hκ]
    have hlead : N.coeff N.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (fun h => by rw [h] at hN2; simp at hN2)
    obtain ⟨v, hv, h1⟩ := hrel _ hlead
    exact hpos _ hN2 le_rfl ⟨v, hv, fun x hx => by
      have := h1 x hx
      rwa [pow_zero, one_mul] at this⟩
  · have h0 : N.coeff 0 ≠ 0 := by
      intro h0
      have h1 : X ∣ N := X_dvd_iff.mpr h0
      have h2 : X ∣ D := by
        rw [hDe]
        exact Dvd.dvd.mul_left (dvd_pow_self X (by omega)) _
      exact not_isUnit_X (hcop.isUnit_of_dvd' h1 h2)
    obtain ⟨v, hv, h1⟩ := hrel 0 h0
    exact hneg e he (by omega) ⟨v, hv, fun x hx => by
      have := h1 x hx
      rw [pow_zero] at this
      exact this.symm⟩

/-- Cancellation of an analytic factor on `[0, 1]`. -/
theorem cancel_An {f g : ℝ → ℝ} (hf : f ∈ An (Set.Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x * f x = 0)
    (hg0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0) : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  push Not at hg0
  obtain ⟨x0, hx0, hne⟩ := hg0
  have h1 : ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1] x0, f x = 0 := by
    have h2 : ∀ᶠ x in 𝓝[Set.Icc (0 : ℝ) 1] x0, g x ≠ 0 :=
      (hg x0 hx0).eventually_ne hne
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hxI
    exact (mul_eq_zero.mp (hfg x hxI)).resolve_left hx
  have h3 : ∃ᶠ x in 𝓝[≠] x0, f x = 0 := by
    rcases lt_or_ge x0 1 with hlt | hge
    · have h4 : ∀ᶠ x in 𝓝[>] x0, f x = 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
        exact h1.filter_mono (nhdsWithin_mono x0 (fun y (hy : y ∈ Set.Ioo x0 1) =>
          (⟨hx0.1.trans hy.1.le, hy.2.le⟩ : y ∈ Set.Icc (0 : ℝ) 1)))
      exact h4.frequently.filter_mono (nhdsWithin_mono x0 (fun y (hy : y ∈ Set.Ioi x0) => ne_of_gt hy))
    · have h0 : (0 : ℝ) < x0 := lt_of_lt_of_le zero_lt_one hge
      have h4 : ∀ᶠ x in 𝓝[<] x0, f x = 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT h0]
        exact h1.filter_mono (nhdsWithin_mono x0 (fun y (hy : y ∈ Set.Ioo 0 x0) =>
          (⟨hy.1.le, hy.2.le.trans hx0.2⟩ : y ∈ Set.Icc (0 : ℝ) 1)))
      exact h4.frequently.filter_mono (nhdsWithin_mono x0 (fun y (hy : y ∈ Set.Iio x0) => ne_of_lt hy))
  exact fun x hx => hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hx0 h3 hx

end Alg

end ConservationLaws
