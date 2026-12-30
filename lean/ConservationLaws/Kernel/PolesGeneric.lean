/-
The genericity conditions of the proof of Theorem `app-thm:kernel` (d) by poles
(sections/appendix/c-no-laws.tex, "Proof of Theorem `app-thm:kernel` (d)", first paragraph),
for the pre-activations `s_k g` of a layer whose rows all have the direction `(1, …, 1)` and the
lengths `s_k > 0` ("choose the direction of the row so that the leading coefficients of the
inputs do not cancel, and for the others the length of the row").

The only condition on the lengths is that `s_{k'} ρ ≠ s_k ρ'` for `k ≠ k'` and poles `ρ, ρ'` of
`σ`. Then at a point where `s_k g` takes the value of a pole, every other `σ(s_{k'} g)` is regular
(`Poles.comp_nonneg_of_ratio`), and the poles of the terms `σ(s_k g)` do not cancel in
`Σ_k σ(s_k g)` (`Poles.val_sum_comp_eq`): at a pole of `g` because all leading coefficients
have the same sign (`Poles.val_sum_comp_of_neg`), elsewhere because only one term has a pole.
-/
import ConservationLaws.Kernel.PolesOrders

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem comp_mul_aeval {p q : ℂ[X]} {u : K} (hq : aeval u q ≠ 0) :
    comp p q u * aeval u q = aeval u p := by
  unfold comp
  field_simp

section Val

variable (ν : AddValuation K (WithTop ℤ))
  (hν : ∀ c : ℂ, c ≠ 0 → ν (algebraMap ℂ K c) = 0)
include hν

/-- `σ(u)` is regular where `u` is regular and takes no value at a pole of `σ`. -/
theorem comp_nonneg_of_no_root {p q : ℂ[X]} (hq : q ≠ 0) {u : K} (hu : 0 ≤ ν u)
    (hroot : ∀ ρ, q.IsRoot ρ → ¬ 0 < ν (u - algebraMap ℂ K ρ)) : 0 ≤ ν (comp p q u) := by
  have hqv := val_aeval_eq_zero_of_no_root ν hν hu hq hroot
  have hq0 : aeval u q ≠ 0 := by
    intro h
    rw [h, ν.map_zero] at hqv
    exact WithTop.top_ne_zero hqv
  have h := congrArg ν (comp_mul_aeval (p := p) hq0)
  rw [ν.map_mul, hqv, add_zero] at h
  rw [h]
  exact val_aeval_nonneg ν hν hu p

/-- A pole of `σ(u)` at a regular point of `u` lies over a pole of `σ`. -/
theorem exists_root_of_comp_neg {p q : ℂ[X]} (hq : q ≠ 0) {u : K} (hu : 0 ≤ ν u)
    (hneg : ν (comp p q u) < 0) : ∃ ρ, q.IsRoot ρ ∧ 0 < ν (u - algebraMap ℂ K ρ) := by
  by_contra h
  push Not at h
  exact absurd (comp_nonneg_of_no_root ν hν hq hu fun ρ hρ => not_lt.mpr (h ρ hρ))
    (not_le.mpr hneg)

/-- **Separation by the lengths of the rows.** If `a u` takes the value of the pole `ρ` and
`b ρ ≠ a ρ'` for all poles `ρ'`, then `σ(b u)` is regular there. -/
theorem comp_nonneg_of_ratio {p q : ℂ[X]} (hq : q ≠ 0) {u : K} {a b ρ : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hpos : 0 < ν (algebraMap ℂ K a * u - algebraMap ℂ K ρ))
    (hratio : ∀ ρ', q.IsRoot ρ' → b * ρ ≠ a * ρ') :
    0 ≤ ν (comp p q (algebraMap ℂ K b * u)) := by
  have hau : 0 ≤ ν (algebraMap ℂ K a * u) := val_nonneg_of_sub ν hν hpos.le
  have hbu : 0 ≤ ν (algebraMap ℂ K b * u) := by
    rw [ν.map_mul, hν b hb, zero_add]
    rw [ν.map_mul, hν a ha, zero_add] at hau
    exact hau
  refine comp_nonneg_of_no_root ν hν hq hbu fun ρ' hρ' hlt => ?_
  have hc : b * ρ / a - ρ' ≠ 0 := by
    intro h
    apply hratio ρ' hρ'
    field_simp at h
    linear_combination h
  have e : algebraMap ℂ K b * u - algebraMap ℂ K ρ' =
      algebraMap ℂ K (b / a) * (algebraMap ℂ K a * u - algebraMap ℂ K ρ) +
        algebraMap ℂ K (b * ρ / a - ρ') := by
    have haK : algebraMap ℂ K a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp only [map_div₀, map_sub, map_mul]
    field_simp
    ring
  have h1 : ν (algebraMap ℂ K (b * ρ / a - ρ')) <
      ν (algebraMap ℂ K (b / a) * (algebraMap ℂ K a * u - algebraMap ℂ K ρ)) := by
    rw [hν _ hc, ν.map_mul, hν _ (div_ne_zero hb ha), zero_add]
    exact hpos
  rw [e, ν.map_add_eq_of_lt_right h1, hν _ hc] at hlt
  exact lt_irrefl _ hlt

/-- **The leading term at a pole.** If `deg q < deg p` and `ν u = a < 0`, then
`σ(u) = c u^μ + R` with `c = lc p / lc q`, `μ = deg p - deg q`, and `R` of higher order. -/
theorem lead_expansion {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) {u : K} {a : ℤ} (hu : ν u = a) (ha : a < 0) :
    ν (comp p q u) = ((((p.natDegree - q.natDegree : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) ∧
      ((((p.natDegree - q.natDegree : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) <
        ν (comp p q u - algebraMap ℂ K (p.leadingCoeff / q.leadingCoeff) *
          u ^ (p.natDegree - q.natDegree)) := by
  set dp := p.natDegree
  set dq := q.natDegree
  set μ := dp - dq with hμ
  set c := p.leadingCoeff / q.leadingCoeff with hc
  have hqv := val_aeval_of_neg ν hν hu ha hq
  have hpv := val_aeval_of_neg ν hν hu ha hp
  have hq0 : aeval u q ≠ 0 := by
    intro h
    rw [h, ν.map_zero] at hqv
    exact WithTop.top_ne_coe hqv
  have hμz : ((μ : ℕ) : ℤ) = (dp : ℤ) - dq := by omega
  -- the order of `σ(u)`
  have hcomp : ν (comp p q u) = ((((μ : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) := by
    have h := congrArg ν (comp_mul_aeval (p := p) hq0)
    rw [ν.map_mul, hqv, hpv] at h
    have h2 : ν (comp p q u) ≠ ⊤ := by
      intro ht
      rw [ht, WithTop.top_add] at h
      exact WithTop.top_ne_coe h
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp h2
    rw [← he, ← WithTop.coe_add, WithTop.coe_inj] at h
    rw [← he, WithTop.coe_inj, hμz]
    linarith
  refine ⟨hcomp, ?_⟩
  -- the remainder
  set r := p - C c * X ^ μ * q with hr
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) hlq
  have e : comp p q u - algebraMap ℂ K c * u ^ μ = aeval u r / aeval u q := by
    rw [hr, map_sub, map_mul, map_mul, aeval_C, map_pow, aeval_X, comp]
    field_simp
  rw [e]
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, zero_div, ν.map_zero]
    exact WithTop.coe_lt_top _
  have hrdeg : r.natDegree ≤ dp - 1 := by
    have hd : (C c * X ^ μ * q).degree = p.degree := by
      rw [degree_mul, degree_C_mul_X_pow μ hc0, degree_eq_natDegree hq,
        degree_eq_natDegree hp]
      norm_cast
      omega
    have hl : p.leadingCoeff = (C c * X ^ μ * q).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow, hc]
      field_simp
    have := natDegree_lt_natDegree hr0 (degree_sub_lt_left hd.symm hp hl)
    omega
  have hrv := le_val_aeval_of_neg ν hν hu ha hrdeg
  have hdiv : ν (aeval u r / aeval u q) + ((dq * a : ℤ) : WithTop ℤ) = ν (aeval u r) := by
    rw [← hqv, ← ν.map_mul, div_mul_cancel₀ _ hq0]
  rw [← hdiv] at hrv
  have := withTop_coe_le_of_add_le hrv
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) this
  have : ((dp - 1 : ℕ) : ℤ) = (dp : ℤ) - 1 := by omega
  rw [this, hμz]
  nlinarith

/-- **No cancellation at a pole of `g`.** If `σ` grows like `z^μ`, `μ ≥ 1`, and all `s_k > 0`,
the leading terms of `σ(s_k g)` have the same sign, and `Σ_k σ(s_k g)` has the order of each
term. -/
theorem val_sum_comp_of_neg {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) {m : ℕ} (hm : 0 < m) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    {u : K} {a : ℤ} (hu : ν u = a) (ha : a < 0) :
    ν (∑ k ∈ Finset.range m, comp p q (algebraMap ℂ K (s k) * u)) =
      ((((p.natDegree - q.natDegree : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) := by
  set μ := p.natDegree - q.natDegree
  set c := p.leadingCoeff / q.leadingCoeff
  have hsu : ∀ k, ν (algebraMap ℂ K (s k) * u) = a := fun k => by
    rw [ν.map_mul, hν _ (by exact_mod_cast (hs k).ne'), zero_add, hu]
  set R : ℕ → K := fun k => comp p q (algebraMap ℂ K (s k) * u) -
    algebraMap ℂ K c * (algebraMap ℂ K (s k) * u) ^ μ
  have e : ∑ k ∈ Finset.range m, comp p q (algebraMap ℂ K (s k) * u) =
      algebraMap ℂ K (c * ∑ k ∈ Finset.range m, ((s k : ℂ)) ^ μ) * u ^ μ +
        ∑ k ∈ Finset.range m, R k := by
    have e1 : ∀ k, comp p q (algebraMap ℂ K (s k) * u) =
        algebraMap ℂ K c * (algebraMap ℂ K (s k) * u) ^ μ + R k := fun k => by
      simp only [R]
      ring
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_add_distrib]
    congr 1
    rw [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_pow, mul_pow]
    ring
  have hsum : (0 : ℝ) < ∑ k ∈ Finset.range m, s k ^ μ :=
    Finset.sum_pos (fun k _ => pow_pos (hs k) μ) ⟨0, Finset.mem_range.mpr hm⟩
  have hc0 : c * ∑ k ∈ Finset.range m, ((s k : ℂ)) ^ μ ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (leadingCoeff_ne_zero.mpr hp)
      (leadingCoeff_ne_zero.mpr hq)) ?_
    have : ((∑ k ∈ Finset.range m, s k ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsum.ne'
    simpa using this
  have hlead : ν (algebraMap ℂ K (c * ∑ k ∈ Finset.range m, ((s k : ℂ)) ^ μ) * u ^ μ) =
      ((((μ : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) := by
    rw [ν.map_mul, hν _ hc0, zero_add, ν.map_pow, hu, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hrest : ((((μ : ℕ) : ℤ) * a : ℤ) : WithTop ℤ) < ν (∑ k ∈ Finset.range m, R k) :=
    ν.map_lt_sum (WithTop.coe_ne_top) fun k _ =>
      (lead_expansion ν hν hp hq hdeg (hsu k) ha).2
  rw [e, ν.map_add_eq_of_lt_left (hlead ▸ hrest), hlead]

/-- **No cancellation of poles in `Σ_k σ(s_k g)`** ("All `u_i` have the same poles with the same
orders"): at a point where one term `σ(s_k g)` has a pole, the sum has the same order. -/
theorem val_sum_comp_eq {p q : ℂ[X]} (hq : q ≠ 0) {m : ℕ} (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (hratio : ∀ k < m, ∀ k' < m, k ≠ k' → ∀ ρ ρ', q.IsRoot ρ → q.IsRoot ρ' →
      (s k' : ℂ) * ρ ≠ (s k : ℂ) * ρ')
    {u : K} {k : ℕ} (hk : k < m) (hneg : ν (comp p q (algebraMap ℂ K (s k) * u)) < 0) :
    ν (∑ k' ∈ Finset.range m, comp p q (algebraMap ℂ K (s k') * u)) =
      ν (comp p q (algebraMap ℂ K (s k) * u)) := by
  have hsk : ∀ k, (s k : ℂ) ≠ 0 := fun k => by exact_mod_cast (hs k).ne'
  have hp : p ≠ 0 := by
    rintro rfl
    simp [comp] at hneg
  by_cases hun : ν u < 0
  · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hun)
    rw [← ha] at hun
    have ha0 : a < 0 := WithTop.coe_lt_coe.mp hun
    by_cases hdeg : q.natDegree < p.natDegree
    · rw [val_sum_comp_of_neg ν hν hp hq hdeg (by omega) s hs ha.symm ha0,
        (lead_expansion ν hν hp hq hdeg (by rw [ν.map_mul, hν _ (hsk k), zero_add, ← ha])
          ha0).1]
    · exfalso
      push Not at hdeg
      have hsu : ν (algebraMap ℂ K (s k) * u) = a := by rw [ν.map_mul, hν _ (hsk k), zero_add, ha]
      have hqv := val_aeval_of_neg ν hν hsu ha0 hq
      have hpv := val_aeval_of_neg ν hν hsu ha0 hp
      have hq0 : aeval (algebraMap ℂ K (s k) * u) q ≠ 0 := by
        intro h
        rw [h, ν.map_zero] at hqv
        exact WithTop.top_ne_coe hqv
      have h := congrArg ν (comp_mul_aeval (p := p) hq0)
      rw [ν.map_mul, hqv, hpv] at h
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hneg)
      rw [← he, ← WithTop.coe_add, WithTop.coe_inj] at h
      rw [← he] at hneg
      have he0 : e < 0 := WithTop.coe_lt_coe.mp hneg
      have : (p.natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast hdeg
      nlinarith
  · push Not at hun
    have hsu : 0 ≤ ν (algebraMap ℂ K (s k) * u) := by
      rw [ν.map_mul, hν _ (hsk k), zero_add]
      exact hun
    obtain ⟨ρ, hρ, hpos⟩ := exists_root_of_comp_neg ν hν hq hsu hneg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
    refine ν.map_add_eq_of_lt_left (lt_of_lt_of_le hneg (ν.map_le_sum fun k' hk' => ?_))
    have hk'k : k' ≠ k := Finset.ne_of_mem_erase hk'
    have hk'm : k' < m := Finset.mem_range.mp (Finset.mem_of_mem_erase hk')
    exact comp_nonneg_of_ratio ν hν hq (hsk k) (hsk k') hpos
      (fun ρ' hρ' => hratio k hk k' hk'm (Ne.symm hk'k) ρ ρ' hρ hρ')

end Val

end

end Poles

end ConservationLaws
