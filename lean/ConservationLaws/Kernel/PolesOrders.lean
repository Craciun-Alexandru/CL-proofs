/-
The pole-order bookkeeping in the proof of Theorem `app-thm:kernel` (d) by poles
(sections/appendix/c-no-laws.tex, "Proof of Theorem `app-thm:kernel` (d)", second paragraph:
"At a pole of `u_i` of order `N` every variation `u̇_i` has a pole of order at most `N+1`, and it
has no other poles ...").

We use the invariant `v = O(u²)` at the poles of `u` and `v` regular where `u` is, written
`min 0 (ν (u²)) ≤ ν v` for every point `ν`. It is weaker than the bound `N + 1` of the paper
(`Poles.min_le_of_pole_bound`) and it suffices for the last step (`Poles.eq_zero_of_two_poles`).

* `Poles.min_le_val_compDeriv_mul`: for `σ = p / q` with `p, q` without common root, if
  `(u, v)` satisfies the invariant at a point, then `min 0 (ν (σ(u)²)) ≤ ν (σ'(u) v)`. The three
  cases are the paper's: `u` takes the value of a pole `ζ` of order `κ` with multiplicity `m`
  (order of `σ'(u) v` at least `-(κ + 1) m ≥ -2 κ m`); `u` has a pole of order `N` and `σ` grows
  like `z^μ`, `μ ≥ 1` (order at least `-(μ + 1) N ≥ -2 μ N`); `u` has a pole and `σ` is bounded
  at infinity (`σ' = O(z⁻²)`, so `σ'(u) v` is regular). No multiplicity-one condition is needed
  for the invariant.
* `Poles.min_le_val_layer`: the invariant passes to the pre-activations
  `u' = Σ_k W_k σ(u_k) + b` of the next layer and their variations, provided the poles of the
  terms `σ(u_k)` do not cancel in `u'`.
* `Poles.layer_step`: the one-layer step of the descent. If the variation
  `Σ_i (ẇ_i σ(u_i) + w_i σ'(u_i) u̇_i) + ḃ` of a pre-activation of the next layer vanishes,
  `w_i ≠ 0`, every `u_i` has a pole, the pairs `(u_i, u̇_i)` satisfy the invariant, and at the
  points where `u_i` takes the value `ζ` or `ζ'` all `σ(u_k)` with `k ≠ i` are regular, then
  `ẇ_i = 0`, `u̇_i = 0` and `ḃ = 0`.
-/
import ConservationLaws.Kernel.PolesCore

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem natDegree_derivative_mul_le (p q : ℂ[X]) :
    (derivative p * q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [derivative_of_natDegree_zero h, zero_mul, natDegree_zero]
    exact Nat.zero_le _
  · have := natDegree_derivative_le p
    exact natDegree_mul_le.trans (by omega)

theorem natDegree_wronskian_le (p q : ℂ[X]) :
    (derivative p * q - p * derivative q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_derivative_mul_le p q) ?_)
  rw [mul_comm]
  have := natDegree_derivative_mul_le q p
  omega

theorem withTop_coe_le_of_add_le {x : WithTop ℤ} {c d : ℤ}
    (h : (d : WithTop ℤ) ≤ x + (c : WithTop ℤ)) : ((d - c : ℤ) : WithTop ℤ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe x =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.mpr (by omega)

/-- A term `ẇ σ(u) + w σ'(u) v` (with `dw` for `ẇ`) of the variation of a pre-activation of
the next layer. -/
def term (p q : ℂ[X]) (dw w : ℂ) (u v : K) : K :=
  algebraMap ℂ K dw * comp p q u + algebraMap ℂ K w * compDeriv p q u * v

theorem withTop_min_two_le (x : WithTop ℤ) : min 0 (x + x) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, ← WithTop.coe_min, WithTop.coe_le_coe]
    omega

section Val

variable (ν : AddValuation K (WithTop ℤ))
  (hν : ∀ c : ℂ, c ≠ 0 → ν (algebraMap ℂ K c) = 0)
include hν

theorem le_val_aeval_of_neg {u : K} {a : ℤ} (hu : ν u = a) (ha : a < 0) {r : ℂ[X]} {n : ℕ}
    (hr : r.natDegree ≤ n) : ((n * a : ℤ) : WithTop ℤ) ≤ ν (aeval u r) := by
  rw [aeval_eq_sum_range]
  refine ν.map_le_sum (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, ν.map_mul, ν.map_pow, hu, ← WithTop.coe_nsmul, nsmul_eq_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (val_const_nonneg ν hν _))
  refine WithTop.coe_le_coe.mpr ?_
  have : (i : ℤ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
  nlinarith

theorem val_aeval_of_neg {u : K} {a : ℤ} (hu : ν u = a) (ha : a < 0) {r : ℂ[X]} (hr : r ≠ 0) :
    ν (aeval u r) = ((r.natDegree * a : ℤ) : WithTop ℤ) := by
  have e : aeval u r = aeval u r.eraseLead +
      algebraMap ℂ K r.leadingCoeff * u ^ r.natDegree := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow r]
    rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
  have hlead : ν (algebraMap ℂ K r.leadingCoeff * u ^ r.natDegree) =
      ((r.natDegree * a : ℤ) : WithTop ℤ) := by
    rw [ν.map_mul, hν _ (leadingCoeff_ne_zero.mpr hr), zero_add, ν.map_pow, hu,
      ← WithTop.coe_nsmul, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos r.natDegree with h0 | hpos
  · have hc : r.coeff 0 ≠ 0 := by
      intro h
      apply hr
      rw [eq_C_of_natDegree_eq_zero h0, h, C_0]
    have e0 : aeval u r = algebraMap ℂ K (r.coeff 0) := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      rw [aeval_C]
    rw [e0, hν _ hc, h0]
    simp
  · have hlt : ν (algebraMap ℂ K r.leadingCoeff * u ^ r.natDegree) < ν (aeval u r.eraseLead) := by
      rw [hlead]
      refine lt_of_lt_of_le ?_ (le_val_aeval_of_neg ν hν hu ha
        (n := r.natDegree - 1) (eraseLead_natDegree_le r))
      refine WithTop.coe_lt_coe.mpr ?_
      have : ((r.natDegree - 1 : ℕ) : ℤ) = (r.natDegree : ℤ) - 1 := by omega
      rw [this]
      nlinarith
    rw [e, ν.map_add_eq_of_lt_right hlt, hlead]

theorem val_aeval_eq_zero_of_no_root {u : K} (hu : 0 ≤ ν u) {q : ℂ[X]} (hq : q ≠ 0)
    (hroot : ∀ ζ, q.IsRoot ζ → ¬ 0 < ν (u - algebraMap ℂ K ζ)) : ν (aeval u q) = 0 := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := q))
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, q.IsRoot a) →
      ν ((s.map (fun a => aeval u (X - C a))).prod) = 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, ν.map_mul,
        ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))]
      have ha := hroot a (h a (Multiset.mem_cons_self a s))
      have h0 : 0 ≤ ν (u - algebraMap ℂ K a) :=
        le_trans (le_min hu (val_const_nonneg ν hν a)) (ν.map_sub _ _)
      rw [map_sub, aeval_X, aeval_C, le_antisymm (not_lt.mp ha) h0, add_zero]
  rw [← hsplit, map_mul, aeval_C, ν.map_mul, hν _ (leadingCoeff_ne_zero.mpr hq), zero_add,
    map_multiset_prod, Multiset.map_map]
  exact key _ (fun a ha => (mem_roots hq).mp ha)

/-- **The pole-order bookkeeping for one term** ("a point where `u_i` takes the value `ζ ∈ 𝒫` of
pole order `κ` is a pole of order `κ` of the pre-activations, while `σ'(u_i) u̇_i` has order at
most `κ + 1`. At a pole of `u_i` of order `N` let `σ` grow like `z^μ` at infinity ..."), with the
invariant `v = O(u²)` at the poles of `u`: if `(u, v)` satisfies it at the point `ν`, then
`σ'(u) v = O(σ(u)²)` at the poles of `σ(u)` and is regular where `σ(u)` is. -/
theorem min_le_val_compDeriv_mul {p q : ℂ[X]} (hq : q ≠ 0)
    (hcop : ∀ ζ, q.IsRoot ζ → p.eval ζ ≠ 0) {u v : K} (hv : min 0 (ν (u ^ 2)) ≤ ν v) :
    min 0 (ν (comp p q u ^ 2)) ≤ ν (compDeriv p q u * v) := by
  set D := derivative p * q - p * derivative q with hDdef
  by_cases hQ0 : aeval u q = 0
  · simp [compDeriv, hQ0]
  by_cases hD : D = 0
  · simp [compDeriv, ← hDdef, hD]
  have hmul : ν (compDeriv p q u * v) + ν (aeval u q ^ 2) = ν (aeval u D) + ν v := by
    rw [← ν.map_mul, ← ν.map_mul]
    congr 1
    unfold compDeriv
    field_simp
    rw [hDdef]
    ring
  have hcomp : ν (comp p q u) + ν (aeval u q) = ν (aeval u p) := by
    rw [← ν.map_mul]
    congr 1
    unfold comp
    field_simp
  by_cases hneg : ν u < 0
  · -- `u` has a pole
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hneg)
    rw [← ha] at hneg
    have ha0 : a < 0 := WithTop.coe_lt_coe.mp hneg
    have hp : p ≠ 0 := by
      rintro rfl
      exact hD (by simp [hDdef])
    have hqv := val_aeval_of_neg ν hν ha.symm ha0 hq
    have hpv := val_aeval_of_neg ν hν ha.symm ha0 hp
    have hv' : ((2 * a : ℤ) : WithTop ℤ) ≤ ν v := by
      have hle : ((a + a : ℤ) : WithTop ℤ) ≤ 0 := by exact_mod_cast (by omega : a + a ≤ 0)
      rw [ν.map_pow, ← ha, two_nsmul, ← WithTop.coe_add, min_eq_right hle] at hv
      have e : ((2 * a : ℤ) : WithTop ℤ) = ((a + a : ℤ) : WithTop ℤ) := by
        congr 1
        ring
      rw [e]
      exact hv
    set dp := p.natDegree
    set dq := q.natDegree
    have hcompv : ν (comp p q u ^ 2) = ((2 * ((dp - dq) * a) : ℤ) : WithTop ℤ) := by
      rw [hqv, hpv] at hcomp
      have h1 := withTop_coe_le_of_add_le hcomp.ge
      have h2 : ν (comp p q u) ≠ ⊤ := by
        intro h
        rw [h, WithTop.top_add] at hcomp
        exact WithTop.top_ne_coe hcomp
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp h2
      rw [← hc, ← WithTop.coe_add, WithTop.coe_inj] at hcomp
      rw [ν.map_pow, ← hc, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
      push_cast
      linarith
    have key : ∀ n : ℕ, D.natDegree ≤ n →
        min 0 (2 * ((dp - dq) * a)) ≤ ((n : ℤ) + 2 - 2 * dq) * a →
        min 0 (ν (comp p q u ^ 2)) ≤ ν (compDeriv p q u * v) := by
      intro n hn hineq
      have hDv := le_val_aeval_of_neg ν hν ha.symm ha0 hn
      rw [ν.map_pow, hqv, ← WithTop.coe_nsmul, nsmul_eq_mul] at hmul
      have h1 : (((n * a + 2 * a : ℤ)) : WithTop ℤ) ≤
          ν (compDeriv p q u * v) + (((2 : ℕ) : ℤ) * (dq * a) : ℤ) := by
        rw [hmul, WithTop.coe_add]
        exact add_le_add hDv hv'
      refine le_trans ?_ (withTop_coe_le_of_add_le h1)
      rw [hcompv, ← WithTop.coe_zero, ← WithTop.coe_min, WithTop.coe_le_coe]
      push_cast
      linarith
    by_cases hdeg : dp = dq
    · -- `σ` is bounded at infinity with `σ(∞) ≠ 0`: subtract the constant `σ(∞)`
      set c := p.leadingCoeff / q.leadingCoeff with hc
      have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
      have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) hlq
      set p₂ := p - C c * q with hp₂
      have hD₂ : D = derivative p₂ * q - p₂ * derivative q := by
        rw [hDdef, hp₂, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
        ring
      have hp₂0 : p₂ ≠ 0 := by
        intro h
        apply hD
        rw [hD₂, h]
        simp
      have hlt : p₂.natDegree < dq := by
        have hd : (C c * q).degree = p.degree := by
          rw [degree_C_mul hc0, degree_eq_natDegree hq, degree_eq_natDegree hp]
          exact_mod_cast hdeg.symm
        have hl : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hc]
          field_simp
        have := degree_sub_lt_left hd.symm hp hl
        have := natDegree_lt_natDegree hp₂0 this
        omega
      refine key (2 * dq - 2) ?_ ?_
      · rw [hD₂]
        have := natDegree_wronskian_le p₂ q
        omega
      · have hdq : (1 : ℤ) ≤ dq := by exact_mod_cast (by omega : 1 ≤ dq)
        have : ((2 * dq - 2 : ℕ) : ℤ) = 2 * (dq : ℤ) - 2 := by omega
        rw [this, hdeg, sub_self, zero_mul, mul_zero, min_self]
        linarith
    · refine key (dp + dq - 1) (natDegree_wronskian_le p q) ?_
      have : ((dp + dq - 1 : ℕ) : ℤ) = (dp : ℤ) + dq - 1 := by omega
      rw [this]
      rcases lt_or_gt_of_ne hdeg with hlt | hgt
      · -- `σ` vanishes at infinity: `σ'(u) v` is regular
        have : ((dp : ℤ) + dq - 1 + 2 - 2 * dq) * a ≥ 0 := by
          have : (dp : ℤ) + 1 ≤ dq := by exact_mod_cast hlt
          nlinarith
        exact le_trans (min_le_left _ _) this
      · -- `σ` grows like `z^μ`, `μ = dp - dq ≥ 1`
        have : (dq : ℤ) + 1 ≤ dp := by exact_mod_cast hgt
        exact le_trans (min_le_right _ _) (by nlinarith)
  · push Not at hneg
    have hv0 : 0 ≤ ν v := by
      rwa [min_eq_left (by rw [ν.map_pow]; exact nsmul_nonneg hneg 2)] at hv
    by_cases hB : ∃ ζ, q.IsRoot ζ ∧ 0 < ν (u - algebraMap ℂ K ζ)
    · -- `u` takes the value of a pole `ζ` of `σ`
      obtain ⟨ζ, hζ, hpos⟩ := hB
      have ht0 : u - algebraMap ℂ K ζ ≠ 0 := by
        intro h
        apply hQ0
        rw [sub_eq_zero] at h
        rw [h, aeval_algebraMap_apply, coe_aeval_eq_eval, hζ.eq_zero, map_zero]
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ν.ne_top_iff.mpr ht0)
      have hm0 : 0 < m := by rw [← hm] at hpos; exact WithTop.coe_lt_coe.mp hpos
      obtain ⟨q₁, hq₁, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq ζ
      set κ := q.rootMultiplicity ζ
      have hκ : 0 < κ := (rootMultiplicity_pos hq).mpr hζ
      have hq₁ζ : q₁.eval ζ ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
      have hqv : ν (aeval u q) = ((κ * m : ℤ) : WithTop ℤ) := by
        conv_lhs => rw [hq₁]
        rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, ν.map_mul, ν.map_pow,
          val_aeval_of_eval_ne_zero ν hν hpos hq₁ζ, add_zero, ← hm, ← WithTop.coe_nsmul,
          nsmul_eq_mul]
      have hpv : ν (aeval u p) = 0 := val_aeval_of_eval_ne_zero ν hν hpos (hcop ζ hζ)
      have hdvd : (X - C ζ) ^ (κ - 1) ∣ D := by
        have h1 : (X - C ζ) ^ κ ∣ q := ⟨q₁, hq₁⟩
        have h2 : (X - C ζ) ^ (κ - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le κ 1)).trans h1
        exact dvd_sub (h2.mul_left _) ((pow_sub_one_dvd_derivative_of_pow_dvd h1).mul_left _)
      obtain ⟨D₁, hD₁⟩ := hdvd
      have hu0 : 0 ≤ ν u := hneg
      have hDv : ((((κ - 1 : ℕ) : ℤ) * m : ℤ) : WithTop ℤ) ≤ ν (aeval u D) := by
        rw [hD₁, map_mul, map_pow, map_sub, aeval_X, aeval_C, ν.map_mul, ν.map_pow, ← hm,
          ← WithTop.coe_nsmul, nsmul_eq_mul]
        exact le_add_of_nonneg_right (val_aeval_nonneg ν hν hu0 _)
      have hcompv : ν (comp p q u ^ 2) = ((2 * (-(κ * m)) : ℤ) : WithTop ℤ) := by
        rw [hqv, hpv] at hcomp
        have h2 : ν (comp p q u) ≠ ⊤ := by
          intro h
          rw [h, WithTop.top_add] at hcomp
          exact WithTop.top_ne_zero hcomp
        obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp h2
        rw [← hc, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hcomp
        rw [ν.map_pow, ← hc, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul]
        push_cast
        linarith
      rw [ν.map_pow, hqv, ← WithTop.coe_nsmul, nsmul_eq_mul] at hmul
      have h1 : (((((κ - 1 : ℕ) : ℤ) * m : ℤ)) : WithTop ℤ) ≤
          ν (compDeriv p q u * v) + (((2 : ℕ) : ℤ) * (κ * m) : ℤ) := by
        rw [hmul]
        exact le_add_of_le_of_nonneg hDv hv0
      refine le_trans ?_ (withTop_coe_le_of_add_le h1)
      rw [hcompv, ← WithTop.coe_zero, ← WithTop.coe_min, WithTop.coe_le_coe]
      have : ((κ - 1 : ℕ) : ℤ) = (κ : ℤ) - 1 := by omega
      rw [this]
      have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
      push_cast
      refine le_trans (min_le_right _ _) ?_
      nlinarith
    · -- `σ(u)` and `σ'(u)` are regular
      push Not at hB
      have hqv : ν (aeval u q) = 0 :=
        val_aeval_eq_zero_of_no_root ν hν hneg hq (fun ζ hζ => not_lt.mpr (hB ζ hζ))
      have hq2 : ν (aeval u q ^ 2) = 0 := by rw [ν.map_pow, hqv, nsmul_zero]
      rw [hq2, add_zero] at hmul
      rw [hmul]
      exact le_trans (min_le_left _ _)
        (add_nonneg (val_aeval_nonneg ν hν hneg _) hv0)

omit hν [Algebra ℂ K] in
theorem min_zero_val_sq_le_val (x : K) : min 0 (ν (x ^ 2)) ≤ ν x := by
  rw [ν.map_pow, two_nsmul]
  exact withTop_min_two_le _

/-- The bookkeeping for a whole term `ẇ σ(u) + w σ'(u) v` of a variation. -/
theorem min_le_val_term {p q : ℂ[X]} (hq : q ≠ 0) (hcop : ∀ ζ, q.IsRoot ζ → p.eval ζ ≠ 0)
    {u v : K} (hv : min 0 (ν (u ^ 2)) ≤ ν v) (dw w : ℂ) :
    min 0 (ν (comp p q u ^ 2)) ≤ ν (term p q dw w u v) := by
  refine le_trans (le_min ?_ ?_) (ν.map_add _ _)
  · rw [ν.map_mul]
    exact le_trans (min_zero_val_sq_le_val ν _) (le_add_of_nonneg_left (val_const_nonneg ν hν _))
  · rw [mul_assoc, ν.map_mul]
    exact le_trans (min_le_val_compDeriv_mul ν hν hq hcop hv)
      (le_add_of_nonneg_left (val_const_nonneg ν hν _))

/-- **The invariant passes to the next layer**, provided the poles of the terms `σ(u_k)` do not
cancel in the pre-activation `u' = Σ_k W_k σ(u_k) + b` ("For the first claim choose the
direction of the row so that the leading coefficients of the inputs do not cancel"). -/
theorem min_le_val_layer {ι : Type*} [Fintype ι] {p q : ℂ[X]} (hq : q ≠ 0)
    (hcop : ∀ ζ, q.IsRoot ζ → p.eval ζ ≠ 0) {u v : ι → K} (W dW : ι → ℂ) (b db : ℂ)
    (hinv : ∀ k, min 0 (ν (u k ^ 2)) ≤ ν (v k))
    (hcanc : ∀ k, ν (comp p q (u k)) < 0 →
      ν (∑ k, algebraMap ℂ K (W k) * comp p q (u k) + algebraMap ℂ K b) ≤ ν (comp p q (u k))) :
    min 0 (ν ((∑ k, algebraMap ℂ K (W k) * comp p q (u k) + algebraMap ℂ K b) ^ 2)) ≤
      ν (∑ k, term p q (dW k) (W k) (u k) (v k) + algebraMap ℂ K db) := by
  set u' := ∑ k, algebraMap ℂ K (W k) * comp p q (u k) + algebraMap ℂ K b
  refine le_trans (le_min (ν.map_le_sum (fun k _ => ?_)) ?_) (ν.map_add _ _)
  · refine le_trans ?_ (min_le_val_term ν hν hq hcop (hinv k) _ _)
    by_cases hk : ν (comp p q (u k)) < 0
    · have h1 : ν (u' ^ 2) ≤ ν (comp p q (u k) ^ 2) := by
        rw [ν.map_pow, ν.map_pow, two_nsmul, two_nsmul]
        exact add_le_add (hcanc k hk) (hcanc k hk)
      exact min_le_min le_rfl h1
    · push Not at hk
      have h0 : 0 ≤ ν (comp p q (u k) ^ 2) := by
        rw [ν.map_pow]
        exact nsmul_nonneg hk 2
      rw [min_eq_left h0]
      exact min_le_left _ _
  · exact le_trans (min_le_left _ _) (val_const_nonneg ν hν _)

end Val

section Step

variable {ι : Type*} (ν : ι → AddValuation K (WithTop ℤ))
  (hν : ∀ i (c : ℂ), c ≠ 0 → ν i (algebraMap ℂ K c) = 0)
  (hliou : ∀ f : K, (∀ i, 0 ≤ ν i f) → ∃ c : ℂ, f = algebraMap ℂ K c)
include hν hliou

/-- **The one-layer step of the descent** ("Now let the variation of a pre-activation
`Σ_i w_i σ(u_i) + b` of the next layer vanish ... So `s_i = 0` and `u̇_i = 0` for all `i`, and
then `db = 0`"). The hypotheses are those of the paper's genericity: `w_i ≠ 0`, every `u_i` has a
pole, the variations satisfy the pole bound (in the form `u̇_i = O(u_i²)` at the poles of
`u_i`, see `Poles.min_le_of_pole_bound`), and at the points where `u_i` takes the value `ζ` or
`ζ'` the other `σ(u_k)` are regular. -/
theorem layer_step {J : Type*} [Fintype J] [DecidableEq J] {p q : ℂ[X]} (hq : q ≠ 0)
    (hcop : ∀ ζ, q.IsRoot ζ → p.eval ζ ≠ 0) {ζ ζ' : ℂ} (hζ : ζ ≠ ζ') (hζq : q.IsRoot ζ)
    (hζq' : q.IsRoot ζ') {u v : J → K} {w dw : J → ℂ} {db : ℂ} (hw : ∀ i, w i ≠ 0)
    (hpole : ∀ i, ∃ x, ν x (u i) < 0)
    (hinv : ∀ i x, min 0 (ν x (u i ^ 2)) ≤ ν x (v i))
    (hsep : ∀ i k, k ≠ i → ∀ x, (0 < ν x (u i - algebraMap ℂ K ζ) ∨
      0 < ν x (u i - algebraMap ℂ K ζ')) → 0 ≤ ν x (comp p q (u k)))
    (hvar : ∑ i, term p q (dw i) (w i) (u i) (v i) + algebraMap ℂ K db = 0) :
    (∀ i, dw i = 0 ∧ v i = 0) ∧ db = 0 := by
  have hi : ∀ i, dw i = 0 ∧ v i = 0 := by
    intro i
    have hreg : ∀ x, (0 < ν x (u i - algebraMap ℂ K ζ) ∨ 0 < ν x (u i - algebraMap ℂ K ζ')) →
        0 ≤ ν x (algebraMap ℂ K (dw i / w i) * comp p q (u i) +
          compDeriv p q (u i) * v i) := by
      intro x hx
      have hrest : 0 ≤ ν x (∑ k ∈ Finset.univ.erase i, term p q (dw k) (w k) (u k) (v k) +
          algebraMap ℂ K db) := by
        refine le_trans (le_min (ν x |>.map_le_sum (fun k hk => ?_)) ?_) ((ν x).map_add _ _)
        · have hki : k ≠ i := Finset.ne_of_mem_erase hk
          have h0 : 0 ≤ ν x (comp p q (u k) ^ 2) := by
            rw [(ν x).map_pow]
            exact nsmul_nonneg (hsep i k hki x hx) 2
          have := min_le_val_term (ν x) (hν x) hq hcop (hinv k x) (dw k) (w k)
          rwa [min_eq_left h0] at this
        · exact val_const_nonneg (ν x) (hν x) db
      have hTi : term p q (dw i) (w i) (u i) (v i) =
          -(∑ k ∈ Finset.univ.erase i, term p q (dw k) (w k) (u k) (v k) +
            algebraMap ℂ K db) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hvar
        linear_combination hvar
      have hE : algebraMap ℂ K (dw i / w i) * comp p q (u i) + compDeriv p q (u i) * v i =
          algebraMap ℂ K (w i)⁻¹ * term p q (dw i) (w i) (u i) (v i) := by
        have hwK : algebraMap ℂ K (w i) ≠ 0 := (_root_.map_ne_zero _).mpr (hw i)
        rw [term, map_div₀, map_inv₀]
        field_simp
      rw [hE, (ν x).map_mul, hν x _ (inv_ne_zero (hw i)), zero_add, hTi, (ν x).map_neg]
      exact hrest
    have hroot : ∀ ζ, q.IsRoot ζ → 0 < q.rootMultiplicity ζ := fun ζ h =>
      (rootMultiplicity_pos hq).mpr h
    obtain ⟨hs, hv⟩ := eq_zero_of_two_poles ν hν hliou hq hζ (hcop ζ hζq) (hcop ζ' hζq')
      (hroot ζ hζq) (hroot ζ' hζq') (hpole i) (hinv i) hreg
    exact ⟨(div_eq_zero_iff.mp hs).resolve_right (hw i), hv⟩
  refine ⟨hi, ?_⟩
  have : ∀ i, term p q (dw i) (w i) (u i) (v i) = 0 := fun i => by
    simp [term, (hi i).1, (hi i).2]
  simp only [this, Finset.sum_const_zero, zero_add] at hvar
  exact (_root_.map_eq_zero _).mp hvar

end Step

end

end Poles

end ConservationLaws
