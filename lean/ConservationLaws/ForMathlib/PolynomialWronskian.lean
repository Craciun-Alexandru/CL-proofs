/-
Degrees and orders at `0` of the Wronskian `W(a, b) = a b' - a' b` of two polynomials, and
logarithmic derivatives of quotients written with the Wronskian
(`U · W(b, a) = V · a · b` says that `a/b` has logarithmic derivative `V/U`).

Mathlib has `Polynomial.wronskian` with `natDegree_wronskian_lt_add` and
`IsCoprime.wronskian_eq_zero_iff`; this file adds the leading coefficient in degree
`deg a + deg b - 1`, the consequence "`W(a, b) = 0` implies `a = c b`", and the product rules.
This file does not depend on the project.
-/
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.FieldSimp

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The coefficient of `a * b'` in degree `deg a + deg b - 1`. -/
theorem coeff_mul_derivative_natDegree (a b : R[X]) :
    (a * derivative b).coeff (a.natDegree + b.natDegree - 1)
      = (b.natDegree : R) * a.leadingCoeff * b.leadingCoeff := by
  rcases Nat.eq_zero_or_pos b.natDegree with h0 | hpos
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, coeff_zero, natDegree_C,
      Nat.cast_zero, zero_mul, zero_mul]
  · have he : a.natDegree + b.natDegree - 1 = a.natDegree + (b.natDegree - 1) := by omega
    rw [he, coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le b), coeff_derivative,
      Nat.sub_add_cancel hpos, leadingCoeff, leadingCoeff]
    rw [Nat.cast_sub hpos]
    push_cast
    ring

/-- The coefficient of the Wronskian in degree `deg a + deg b - 1`. -/
theorem coeff_wronskian_natDegree (a b : R[X]) :
    (wronskian a b).coeff (a.natDegree + b.natDegree - 1)
      = ((b.natDegree : R) - a.natDegree) * a.leadingCoeff * b.leadingCoeff := by
  rw [wronskian, coeff_sub, coeff_mul_derivative_natDegree, mul_comm (derivative a) b,
    add_comm a.natDegree, coeff_mul_derivative_natDegree]
  ring

/-- Product rule for the Wronskian of products. -/
theorem wronskian_mul_mul (a₁ a₂ b₁ b₂ : R[X]) :
    wronskian (b₁ * b₂) (a₁ * a₂)
      = a₂ * b₂ * wronskian b₁ a₁ + a₁ * b₁ * wronskian b₂ a₂ := by
  simp only [wronskian, derivative_mul]
  ring

/-- Logarithmic derivatives add: if `a₁/b₁` and `a₂/b₂` have logarithmic derivatives `V₁/U`
and `V₂/U`, then `a₁a₂/(b₁b₂)` has logarithmic derivative `(V₁ + V₂)/U`. -/
theorem logDeriv_mul {U V₁ V₂ a₁ a₂ b₁ b₂ : R[X]} (h₁ : U * wronskian b₁ a₁ = V₁ * a₁ * b₁)
    (h₂ : U * wronskian b₂ a₂ = V₂ * a₂ * b₂) :
    U * wronskian (b₁ * b₂) (a₁ * a₂) = (V₁ + V₂) * (a₁ * a₂) * (b₁ * b₂) := by
  rw [wronskian_mul_mul]
  linear_combination a₂ * b₂ * h₁ + a₁ * b₁ * h₂

/-- Logarithmic derivative of a power. -/
theorem logDeriv_pow {U V a b : R[X]} (h : U * wronskian b a = V * a * b) (k : ℕ) :
    U * wronskian (b ^ k) (a ^ k) = (C (k : R) * V) * a ^ k * b ^ k := by
  induction k with
  | zero => simp [wronskian]
  | succ k ih =>
    rw [pow_succ, pow_succ, logDeriv_mul ih h]
    simp only [Nat.cast_succ, C_add, C_1]
    ring

/-- Logarithmic derivative of a polynomial (`b = 1`). -/
theorem logDeriv_one_left {U V a : R[X]} (h : U * derivative a = V * a) :
    U * wronskian 1 a = V * a * 1 := by
  simp [wronskian, h]

/-- Logarithmic derivative of an inverse polynomial (`a = 1`). -/
theorem logDeriv_one_right {U V b : R[X]} (h : U * derivative b = V * b) :
    U * wronskian b 1 = (-V) * 1 * b := by
  simp only [wronskian, derivative_one, mul_zero, zero_sub, mul_one]
  linear_combination -h

/-- The Wronskian of `X^(r+1) * u` with `b`, with the factor `X^r` taken out. -/
theorem wronskian_X_pow_mul (b u : R[X]) (r : ℕ) :
    wronskian b (X ^ (r + 1) * u)
      = X ^ r * (C ((r + 1 : ℕ) : R) * u * b + X * wronskian b u) := by
  simp only [wronskian, derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
  simp only [map_natCast]
  ring

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- If `deg a ≠ deg b`, the Wronskian has degree `deg a + deg b - 1`. -/
theorem natDegree_wronskian_of_ne {a b : R[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a.natDegree ≠ b.natDegree) :
    (wronskian a b).natDegree = a.natDegree + b.natDegree - 1 ∧
      (wronskian a b).leadingCoeff
        = ((b.natDegree : R) - a.natDegree) * a.leadingCoeff * b.leadingCoeff := by
  have hc : (wronskian a b).coeff (a.natDegree + b.natDegree - 1) ≠ 0 := by
    rw [coeff_wronskian_natDegree]
    refine mul_ne_zero (mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr ha))
      (leadingCoeff_ne_zero.mpr hb)
    rw [sub_ne_zero]
    exact fun h => hne (Nat.cast_injective h).symm
  have hw : wronskian a b ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  have hlt := natDegree_wronskian_lt_add hw
  have hd : (wronskian a b).natDegree = a.natDegree + b.natDegree - 1 :=
    le_antisymm (by omega) (le_natDegree_of_ne_zero hc)
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, coeff_wronskian_natDegree]

/-- The Wronskian of two nonzero polynomials of different degrees is nonzero. -/
theorem wronskian_ne_zero_of_natDegree_ne {a b : R[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a.natDegree ≠ b.natDegree) : wronskian a b ≠ 0 := by
  intro h
  have := (natDegree_wronskian_of_ne ha hb hne).2
  rw [h, leadingCoeff_zero] at this
  have h2 : ((b.natDegree : R) - a.natDegree) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hne (Nat.cast_injective h).symm
  exact mul_ne_zero (mul_ne_zero h2 (leadingCoeff_ne_zero.mpr ha))
    (leadingCoeff_ne_zero.mpr hb) this.symm

end Domain

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- If the Wronskian of `a` and `b ≠ 0` vanishes, then `a` is a constant multiple of `b`. -/
theorem eq_C_mul_of_wronskian_eq_zero {a b : K[X]} (hb : b ≠ 0) (h : wronskian a b = 0) :
    ∃ c : K, a = C c * b := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, C_0, zero_mul]⟩
  have hdeg : a.natDegree = b.natDegree := by
    by_contra hne
    exact wronskian_ne_zero_of_natDegree_ne ha hb hne h
  set c := a.leadingCoeff / b.leadingCoeff
  refine ⟨c, ?_⟩
  by_contra hne
  have h1 : a - C c * b ≠ 0 := sub_ne_zero.mpr hne
  have hw : wronskian (a - C c * b) b = 0 := by
    have : wronskian (C c * b) b = C c * wronskian b b := by
      simp only [wronskian, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    rw [sub_eq_add_neg, wronskian_add_left, wronskian_neg_left, this, wronskian_self_eq_zero,
      h]
    simp
  have hb0 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  have hcoef : (a - C c * b).coeff b.natDegree = 0 := by
    rw [coeff_sub, coeff_C_mul, ← leadingCoeff, ← hdeg, ← leadingCoeff]
    simp only [c, div_mul_cancel₀ _ hb0, sub_self]
  have hle : (a - C c * b).natDegree ≤ b.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le hdeg.le ?_)
    exact (natDegree_C_mul_le _ _)
  have hlt : (a - C c * b).natDegree ≠ b.natDegree := by
    intro heq
    apply h1
    rw [← leadingCoeff_eq_zero, leadingCoeff, heq, hcoef]
  exact wronskian_ne_zero_of_natDegree_ne h1 hb hlt hw

end Field

section XPow

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- A nonzero polynomial is `X^r * q` with `q(0) ≠ 0`. -/
theorem exists_eq_X_pow_mul_eval_zero_ne_zero {p : R[X]} (hp : p ≠ 0) :
    ∃ (r : ℕ) (q : R[X]), p = X ^ r * q ∧ q.eval 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at hq hnd
  refine ⟨_, q, hq, ?_⟩
  rw [X_dvd_iff, coeff_zero_eq_eval_zero] at hnd
  exact hnd

/-- The order at `0` is well defined: `X^a P = X^b Q` with `P(0), Q(0) ≠ 0` forces `a = b`. -/
theorem eq_of_X_pow_mul_eq_X_pow_mul {a b : ℕ} {P Q : R[X]} (hP : P.eval 0 ≠ 0)
    (hQ : Q.eval 0 ≠ 0) (h : X ^ a * P = X ^ b * Q) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have h2 : X ^ a * P = X ^ a * (X ^ (b - a) * Q) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le]
    have h3 := mul_left_cancel₀ (pow_ne_zero a X_ne_zero) h2
    apply hP
    rw [h3, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · exact hab
  · exfalso
    have h2 : X ^ b * Q = X ^ b * (X ^ (a - b) * P) := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le]
    have h3 := mul_left_cancel₀ (pow_ne_zero b X_ne_zero) h2
    apply hQ
    rw [h3, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]

end XPow

section Expand

variable {R : Type*} [CommRing R]

/-- A polynomial whose coefficients vanish off the multiples of `p` is `expand p` of its
contraction. -/
theorem expand_contract_of_coeff {p : ℕ} (hp : p ≠ 0) {f : R[X]}
    (hf : ∀ n, ¬ p ∣ n → f.coeff n = 0) : expand R p (contract p f) = f := by
  ext n
  rw [coeff_expand (Nat.pos_of_ne_zero hp), coeff_contract hp]
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · exact (hf n h).symm

/-- The coefficients of `X * p'`. -/
theorem coeff_X_mul_derivative (p : R[X]) (n : ℕ) :
    (X * derivative p).coeff n = p.coeff n * n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

end Expand

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial whose derivative is a monomial `κ X^n` is a binomial. -/
theorem eq_of_derivative_eq_C_mul_X_pow {B : K[X]} {κ : K} {n : ℕ}
    (h : derivative B = C κ * X ^ n) :
    B = C (κ / (n + 1)) * X ^ (n + 1) + C (B.eval 0) := by
  ext i
  rcases i with _ | i
  · simp [coeff_zero_eq_eval_zero]
  · have h1 := congrArg (fun p => p.coeff i) h
    simp only [coeff_derivative, coeff_C_mul, coeff_X_pow] at h1
    rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, if_neg (Nat.succ_ne_zero i), add_zero]
    have hi : ((i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    by_cases h3 : i = n
    · subst h3
      rw [if_pos rfl] at h1
      rw [if_pos rfl]
      field_simp
      linear_combination h1
    · rw [if_neg h3] at h1
      rw [if_neg (by omega), mul_zero]
      rcases mul_eq_zero.mp (h1.trans (mul_zero κ)) with h4 | h4
      · exact h4
      · exact absurd h4 hi

/-- **Invariance under `z ↦ ωz`, by coefficients.** If `U` and `V` are polynomials in `X^m`,
`U(0) ≠ 0`, `V(0) = 0`, and `U · X B' = V · B`, then `B` is a polynomial in `X^m`. -/
theorem coeff_eq_zero_of_mul_X_derivative {m : ℕ} {U V B : K[X]}
    (hU : ∀ i, ¬ m ∣ i → U.coeff i = 0) (hV : ∀ i, ¬ m ∣ i → V.coeff i = 0)
    (hU0 : U.coeff 0 ≠ 0) (hV0 : V.coeff 0 = 0) (h : U * (X * derivative B) = V * B) :
    ∀ i, ¬ m ∣ i → B.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hi (dvd_zero m)
  have key : ∀ x ∈ Finset.antidiagonal i, x ≠ (0, i) → ∀ W : K[X],
      (∀ j, ¬ m ∣ j → W.coeff j = 0) → W.coeff x.1 * B.coeff x.2 = 0 := by
    intro x hx hne W hW
    rw [Finset.mem_antidiagonal] at hx
    have ha : x.1 ≠ 0 := by
      intro h0
      apply hne
      ext
      · exact h0
      · simp only
        omega
    by_cases hm : m ∣ x.1
    · have hb : ¬ m ∣ x.2 := fun hb => hi (hx ▸ dvd_add hm hb)
      rw [ih x.2 (by omega) hb, mul_zero]
    · rw [hW _ hm, zero_mul]
  have h1 : (U * (X * derivative B)).coeff i = (V * B).coeff i := by rw [h]
  rw [coeff_mul, coeff_mul, Finset.sum_eq_single (0, i), Finset.sum_eq_zero] at h1
  · rw [coeff_X_mul_derivative] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hU0
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd (Nat.cast_eq_zero.mp h3) hi0
  · intro x hx
    by_cases hne : x = (0, i)
    · rw [hne]
      simp only [hV0, zero_mul]
    · exact key x hx hne V hV
  · intro x hx hne
    rw [coeff_X_mul_derivative, ← mul_assoc]
    rw [key x hx hne U hU, zero_mul]
  · intro h0
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add i)) h0

end Field

section Monomial

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem wronskian_C_mul_right (b a : K[X]) (c : K) :
    wronskian b (C c * a) = C c * wronskian b a := by
  simp only [wronskian, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

/-- **Wronskian a monomial.** If `A(0), B(0) ≠ 0`, `deg A = deg B` and `W(B, A) = κ X^n` with
`κ ≠ 0`, then `A` and `B` are linear combinations of `1` and `X^(n+1)`. -/
theorem exists_eq_of_wronskian_eq_C_mul_X_pow {A B : K[X]} (hA0 : A.eval 0 ≠ 0)
    (hB0 : B.eval 0 ≠ 0) (hd : A.natDegree = B.natDegree) {κ : K} (hκ : κ ≠ 0) {n : ℕ}
    (hW : wronskian B A = C κ * X ^ n) :
    ∃ a b c d : K, A = C a * X ^ (n + 1) + C b ∧ B = C c * X ^ (n + 1) + C d := by
  have hA : A ≠ 0 := fun h => hA0 (by rw [h, eval_zero])
  have hB : B ≠ 0 := fun h => hB0 (by rw [h, eval_zero])
  have hXn : ∀ c : K, c ≠ 0 → C c * X ^ n ≠ 0 := fun c hc =>
    mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero n X_ne_zero)
  -- the combination vanishing at `0`
  set U := C (B.eval 0) * A - C (A.eval 0) * B with hU
  have hWU : wronskian B U = C (B.eval 0 * κ) * X ^ n := by
    rw [hU, sub_eq_add_neg, wronskian_add_right, wronskian_neg_right, wronskian_C_mul_right,
      wronskian_C_mul_right, wronskian_self_eq_zero, hW, C_mul]
    ring
  have hU0 : U ≠ 0 := by
    intro h
    rw [h, wronskian_zero_right] at hWU
    exact hXn _ (mul_ne_zero hB0 hκ) hWU.symm
  obtain ⟨r, U₁, hU₁, hU₁0⟩ := exists_eq_X_pow_mul_eval_zero_ne_zero hU0
  have hr : r ≠ 0 := by
    rintro rfl
    have : U.eval 0 = 0 := by rw [hU]; simp only [eval_sub, eval_mul, eval_C]; ring
    rw [hU₁, pow_zero, one_mul] at this
    exact hU₁0 this
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hr' : r' = n := by
    have h1 := hWU
    rw [hU₁, wronskian_X_pow_mul] at h1
    refine eq_of_X_pow_mul_eq_X_pow_mul ?_ ?_ (h1.trans (mul_comm _ _))
    · simp only [eval_add, eval_mul, eval_C, eval_X, zero_mul, add_zero]
      refine mul_ne_zero (mul_ne_zero ?_ hU₁0) hB0
      exact_mod_cast Nat.succ_ne_zero r'
    · rw [eval_C]
      exact mul_ne_zero hB0 hκ
  subst hr'
  -- the combination of lower degree
  set V := C B.leadingCoeff * A - C A.leadingCoeff * B with hV
  have hWV : wronskian B V = C (B.leadingCoeff * κ) * X ^ r' := by
    rw [hV, sub_eq_add_neg, wronskian_add_right, wronskian_neg_right, wronskian_C_mul_right,
      wronskian_C_mul_right, wronskian_self_eq_zero, hW, C_mul]
    ring
  have hlB : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hlA : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
  have hV0 : V ≠ 0 := by
    intro h
    rw [h, wronskian_zero_right] at hWV
    exact hXn _ (mul_ne_zero hlB hκ) hWV.symm
  have hVle : V.natDegree ≤ B.natDegree := by
    rw [hV]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans hd.le
    · exact natDegree_C_mul_le _ _
  have hVne : V.natDegree ≠ B.natDegree := by
    intro heq
    apply hV0
    rw [← leadingCoeff_eq_zero, leadingCoeff, heq, hV, coeff_sub, coeff_C_mul, coeff_C_mul,
      ← hd, ← leadingCoeff, hd, ← leadingCoeff]
    ring
  have hdegV := (natDegree_wronskian_of_ne hB hV0 (Ne.symm hVne)).1
  rw [hWV, natDegree_C_mul_X_pow _ _ (mul_ne_zero hlB hκ)] at hdegV
  have hU₁ne : U₁ ≠ 0 := fun h => hU₁0 (by rw [h, eval_zero])
  have hdegU : U.natDegree = r' + 1 + U₁.natDegree := by
    rw [hU₁, natDegree_mul (pow_ne_zero _ X_ne_zero) hU₁ne, natDegree_X_pow]
  have hUle : U.natDegree ≤ B.natDegree := by
    rw [hU]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans hd.le
    · exact natDegree_C_mul_le _ _
  have hU₁c : U₁.natDegree = 0 := by omega
  have hVc : V.natDegree = 0 := by omega
  set u := U₁.coeff 0
  set v := V.coeff 0
  have hUu : U = C u * X ^ (r' + 1) := by
    rw [hU₁, eq_C_of_natDegree_eq_zero hU₁c]
    ring
  have hVv : V = C v := eq_C_of_natDegree_eq_zero hVc
  have hu : u ≠ 0 := by
    intro h
    apply hU0
    rw [hUu, h, C_0, zero_mul]
  -- solve the linear system
  set δ := A.eval 0 * B.leadingCoeff - A.leadingCoeff * B.eval 0
  have eA : C (A.eval 0) * V - C A.leadingCoeff * U = C δ * A := by
    rw [hV, hU]
    simp only [δ, C_sub, C_mul]
    ring
  have eB : C (B.eval 0) * V - C B.leadingCoeff * U = C δ * B := by
    rw [hV, hU]
    simp only [δ, C_sub, C_mul]
    ring
  have hδ : δ ≠ 0 := by
    intro h0
    rw [h0, C_0, zero_mul, hVv, hUu] at eA
    have := congrArg (fun p => p.coeff (r' + 1)) eA
    simp only [coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, coeff_zero,
      if_neg (Nat.succ_ne_zero r')] at this
    simp only [mul_zero, mul_one, zero_sub, neg_eq_zero, if_true] at this
    exact mul_ne_zero hlA hu this
  have hc : ∀ x : K, δ * (x / δ) = x := fun x => by field_simp
  refine ⟨-(A.leadingCoeff * u) / δ, A.eval 0 * v / δ, -(B.leadingCoeff * u) / δ,
    B.eval 0 * v / δ, ?_, ?_⟩
  · apply mul_left_cancel₀ (C_ne_zero.mpr hδ)
    rw [← eA, hVv, hUu]
    have e1 : ∀ x y : K, C δ * (C (x / δ) * X ^ (r' + 1) + C (y / δ))
        = C (δ * (x / δ)) * X ^ (r' + 1) + C (δ * (y / δ)) := fun x y => by
      simp only [C_mul]; ring
    rw [e1, hc, hc]
    simp only [C_mul, C_neg]
    ring
  · apply mul_left_cancel₀ (C_ne_zero.mpr hδ)
    rw [← eB, hVv, hUu]
    have e1 : ∀ x y : K, C δ * (C (x / δ) * X ^ (r' + 1) + C (y / δ))
        = C (δ * (x / δ)) * X ^ (r' + 1) + C (δ * (y / δ)) := fun x y => by
      simp only [C_mul]; ring
    rw [e1, hc, hc]
    simp only [C_mul, C_neg]
    ring

end Monomial

end Polynomial
