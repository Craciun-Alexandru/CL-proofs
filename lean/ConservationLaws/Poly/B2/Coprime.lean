/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.ForMathlib.HomogeneousFactor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Associated

/-!
# Lemma COP (coprimality) of the B2 blueprint

blueprint `polynomial-b2` §2.3 (WP-B2, the explicit-polynomial part). For
`a : Fin d → ℝ` injective with positive entries, in `ℝ[v_1, …, v_d]`:
* `cop_fpow`: for `d ≥ 2` and `0 < r < s`, `f_r = Σ a_i v_i^r` and `f_s` have no irreducible
  common factor;
* `cop_D1_D2`: for `2 < r < s`,
  `D1 = Π_i a_i v_i^{s−r} · Π_{i<k} (a_k v_k^{r−2} − a_i v_i^{r−2})` and
  `D2 = Π_{i<k} (a_k v_k^{s−2} − a_i v_i^{s−2})` have no irreducible common factor;
* `cop_D1_of_not_X_dvd`: for `r = 2`, `D1` (a nonzero constant times a monomial) has no
  irreducible common factor with any `D3` which no variable divides.

The proof is real except for one complex root: an irreducible common factor `π` is homogeneous of
positive degree (`IsWeightedHomogeneous.of_dvd`). Restricted to a coordinate line through two
coordinates `i, k` (`restr i k`: `v_i ↦ T`, `v_k ↦ 1`, others `↦ 0`) it divides two binomials
`u T^p + v`, `u T^q + v` with `|u| ≠ |v|`, which have no common complex root (`|T| = 1` would follow);
so both restrictions `restr i k π`, `restr k i π` are constant, and by homogeneity the first is
`0`, which is impossible. When the two binomial factors of `D1`, `D2` use different pairs of
coordinates, `π` does not involve a coordinate `u` of the first pair, so `π` vanishes at the
`u`-th unit vector, while the first factor does not.
-/

set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Cop

open MvPolynomial

variable {d : ℕ}

/-- The polynomial `f_k = Σ_i a_i v_i^k`. -/
noncomputable def fpow (a : Fin d → ℝ) (k : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (a i) * X i ^ k

/-- The pairs `i < k`. -/
def pairs (d : ℕ) : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2

/-- The binomial `a_k v_k^p − a_i v_i^p`. -/
noncomputable def bin (a : Fin d → ℝ) (p : ℕ) (q : Fin d × Fin d) : MvPolynomial (Fin d) ℝ :=
  C (a q.2) * X q.2 ^ p - C (a q.1) * X q.1 ^ p

/-- `D1 = Π_i a_i v_i^{s−r} · Π_{i<k} (a_k v_k^{r−2} − a_i v_i^{r−2})`. -/
noncomputable def D1 (a : Fin d → ℝ) (r s : ℕ) : MvPolynomial (Fin d) ℝ :=
  (∏ i, C (a i) * X i ^ (s - r)) * ∏ q ∈ pairs d, bin a (r - 2) q

/-- `D2 = Π_{i<k} (a_k v_k^{s−2} − a_i v_i^{s−2})`. -/
noncomputable def D2 (a : Fin d → ℝ) (s : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ q ∈ pairs d, bin a (s - 2) q

/-! ### Restriction to a coordinate line -/

/-- `v_i ↦ T`, `v_k ↦ 1`, the other coordinates `↦ 0`. -/
noncomputable def img (i k : Fin d) (m : Fin d) : Polynomial ℝ :=
  if m = i then Polynomial.X else if m = k then 1 else 0

/-- The restriction to the line `v_i = T`, `v_k = 1`, other coordinates `0`. -/
noncomputable def restr (i k : Fin d) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval (img i k)

theorem eval_restr (i k : Fin d) (x : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    (restr i k p).eval x = eval (fun m => (img i k m).eval x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restr]
  | add p q hp hq => simp [hp, hq]
  | mul_X p m hp => simp [restr, hp] at hp ⊢

theorem eval_img (i k : Fin d) (x : ℝ) (m : Fin d) :
    (img i k m).eval x = if m = i then x else if m = k then 1 else 0 := by
  unfold img; split_ifs <;> simp

theorem restr_X_pow (i k : Fin d) (hik : i ≠ k) {p : ℕ} (hp : 0 < p) (m : Fin d) :
    restr i k (X m ^ p) = if m = i then Polynomial.X ^ p else if m = k then 1 else 0 := by
  simp only [restr, map_pow, aeval_X, img]
  split_ifs <;> simp [zero_pow hp.ne']

theorem restr_fpow (a : Fin d → ℝ) (i k : Fin d) (hik : i ≠ k) {p : ℕ} (hp : 0 < p) :
    restr i k (fpow a p) = Polynomial.C (a i) * Polynomial.X ^ p + Polynomial.C (a k) := by
  rw [fpow, map_sum, Fintype.sum_eq_add i k hik]
  · simp only [map_mul, restr_X_pow i k hik hp, if_pos rfl, if_neg hik.symm]
    simp [restr]
  · intro m hm
    rw [map_mul, restr_X_pow i k hik hp, if_neg hm.1, if_neg hm.2, mul_zero]

theorem restr_bin (a : Fin d → ℝ) (i k : Fin d) (hik : i ≠ k) {p : ℕ} (hp : 0 < p) :
    restr i k (bin a p (i, k)) = Polynomial.C (-a i) * Polynomial.X ^ p + Polynomial.C (a k) := by
  simp only [bin, map_sub, map_mul, restr_X_pow i k hik hp, if_pos rfl, if_neg hik.symm]
  simp [restr]; ring

theorem restr_bin' (a : Fin d → ℝ) (i k : Fin d) (hik : i ≠ k) {p : ℕ} (hp : 0 < p) :
    restr k i (bin a p (i, k)) = Polynomial.C (a k) * Polynomial.X ^ p + Polynomial.C (-a i) := by
  simp only [bin, map_sub, map_mul, restr_X_pow k i hik.symm hp, if_pos rfl, if_neg hik]
  simp [restr]; ring

/-! ### The two-variable lemmas -/

/-- Two binomials `u T^p + v`, `u T^q + v` with `|u| ≠ |v|`, `0 < p < q`, have no common factor of
positive degree. -/
theorem natDegree_eq_zero_of_dvd_binomials {Q : Polynomial ℝ} {u v : ℝ} (hu : u ≠ 0)
    (hv : v ≠ 0) (huv : |u| ≠ |v|) {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (h1 : Q ∣ Polynomial.C u * Polynomial.X ^ p + Polynomial.C v)
    (h2 : Q ∣ Polynomial.C u * Polynomial.X ^ q + Polynomial.C v) : Q.natDegree = 0 := by
  by_contra hQ
  have hdeg : 0 < (Q.map (algebraMap ℝ ℂ)).degree := by
    rw [Polynomial.degree_map]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hQ)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have e1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (Polynomial.map_dvd (algebraMap ℝ ℂ) h1) hz
  have e2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
    (Polynomial.map_dvd (algebraMap ℝ ℂ) h2) hz
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at e1 e2
  have n1 : ‖(algebraMap ℝ ℂ u)‖ * ‖z‖ ^ p = ‖(algebraMap ℝ ℂ v)‖ := by
    rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_left e1, norm_neg]
  have n2 : ‖(algebraMap ℝ ℂ u)‖ * ‖z‖ ^ q = ‖(algebraMap ℝ ℂ v)‖ := by
    rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_left e2, norm_neg]
  simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at n1 n2
  have hu' : |u| ≠ 0 := abs_ne_zero.mpr hu
  have hz0 : ‖z‖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne', mul_zero] at n1
    exact hv (abs_eq_zero.mp n1.symm)
  have hpow : ‖z‖ ^ p = ‖z‖ ^ q := mul_left_cancel₀ hu' (n1.trans n2.symm)
  have hqp : ‖z‖ ^ (q - p) = 1 := by
    have e : ‖z‖ ^ q = ‖z‖ ^ p * ‖z‖ ^ (q - p) := by rw [← pow_add]; congr 1; omega
    rw [e] at hpow
    exact (mul_eq_left₀ (pow_ne_zero _ hz0)).mp hpow.symm
  have h1z : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hqp
  rw [h1z, one_pow, mul_one] at n1
  exact huv n1

/-- A homogeneous polynomial of positive degree whose restrictions to the lines through the
coordinates `i, k` in both orders are constant restricts to `0`. -/
theorem restr_eq_zero_of_isHomogeneous {π : MvPolynomial (Fin d) ℝ} {e : ℕ}
    (hπ : π.IsHomogeneous e) (he : 1 ≤ e) {i k : Fin d} (hik : i ≠ k)
    (h1 : (restr i k π).natDegree = 0) (h2 : (restr k i π).natDegree = 0) : restr i k π = 0 := by
  set c1 := (restr i k π).coeff 0
  set c2 := (restr k i π).coeff 0
  have hc1 : ∀ x, (restr i k π).eval x = c1 := fun x => by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h1]
    rw [Polynomial.eval_C]
  have hc2 : ∀ x, (restr k i π).eval x = c2 := fun x => by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h2]
    rw [Polynomial.eval_C]
  have key : ∀ x : ℝ, x ≠ 0 → c1 = x ^ e * c2 := by
    intro x hx
    rw [← hc1 x, ← hc2 x⁻¹, eval_restr, eval_restr, ← hπ.eval_smul]
    have hpt : (fun m => (img i k m).eval x) = x • fun m => (img k i m).eval x⁻¹ := by
      funext m
      simp only [eval_img, Pi.smul_apply, smul_eq_mul]
      by_cases hmi : m = i
      · subst hmi; simp [hik]
      · by_cases hmk : m = k
        · subst hmk; simp [hmi, hx]
        · simp [hmi, hmk]
    rw [hpt]
  have k1 := key 1 one_ne_zero
  have k2 := key 2 two_ne_zero
  rw [one_pow, one_mul] at k1
  rw [← k1] at k2
  have h2e : (2 : ℝ) ^ e ≠ 1 := (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)).ne'
  have hc : c1 = 0 := by
    by_contra hc
    apply h2e
    have := k2.symm
    field_simp at this
    linarith [this]
  rw [Polynomial.eq_C_of_natDegree_eq_zero h1]
  show Polynomial.C c1 = 0
  rw [hc, map_zero]

/-! ### Irreducible factors of homogeneous polynomials -/

/-- An irreducible factor of a nonzero homogeneous polynomial is homogeneous of positive
degree. -/
theorem exists_isHomogeneous_of_dvd {π F : MvPolynomial (Fin d) ℝ} {n : ℕ}
    (hπ : Irreducible π) (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hdvd : π ∣ F) :
    ∃ e, 1 ≤ e ∧ π.IsHomogeneous e := by
  obtain ⟨e, he⟩ := IsWeightedHomogeneous.of_dvd hF hF0 hdvd
  refine ⟨e, ?_, he⟩
  by_contra h0
  have he0 : e = 0 := by omega
  subst he0
  have ht : π.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := π)).mpr he
  rw [totalDegree_eq_zero_iff_eq_C] at ht
  apply hπ.not_isUnit
  rw [ht]
  have hc : π.coeff 0 ≠ 0 := fun hc => hπ.ne_zero (by rw [ht, hc, map_zero])
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem isHomogeneous_C_mul_X_pow (c : ℝ) (i : Fin d) (p : ℕ) :
    (C c * X i ^ p : MvPolynomial (Fin d) ℝ).IsHomogeneous p := by
  simpa using (isHomogeneous_C (Fin d) c).mul (isHomogeneous_X_pow i p)

theorem isHomogeneous_bin (a : Fin d → ℝ) (p : ℕ) (q : Fin d × Fin d) :
    (bin a p q).IsHomogeneous p := by
  have h1 := isHomogeneous_C_mul_X_pow (a q.2) q.2 p
  have h2 := isHomogeneous_C_mul_X_pow (a q.1) q.1 p
  rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
  exact Submodule.sub_mem _ h1 h2

theorem isHomogeneous_fpow (a : Fin d → ℝ) (p : ℕ) : (fpow a p).IsHomogeneous p :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X_pow _ _ _

/-- The point `e_u`. -/
theorem eval_bin_single (a : Fin d → ℝ) {p : ℕ} (hp : 0 < p) (q : Fin d × Fin d)
    (hq : q.1 ≠ q.2) (u : Fin d) :
    eval (Pi.single u 1) (bin a p q)
      = (if u = q.2 then a q.2 else 0) - (if u = q.1 then a q.1 else 0) := by
  simp only [bin, map_sub, map_mul, eval_C, map_pow, eval_X]
  by_cases h2 : u = q.2
  · subst h2; simp [hq, Ne.symm hq, zero_pow hp.ne']
  · by_cases h1 : u = q.1
    · subst h1; simp [hq, Ne.symm hq, zero_pow hp.ne']
    · simp [Pi.single_apply, h1, h2, Ne.symm h1, Ne.symm h2, zero_pow hp.ne']

theorem bin_ne_zero {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0) {p : ℕ} (hp : 0 < p) {q : Fin d × Fin d}
    (hq : q.1 ≠ q.2) : bin a p q ≠ 0 := by
  intro h
  have := eval_bin_single a hp q hq q.2
  rw [h, map_zero, if_pos rfl, if_neg (Ne.symm hq), sub_zero] at this
  exact ha _ this.symm

/-- If an irreducible homogeneous `π` of positive degree divides `g` and `g` does not involve
`u`, then `π` vanishes at the unit vector `e_u`. -/
theorem eval_single_eq_zero {π g : MvPolynomial (Fin d) ℝ} {e : ℕ} (hπ : π.IsHomogeneous e)
    (he : 1 ≤ e) (hg0 : g ≠ 0) (hdvd : π ∣ g) (u : Fin d) (hg : degreeOf u g = 0) :
    eval (Pi.single u 1) π = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hπ0 : π ≠ 0 := left_ne_zero_of_mul hg0
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hg0
  rw [degreeOf_mul_eq hπ0 hq0] at hg
  have hdeg : degreeOf u π = 0 := by omega
  rw [eval_eq]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmu : m u = 0 := Nat.le_zero.mp (hdeg ▸ monomial_le_degreeOf u hm)
  have hm0 : m ≠ 0 := by
    intro h0
    have := hπ (mem_support_iff.mp hm)
    rw [h0, map_zero] at this
    omega
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hm0
  have hxu : x ≠ u := fun h => hx (by rw [h, hmu]; rfl)
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hx) ?_)
  rw [Pi.single_eq_of_ne hxu]
  exact zero_pow hx

theorem degreeOf_bin_eq_zero (a : Fin d → ℝ) (p : ℕ) (q : Fin d × Fin d) (u : Fin d)
    (h1 : u ≠ q.1) (h2 : u ≠ q.2) : degreeOf u (bin a p q) = 0 := by
  classical
  have hX : ∀ m : Fin d, u ≠ m → degreeOf u (C (a m) * X m ^ p : MvPolynomial (Fin d) ℝ) = 0 :=
    fun m hm => Nat.le_zero.mp <| (degreeOf_C_mul_le _ _ _).trans <|
      (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X, if_neg hm, mul_zero])
  exact Nat.le_zero.mp ((degreeOf_sub_le _ _ _).trans (by rw [hX _ h2, hX _ h1]; rfl))

/-! ### The statements -/

variable {a : Fin d → ℝ}

/-- An irreducible polynomial in a UFD is prime. -/
theorem prime_of_irreducible {π : MvPolynomial (Fin d) ℝ} (hπ : Irreducible π) : Prime π :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ

theorem abs_ne (ha : Function.Injective a) (hpos : ∀ i, 0 < a i) {i k : Fin d} (hik : i ≠ k) :
    |a i| ≠ |a k| := by
  rw [abs_of_pos (hpos i), abs_of_pos (hpos k)]
  exact fun h => hik (ha h)

/-- The binomial core: an irreducible common factor of two polynomials whose restrictions to the
lines through `i, k` (both orders) are binomials of degrees `0 < p < q` does not exist. -/
theorem no_common_factor_of_restr {π F G : MvPolynomial (Fin d) ℝ} (hπ : Irreducible π)
    {n : ℕ} (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hπF : π ∣ F) (hπG : π ∣ G)
    {i k : Fin d} (hik : i ≠ k) {p q : ℕ} (hp : 0 < p) (hpq : p < q) {u v u' v' : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : |u| ≠ |v|) (hu' : u' ≠ 0) (hv' : v' ≠ 0)
    (huv' : |u'| ≠ |v'|)
    (hF1 : restr i k F = Polynomial.C u * Polynomial.X ^ p + Polynomial.C v)
    (hG1 : restr i k G = Polynomial.C u * Polynomial.X ^ q + Polynomial.C v)
    (hF2 : restr k i F = Polynomial.C u' * Polynomial.X ^ p + Polynomial.C v')
    (hG2 : restr k i G = Polynomial.C u' * Polynomial.X ^ q + Polynomial.C v') : False := by
  obtain ⟨e, he, hπe⟩ := exists_isHomogeneous_of_dvd hπ hF hF0 hπF
  have d1 := natDegree_eq_zero_of_dvd_binomials hu hv huv hp hpq
    (hF1 ▸ map_dvd (restr i k) hπF) (hG1 ▸ map_dvd (restr i k) hπG)
  have d2 := natDegree_eq_zero_of_dvd_binomials hu' hv' huv' hp hpq
    (hF2 ▸ map_dvd (restr k i) hπF) (hG2 ▸ map_dvd (restr k i) hπG)
  have h0 := restr_eq_zero_of_isHomogeneous hπe he hik d1 d2
  have hd := map_dvd (restr i k) hπF
  rw [h0, zero_dvd_iff, hF1] at hd
  have := congrArg (Polynomial.eval 0) hd
  simp [zero_pow hp.ne'] at this
  exact hv this

/-- **COP (b)**: for `d ≥ 2`, `0 < r < s`, `a` injective and positive, `f_r` and `f_s` have no
irreducible common factor. -/
theorem cop_fpow (ha : Function.Injective a) (hpos : ∀ i, 0 < a i) (hd : 2 ≤ d) {r s : ℕ}
    (hr : 0 < r) (hrs : r < s) (π : MvPolynomial (Fin d) ℝ) (hπ : Irreducible π) :
    ¬ (π ∣ fpow a r ∧ π ∣ fpow a s) := by
  rintro ⟨h1, h2⟩
  set i : Fin d := ⟨0, by omega⟩
  set k : Fin d := ⟨1, by omega⟩
  have hik : i ≠ k := fun h => by simp [i, k, Fin.ext_iff] at h
  have hF0 : fpow a r ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) (restr_fpow a i k hik hr)
    rw [h, map_zero] at this
    simp [zero_pow hr.ne'] at this
    exact (hpos k).ne' this.symm
  exact no_common_factor_of_restr hπ (isHomogeneous_fpow a r) hF0 h1 h2 hik hr hrs
    (hpos i).ne' (hpos k).ne' (abs_ne ha hpos hik) (hpos k).ne' (hpos i).ne'
    (abs_ne ha hpos hik.symm) (restr_fpow a i k hik hr) (restr_fpow a i k hik (hr.trans hrs))
    (restr_fpow a k i hik.symm hr) (restr_fpow a k i hik.symm (hr.trans hrs))

theorem mem_pairs {q : Fin d × Fin d} : q ∈ pairs d ↔ q.1 < q.2 := by simp [pairs]

/-- An irreducible factor of `C c · X_i^n` (`c ≠ 0`) is associated to `X_i`; in particular `X_i`
divides it. -/
theorem X_dvd_of_dvd_C_mul_X_pow {π : MvPolynomial (Fin d) ℝ} (hπ : Irreducible π) {c : ℝ}
    (hc : c ≠ 0) {i : Fin d} {n : ℕ} (h : π ∣ C c * X i ^ n) : X i ∣ π := by
  have hp := prime_of_irreducible hπ
  have hCu : IsUnit (C c : MvPolynomial (Fin d) ℝ) := (isUnit_iff_ne_zero.mpr hc).map C
  rcases hp.dvd_or_dvd h with h' | h'
  · exact absurd (isUnit_of_dvd_unit h' hCu) hπ.not_isUnit
  · exact hπ.dvd_symm (prime_X (R := ℝ) (σ := Fin d)).irreducible (hp.dvd_of_dvd_pow h')

theorem isUnit_bin_zero (ha : Function.Injective a) {q : Fin d × Fin d} (hq : q.1 ≠ q.2) :
    IsUnit (bin a 0 q) := by
  have e : bin a 0 q = C (a q.2 - a q.1) := by simp [bin]
  rw [e]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hq (ha h).symm)).map C

/-- A prime factor of `D1` divides some `v_i` or one of the binomials. -/
theorem dvd_D1 {π : MvPolynomial (Fin d) ℝ} (hπ : Irreducible π) (hpos : ∀ i, 0 < a i) {r s : ℕ}
    (h : π ∣ D1 a r s) : (∃ i, X i ∣ π) ∨ ∃ q ∈ pairs d, π ∣ bin a (r - 2) q := by
  have hp := prime_of_irreducible hπ
  rcases hp.dvd_or_dvd h with h1 | h1
  · obtain ⟨i, -, hi⟩ := (hp.dvd_finsetProd_iff _).mp h1
    exact Or.inl ⟨i, X_dvd_of_dvd_C_mul_X_pow hπ (hpos i).ne' hi⟩
  · exact Or.inr ((hp.dvd_finsetProd_iff _).mp h1)

/-- `v_u` does not divide a binomial `a_k v_k^p − a_i v_i^p` (`p > 0`). -/
theorem not_X_dvd_bin (hpos : ∀ i, 0 < a i) {p : ℕ} (hp : 0 < p) {q : Fin d × Fin d}
    (hq : q.1 ≠ q.2) (u : Fin d) : ¬ X u ∣ bin a p q := by
  rintro ⟨w, hw⟩
  -- evaluate at the unit vector of a coordinate of the pair different from `u`
  by_cases hu : u = q.2
  · have := congrArg (eval (Pi.single q.1 1)) hw
    rw [eval_bin_single a hp q hq, map_mul, eval_X, hu, Pi.single_eq_of_ne (Ne.symm hq), zero_mul,
      if_neg hq, if_pos rfl, zero_sub, neg_eq_zero] at this
    exact (hpos _).ne' this
  · have := congrArg (eval (Pi.single q.2 1)) hw
    rw [eval_bin_single a hp q hq, map_mul, eval_X, Pi.single_eq_of_ne hu, zero_mul,
      if_pos rfl, if_neg (Ne.symm hq), sub_zero] at this
    exact (hpos _).ne' this

/-- **COP (a), `r > 2`**: `D1` and `D2` have no irreducible common factor. -/
theorem cop_D1_D2 (ha : Function.Injective a) (hpos : ∀ i, 0 < a i) {r s : ℕ} (hr : 2 < r)
    (hrs : r < s) (π : MvPolynomial (Fin d) ℝ) (hπ : Irreducible π) :
    ¬ (π ∣ D1 a r s ∧ π ∣ D2 a s) := by
  rintro ⟨h1, h2⟩
  have hp := prime_of_irreducible hπ
  have hr2 : 0 < r - 2 := by omega
  have hs2 : r - 2 < s - 2 := by omega
  obtain ⟨⟨l, j⟩, hlj, hg⟩ := (hp.dvd_finsetProd_iff _).mp h2
  have hlj' : l < j := mem_pairs.mp hlj
  have hljne : l ≠ j := hlj'.ne
  have hg0 : bin a (s - 2) (l, j) ≠ 0 := bin_ne_zero (fun i => (hpos i).ne') (by omega) hljne
  rcases dvd_D1 hπ hpos h1 with ⟨u, hu⟩ | ⟨⟨i, k⟩, hik, hh⟩
  · exact not_X_dvd_bin hpos (by omega : 0 < s - 2) hljne u (hu.trans hg)
  · have hik' : i < k := mem_pairs.mp hik
    have hikne : i ≠ k := hik'.ne
    have hh0 : bin a (r - 2) (i, k) ≠ 0 := bin_ne_zero (fun i => (hpos i).ne') hr2 hikne
    by_cases hsame : i = l ∧ k = j
    · obtain ⟨rfl, rfl⟩ := hsame
      exact no_common_factor_of_restr hπ (isHomogeneous_bin a _ _) hh0 hh hg hikne hr2 hs2
        (neg_ne_zero.mpr (hpos i).ne') (hpos k).ne' (by rw [abs_neg]; exact abs_ne ha hpos hikne)
        (hpos k).ne' (neg_ne_zero.mpr (hpos i).ne')
        (by rw [abs_neg]; exact abs_ne ha hpos hikne.symm)
        (restr_bin a i k hikne hr2) (restr_bin a i k hikne (by omega))
        (restr_bin' a i k hikne hr2) (restr_bin' a i k hikne (by omega))
    · -- a coordinate `u` of the pair `(i, k)` which is not in `(l, j)`
      obtain ⟨u, huik, hul, huj⟩ : ∃ u, (u = i ∨ u = k) ∧ u ≠ l ∧ u ≠ j := by
        by_cases hi : i ≠ l ∧ i ≠ j
        · exact ⟨i, Or.inl rfl, hi⟩
        · by_cases hk : k ≠ l ∧ k ≠ j
          · exact ⟨k, Or.inr rfl, hk⟩
          · exfalso
            apply hsame
            simp only [not_and_or, not_not] at hi hk
            have := Fin.lt_def.mp hik'
            have := Fin.lt_def.mp hlj'
            rcases hi with hi | hi <;> rcases hk with hk | hk <;> subst_vars <;>
              first | exact ⟨rfl, rfl⟩ | omega
      obtain ⟨e, he, hπe⟩ := exists_isHomogeneous_of_dvd hπ (isHomogeneous_bin a _ _) hh0 hh
      have hz := eval_single_eq_zero hπe he hg0 hg u (degreeOf_bin_eq_zero a _ _ u hul huj)
      obtain ⟨w, hw⟩ := hh
      have := congrArg (eval (Pi.single u 1)) hw
      rw [map_mul, hz, zero_mul, eval_bin_single a hr2 _ hikne] at this
      rcases huik with rfl | rfl
      · rw [if_neg hikne, if_pos rfl, zero_sub, neg_eq_zero] at this
        exact (hpos _).ne' this
      · rw [if_pos rfl, if_neg (Ne.symm hikne), sub_zero] at this
        exact (hpos _).ne' this

/-- **COP (a), `r = 2`**: `D1` (a nonzero constant times a monomial) has no irreducible common
factor with a polynomial `D3` which no variable divides. -/
theorem cop_D1_of_not_X_dvd (ha : Function.Injective a) (hpos : ∀ i, 0 < a i) {s : ℕ}
    {D3 : MvPolynomial (Fin d) ℝ} (hD3 : ∀ i, ¬ X i ∣ D3) (π : MvPolynomial (Fin d) ℝ)
    (hπ : Irreducible π) : ¬ (π ∣ D1 a 2 s ∧ π ∣ D3) := by
  rintro ⟨h1, h3⟩
  rcases dvd_D1 hπ hpos h1 with ⟨u, hu⟩ | ⟨q, hq, hh⟩
  · exact hD3 u (hu.trans h3)
  · exact hπ.not_isUnit (isUnit_of_dvd_unit hh (isUnit_bin_zero ha (mem_pairs.mp hq).ne))

end Cop

end PolyB2

end ConservationLaws
