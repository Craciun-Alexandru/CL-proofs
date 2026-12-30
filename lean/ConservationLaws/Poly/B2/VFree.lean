/-
WP-B5 of the blueprint `polynomial-b2`: polynomial tools for §4 (B2-P1' and POLY).

* `VFree P`: `P ∈ ℝ[v, y]` is free of `v` (weighted homogeneous of `v`-degree `0`), with the
  equivalent forms `vfree_iff_support`, `vfree_iff_pderiv`, `vfree_iff_degreeOf`; closure under
  products and divisors (`vfree_of_dvd`); a nonzero polynomial all of whose prime factors are free
  of `v` is free of `v` (`vfree_of_prime_factors`).
* `hc_mul_of_hom`: `hc_m (P H) = hc_{m-e}(P) H` for `H` homogeneous of degree `e`.
* `sum_X_mul_pderiv_of_hom_one`: Euler's identity in `v` for `v`-degree `1`.
* `cramer_toL`: Cramer's rule with polynomial matrix over the fraction field.
* `sum_hc_eq`: a polynomial is the sum of its `v`-homogeneous components `hc (k - 1)`.
-/
import ConservationLaws.Poly.B2.Complement

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- `P` is free of the fast variables `v`. -/
def VFree (P : A n ι) : Prop := IsWeightedHomogeneous vwt P 0

theorem vfree_iff_support {P : A n ι} :
    VFree P ↔ ∀ m ∈ P.support, ∀ i, m (Sum.inl i) = 0 := by
  constructor
  · intro h m hm i
    have h1 := h (mem_support_iff.mp hm)
    rw [weight_vwt] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp h1 i
      (Finset.mem_univ i)
    exact_mod_cast h2
  · intro h m hm
    rw [weight_vwt]
    exact Finset.sum_eq_zero fun i _ => by
      simp [h m (mem_support_iff.mpr hm) i]

theorem eq_zero_of_hom_neg {P : A n ι} {e : ℤ} (h : IsWeightedHomogeneous vwt P e)
    (he : e < 0) : P = 0 := by
  ext m
  by_contra hm
  have := h hm
  have := weight_vwt_nonneg m
  simp only [MvPolynomial.coeff_zero] at *
  omega

theorem vfree_iff_pderiv {P : A n ι} : VFree P ↔ ∀ j, pderiv (Sum.inl j) P = 0 := by
  classical
  constructor
  · intro h j
    exact eq_zero_of_hom_neg (isWeightedHomogeneous_pderiv_inl h j) (by norm_num)
  · intro h
    rw [vfree_iff_support]
    intro m hm i
    by_contra hmi
    have hle : Finsupp.single (Sum.inl i : Fin n ⊕ ι) 1 ≤ m := by
      rw [Finsupp.single_le_iff]; omega
    have h1 := congrArg (fun p : A n ι => p.coeff (m - Finsupp.single (Sum.inl i) 1)) (h i)
    simp only [coeff_pderiv, tsub_add_cancel_of_le hle, MvPolynomial.coeff_zero] at h1
    have h2 : (((m - Finsupp.single (Sum.inl i : Fin n ⊕ ι) 1 : Fin n ⊕ ι →₀ ℕ) (Sum.inl i) : ℕ) : ℝ) + 1 ≠ 0 := by
      positivity
    exact mem_support_iff.mp hm ((mul_eq_zero.mp h1).resolve_right h2)

theorem vfree_iff_degreeOf {P : A n ι} : VFree P ↔ ∀ j, degreeOf (Sum.inl j) P = 0 := by
  rw [vfree_iff_support]
  constructor
  · intro h j
    exact Nat.lt_one_iff.mp ((degreeOf_lt_iff one_pos).mpr fun m hm => by
      rw [h m hm j]; exact one_pos)
  · intro h m hm j
    have := monomial_le_degreeOf (Sum.inl j) hm
    rw [h j] at this
    omega

theorem VFree.mul {P Q : A n ι} (hP : VFree P) (hQ : VFree Q) : VFree (P * Q) := by
  have := IsWeightedHomogeneous.mul hP hQ
  rwa [add_zero] at this

theorem vfree_C (r : ℝ) : VFree (C r : A n ι) := isWeightedHomogeneous_C _ _

theorem vfree_one : VFree (1 : A n ι) := by simpa using vfree_C (n := n) (ι := ι) 1

theorem VFree.neg {P : A n ι} (hP : VFree P) : VFree (-P) := by
  intro m hm
  exact hP (by simpa using hm)

theorem vfree_prod {κ : Type*} (s : Finset κ) {P : κ → A n ι} (h : ∀ k ∈ s, VFree (P k)) :
    VFree (∏ k ∈ s, P k) := by
  have := IsWeightedHomogeneous.prod s P (fun _ => (0 : ℤ)) h
  show IsWeightedHomogeneous _ _ 0
  simpa using this

theorem vfree_of_dvd {P Q : A n ι} (hP : VFree P) (hP0 : P ≠ 0) (hQ : Q ∣ P) : VFree Q := by
  obtain ⟨R, rfl⟩ := hQ
  have hQ0 : Q ≠ 0 := left_ne_zero_of_mul hP0
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hP0
  rw [vfree_iff_degreeOf] at hP ⊢
  intro j
  have := hP j
  rw [degreeOf_mul_eq hQ0 hR0] at this
  omega

/-- A nonzero polynomial whose prime factors are all free of `v` is free of `v`. -/
theorem vfree_of_prime_factors {Q : A n ι} (hQ : Q ≠ 0)
    (h : ∀ π : A n ι, Prime π → π ∣ Q → VFree π) : VFree Q := by
  suffices ∀ x : A n ι, x ∣ Q → VFree x from this Q dvd_rfl
  intro x
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h0; exact absurd (zero_dvd_iff.mp h0) hQ
  | h₂ x hx =>
    intro _
    exact vfree_of_dvd vfree_one one_ne_zero hx.dvd
  | h₃ a p _ hp ih =>
    intro hpa
    exact (h p hp (dvd_trans (dvd_mul_right p a) hpa)).mul
      (ih (dvd_trans (dvd_mul_left a p) hpa))

theorem VFree.dL_toL {P : A n ι} (hP : VFree P) (j : Fin n) : dL j (toL P) = 0 := by
  rw [fracPderiv_algebraMap, vfree_iff_pderiv.mp hP j, map_zero]

theorem pderiv_X_pow_of_ne {i j : Fin n} (h : j ≠ i) (a : ℕ) :
    pderiv (Sum.inl j) (X (Sum.inl i) ^ a : A n ι) = 0 := by
  rw [Derivation.leibniz_pow, pderiv_X_of_ne (fun e => h (Sum.inl_injective e).symm), smul_zero,
    smul_zero]

/-! ### Homogeneous components of products -/

theorem hc_mul_of_hom {P H : A n ι} {e : ℤ} (hH : IsWeightedHomogeneous vwt H e) (m : ℤ) :
    hc m (P * H) = hc (m - e) P * H := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  have key : ∀ x ∈ Finset.antidiagonal d, H.coeff x.2 ≠ 0 →
      (Finsupp.weight vwt d = m ↔ Finsupp.weight vwt x.1 = m - e) := by
    intro x hx hHx
    have h1 := hH hHx
    rw [Finset.mem_antidiagonal] at hx
    rw [← hx, map_add]
    omega
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hHx : H.coeff x.2 = 0
    · simp [hHx]
    · rw [coeff_weightedHomogeneousComponent, if_pos ((key x hx hHx).mp hd)]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hHx : H.coeff x.2 = 0
    · simp [hHx]
    · rw [coeff_weightedHomogeneousComponent, if_neg (fun h' => hd ((key x hx hHx).mpr h')),
        zero_mul]

/-! ### Euler's identity in `v` for degree one -/

theorem sum_X_mul_pderiv_of_hom_one {L : A n ι} (hL : IsWeightedHomogeneous vwt L 1) :
    ∑ j, X (Sum.inl j) * pderiv (Sum.inl j) L = L := by
  classical
  ext m
  rw [coeff_sum]
  have hterm : ∀ j : Fin n, (X (Sum.inl j) * pderiv (Sum.inl j) L).coeff m =
      (m (Sum.inl j) : ℝ) * L.coeff m := by
    intro j
    rw [coeff_X_mul']
    split_ifs with hj
    · have hle : Finsupp.single (Sum.inl j : Fin n ⊕ ι) 1 ≤ m := by
        rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      rw [coeff_pderiv, tsub_add_cancel_of_le hle, mul_comm]
      congr 1
      have : (m - Finsupp.single (Sum.inl j : Fin n ⊕ ι) 1 : Fin n ⊕ ι →₀ ℕ) (Sum.inl j) + 1 =
          m (Sum.inl j) := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have := Finsupp.mem_support_iff.mp hj
        omega
      exact_mod_cast this
    · rw [Finsupp.notMem_support_iff.mp hj]; simp
  simp only [hterm, ← Finset.sum_mul]
  by_cases hm : L.coeff m = 0
  · simp [hm]
  · have h1 := hL hm
    rw [weight_vwt] at h1
    have h2 : (∑ j : Fin n, (m (Sum.inl j) : ℝ)) = 1 := by exact_mod_cast h1
    rw [h2, one_mul]

/-! ### Cramer's rule over the fraction field -/

theorem cramer_toL {B : Matrix (Fin n) (Fin n) (A n ι)} {x : Fin n → 𝕃} {s : Fin n → A n ι}
    (h : B.map toL *ᵥ x = fun b => toL (s b)) (i : Fin n) :
    x i * toL B.det = toL ((B.adjugate *ᵥ s) i) := by
  have h1 : (B.adjugate.map toL) *ᵥ (B.map toL *ᵥ x) = toL B.det • x := by
    rw [mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, Matrix.map_smul' _ _ _ (map_mul toL), Matrix.map_one _
      (map_zero _) (map_one _), smul_mulVec, one_mulVec]
  rw [h] at h1
  have h2 := congrFun h1 i
  rw [Pi.smul_apply, smul_eq_mul] at h2
  rw [mul_comm, ← h2]
  simp [mulVec, dotProduct, map_sum]

/-! ### Sum of the homogeneous components -/

theorem sum_hc_eq (P : A n ι) :
    ∑ k ∈ Finset.range (P.totalDegree + 2), hc ((k : ℤ) - 1) P = P := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_weightedHomogeneousComponent]
  by_cases hd : P.coeff d = 0
  · simp [hd]
  · have h1 := le_totalDegree (mem_support_iff.mpr hd)
    have h2 := weight_vwt_le d
    have h3 := weight_vwt_nonneg d
    obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le h3
    rw [Finset.sum_eq_single (w + 1)]
    · rw [if_pos (by push_cast; omega)]
    · intro k _ hk
      rw [if_neg (by omega)]
    · intro hk
      exfalso
      apply hk
      rw [Finset.mem_range]
      omega

end Compl

end PolyB2

end ConservationLaws
