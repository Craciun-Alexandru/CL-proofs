/-
WP-B5 of the blueprint `polynomial-b2`, §4.2: Lemma B2-P1' and the homogeneity of the form
(Lemma 3.2 (iii), in polynomial form).

Fix a frame `Z` of words (`normDet a Z ≠ 0`), a covector `λ` constant in `v` killing `E_gen`, and
the form `p = form Z λ` of `Complement.lean`. Write `q_i = v_i^a p_i`.

* `exists_den_lam`: `λ = Λ / c₀` with `Λ`, `c₀` free of `v`.
* `q_mul_normDet` (Cramer): `q_i · c₀ D_W ∈ ℝ[v, y]` for every `n`-tuple of words `W`.
* `exists_vfree_den` (reduced fractions in the UFD `ℝ[v, y]`): a rational function `φ` such that
  for every prime `π` not free of `v` some `D` with `π ∤ D` has `φ c₀ D` polynomial, has a
  denominator free of `v`.
* **Lemma B2-P1'** `exists_num`: with PERS (`PersHyp`), there are `c ≠ 0` free of `v` and
  polynomials `N_i` with `q_i c = N_i`, and `Λ'` free of `v` with `λ c = Λ'`.
* `poly_relation`: `Σ_i N_i f̃_i + Σ_x Λ'_x g_x = 0` for every word (`f̃` the normalized rows).
* **Homogeneity** `num_hom`: every `N_i` is `v`-homogeneous of degree `a + 1` (take the
  `v`-homogeneous component of degree `e + 1` of the relation for a word of type `(e, e + 1)`,
  then use the frame). This replaces the scaling automorphism of the blueprint.
-/
import ConservationLaws.Poly.B2.VFree

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- **Lemma PERS** as a hypothesis, in the form proved in `Poly/B2/Persist.lean`: every polynomial
of positive `v`-degree fails to divide the normalized determinant of some `n`-tuple of words. -/
def PersHyp (a : ℕ) (g : Fin n → A n ι) (q : ι → A n ι) : Prop :=
  ∀ Fc : A n ι, (∃ m ∈ Fc.support, ∃ i, m (Sum.inl i) ≠ 0) →
    ∃ W : Fin n → PField n ι, (∀ b, IsWord g q (W b)) ∧ ¬ Fc ∣ normDet a W

theorem not_vfree_iff {P : A n ι} : ¬ VFree P ↔ ∃ m ∈ P.support, ∃ i, m (Sum.inl i) ≠ 0 := by
  rw [vfree_iff_support]
  push Not
  rfl

theorem isWeightedHomogeneous_normRow' {a : ℕ} {f : Fin n → A n ι} {i : Fin n} {e : ℤ}
    (h : IsWeightedHomogeneous vwt (f i) e) :
    IsWeightedHomogeneous vwt (normRow a f i) (e - a) := by
  intro m hm
  rw [normRow, coeff_divMonomial] at hm
  have h1 := h hm
  have h2 : Finsupp.weight vwt (Finsupp.single (Sum.inl i : Fin n ⊕ ι) a) = a := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [map_add, h2] at h1
  linarith

/-- A covector constant in `v` has a common denominator free of `v`. -/
theorem exists_den_lam {lam : ι → 𝕃} (hc : IsConst lam) :
    ∃ c₀ : A n ι, c₀ ≠ 0 ∧ VFree c₀ ∧ ∃ Λ : ι → A n ι, (∀ x, VFree (Λ x)) ∧
      ∀ x, lam x * toL c₀ = toL (Λ x) := by
  classical
  choose P Q hQ0 hP hQ hPQ using fun x =>
    exists_frac_of_fracPderiv_inl_eq_zero (k := ℝ) (φ := lam x) fun j => hc j x
  refine ⟨∏ x, Q x, Finset.prod_ne_zero_iff.mpr fun x _ => hQ0 x,
    vfree_prod _ fun x _ => vfree_iff_pderiv.mpr (hQ x),
    fun x => P x * ∏ y ∈ Finset.univ.erase x, Q y,
    fun x => (vfree_iff_pderiv.mpr (hP x)).mul (vfree_prod _ fun y _ => vfree_iff_pderiv.mpr (hQ y)),
    fun x => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ x), map_mul, ← mul_assoc, hPQ,
    map_mul]

/-- **Cramer** (B2-P1', polynomial relations): `q_i · c₀ D_W` is a polynomial. -/
theorem q_mul_normDet {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) {Z : Fin n → PField n ι} (hZ : ∀ b, IsWord g q (Z b))
    (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃} (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0)
    {c₀ : A n ι} {Λ : ι → A n ι} (hΛ : ∀ x, lam x * toL c₀ = toL (Λ x))
    {W : Fin n → PField n ι} (hW : ∀ b, IsWord g q (W b)) (i : Fin n) :
    ∃ H : A n ι, toL (X (Sum.inl i) ^ a) * form Z lam i * toL (c₀ * normDet a W) = toL H := by
  set p := form Z lam
  set x : Fin n → 𝕃 := fun i => toL c₀ * (toL (X (Sum.inl i) ^ a) * p i)
  set s : Fin n → A n ι := fun b => -(Λ ⬝ᵥ (W b).2)
  have hF : ∀ b i, (lift (W b)).1 i = toL (X (Sum.inl i) ^ a) * toL (normRow a (W b).1 i) :=
    fun b i => by rw [← map_mul, X_pow_mul_normRow ((hW b).rowDiv hrow i)]; rfl
  have h1 : (normMat a W)ᵀ.map toL *ᵥ x = fun b => toL c₀ * (p ⬝ᵥ (lift (W b)).1) := by
    funext b
    simp only [mulVec, dotProduct, map_apply, transpose_apply, normMat, of_apply, hF,
      Finset.mul_sum, x]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hmul : (normMat a W)ᵀ.map toL *ᵥ x = fun b => toL (s b) := by
    rw [h1]
    funext b
    have hrel : p ⬝ᵥ (lift (W b)).1 + lam ⬝ᵥ (lift (W b)).2 = 0 :=
      form_relation_word hZ hdet hlam (hW b)
    rw [eq_neg_of_add_eq_zero_left hrel]
    simp only [s, dotProduct, map_neg, map_sum, map_mul, ← hΛ, lift, Finset.mul_sum, mul_neg]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨((normMat a W)ᵀ.adjugate *ᵥ s) i, ?_⟩
  have := cramer_toL hmul i
  rw [det_transpose] at this
  rw [← this, normDet, map_mul]
  simp only [x]
  ring

/-- Reduced fractions (B2-P1', denominator): if for every prime `π` not free of `v` there is `D`
with `π ∤ D` and `φ c₀ D` polynomial, then `φ` has a denominator free of `v`. -/
theorem exists_vfree_den {φ : 𝕃} {c₀ : A n ι} (hc₀ : c₀ ≠ 0) (hc₀v : VFree c₀)
    (h : ∀ π : A n ι, Prime π → ¬ VFree π →
      ∃ D H : A n ι, ¬ π ∣ D ∧ φ * toL (c₀ * D) = toL H) :
    ∃ N Q : A n ι, Q ≠ 0 ∧ VFree Q ∧ φ * toL Q = toL N := by
  obtain ⟨N, Q, hNQ, rfl⟩ := IsFractionRing.exists_reduced_fraction (A n ι) φ
  have hQ0 : (Q : A n ι) ≠ 0 := nonZeroDivisors.coe_ne_zero Q
  refine ⟨N, Q, hQ0, ?_, IsLocalization.mk'_spec _ N Q⟩
  refine vfree_of_prime_factors hQ0 fun π hπ hπQ => ?_
  by_contra hv
  obtain ⟨D, H, hD, hH⟩ := h π hπ hv
  have e : toL (N * (c₀ * D)) = toL (H * (Q : A n ι)) := by
    rw [map_mul, map_mul toL H, ← hH, ← IsLocalization.mk'_spec 𝕃 N Q]; ring
  have e' := IsFractionRing.injective (A n ι) 𝕃 e
  have hQd : (Q : A n ι) ∣ c₀ * D := hNQ.symm.dvd_of_dvd_mul_left ⟨H, by rw [e', mul_comm]⟩
  rcases hπ.dvd_or_dvd (dvd_trans hπQ hQd) with h1 | h1
  · exact hv (vfree_of_dvd hc₀v hc₀ h1)
  · exact hD h1

/-- **Lemma B2-P1'** (blueprint §4.2), with a common denominator: there are `c ≠ 0` free of `v`,
polynomials `N_i` with `v_i^a p_i c = N_i`, and `Λ'` free of `v` with `λ c = Λ'`. -/
theorem exists_num {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) (hpers : PersHyp a g q) {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃} (hc : IsConst lam)
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) :
    ∃ c : A n ι, c ≠ 0 ∧ VFree c ∧ ∃ N : Fin n → A n ι, ∃ Λ' : ι → A n ι,
      (∀ x, VFree (Λ' x)) ∧ (∀ x, lam x * toL c = toL (Λ' x)) ∧
      ∀ i, toL (X (Sum.inl i) ^ a) * form Z lam i * toL c = toL (N i) := by
  classical
  obtain ⟨c₀, hc₀, hc₀v, Λ, hΛv, hΛ⟩ := exists_den_lam hc
  have hq : ∀ i, ∃ N Q : A n ι, Q ≠ 0 ∧ VFree Q ∧
      toL (X (Sum.inl i) ^ a) * form Z lam i * toL Q = toL N := fun i =>
    exists_vfree_den hc₀ hc₀v fun π _ hv => by
      obtain ⟨W, hW, hnd⟩ := hpers π (not_vfree_iff.mp hv)
      obtain ⟨H, hH⟩ := q_mul_normDet hrow hZ hdet hlam hΛ hW i
      exact ⟨normDet a W, H, hnd, hH⟩
  choose N Q hQ0 hQv hNQ using hq
  refine ⟨c₀ * ∏ i, Q i, mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun i _ => hQ0 i),
    hc₀v.mul (vfree_prod _ fun i _ => hQv i),
    fun i => N i * (c₀ * ∏ j ∈ Finset.univ.erase i, Q j), fun x => Λ x * ∏ i, Q i,
    fun x => (hΛv x).mul (vfree_prod _ fun i _ => hQv i), fun x => ?_, fun i => ?_⟩
  · rw [map_mul, ← mul_assoc, hΛ, map_mul]
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)]
    simp only [map_mul, ← hNQ i]
    ring

/-- The relation `Σ_i N_i f̃_i + Σ_x Λ'_x g_x = 0` in `ℝ[v, y]` for every word. -/
theorem poly_relation {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) {Z : Fin n → PField n ι} (hZ : ∀ b, IsWord g q (Z b))
    (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃} (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0)
    {c : A n ι} {N : Fin n → A n ι} {Λ' : ι → A n ι} (hΛ' : ∀ x, lam x * toL c = toL (Λ' x))
    (hN : ∀ i, toL (X (Sum.inl i) ^ a) * form Z lam i * toL c = toL (N i))
    {W : PField n ι} (hW : IsWord g q W) :
    ∑ i, N i * normRow a W.1 i + ∑ x, Λ' x * W.2 x = 0 := by
  apply IsFractionRing.injective (A n ι) 𝕃
  have hrel := form_relation_word hZ hdet hlam hW
  have h1 := congrArg (· * toL c) hrel
  simp only [zero_mul, add_mul, dotProduct, Finset.sum_mul] at h1
  rw [map_add, map_sum, map_sum, map_zero, ← h1]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hN i]
    show _ = form Z lam i * toL (W.1 i) * toL c
    rw [← X_pow_mul_normRow (hW.rowDiv hrow i), map_mul]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← hΛ' x, lift]
    ring

/-- **Homogeneity of the form** (blueprint Lemma 3.2 (iii), polynomial version): every `N_i` is
`v`-homogeneous of degree `a + 1`. -/
theorem num_hom {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    {Z : Fin n → PField n ι} (hZ : ∀ b, IsWord g q (Z b))
    (hnd : normDet a Z ≠ 0) {N : Fin n → A n ι} {Λ' : ι → A n ι}
    (hΛv : ∀ x, VFree (Λ' x))
    (hrel : ∀ W, IsWord g q W → ∑ i, N i * normRow a W.1 i + ∑ x, Λ' x * W.2 x = 0) (i : Fin n) :
    IsWeightedHomogeneous vwt (N i) ((a : ℤ) + 1) := by
  set H : Fin n → A n ι := fun i => hc ((a : ℤ) + 1) (N i)
  have hrel' : ∀ W, IsWord g q W → ∑ i, H i * normRow a W.1 i + ∑ x, Λ' x * W.2 x = 0 := by
    intro W hW
    obtain ⟨e, he⟩ := hW.bihom
    have h0 := congrArg (hc (e + 1)) (hrel W hW)
    rw [map_zero, map_add, map_sum, map_sum] at h0
    rw [← h0]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc_mul_of_hom (isWeightedHomogeneous_normRow' (he.1 i)),
        show e + 1 - (e - (a : ℤ)) = (a : ℤ) + 1 by ring]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have := IsWeightedHomogeneous.mul (hΛv x) (he.2 x)
      rw [zero_add] at this
      exact (weightedHomogeneousComponent_eq_self this).symm
  have hz : (normMat a Z)ᵀ *ᵥ (N - H) = 0 := by
    funext b
    have h1 := hrel (Z b) (hZ b)
    have h2 := hrel' (Z b) (hZ b)
    simp only [mulVec, dotProduct, transpose_apply, normMat, of_apply, Pi.sub_apply, Pi.zero_apply]
    rw [← sub_eq_zero.mpr (h1.trans h2.symm), add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hNH := eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) hz
  have : N i = H i := sub_eq_zero.mp (congrFun hNH i)
  rw [this]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

end Compl

end PolyB2

end ConservationLaws
