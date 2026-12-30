/-
WP-B5 of the blueprint `polynomial-b2`, §4.1 and §4.3: Lemma POLY and the case `n = 1`.

The output is the **linear data** of the complement: `c ≠ 0` free of `v`, a symmetric matrix `M'`
with entries free of `v`, and `Λ'` free of `v`, with `λ c = Λ'` and `p_i c = Σ_j v_j M'_{ij}`
(`LinData`).

* **Lemma POLY** `exists_linData`: from B2-P1' (numerators `N_i` homogeneous of degree `a + 1`,
  `LinearForm.lean`) and closedness. No Laurent expansion: the closedness relation
  `v_j^a ∂_j N_i = v_i^a ∂_i N_j` shows that every monomial of `N_i` has `v_i`-exponent `≥ a`
  (`num_dvd`), and `N_i / v_i^a` is homogeneous of degree `1`, hence linear (Euler).
* **`n = 1`** `exists_linData_one` (§4.1, no PERS needed): a homogeneous polynomial in one fast
  variable is `v^e` times a polynomial free of `v`.
-/
import ConservationLaws.Poly.B2.LinearForm

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- **The linear data of the complement**: `c ≠ 0` free of `v`, `M'` symmetric with entries free of
`v`, `Λ'` free of `v`, with `λ c = Λ'` and `p_i c = Σ_j v_j M'_{ij}`. -/
def LinData (p : Fin n → 𝕃) (lam : ι → 𝕃) (c : A n ι) (M' : Matrix (Fin n) (Fin n) (A n ι))
    (Λ' : ι → A n ι) : Prop :=
  c ≠ 0 ∧ VFree c ∧ (∀ i j, VFree (M' i j)) ∧ M'.IsSymm ∧ (∀ x, VFree (Λ' x)) ∧
    (∀ x, lam x * toL c = toL (Λ' x)) ∧ ∀ i, p i * toL c = toL (∑ j, X (Sum.inl j) * M' i j)

theorem dL_toL_mul_X_pow {c : A n ι} (hc : VFree c) {i j : Fin n} (h : j ≠ i) (a : ℕ) :
    dL j (toL (c * X (Sum.inl i) ^ a)) = 0 := by
  rw [fracPderiv_algebraMap, Derivation.leibniz, pderiv_X_pow_of_ne h, vfree_iff_pderiv.mp hc j,
    smul_zero, smul_zero, add_zero, map_zero]

theorem toL_X_pow_ne_zero (i : Fin n) (a : ℕ) : toL (X (Sum.inl i) ^ a : A n ι) ≠ 0 := by
  rw [map_pow]
  exact pow_ne_zero _ (fun h => X_ne_zero (R := ℝ) (Sum.inl i : Fin n ⊕ ι)
    (IsFractionRing.injective (A n ι) 𝕃 (by rw [h, map_zero])))

theorem le_of_X_pow_mul_dvd {P R : A n ι} {i j : Fin n} (h : j ≠ i) {a : ℕ}
    (hPR : P * X (Sum.inl j) ^ a = R * X (Sum.inl i) ^ a) {m : Fin n ⊕ ι →₀ ℕ}
    (hm : m ∈ P.support) : a ≤ m (Sum.inl i) := by
  classical
  have h1 := congrArg (fun F : A n ι => F.coeff (m + Finsupp.single (Sum.inl j) a)) hPR
  simp only [X_pow_eq_monomial] at h1
  rw [coeff_mul_monomial, mul_one, coeff_mul_monomial'] at h1
  have hne : (Sum.inl i : Fin n ⊕ ι) ≠ Sum.inl j := fun e => h (Sum.inl_injective e).symm
  split_ifs at h1 with hle
  · have := (Finsupp.le_def.mp hle) (Sum.inl i)
    simpa [Finsupp.single_apply, hne, Ne.symm hne] using this
  · exact absurd h1 (mem_support_iff.mp hm)

/-- **POLY, divisibility**: under closedness every monomial of `N_i` has `v_i`-exponent `≥ a`. -/
theorem num_le {a : ℕ} {N : Fin n → A n ι} (hN : ∀ i, IsWeightedHomogeneous vwt (N i) ((a : ℤ) + 1))
    (hcl : ∀ i j, j ≠ i → pderiv (Sum.inl j) (N i) * X (Sum.inl j) ^ a =
      pderiv (Sum.inl i) (N j) * X (Sum.inl i) ^ a)
    (i : Fin n) {m : Fin n ⊕ ι →₀ ℕ} (hm : m ∈ (N i).support) : a ≤ m (Sum.inl i) := by
  classical
  by_contra hlt
  push Not at hlt
  have hw := hN i (mem_support_iff.mp hm)
  rw [weight_vwt] at hw
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ m (Sum.inl j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ k : Fin n, (m (Sum.inl k) : ℤ) = m (Sum.inl i) := by
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hcon k hk]) (by simp)]
    omega
  have hle : Finsupp.single (Sum.inl j : Fin n ⊕ ι) 1 ≤ m := by
    rw [Finsupp.single_le_iff]; omega
  have hm' : m - Finsupp.single (Sum.inl j) 1 ∈ (pderiv (Sum.inl j) (N i)).support := by
    rw [mem_support_iff, coeff_pderiv, tsub_add_cancel_of_le hle]
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
  have := le_of_X_pow_mul_dvd hji (hcl i j hji) hm'
  have hne : (Sum.inl j : Fin n ⊕ ι) ≠ Sum.inl i := fun e => hji (Sum.inl_injective e)
  simp [Finsupp.tsub_apply, Ne.symm hne] at this
  omega

theorem X_pow_mul_divMonomial {a : ℕ} {P : A n ι} {i : Fin n}
    (h : ∀ m ∈ P.support, a ≤ m (Sum.inl i)) :
    X (Sum.inl i) ^ a * P.divMonomial (Finsupp.single (Sum.inl i) a) = P := by
  classical
  ext m
  rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
  split_ifs with hle
  · rw [coeff_divMonomial, add_tsub_cancel_of_le hle]
  · by_contra hm
    exact hle (Finsupp.single_le_iff.mpr (h m (mem_support_iff.mpr (Ne.symm hm))))

theorem isWeightedHomogeneous_divMonomial {a : ℕ} {P : A n ι} {i : Fin n} {e : ℤ}
    (h : IsWeightedHomogeneous vwt P e) :
    IsWeightedHomogeneous vwt (P.divMonomial (Finsupp.single (Sum.inl i) a)) (e - a) := by
  intro m hm
  rw [coeff_divMonomial] at hm
  have h1 := h hm
  have h2 : Finsupp.weight vwt (Finsupp.single (Sum.inl i : Fin n ⊕ ι) a) = a := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [map_add, h2] at h1
  linarith

theorem vfree_pderiv_of_hom_one {L : A n ι} (hL : IsWeightedHomogeneous vwt L 1) (j : Fin n) :
    VFree (pderiv (Sum.inl j) L) := by
  have := isWeightedHomogeneous_pderiv_inl hL j
  simpa [VFree] using this

/-- **Lemma POLY** (blueprint §4.3): from B2-P1' and closedness, the form is linear with a
symmetric matrix free of `v`. -/
theorem linData_of_num {p : Fin n → 𝕃} {lam : ι → 𝕃} {a : ℕ} {c : A n ι} (hc0 : c ≠ 0)
    (hcv : VFree c) {N : Fin n → A n ι} {Λ' : ι → A n ι} (hΛv : ∀ x, VFree (Λ' x))
    (hΛ : ∀ x, lam x * toL c = toL (Λ' x))
    (hN : ∀ i, toL (X (Sum.inl i) ^ a) * p i * toL c = toL (N i))
    (hhom : ∀ i, IsWeightedHomogeneous vwt (N i) ((a : ℤ) + 1))
    (hcl : ∀ i k, dL k (p i) = dL i (p k)) :
    ∃ M' : Matrix (Fin n) (Fin n) (A n ι), LinData p lam c M' Λ' := by
  classical
  have inj := IsFractionRing.injective (A n ι) 𝕃
  -- `∂_j p_i · c v_i^a = ∂_j N_i` for `j ≠ i`
  have hd : ∀ i j, j ≠ i → dL j (p i) * toL (c * X (Sum.inl i) ^ a) =
      toL (pderiv (Sum.inl j) (N i)) := by
    intro i j hji
    have h1 := congrArg (dL j) (hN i)
    rw [fracPderiv_algebraMap] at h1
    rw [← h1, show toL (X (Sum.inl i) ^ a) * p i * toL c = p i * toL (c * X (Sum.inl i) ^ a) by
      rw [map_mul]; ring, Derivation.leibniz, dL_toL_mul_X_pow hcv hji, smul_zero, zero_add,
      smul_eq_mul, mul_comm]
  have hcl' : ∀ i j, j ≠ i → pderiv (Sum.inl j) (N i) * X (Sum.inl j) ^ a =
      pderiv (Sum.inl i) (N j) * X (Sum.inl i) ^ a := by
    intro i j hji
    apply mul_left_cancel₀ hc0
    apply inj
    have e1 := hd i j hji
    have e2 := hd j i (Ne.symm hji)
    rw [hcl i j] at e1
    simp only [map_mul] at e1 e2 ⊢
    rw [← e1, ← e2]
    ring
  set L : Fin n → A n ι := fun i => (N i).divMonomial (Finsupp.single (Sum.inl i) a)
  have hXL : ∀ i, X (Sum.inl i) ^ a * L i = N i := fun i =>
    X_pow_mul_divMonomial fun m hm => num_le hhom hcl' i hm
  have hLhom : ∀ i, IsWeightedHomogeneous vwt (L i) 1 := fun i => by
    have := isWeightedHomogeneous_divMonomial (i := i) (a := a) (hhom i)
    simpa using this
  have hpL : ∀ i, p i * toL c = toL (L i) := fun i => by
    apply mul_left_cancel₀ (toL_X_pow_ne_zero i a)
    rw [← map_mul, hXL, ← hN i]; ring
  set M' : Matrix (Fin n) (Fin n) (A n ι) := Matrix.of fun i j => pderiv (Sum.inl j) (L i)
  have hdM : ∀ i j, dL j (p i) * toL c = toL (M' i j) := fun i j => by
    have h1 := congrArg (dL j) (hpL i)
    rw [Derivation.leibniz, hcv.dL_toL, smul_zero, zero_add, smul_eq_mul,
      fracPderiv_algebraMap] at h1
    rw [mul_comm, h1]; rfl
  refine ⟨M', hc0, hcv, fun i j => vfree_pderiv_of_hom_one (hLhom i) j, ?_, hΛv, hΛ,
    fun i => by rw [hpL i]; exact congrArg toL (sum_X_mul_pderiv_of_hom_one (hLhom i)).symm⟩
  refine Matrix.ext fun i j => ?_
  apply inj
  rw [transpose_apply, ← hdM, ← hdM, hcl]

/-! ### The case `n = 1` (blueprint §4.1) -/

theorem hom_one_var {ι : Type} [Fintype ι] {P : A 1 ι} {k : ℕ}
    (hP : IsWeightedHomogeneous vwt P k) :
    X (Sum.inl 0) ^ k * P.divMonomial (Finsupp.single (Sum.inl 0) k) = P ∧
      VFree (P.divMonomial (Finsupp.single (Sum.inl 0) k)) := by
  have hm : ∀ m ∈ P.support, m (Sum.inl 0) = k := fun m hm => by
    have := hP (mem_support_iff.mp hm)
    rw [weight_vwt, Fin.sum_univ_one] at this
    exact_mod_cast this
  refine ⟨X_pow_mul_divMonomial fun m h => (hm m h).ge, ?_⟩
  rw [vfree_iff_support]
  intro m hm' i
  rw [mem_support_iff, coeff_divMonomial] at hm'
  have := hm _ (mem_support_iff.mpr hm')
  rw [Fin.fin_one_eq_zero i]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
  omega

/-- **The case `n = 1`** (blueprint §4.1): the linear data exist without PERS. -/
theorem exists_linData_one {ι : Type} [Fintype ι] {g : Fin 1 → A 1 ι} {q : ι → A 1 ι}
    {Z : Fin 1 → PField 1 ι} (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0)
    {lam : ι → FractionRing (A 1 ι)} (hc : IsConst lam) :
    ∃ c M' Λ', LinData (form Z lam) lam c M' Λ' := by
  classical
  have inj := IsFractionRing.injective (A 1 ι) (FractionRing (A 1 ι))
  obtain ⟨c₀, hc₀, hc₀v, Λ, hΛv, hΛ⟩ := exists_den_lam hc
  set f := (Z 0).1 0
  have hf0 : f ≠ 0 := by
    rwa [det_unique] at hdet
  obtain ⟨e, he⟩ := (hZ 0).bihom
  have hfe := he.1 0
  obtain ⟨m0, hm0⟩ : ∃ m, f.coeff m ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (MvPolynomial.ext _ _ h)
  have he0 : 0 ≤ e := by rw [← hfe hm0]; exact weight_vwt_nonneg _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  set R : A 1 ι := -(Λ ⬝ᵥ (Z 0).2)
  have hR : IsWeightedHomogeneous vwt R ((k : ℤ) + 1) := by
    refine IsWeightedHomogeneous.neg ?_
    refine IsWeightedHomogeneous.sum _ _ _ fun x _ => ?_
    have := IsWeightedHomogeneous.mul (hΛv x) (he.2 x)
    rwa [zero_add] at this
  obtain ⟨hf1, hf2⟩ := hom_one_var (k := k) hfe
  obtain ⟨hR1, hR2⟩ := hom_one_var (k := k + 1) (by exact_mod_cast hR)
  set f' := f.divMonomial (Finsupp.single (Sum.inl 0) k)
  set R' := R.divMonomial (Finsupp.single (Sum.inl 0) (k + 1))
  replace hf1 : X (Sum.inl 0) ^ k * f' = f := hf1
  have hf'0 : f' ≠ 0 := fun h => hf0 (by rw [← hf1, h, mul_zero])
  -- `p_0 f = −λ ⬝ g`, times `c₀`
  have hrel := form_dotProduct hdet lam 0
  have h1 : form Z lam 0 * toL (c₀ * f) = toL R := by
    have : form Z lam ⬝ᵥ (lift (Z 0)).1 = form Z lam 0 * toL f := by
      simp [dotProduct, lift, f]
    rw [this] at hrel
    rw [map_mul, ← mul_assoc, mul_comm _ (toL c₀), mul_assoc, hrel]
    simp only [R, dotProduct, map_neg, map_sum, map_mul, ← hΛ, lift, Finset.mul_sum, mul_neg]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : form Z lam 0 * toL (c₀ * f') = toL (X (Sum.inl 0) * R') := by
    apply mul_left_cancel₀ (toL_X_pow_ne_zero (n := 1) (ι := ι) 0 k)
    rw [← hf1] at h1
    rw [← hR1, pow_succ] at h1
    simp only [map_mul] at h1 ⊢
    linear_combination h1
  refine ⟨c₀ * f', of fun _ _ => R', fun x => Λ x * f', mul_ne_zero hc₀ hf'0, hc₀v.mul hf2,
    fun _ _ => hR2, ?_, fun x => (hΛv x).mul hf2, fun x => ?_, fun i => ?_⟩
  · ext i j; rfl
  · rw [map_mul, ← mul_assoc, hΛ, map_mul]
  · rw [Fin.fin_one_eq_zero i, Fin.sum_univ_one, h2]; rfl

end Compl

end PolyB2

end ConservationLaws
