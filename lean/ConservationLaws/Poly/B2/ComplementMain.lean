/-
WP-B5 of the blueprint `polynomial-b2`: the main statements of §3 and §4 (B2-C and its
linearity).

Hypotheses (what the earlier steps provide):
* `hrow`: row divisibility `v_i^a ∣ g_i` (Lemma WD(a) then gives it for every word);
* `hF`: a frame of words with nonzero normalized determinant (Corollary B2-F);
* `hpers`: `n = 1`, or Lemma PERS in the form `PersHyp` (as proved in `Poly/B2/Persist.lean`).
Bihomogeneity of words (Lemma WD(b)) is proved in `FastWords.lean` and is not a hypothesis.

Main results.
* `complement` (the fixed target of the blueprint): for every covector `λ` constant in `v` which
  kills `E_0`, there is a symmetric matrix `M` with entries constant in `v` such that
  `(M v) ⬝ f + λ ⬝ g = 0` in `𝕃` for every word `(f, g)`.
* `complement_poly`: the same, cleared of denominators: polynomials `c ≠ 0`, `M'` (symmetric),
  `Λ'`, all free of `v`, with `λ c = Λ'` and the polynomial identity
  `Σ_i (Σ_j v_j M'_{ij}) g_i + Σ_x Λ'_x q_x = 0` in `ℝ[v, y]` (the identity `Ψ = 0` of
  Theorem 5.1, at `t = 1`).
* `exists_identity_of_not_mem_Egen` (**the form used by Theorem 5.1**): if a polynomial vector `T`
  does not lie in `E_gen`, there are such `c, M', Λ'` with the polynomial identity and
  `Σ_x Λ'_x T_x ≠ 0`.
-/
import ConservationLaws.Poly.B2.LinearPoly

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- The fast variables `v` as a vector over `𝕃`. -/
noncomputable def vL : Fin n → 𝕃 := fun i => toL (X (Sum.inl i))

theorem fastMat_det_ne_zero {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) {Z : Fin n → PField n ι} (hZ : ∀ b, IsWord g q (Z b))
    (hnd : normDet a Z ≠ 0) : (fastMat Z).det ≠ 0 := by
  rw [det_eq_prod_mul_normDet (fun b i => (hZ b).rowDiv hrow i)]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero _)) hnd

/-- The linear data exist (POLY with B2-P1' and PERS, or the case `n = 1`). -/
theorem exists_linData {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) (hpers : n = 1 ∨ PersHyp a g q)
    {Z : Fin n → PField n ι} (hZ : ∀ b, IsWord g q (Z b)) (hnd : normDet a Z ≠ 0)
    {lam : ι → 𝕃} (hc : IsConst lam) (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) :
    ∃ c M' Λ', LinData (form Z lam) lam c M' Λ' := by
  have hdet := fastMat_det_ne_zero hrow hZ hnd
  rcases hpers with rfl | hpers
  · exact exists_linData_one hZ hdet hc
  · obtain ⟨c, hc0, hcv, N, Λ', hΛv, hΛ, hN⟩ := exists_num hrow hpers hZ hdet hc hlam
    have hhom := num_hom hZ hnd hΛv fun W hW => poly_relation hrow hZ hdet hlam hΛ hN hW
    obtain ⟨M', hM'⟩ := linData_of_num hc0 hcv hΛv hΛ hN hhom (form_closed hZ hdet hc hlam)
    exact ⟨c, M', Λ', hM'⟩

/-! ### From the linear data to the statements -/

theorem isWeightedHomogeneous_lin {M : Fin n → A n ι} (h : ∀ j, VFree (M j)) :
    IsWeightedHomogeneous vwt (∑ j, X (Sum.inl j) * M j) 1 := by
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have h1 : IsWeightedHomogeneous vwt (X (Sum.inl j) : A n ι) 1 := by
    have := isWeightedHomogeneous_X ℝ vwt (Sum.inl j : Fin n ⊕ ι)
    simpa using this
  simpa using h1.mul (h j)

/-- The coefficient identities `Σ_i L_i hc_{k-1}(g_i) + Σ_x Λ'_x hc_k(q_x) = 0`. -/
theorem coeff_identity {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃}
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {c : A n ι} {M' : Matrix (Fin n) (Fin n) (A n ι)}
    {Λ' : ι → A n ι} (hd : LinData (form Z lam) lam c M' Λ') (k : ℕ) :
    ∑ i, (∑ j, X (Sum.inl j) * M' i j) * hc ((k : ℤ) - 1) (g i) +
      ∑ x, Λ' x * hc (k : ℤ) (q x) = 0 := by
  obtain ⟨-, -, -, -, -, hΛ, hp⟩ := hd
  apply IsFractionRing.injective (A n ι) 𝕃
  have hrel := form_relation_word hZ hdet hlam (IsWord.gen (g := g) (q := q) k)
  have h1 := congrArg (· * toL c) hrel
  simp only [zero_mul, add_mul, dotProduct, Finset.sum_mul] at h1
  rw [map_add, map_sum, map_sum, map_zero, ← h1]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hp i]
    simp only [lift, gen]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← hΛ x]
    simp only [lift, gen]
    ring

/-- The polynomial identity `Σ_i (Σ_j v_j M'_{ij}) g_i + Σ_x Λ'_x q_x = 0`. -/
theorem poly_identity {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃}
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {c : A n ι} {M' : Matrix (Fin n) (Fin n) (A n ι)}
    {Λ' : ι → A n ι} (hd : LinData (form Z lam) lam c M' Λ') :
    ∑ i, (∑ j, X (Sum.inl j) * M' i j) * g i + ∑ x, Λ' x * q x = 0 := by
  classical
  have hMv := hd.2.2.1
  have hΛv := hd.2.2.2.2.1
  set Ψ := ∑ i, (∑ j, X (Sum.inl j) * M' i j) * g i + ∑ x, Λ' x * q x
  have hcomp : ∀ k : ℕ, hc (k : ℤ) Ψ = 0 := by
    intro k
    rw [← coeff_identity hZ hdet hlam hd k]
    simp only [Ψ, map_add, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, hc_mul_of_hom (isWeightedHomogeneous_lin (hMv i)), mul_comm]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, hc_mul_of_hom (hΛv x), sub_zero, mul_comm]
  ext d
  have h0 := weight_vwt_nonneg d
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  have := congrArg (fun P : A n ι => P.coeff d) (hcomp k)
  simp only [coeff_weightedHomogeneousComponent, hk, if_true, MvPolynomial.coeff_zero] at this
  rw [this, MvPolynomial.coeff_zero]

/-- The matrix `M = M' / c` over `𝕃`. -/
noncomputable def matL (c : A n ι) (M' : Matrix (Fin n) (Fin n) (A n ι)) :
    Matrix (Fin n) (Fin n) 𝕃 :=
  Matrix.of fun i j => toL (M' i j) / toL c

theorem matL_spec {p : Fin n → 𝕃} {lam : ι → 𝕃} {c : A n ι}
    {M' : Matrix (Fin n) (Fin n) (A n ι)} {Λ' : ι → A n ι} (hd : LinData p lam c M' Λ') :
    (matL c M').IsSymm ∧ (∀ i j k, dL k (matL c M' i j) = 0) ∧ matL c M' *ᵥ vL = p := by
  obtain ⟨hc0, hcv, hMv, hsym, -, -, hp⟩ := hd
  have hcL : toL c ≠ 0 := fun h => hc0 (IsFractionRing.injective (A n ι) 𝕃 (by rw [h, map_zero]))
  refine ⟨?_, fun i j k => ?_, funext fun i => ?_⟩
  · refine Matrix.ext fun i j => ?_
    simp only [matL, transpose_apply, of_apply]
    rw [← transpose_apply M' i j, hsym.eq]
  · simp only [matL, of_apply]
    rw [Derivation.leibniz_div, (hMv i j).dL_toL, hcv.dL_toL]
    simp
  · rw [eq_div_of_mul_eq hcL (hp i)]
    simp only [mulVec, dotProduct, matL, vL, of_apply, map_sum, map_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Main statements -/

/-- **The complement is linear** (blueprint §3 Lemma 3.2 and §4, B2-C): for every covector `λ`
constant in `v` which kills `E_0` (the vectors of `E_gen` constant in `v`), there is a symmetric
matrix `M` with entries constant in `v` such that `(M v) ⬝ f + λ ⬝ g = 0` for every word
`(f, g)`. -/
theorem complement {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hF : ∃ Z : Fin n → PField n ι, (∀ b, IsWord g q (Z b)) ∧ normDet a Z ≠ 0)
    (hpers : n = 1 ∨ PersHyp a g q) {lam : ι → 𝕃} (hc : IsConst lam)
    (hlam : ∀ η ∈ Egen g q, IsConst η → lam ⬝ᵥ η = 0) :
    ∃ M : Matrix (Fin n) (Fin n) 𝕃, M.IsSymm ∧ (∀ i j k, dL k (M i j) = 0) ∧
      ∀ W, IsWord g q W → (M *ᵥ vL) ⬝ᵥ (lift W).1 + lam ⬝ᵥ (lift W).2 = 0 := by
  obtain ⟨Z, hZ, hnd⟩ := hF
  have hdet := fastMat_det_ne_zero hrow hZ hnd
  have hlam' : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0 := fun η hη =>
    dotProduct_eq_zero_of_E0 hZ hdet lam hlam hη
  obtain ⟨c, M', Λ', hd⟩ := exists_linData hrow hpers hZ hnd hc hlam'
  obtain ⟨hsym, hconst, hp⟩ := matL_spec hd
  exact ⟨matL c M', hsym, hconst, fun W hW => by
    rw [hp]; exact form_relation_word hZ hdet hlam' hW⟩

/-- **The complement, cleared of denominators**: polynomials `c ≠ 0`, `M'` symmetric and `Λ'`, all
free of `v`, with `λ c = Λ'` and `Σ_i (Σ_j v_j M'_{ij}) g_i + Σ_x Λ'_x q_x = 0`. -/
theorem complement_poly {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hF : ∃ Z : Fin n → PField n ι, (∀ b, IsWord g q (Z b)) ∧ normDet a Z ≠ 0)
    (hpers : n = 1 ∨ PersHyp a g q) {lam : ι → 𝕃} (hc : IsConst lam)
    (hlam : ∀ η ∈ Egen g q, IsConst η → lam ⬝ᵥ η = 0) :
    ∃ (c : A n ι) (M' : Matrix (Fin n) (Fin n) (A n ι)) (Λ' : ι → A n ι),
      c ≠ 0 ∧ VFree c ∧ (∀ i j, VFree (M' i j)) ∧ M'.IsSymm ∧ (∀ x, VFree (Λ' x)) ∧
      (∀ x, lam x * toL c = toL (Λ' x)) ∧
      ∑ i, (∑ j, X (Sum.inl j) * M' i j) * g i + ∑ x, Λ' x * q x = 0 := by
  obtain ⟨Z, hZ, hnd⟩ := hF
  have hdet := fastMat_det_ne_zero hrow hZ hnd
  have hlam' : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0 := fun η hη =>
    dotProduct_eq_zero_of_E0 hZ hdet lam hlam hη
  obtain ⟨c, M', Λ', hd⟩ := exists_linData hrow hpers hZ hnd hc hlam'
  have hid := poly_identity hZ hdet hlam' hd
  obtain ⟨hc0, hcv, hMv, hsym, hΛv, hΛ, -⟩ := hd
  exact ⟨c, M', Λ', hc0, hcv, hMv, hsym, hΛv, hΛ, hid⟩

/-- **The form used by Theorem 5.1** (blueprint §5): if a polynomial vector `T` does not lie in
`E_gen`, there are polynomials `c ≠ 0`, `M'` symmetric and `Λ'`, all free of `v`, with
`Σ_i (Σ_j v_j M'_{ij}) g_i + Σ_x Λ'_x q_x = 0` and `Σ_x Λ'_x T_x ≠ 0`. -/
theorem exists_identity_of_not_mem_Egen {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hF : ∃ Z : Fin n → PField n ι, (∀ b, IsWord g q (Z b)) ∧ normDet a Z ≠ 0)
    (hpers : n = 1 ∨ PersHyp a g q) {T : ι → A n ι}
    (hT : (fun x => toL (T x)) ∉ Egen g q) :
    ∃ (c : A n ι) (M' : Matrix (Fin n) (Fin n) (A n ι)) (Λ' : ι → A n ι),
      c ≠ 0 ∧ VFree c ∧ (∀ i j, VFree (M' i j)) ∧ M'.IsSymm ∧ (∀ x, VFree (Λ' x)) ∧
      ∑ i, (∑ j, X (Sum.inl j) * M' i j) * g i + ∑ x, Λ' x * q x = 0 ∧
      ∑ x, Λ' x * T x ≠ 0 := by
  obtain ⟨Z, hZ, hnd⟩ := hF
  have hdet := fastMat_det_ne_zero hrow hZ hnd
  obtain ⟨lam, hc, hlam, hlT⟩ := exists_const_perp hZ hdet hT
  obtain ⟨c, M', Λ', hd⟩ := exists_linData hrow hpers hZ hnd hc hlam
  have hid := poly_identity hZ hdet hlam hd
  obtain ⟨hc0, hcv, hMv, hsym, hΛv, hΛ, -⟩ := hd
  refine ⟨c, M', Λ', hc0, hcv, hMv, hsym, hΛv, hid, fun h0 => ?_⟩
  have hcL : toL c ≠ 0 := fun h => hc0 (IsFractionRing.injective (A n ι) 𝕃 (by rw [h, map_zero]))
  apply hlT
  have h1 := congrArg toL h0
  rw [map_sum, map_zero] at h1
  simp only [map_mul, ← hΛ] at h1
  have h2 : (lam ⬝ᵥ fun x => toL (T x)) * toL c = 0 := by
    rw [← h1, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h2).resolve_right hcL

/-- Contrapositive form of `exists_identity_of_not_mem_Egen`: a polynomial vector `T` such that
`Σ_x Λ'_x T_x = 0` for all such data lies in `E_gen`. -/
theorem mem_Egen_of_identity {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hF : ∃ Z : Fin n → PField n ι, (∀ b, IsWord g q (Z b)) ∧ normDet a Z ≠ 0)
    (hpers : n = 1 ∨ PersHyp a g q) {T : ι → A n ι}
    (hT : ∀ (c : A n ι) (M' : Matrix (Fin n) (Fin n) (A n ι)) (Λ' : ι → A n ι),
      c ≠ 0 → VFree c → (∀ i j, VFree (M' i j)) → M'.IsSymm → (∀ x, VFree (Λ' x)) →
      ∑ i, (∑ j, X (Sum.inl j) * M' i j) * g i + ∑ x, Λ' x * q x = 0 →
      ∑ x, Λ' x * T x = 0) :
    (fun x => toL (T x)) ∈ Egen g q := by
  by_contra h
  obtain ⟨c, M', Λ', h1, h2, h3, h4, h5, h6, h7⟩ := exists_identity_of_not_mem_Egen hrow hF hpers h
  exact h7 (hT c M' Λ' h1 h2 h3 h4 h5 h6)

end Compl

end PolyB2

end ConservationLaws
