/-
Generic points: properties which hold outside the zero set of a nonzero polynomial.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Lemmas `app-m-lem:free`
and `app-m-lem:forms`.

* `exists_eval_ne_zero`, `dense_setOf_eval_ne_zero`: a nonzero real polynomial does not vanish
  at some point, and its nonvanishing set is open and dense.
* `exists_poly_linearIndependent`: linear independence of vectors with polynomial entries holds
  at one point only if it holds outside the zero set of a nonzero polynomial (the Gram
  determinant).
* `exists_orth`: for linearly independent `a, b` with no vanishing entry, a vector orthogonal to
  `a`, not orthogonal to `b`, with no vanishing entry.
* `FeatSys.exists_poly_free_layer`: generic form of Lemma `app-m-lem:free`: if `Free0` holds
  outside the zero set of a nonzero polynomial, then after adding a layer `Free` does too.
-/
import ConservationLaws.Unified.Independence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

/-! ### Nonvanishing of a nonzero polynomial -/

section nonvanishing

variable {σ : Type*}

/-- A nonzero real polynomial does not vanish at some point. -/
theorem exists_eval_ne_zero {P : MvPolynomial σ ℝ} (hP : P ≠ 0) : ∃ θ : σ → ℝ, eval θ P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (MvPolynomial.funext fun θ => by simp [h θ])

/-- A real polynomial which vanishes on a nonempty open set is zero. -/
theorem eq_zero_of_eval_eq_zero_on_open [Fintype σ] {P : MvPolynomial σ ℝ} {V : Set (σ → ℝ)}
    (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ θ ∈ V, eval θ P = 0) : P = 0 := by
  obtain ⟨θ₁, h₁⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV θ₁ h₁
  refine MvPolynomial.funext_set (fun i => Metric.ball (θ₁ i) ε) (fun i => ?_) fun θ hθ => ?_
  · rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]
    exact h θ (hball (by rw [ball_pi _ hε]; exact hθ))

theorem isOpen_setOf_eval_ne_zero [Fintype σ] (P : MvPolynomial σ ℝ) :
    IsOpen {θ : σ → ℝ | eval θ P ≠ 0} :=
  isOpen_ne_fun (contDiff_eval P (n := 0)).continuous continuous_const

/-- The nonvanishing set of a nonzero real polynomial is dense. -/
theorem dense_setOf_eval_ne_zero [Fintype σ] {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    Dense {θ : σ → ℝ | eval θ P ≠ 0} := by
  rw [dense_iff_inter_open]
  intro V hV hne
  by_contra hempty
  refine hP (eq_zero_of_eval_eq_zero_on_open hV hne fun θ hθ => ?_)
  by_contra h
  exact hempty ⟨θ, hθ, h⟩

/-- Finitely many nonzero real polynomials do not vanish simultaneously at some point. -/
theorem exists_forall_eval_ne_zero {β : Type*} [Fintype β] {P : β → MvPolynomial σ ℝ}
    (hP : ∀ b, P b ≠ 0) : ∃ θ : σ → ℝ, ∀ b, eval θ (P b) ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_eval_ne_zero (Finset.prod_ne_zero_iff.2 fun b _ => hP b)
  rw [map_prod, Finset.prod_ne_zero_iff] at hθ
  exact ⟨θ, fun b => hθ b (Finset.mem_univ b)⟩

end nonvanishing

/-! ### Linear independence is generic -/

section gram

variable {σ β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ]

/-- The rows of a real matrix are linearly independent iff its Gram determinant does not
vanish. -/
theorem linearIndependent_row_iff_det_ne_zero (A : Matrix β γ ℝ) :
    LinearIndependent ℝ A.row ↔ (A * A.transpose).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit,
    linearIndependent_iff_card_eq_finrank_span, linearIndependent_iff_card_eq_finrank_span,
    Set.finrank, Set.finrank, Matrix.finrank_span_range_row, Matrix.finrank_span_range_row,
    Matrix.rank_self_mul_transpose]

/-- The Gram determinant of a family of vectors with polynomial entries. -/
noncomputable def gramDet (v : β → γ → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  (Matrix.of v * (Matrix.of v).transpose).det

theorem eval_gramDet (v : β → γ → MvPolynomial σ ℝ) (θ : σ → ℝ) :
    eval θ (gramDet v) = (Matrix.of (fun b i => eval θ (v b i)) *
      (Matrix.of fun b i => eval θ (v b i)).transpose).det := by
  rw [gramDet, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
  rfl

end gram

section indep

variable {σ β γ : Type*} [Fintype β] [Fintype γ]

/-- **Linear independence is generic.** If vectors with polynomial entries are linearly
independent at one point, they are so outside the zero set of a nonzero polynomial. -/
theorem exists_poly_linearIndependent {v : β → γ → MvPolynomial σ ℝ} {θ₀ : σ → ℝ}
    (h : LinearIndependent ℝ fun b i => eval θ₀ (v b i)) :
    ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧
      ∀ θ, eval θ P ≠ 0 → LinearIndependent ℝ fun b i => eval θ (v b i) := by
  classical
  refine ⟨gramDet v, fun h0 => ?_, fun θ hθ => ?_⟩
  · have := (linearIndependent_row_iff_det_ne_zero
      (Matrix.of fun b i => eval θ₀ (v b i))).1 h
    rw [← eval_gramDet, h0, map_zero] at this
    exact this rfl
  · rw [eval_gramDet] at hθ
    exact (linearIndependent_row_iff_det_ne_zero (Matrix.of fun b i => eval θ (v b i))).2 hθ

/-- Two vectors with polynomial entries. -/
theorem exists_poly_linearIndependent_pair {f g : γ → MvPolynomial σ ℝ} {θ₀ : σ → ℝ}
    (h : LinearIndependent ℝ ![fun i => eval θ₀ (f i), fun i => eval θ₀ (g i)]) :
    ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 →
      LinearIndependent ℝ ![fun i => eval θ (f i), fun i => eval θ (g i)] := by
  have e : ∀ θ : σ → ℝ, (fun (b : Fin 2) i => eval θ (![f, g] b i)) =
      ![fun i => eval θ (f i), fun i => eval θ (g i)] := fun θ => by
    funext b; fin_cases b <;> rfl
  obtain ⟨P, hP, hP'⟩ := exists_poly_linearIndependent (v := ![f, g]) (θ₀ := θ₀) (by rwa [e])
  exact ⟨P, hP, fun θ hθ => by rw [← e]; exact hP' θ hθ⟩

end indep

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-- Independence of the gradients of the balances is generic. -/
theorem LowerIndep.exists_poly {θ₀ : ι → ℝ} (h : 𝔞.LowerIndep θ₀) :
    ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 → 𝔞.LowerIndep θ :=
  exists_poly_linearIndependent (v := fun ν i => pderiv i (𝔞.lower ν)) h

/-- Independence of the first two terms is generic. -/
theorem exists_poly_linearIndependent_A0_Ae {e : ℕ} {x : 𝒳} {θ₀ : ι → ℝ}
    (h : LinearIndependent ℝ ![𝔞.A0 x θ₀, 𝔞.Ae e x θ₀]) :
    ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 →
      LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ] :=
  exists_poly_linearIndependent_pair (f := fun k => (𝔞.a x k).coeff 0)
    (g := fun k => (𝔞.a x k).coeff e) h

end FeatSys

/-! ### Avoiding hyperplanes -/

section hyperplanes

variable {n : ℕ}

theorem sum_mul_self_ne_zero {a : Fin n → ℝ} (ha : a ≠ 0) : ∑ k, a k * a k ≠ 0 := by
  intro h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k)] at h
  exact ha (funext fun k => mul_self_eq_zero.1 (h k (Finset.mem_univ k)))

/-- Two vectors are linearly independent if a `2 × 2` minor does not vanish. -/
theorem linearIndependent_pair_of_minor {u v : Fin n → ℝ} {k k' : Fin n}
    (h : u k' * v k - u k * v k' ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e := congrFun hst k
  have e' := congrFun hst k'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e e'
  constructor
  · have : s * (u k' * v k - u k * v k') = 0 := by linear_combination v k * e' - v k' * e
    exact (mul_eq_zero.1 this).resolve_right h
  · have : t * (u k' * v k - u k * v k') = 0 := by linear_combination u k' * e - u k * e'
    exact (mul_eq_zero.1 this).resolve_right h

/-- Two nonzero orthogonal vectors are linearly independent. -/
theorem linearIndependent_pair_of_orth {w a : Fin n → ℝ} (h : ∑ k, w k * a k = 0) (hw : w ≠ 0)
    (ha : a ≠ 0) : LinearIndependent ℝ ![w, a] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e : ∀ k, s * w k + t * a k = 0 := fun k => by
    simpa using congrFun hst k
  have ht : t * ∑ k, a k * a k = 0 := by
    have : ∑ k, (s * w k + t * a k) * a k = 0 := by simp [e]
    rw [← this]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [show ∑ k, s * w k * a k = s * ∑ k, w k * a k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, h]
    simp only [mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ => by ring
  have ht0 : t = 0 := (mul_eq_zero.1 ht).resolve_right (sum_mul_self_ne_zero ha)
  refine ⟨?_, ht0⟩
  subst ht0
  by_contra hs
  exact hw (funext fun k => by simpa [hs] using e k)

/-- **Avoiding hyperplanes.** For linearly independent `a, b` with no vanishing entry, there is a
vector `w` with `⟨w, a⟩ = 0`, `⟨w, b⟩ ≠ 0` and no vanishing entry. -/
theorem exists_orth {a b : Fin n → ℝ} (hab : LinearIndependent ℝ ![a, b])
    (ha : ∀ k, a k ≠ 0) :
    ∃ w : Fin n → ℝ, ∑ k, w k * a k = 0 ∧ ∑ k, w k * b k ≠ 0 ∧ ∀ k, w k ≠ 0 := by
  have hn : 2 ≤ n := by simpa using hab.fintype_card_le_finrank
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have ha0 : a ≠ 0 := fun h0 => ha ⟨0, by omega⟩ (by rw [h0]; rfl)
  set s : ℝ := ∑ i, a i * a i with hs_def
  have hs : s ≠ 0 := sum_mul_self_ne_zero ha0
  -- the orthogonal projection onto `a^⊥`
  let p : (Fin n → ℝ) → Fin n → ℝ := fun t k => t k - a k / s * ∑ i, a i * t i
  have hpa : ∀ t, ∑ k, p t k * a k = 0 := by
    intro t
    simp only [p, sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ k, a k / s * (∑ i, a i * t i) * a k = (∑ i, a i * t i) / s * s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
      div_mul_cancel₀ _ hs, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hfix : ∀ t, ∑ i, a i * t i = 0 → p t = t := fun t h => by
    funext k; simp [p, h]
  let L : MvPolynomial (Fin n) ℝ := ∑ i, C (a i) * X i
  let Pk : Fin n → MvPolynomial (Fin n) ℝ := fun k => X k - C (a k / s) * L
  let Pb : MvPolynomial (Fin n) ℝ := ∑ k, C (b k) * Pk k
  have hPk : ∀ t k, eval t (Pk k) = p t k := fun t k => by simp [Pk, L, p]
  have hPb : ∀ t, eval t Pb = ∑ k, p t k * b k := fun t => by
    simp only [Pb, map_sum, map_mul, eval_C, hPk]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPb0 : Pb ≠ 0 := by
    intro h0
    obtain ⟨w₁, hw₁⟩ := exists_sum_mul_eq hab ![0, 1]
    have h0' := hw₁ 0
    have h1' := hw₁ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    have := hPb w₁
    rw [h0, map_zero, hfix w₁ (by rw [← h0']; exact Finset.sum_congr rfl fun i _ => mul_comm _ _),
      h1'] at this
    exact zero_ne_one this
  have hPk0 : ∀ k, Pk k ≠ 0 := by
    intro k h0
    obtain ⟨j, hj⟩ := exists_ne k
    let t : Fin n → ℝ := fun i => a j * (if i = k then 1 else 0) - a k * (if i = j then 1 else 0)
    have ht : ∑ i, a i * t i = 0 := by
      simp only [t, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have := hPk t k
    rw [h0, map_zero, hfix t ht] at this
    simp [t, Ne.symm hj] at this
    exact ha j this.symm
  obtain ⟨t, ht⟩ := exists_eval_ne_zero (mul_ne_zero hPb0 (Finset.prod_ne_zero_iff.2
    fun k _ => hPk0 k))
  rw [map_mul, map_prod] at ht
  refine ⟨p t, hpa t, ?_, fun k => ?_⟩
  · rw [← hPb]; exact left_ne_zero_of_mul ht
  · rw [← hPk]
    exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ht) k (Finset.mem_univ k)

/-- The vector of `exists_orth` is linearly independent of `a`. -/
theorem exists_orth_linearIndependent {a b : Fin n → ℝ} (hab : LinearIndependent ℝ ![a, b])
    (ha : ∀ k, a k ≠ 0) :
    ∃ w : Fin n → ℝ, ∑ k, w k * a k = 0 ∧ ∑ k, w k * b k ≠ 0 ∧ (∀ k, w k ≠ 0) ∧
      LinearIndependent ℝ ![w, a] := by
  obtain ⟨w, h1, h2, h3⟩ := exists_orth hab ha
  have hn : 2 ≤ n := by simpa using hab.fintype_card_le_finrank
  refine ⟨w, h1, h2, h3, linearIndependent_pair_of_orth h1 ?_ ?_⟩
  · exact fun h0 => h3 ⟨0, by omega⟩ (by rw [h0]; rfl)
  · exact fun h0 => ha ⟨0, by omega⟩ (by rw [h0]; rfl)

end hyperplanes

/-! ### `Free` is generic after a layer -/

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-- **`Free` is generic after a layer** (generic form of Lemma `app-m-lem:free`): if `Free0`
holds outside the zero set of a nonzero polynomial and the constant coefficients of the
activations do not vanish identically, then `Free` holds for `𝔞.layer r m` outside the zero set
of a nonzero polynomial. -/
theorem exists_poly_free_layer {r : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {x : 𝒳}
    (ha : ∀ k, (𝔞.a x k).coeff 0 ≠ 0)
    (hP : ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 → 𝔞.Free0 x θ) (m : ℕ) :
    ∃ P' : MvPolynomial (ι ⊕ Fin m × Fin n) ℝ, P' ≠ 0 ∧
      ∀ θ', eval θ' P' ≠ 0 → (𝔞.layer r m).Free x θ' := by
  obtain ⟨P, hP0, hP⟩ := hP
  let k0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin n := ⟨1, by omega⟩
  have hk : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
  let minor : Fin m → MvPolynomial (ι ⊕ Fin m × Fin n) ℝ := fun i =>
    X (Sum.inr (i, k1)) * rename Sum.inl ((𝔞.a x k0).coeff 0) -
      X (Sum.inr (i, k0)) * rename Sum.inl ((𝔞.a x k1).coeff 0)
  have hminor : ∀ (θ : ι → ℝ) (V : Fin m × Fin n → ℝ) i, eval (Sum.elim θ V) (minor i) =
      V (i, k1) * 𝔞.A0 x θ k0 - V (i, k0) * 𝔞.A0 x θ k1 := by
    intro θ V i; simp [minor, eval_rename_inl, A0]
  have hminor0 : ∀ i, minor i ≠ 0 := by
    intro i h0
    obtain ⟨θ, hθ⟩ := exists_eval_ne_zero (ha k0)
    have := hminor θ (fun q => if q = (i, k1) then 1 else 0) i
    rw [h0, map_zero] at this
    simp [hk] at this
    exact hθ this.symm
  refine ⟨rename Sum.inl P * (∏ i, minor i) * ∏ i, (𝔞.pre m x i).coeff 0, ?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => hminor0 i))
      (Finset.prod_ne_zero_iff.2 fun i _ => coeff_zero_pre_ne_zero ⟨k0, ha k0⟩ m i)
    exact fun h0 => hP0 (rename_injective _ Sum.inl_injective (by rw [h0, map_zero]))
  · intro θ' h
    rw [← Sum.elim_comp_inl_inr θ'] at h ⊢
    rw [map_mul, map_mul, map_prod, map_prod] at h
    have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
    have h12 := left_ne_zero_of_mul h
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h12)
    have h1 := left_ne_zero_of_mul h12
    rw [eval_rename_inl] at h1
    refine Free0.layer (hP _ h1) hr (fun i => ?_) (fun i => h3 i (Finset.mem_univ i))
    refine linearIndependent_pair_of_minor (k := k0) (k' := k1) ?_
    have := h2 i (Finset.mem_univ i)
    rwa [hminor] at this

end FeatSys

end Unified

end ConservationLaws
