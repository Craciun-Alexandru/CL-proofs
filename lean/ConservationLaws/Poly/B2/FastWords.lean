/-
WP-B1 of the blueprint `polynomial-b2`: the polynomial frozen system and its words.

Paper: `appendix/c2-analytic.tex`, Section `an-fast`, Lemma `an-quad` (bias-free half): "Every
fast word has component `i` divisible by `v_i^{r−1}`, also after bracketing".

**The model.** The variables are `v = (v_i)_{i : Fin n}` (fast) and `y = (y_j)_{j : ι}` (slow
parameters); `A n ι = ℝ[v, y]`. A *polynomial frozen system* is given by `g : Fin n → A` and
`q : ι → A` (the maps `g(z, y)`, `q(z, y)` of `PolyNet.gN`, `PolyNet.qN` in coordinates). Its
fields `A_t(v, η) = (t g(t v, y), q(t v, y))` are independent of `η`; their coefficient fields in
`t` are
  `gen g q k = (hc_{k-1}(g), hc_k(q))`,
where `hc_e` is the `v`-homogeneous component of degree `e` (weights `1` on `v`, `0` on `y`).
Fields are pairs `(f, g) : (Fin n → A) × (ι → A)` and the bracket is
  `[(f₁, g₁), (f₂, g₂)] = ([f₁, f₂], f₁(g₂) − f₂(g₁))`, `f(p) = Σ_j f_j ∂_{v_j} p`
(Mathlib's convention `[X, Y] = DY·X − DX·Y`).

**Main results.**
* `IsWord.bihom` (Lemma WD(b)): every word is bihomogeneous of type `(e, e + 1)`, `e : ℤ`.
* `IsWord.rowDiv` (Lemma WD(a)): if `v_i^a ∣ g_i` for all `i`, then `v_i^a ∣ f_i` for every word
  `(f, g)`.
* `normDet` (the normalized determinant `D_W`) and `det_eq_prod_mul_normDet`.
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ} {ι : Type}

/-- The polynomial ring `ℝ[v, y]`. -/
abbrev A (n : ℕ) (ι : Type) : Type _ := MvPolynomial (Fin n ⊕ ι) ℝ

/-- The `v`-degree weights: `1` on the fast variables, `0` on the slow ones. -/
def vwt : Fin n ⊕ ι → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

@[simp] theorem vwt_inl (i : Fin n) : (vwt (ι := ι) (Sum.inl i)) = 1 := rfl
@[simp] theorem vwt_inr (j : ι) : (vwt (n := n) (Sum.inr j)) = 0 := rfl

/-- Polynomial fields: a fast part and a slow part. -/
abbrev PField (n : ℕ) (ι : Type) : Type _ := (Fin n → A n ι) × (ι → A n ι)

/-- The derivation `f(p) = Σ_j f_j ∂_{v_j} p`. -/
noncomputable def dv (f : Fin n → A n ι) (p : A n ι) : A n ι :=
  ∑ j, f j * pderiv (Sum.inl j) p

/-- The bracket of polynomial fields independent of `η`:
`[(f₁, g₁), (f₂, g₂)] = ([f₁, f₂], f₁(g₂) − f₂(g₁))`. -/
noncomputable def bracket (W₁ W₂ : PField n ι) : PField n ι :=
  (fun i => dv W₁.1 (W₂.1 i) - dv W₂.1 (W₁.1 i), fun j => dv W₁.1 (W₂.2 j) - dv W₂.1 (W₁.2 j))

/-- The `v`-homogeneous component of degree `e`. -/
noncomputable abbrev hc (e : ℤ) : A n ι →ₗ[ℝ] A n ι := weightedHomogeneousComponent vwt e

/-- The coefficient field of `t^k` of `A_t(v, η) = (t g(t v, y), q(t v, y))`. -/
noncomputable def gen (g : Fin n → A n ι) (q : ι → A n ι) (k : ℕ) : PField n ι :=
  (fun i => hc ((k : ℤ) - 1) (g i), fun j => hc (k : ℤ) (q j))

/-- The words of the polynomial frozen system: Lie words in the coefficient fields. -/
inductive IsWord (g : Fin n → A n ι) (q : ι → A n ι) : PField n ι → Prop
  | gen (k : ℕ) : IsWord g q (gen g q k)
  | bracket {W₁ W₂ : PField n ι} : IsWord g q W₁ → IsWord g q W₂ → IsWord g q (bracket W₁ W₂)

/-! ### Homogeneity (Lemma WD(b)) -/

theorem isWeightedHomogeneous_pderiv_inl {p : A n ι} {e : ℤ}
    (hp : IsWeightedHomogeneous vwt p e) (j : Fin n) :
    IsWeightedHomogeneous vwt (pderiv (Sum.inl j) p) (e - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h1 : p.coeff (m + Finsupp.single (Sum.inl j) 1) ≠ 0 := left_ne_zero_of_mul hm
  have := hp h1
  rw [map_add, Finsupp.weight_single] at this
  simp only [vwt_inl, one_smul] at this
  omega

theorem isWeightedHomogeneous_dv {f : Fin n → A n ι} {p : A n ι} {e₁ e₂ : ℤ}
    (hf : ∀ i, IsWeightedHomogeneous vwt (f i) e₁) (hp : IsWeightedHomogeneous vwt p e₂) :
    IsWeightedHomogeneous vwt (dv f p) (e₁ + e₂ - 1) := by
  unfold dv
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have := (hf j).mul (isWeightedHomogeneous_pderiv_inl hp j)
  convert this using 1; ring

/-- Bihomogeneity of type `(e, e + 1)`: fast part of `v`-degree `e`, slow part of `e + 1`. -/
def Bihom (W : PField n ι) (e : ℤ) : Prop :=
  (∀ i, IsWeightedHomogeneous vwt (W.1 i) e) ∧ ∀ j, IsWeightedHomogeneous vwt (W.2 j) (e + 1)

theorem bihom_gen (g : Fin n → A n ι) (q : ι → A n ι) (k : ℕ) :
    Bihom (gen g q k) ((k : ℤ) - 1) :=
  ⟨fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    fun j => by
      simp only [gen, sub_add_cancel]
      exact weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩

theorem Bihom.bracket {W₁ W₂ : PField n ι} {e₁ e₂ : ℤ} (h₁ : Bihom W₁ e₁) (h₂ : Bihom W₂ e₂) :
    Bihom (bracket W₁ W₂) (e₁ + e₂ - 1) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine (isWeightedHomogeneous_dv h₁.1 (h₂.1 i)).sub ?_
    have := isWeightedHomogeneous_dv h₂.1 (h₁.1 i)
    convert this using 1; ring
  · refine IsWeightedHomogeneous.sub ?_ ?_
    · have := isWeightedHomogeneous_dv h₁.1 (h₂.2 j)
      convert this using 1; ring
    · have := isWeightedHomogeneous_dv h₂.1 (h₁.2 j)
      convert this using 1; ring

/-- **Lemma WD(b)** (blueprint `polynomial-b2` §2.1): every word is bihomogeneous. -/
theorem IsWord.bihom {g : Fin n → A n ι} {q : ι → A n ι} {W : PField n ι} (hW : IsWord g q W) :
    ∃ e : ℤ, Bihom W e := by
  induction hW with
  | gen k => exact ⟨_, bihom_gen g q k⟩
  | bracket _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₁; obtain ⟨e₂, h₂⟩ := ih₂
    exact ⟨_, h₁.bracket h₂⟩

/-! ### Row divisibility (Lemma WD(a)) -/

theorem weightedHomogeneousComponent_X_pow_mul {σ : Type*} (w : σ → ℤ) (i : σ) (a : ℕ) (m : ℤ)
    (p : MvPolynomial σ ℝ) :
    weightedHomogeneousComponent w m (X i ^ a * p)
      = X i ^ a * weightedHomogeneousComponent w (m - a * w i) p := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, X_pow_eq_monomial, coeff_monomial_mul',
    coeff_monomial_mul', coeff_weightedHomogeneousComponent]
  by_cases hle : Finsupp.single i a ≤ d
  · have hw : Finsupp.weight w d = Finsupp.weight w (d - Finsupp.single i a) + a * w i := by
      conv_lhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.weight_single, nsmul_eq_mul]
    simp only [hle, ite_true]
    by_cases hm : Finsupp.weight w d = m
    · rw [if_pos hm, if_pos (by omega)]
    · rw [if_neg hm, if_neg (by omega), mul_zero]
  · simp [hle]

theorem dvd_pderiv_of_ne {σ : Type*} {i j : σ} (hij : j ≠ i) {a : ℕ} {p : MvPolynomial σ ℝ}
    (hp : X i ^ a ∣ p) : X i ^ a ∣ pderiv j p := by
  obtain ⟨c, rfl⟩ := hp
  have h0 : pderiv j (X i ^ a : MvPolynomial σ ℝ) = 0 := by
    rw [Derivation.leibniz_pow, pderiv_X_of_ne hij.symm, smul_zero, smul_zero]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  exact dvd_mul_right _ _

theorem dvd_dv {f : Fin n → A n ι} {p : A n ι} {i : Fin n} {a : ℕ}
    (hf : X (Sum.inl i) ^ a ∣ f i) (hp : X (Sum.inl i) ^ a ∣ p) :
    X (Sum.inl i) ^ a ∣ dv f p := by
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hj : j = i
  · subst hj; exact dvd_mul_of_dvd_left hf _
  · exact dvd_mul_of_dvd_right (dvd_pderiv_of_ne (fun e => hj (Sum.inl_injective e)) hp) _

/-- **Lemma WD(a)** (blueprint `polynomial-b2` §2.1): if `v_i^a` divides `g_i` for every
`i`, then `v_i^a` divides the `i`-th fast component of every word. For the network,
`g_i = σ'(v_i) G_i(σ(v); y)` and `a = r − 1`. -/
theorem IsWord.rowDiv {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hg : ∀ i, X (Sum.inl i) ^ a ∣ g i) {W : PField n ι} (hW : IsWord g q W) (i : Fin n) :
    X (Sum.inl i) ^ a ∣ W.1 i := by
  induction hW generalizing i with
  | gen k =>
    obtain ⟨c, hcg⟩ := hg i
    show X (Sum.inl i) ^ a ∣ hc ((k : ℤ) - 1) (g i)
    rw [hcg, hc, weightedHomogeneousComponent_X_pow_mul]
    exact dvd_mul_right _ _
  | bracket _ _ ih₁ ih₂ =>
    exact dvd_sub (dvd_dv (ih₁ i) (ih₂ i)) (dvd_dv (ih₂ i) (ih₁ i))

/-! ### The normalized determinant -/

/-- The normalized fast part: row `i` divided by `v_i^a` (exact when `v_i^a` divides it). -/
noncomputable def normRow (a : ℕ) (f : Fin n → A n ι) (i : Fin n) : A n ι :=
  (f i).divMonomial (Finsupp.single (Sum.inl i) a)

theorem X_pow_mul_normRow {a : ℕ} {f : Fin n → A n ι} {i : Fin n}
    (h : X (Sum.inl i) ^ a ∣ f i) : X (Sum.inl i) ^ a * normRow a f i = f i := by
  obtain ⟨c, hc⟩ := h
  rw [normRow, hc, X_pow_eq_monomial, divMonomial_monomial_mul]

/-- The fast matrix of a `n`-tuple of fields: column `b` is the fast part of `W b`. -/
noncomputable def fastMat (W : Fin n → PField n ι) : Matrix (Fin n) (Fin n) (A n ι) :=
  Matrix.of fun i b => (W b).1 i

/-- The normalized fast matrix (rows divided by `v_i^a`). -/
noncomputable def normMat (a : ℕ) (W : Fin n → PField n ι) : Matrix (Fin n) (Fin n) (A n ι) :=
  Matrix.of fun i b => normRow a (W b).1 i

/-- **The normalized determinant** `D_W = det(f_{W_1}, …, f_{W_n}) / Π_i v_i^a`. -/
noncomputable def normDet (a : ℕ) (W : Fin n → PField n ι) : A n ι := (normMat a W).det

theorem fastMat_eq {a : ℕ} {W : Fin n → PField n ι} (h : ∀ b i, X (Sum.inl i) ^ a ∣ (W b).1 i) :
    fastMat W = Matrix.diagonal (fun i => X (Sum.inl i) ^ a) * normMat a W := by
  ext i b
  rw [Matrix.diagonal_mul, fastMat, normMat, Matrix.of_apply, Matrix.of_apply,
    X_pow_mul_normRow (h b i)]

theorem det_eq_prod_mul_normDet {a : ℕ} {W : Fin n → PField n ι}
    (h : ∀ b i, X (Sum.inl i) ^ a ∣ (W b).1 i) :
    (fastMat W).det = (∏ i, X (Sum.inl i) ^ a) * normDet a W := by
  rw [fastMat_eq h, Matrix.det_mul, Matrix.det_diagonal, normDet]

end PolyB2

end ConservationLaws
