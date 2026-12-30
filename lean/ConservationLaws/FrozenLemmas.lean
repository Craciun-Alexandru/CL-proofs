/-
Lemmas for the frozen system (Section `app-m-sec:frozen` of
sections/appendix/e-monomial-proof.tex): everything which does not need the fiber.

* The fields `V_0`, `V_1`, `V_r` in one pair of variables `(y, z)` and **Lemma
  `app-m-lem:ad`**: `fieldV0`, `fieldV1r`, `fieldB`, `betaSeq`, `muSeq`, `lieBracket_fieldV0_fieldB`,
  `iterate_ad_fieldV1r`, `iterate_adV0_V1`, `lieBracket_fieldV1r_fieldB_apply`, `muSeq_pos`,
  `betaSeq_sub_lt_zero`, `lieBracket_V0_Vr`.
* The Vandermonde step of Step 1: `eq_zero_of_sum_mul_pow_eq_zero`, `eq_zero_of_sum_pow_even`.
* The set `𝒫` of exponents and the two exponents outside of it: `InP`, `not_inP_eta`,
  `not_inP_omega`.
* Brackets of fields which act on the variables of different neurons separately:
  `diagField`, `lieBracket_diagField`, `iterate_lieBracket_diagField`.
* Fields on a product `E₁ × E₂` which depend on the first variable only:
  `lieBracket_fstOnly`.
* Coefficients of the polynomials `(a + b t^p)^n` in `t`: `coeff_lin_pow` and its variants.
-/
import ConservationLaws.FieldLemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff
open Set Module VectorField

/-! ### Words of the form `(ad B_a)^n B_k` -/

section words

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

/-- The word `(a, …, a, k)` with `n` letters `a` is `(ad B_a)^n B_k`. -/
theorem word_replicate_append (B : I → E → E) (a k : I) (n : ℕ) :
    word B (List.replicate n a ++ [k]) = (fun Y => lieBracket ℝ (B a) Y)^[n] (B k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', List.replicate_succ, List.cons_append,
      word_cons B a (by simp), ih]

theorem contDiff_iterate_lieBracket {A B : E → E} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (n : ℕ) : ContDiff ℝ ∞ ((fun Y => lieBracket ℝ A Y)^[n] B) := by
  induction n with
  | zero => exact hB
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hA.lieBracket_vectorField ih (by simp)

/-- A linear functional of a coefficient field, evaluated at a point at which the functional
of the fields `P t` is a polynomial of degree at most `N` in `t`. -/
theorem coeffField_apply_of_eval {P : ℝ → E → E} {N : ℕ} (f : E →ₗ[ℝ] ℝ) (b : E)
    (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ N) (h : ∀ t, f (P t b) = Q.eval t)
    (k : Fin (N + 1)) : f (coeffField P N k b) = Q.coeff k := by
  rw [coeffField, interp_apply, map_interp]
  simp only [h]
  exact interp_eval hQ k

end words

/-! ### Fields on a product which depend on the first variable only -/

section fstOnly

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

/-- The bracket of two fields on `E₁ × E₂` which depend on the first variable only (Step 2 of
Section `app-m-sec:frozen`: "write a field which depends on `v` only as a pair `(P, Q)`"). -/
theorem lieBracket_fstOnly {Y Z : E₁ × E₂ → E₁ × E₂} (hY : Differentiable ℝ Y)
    (hZ : Differentiable ℝ Z) (hYv : ∀ p q, Y p = Y (p.1, q)) (hZv : ∀ p q, Z p = Z (p.1, q))
    (q₀ : E₂) (p : E₁ × E₂) :
    lieBracket ℝ Y Z p
      = (lieBracket ℝ (fun v => (Y (v, q₀)).1) (fun v => (Z (v, q₀)).1) p.1,
          fderiv ℝ (fun v => (Z (v, q₀)).2) p.1 (Y p).1
            - fderiv ℝ (fun v => (Y (v, q₀)).2) p.1 (Z p).1) := by
  have hpair : Differentiable ℝ fun v : E₁ => (v, q₀) :=
    differentiable_id.prodMk (differentiable_const q₀)
  have eY : Y = fun p : E₁ × E₂ => ((fun v => (Y (v, q₀)).1) p.1, (Y (p.1, q₀)).2) := by
    funext p; rw [hYv p q₀]
  have eZ : Z = fun p : E₁ × E₂ => ((fun v => (Z (v, q₀)).1) p.1, (Z (p.1, q₀)).2) := by
    funext p; rw [hZv p q₀]
  have dY1 : Differentiable ℝ fun v => (Y (v, q₀)).1 := (hY.comp hpair).fst
  have dZ1 : Differentiable ℝ fun v => (Z (v, q₀)).1 := (hZ.comp hpair).fst
  have dY2 : Differentiable ℝ fun v => (Y (v, q₀)).2 := (hY.comp hpair).snd
  have dZ2 : Differentiable ℝ fun v => (Z (v, q₀)).2 := (hZ.comp hpair).snd
  have dY2' : Differentiable ℝ fun p : E₁ × E₂ => (Y (p.1, q₀)).2 := dY2.comp differentiable_fst
  have dZ2' : Differentiable ℝ fun p : E₁ × E₂ => (Z (p.1, q₀)).2 := dZ2.comp differentiable_fst
  have key : ∀ {R : E₁ → E₂}, Differentiable ℝ R → ∀ w : E₁ × E₂,
      fderiv ℝ (fun p : E₁ × E₂ => R p.1) p w = fderiv ℝ R p.1 w.1 := by
    intro R hR w
    have := ((hR p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv
    have e : (R ∘ fun p : E₁ × E₂ => p.1) = fun p : E₁ × E₂ => R p.1 := rfl
    rw [e] at this
    rw [this]
    rfl
  conv_lhs => rw [eY, eZ]
  rw [lieBracket_prod dY1 dZ1 dY2' dZ2' p, key dZ2, key dY2]
  congr 2
  · rw [hYv p q₀]
  · rw [hZv p q₀]

/-- The bracket of two smooth fields which depend on the first variable only depends on the
first variable only. -/
theorem lieBracket_fstOnly_congr {Y Z : E₁ × E₂ → E₁ × E₂} (hY : Differentiable ℝ Y)
    (hZ : Differentiable ℝ Z) (hYv : ∀ p q, Y p = Y (p.1, q)) (hZv : ∀ p q, Z p = Z (p.1, q))
    (p : E₁ × E₂) (q : E₂) : lieBracket ℝ Y Z p = lieBracket ℝ Y Z (p.1, q) := by
  rw [lieBracket_fstOnly hY hZ hYv hZv p.2 p, lieBracket_fstOnly hY hZ hYv hZv p.2 (p.1, q),
    hYv p q, hZv p q]

end fstOnly

/-! ### The fields `V_0`, `V_1`, `V_r` and Lemma `app-m-lem:ad` -/

section ad

/-- The field `s V_0 = s y^{r-1} ∂_y` in the variables `(y, z)`, where `r = δ + 2`. -/
def fieldV0 (δ : ℕ) (s : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (s * p.1 ^ (δ + 1), 0)

/-- The field `β y^α z ∂_y + (μ y^{α+1} + c z^{r-1}) ∂_z`, where `r = δ + 2`. For `c = 0` this
is the form of the fields `(ad V_0)^n V_1` in Lemma `app-m-lem:ad`. -/
def fieldB (δ : ℕ) (β μ : ℝ) (α : ℕ) (c : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun p => (β * p.1 ^ α * p.2, μ * p.1 ^ (α + 1) + c * p.2 ^ (δ + 1))

/-- The field `c₁ V_1 + c₂ V_r`, where `V_1 = (r-1) y^{r-2} z ∂_y + y^{r-1} ∂_z` and
`V_r = z^{r-1} ∂_z`, `r = δ + 2`. -/
def fieldV1r (δ : ℕ) (c₁ c₂ : ℝ) : ℝ × ℝ → ℝ × ℝ := fieldB δ (c₁ * (δ + 1)) c₁ δ c₂

theorem fieldV1r_apply (δ : ℕ) (c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    fieldV1r δ c₁ c₂ p = (c₁ * (δ + 1) * p.1 ^ δ * p.2, c₁ * p.1 ^ (δ + 1) + c₂ * p.2 ^ (δ + 1)) :=
  rfl

theorem contDiff_fieldV0 (δ : ℕ) (s : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fieldV0 δ s) := by
  unfold fieldV0; fun_prop

theorem contDiff_fieldB (δ : ℕ) (β μ : ℝ) (α : ℕ) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fieldB δ β μ α c) := by
  unfold fieldB; fun_prop

theorem contDiff_fieldV1r (δ : ℕ) (c₁ c₂ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fieldV1r δ c₁ c₂) := contDiff_fieldB _ _ _ _ _

theorem fderiv_fieldV0 (δ : ℕ) (s : ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (fieldV0 δ s) p w = (s * ((δ + 1 : ℕ) * p.1 ^ δ) * w.1, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have a := (h1.pow (δ + 1)).const_mul s
  have b : HasFDerivAt (fun _ : ℝ × ℝ => (0 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) p := hasFDerivAt_const _ _
  have := (a.prodMk b).fderiv
  unfold fieldV0
  rw [this]
  simp
  ring

theorem fderiv_fieldB (δ : ℕ) (β μ : ℝ) (α : ℕ) (c : ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (fieldB δ β μ α c) p w
      = (β * ((α : ℝ) * p.1 ^ (α - 1)) * p.2 * w.1 + β * p.1 ^ α * w.2,
          μ * ((α + 1 : ℕ) * p.1 ^ α) * w.1 + c * ((δ + 1 : ℕ) * p.2 ^ δ) * w.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have a := ((h1.pow α).const_mul β).mul h2
  have b := ((h1.pow (α + 1)).const_mul μ).add ((h2.pow (δ + 1)).const_mul c)
  rw [show fderiv ℝ (fieldB δ β μ α c) p = _ from (a.prodMk b).fderiv]
  simp
  constructor <;> ring

/-- `α y^{α-1} · y = α y^α`, also for `α = 0`. -/
theorem natCast_mul_pow_pred_mul (α : ℕ) (y : ℝ) : (α : ℝ) * y ^ (α - 1) * y = α * y ^ α := by
  cases α with
  | zero => simp
  | succ α => simp [pow_succ]; ring

/-- **Lemma `app-m-lem:ad`, the computation of `[V_0, B]`**: for
`B = β y^α z ∂_y + (μ y^{α+1} + c z^{r-1}) ∂_z`, the bracket `[s V_0, B]` has the same form with
`α + δ`, `s β (α - r + 1)`, `s μ (α + 1)`, `0` in place of `α`, `β`, `μ`, `c`. -/
theorem lieBracket_fieldV0_fieldB (δ : ℕ) (s β μ : ℝ) (α : ℕ) (c : ℝ) :
    lieBracket ℝ (fieldV0 δ s) (fieldB δ β μ α c)
      = fieldB δ (s * β * (α - δ - 1)) (s * μ * (α + 1)) (α + δ) 0 := by
  funext p
  obtain ⟨y, z⟩ := p
  simp only [lieBracket, fderiv_fieldB, fderiv_fieldV0]
  simp only [fieldV0, fieldB]
  have h := natCast_mul_pow_pred_mul α y
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    push_cast
    linear_combination (s * β * z * y ^ δ) * h
  · simp only [Prod.snd_sub]
    push_cast
    ring

/-- `[V_0, V_r] = 0`: "the fields `V_0` and `V_r` commute". -/
theorem lieBracket_V0_Vr (δ : ℕ) (s c : ℝ) :
    lieBracket ℝ (fieldV0 δ s) (fieldV1r δ 0 c) = 0 := by
  unfold fieldV1r
  rw [lieBracket_fieldV0_fieldB]
  funext p
  simp [fieldB]

/-- The numbers `μ_n` of Lemma `app-m-lem:ad`: `μ_0 = 1`, `μ_{n+1} = (1 + (n+1) δ) μ_n`. -/
noncomputable def muSeq (δ : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 + (n + 1 : ℕ) * δ) * muSeq δ n

/-- The numbers `β_n` of Lemma `app-m-lem:ad`: `β_0 = r - 1`, `β_{n+1} = (n δ - 1) β_n`. -/
noncomputable def betaSeq (δ : ℕ) : ℕ → ℝ
  | 0 => δ + 1
  | n + 1 => ((n : ℕ) * δ - 1) * betaSeq δ n

theorem fieldB_congr (δ : ℕ) {β β' μ μ' : ℝ} {α α' : ℕ} (c : ℝ) (hβ : β = β') (hμ : μ = μ')
    (hα : α = α') : fieldB δ β μ α c = fieldB δ β' μ' α' c := by
  subst hβ hμ hα; rfl

/-- **Lemma `app-m-lem:ad`, with constants**: for `n ≥ 1`,
`(ad s V_0)^n (c₁ V_1 + c₂ V_r) = s^n c₁ (β_n y^{(n+1)δ} z ∂_y + μ_n y^{1+(n+1)δ} ∂_z)`. -/
theorem iterate_ad_fieldV1r (δ : ℕ) (s c₁ c₂ : ℝ) (n : ℕ) :
    (fun Y => lieBracket ℝ (fieldV0 δ s) Y)^[n + 1] (fieldV1r δ c₁ c₂)
      = fieldB δ (s ^ (n + 1) * c₁ * betaSeq δ (n + 1)) (s ^ (n + 1) * c₁ * muSeq δ (n + 1))
          ((n + 2) * δ) 0 := by
  induction n with
  | zero =>
    rw [Function.iterate_one, fieldV1r, lieBracket_fieldV0_fieldB]
    refine fieldB_congr δ 0 ?_ ?_ (by ring)
    · simp only [betaSeq]; push_cast; ring
    · simp only [muSeq]; push_cast; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, lieBracket_fieldV0_fieldB]
    refine fieldB_congr δ 0 ?_ ?_ (by ring)
    · simp only [betaSeq]; push_cast; ring
    · simp only [muSeq]; push_cast; ring

/-- **Lemma `app-m-lem:ad`, the formula**:
`(ad V_0)^n V_1 = β_n y^{(n+1)δ} z ∂_y + μ_n y^{1+(n+1)δ} ∂_z` for `n ≥ 0`, where `δ = r - 2`. -/
theorem iterate_adV0_V1 (δ : ℕ) (n : ℕ) :
    (fun Y => lieBracket ℝ (fieldV0 δ 1) Y)^[n] (fieldV1r δ 1 0)
      = fieldB δ (betaSeq δ n) (muSeq δ n) ((n + 1) * δ) 0 := by
  cases n with
  | zero =>
    rw [Function.iterate_zero, id, fieldV1r]
    exact fieldB_congr δ 0 (by simp [betaSeq]) (by simp [muSeq]) (by ring)
  | succ n =>
    rw [iterate_ad_fieldV1r]
    exact fieldB_congr δ 0 (by ring) (by ring) rfl

/-- **Lemma `app-m-lem:ad`, the first value**: `((ad V_0)^n V_1)(1, 0) = μ_n ∂_z`. -/
theorem fieldB_apply_one_zero (δ : ℕ) (β μ : ℝ) (α : ℕ) :
    fieldB δ β μ α 0 (1, 0) = (0, μ) := by
  simp [fieldB]

/-- **Lemma `app-m-lem:ad`, the second value**: for `B = β y^α z ∂_y + μ y^{α+1} ∂_z`,
`[c₁ V_1 + c₂ V_r, B](1, 0) = c₁ (β - (r-1) μ) ∂_y - c₂ (r-1) 0^{r-2} μ ∂_z`. For `c₂ = 0`,
`c₁ = 1` this is `[V_1, B](1,0) = (β - (r-1) μ) ∂_y`. -/
theorem lieBracket_fieldV1r_fieldB_apply (δ : ℕ) (c₁ c₂ β μ : ℝ) (α : ℕ) :
    lieBracket ℝ (fieldV1r δ c₁ c₂) (fieldB δ β μ α 0) (1, 0)
      = (c₁ * (β - (δ + 1) * μ), -(c₂ * (δ + 1) * 0 ^ δ * μ)) := by
  simp only [lieBracket, fieldV1r, fderiv_fieldB]
  simp only [fieldB]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    simp
    ring
  · simp only [Prod.snd_sub]
    simp
    exact Or.inl (by ring)

theorem muSeq_pos (δ n : ℕ) : 0 < muSeq δ n := by
  induction n with
  | zero => simp [muSeq]
  | succ n ih => rw [muSeq]; positivity

theorem betaSeq_zero_delta (n : ℕ) : betaSeq 0 n = (-1) ^ n := by
  induction n with
  | zero => simp [betaSeq]
  | succ n ih => rw [betaSeq, ih, pow_succ]; push_cast; ring

theorem betaSeq_nonpos (δ n : ℕ) (hδ : 1 ≤ δ) : betaSeq δ (n + 1) ≤ 0 := by
  induction n with
  | zero =>
    simp only [betaSeq]
    push_cast
    have : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    nlinarith
  | succ n ih =>
    rw [betaSeq]
    refine mul_nonpos_of_nonneg_of_nonpos ?_ ih
    have h1 : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith

/-- **Lemma `app-m-lem:ad`, the signs**: for odd `n`, `μ_n > 0` (`muSeq_pos`) and
`β_n - (r-1) μ_n < 0`. -/
theorem betaSeq_sub_lt_zero (δ : ℕ) {n : ℕ} (hn : Odd n) :
    betaSeq δ n - (δ + 1) * muSeq δ n < 0 := by
  have hμ := muSeq_pos δ n
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  rcases Nat.eq_zero_or_pos δ with rfl | hpos
  · rw [betaSeq_zero_delta, hn.neg_one_pow]
    push_cast
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      obtain ⟨k, rfl⟩ := hn
      exact ⟨2 * k, rfl⟩
    have := betaSeq_nonpos δ m hpos
    nlinarith

end ad

/-! ### The Vandermonde step -/

section vandermonde

open Polynomial in
/-- If `∑_{i ∈ S} d_i x_i^m = 0` for all `m ≥ 0` and the numbers `x_i`, `i ∈ S`, are pairwise
different, then all `d_i` vanish (invertibility of the Vandermonde matrix). -/
theorem eq_zero_of_sum_mul_pow_eq_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x d : ι → ℝ) (hx : Set.InjOn x S) (h : ∀ m : ℕ, ∑ i ∈ S, d i * x i ^ m = 0) :
    ∀ i ∈ S, d i = 0 := by
  have hpoly : ∀ P : ℝ[X], ∑ i ∈ S, d i * P.eval (x i) = 0 := by
    intro P
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have : ∑ i ∈ S, d i * (P.coeff m * x i ^ m) = P.coeff m * ∑ i ∈ S, d i * x i ^ m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h m, mul_zero]
  intro i₀ hi₀
  have h1 := hpoly (∏ j ∈ S.erase i₀, (X - C (x j)))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at h1
  rw [Finset.sum_eq_single i₀] at h1
  · have hne : ∏ j ∈ S.erase i₀, (x i₀ - x j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
      exact sub_ne_zero.mpr fun e => hji (hx hjS hi₀ e.symm)
    exact (mul_eq_zero.mp h1).resolve_right hne
  · intro i hi hne
    have : ∏ j ∈ S.erase i₀, (x i - x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (sub_self _)
    rw [this, mul_zero]
  · intro hn; exact absurd hi₀ hn

/-- **The Vandermonde step of Step 1** (before `app-m-eq:step1`): if the numbers `s_i`, `i ∈ S`,
are positive and pairwise different and `∑_{i ∈ S} s_i^{2m+a} d_i = 0` for all `m ≥ 0`, then all
`d_i` vanish. (The matrices `(s_i^{n+1})` and `(s_i^{n+2})`, `n = 3, 5, …`, are Vandermonde
matrices in the numbers `s_i²` with rows multiplied by `s_i⁴` and `s_i⁵`.) -/
theorem eq_zero_of_sum_pow_even {ι : Type*} [DecidableEq ι] (S : Finset ι) (s d : ι → ℝ)
    (hs : ∀ i ∈ S, 0 < s i) (hinj : Set.InjOn s S) (a : ℕ)
    (h : ∀ m : ℕ, ∑ i ∈ S, s i ^ (2 * m + a) * d i = 0) : ∀ i ∈ S, d i = 0 := by
  have key := eq_zero_of_sum_mul_pow_eq_zero S (fun i => s i ^ 2) (fun i => d i * s i ^ a) ?_ ?_
  · intro i hi
    have := key i hi
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (hs i hi).ne')
  · intro i hi j hj hij
    have hij' : s i ^ 2 = s j ^ 2 := hij
    exact hinj hi hj ((pow_left_inj₀ (hs i hi).le (hs j hj).le two_ne_zero).mp hij')
  · intro m
    rw [← h m]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_mul]; ring

end vandermonde

/-! ### The exponents outside of `𝒫` -/

section exponents

/-- The set `𝒫 = {j p_ℓ : 1 ≤ j ≤ r, 1 ≤ ℓ ≤ h - 1}` of the positive powers of `t` in the first
line of `app-m-eq:frozen`, where `p_ℓ = r^{ℓ-1}`. -/
def InP (r h k : ℕ) : Prop := ∃ j ℓ, 1 ≤ j ∧ j ≤ r ∧ 1 ≤ ℓ ∧ ℓ < h ∧ k = j * r ^ (ℓ - 1)

/-- If `r^a = r^b j` with `1 ≤ j ≤ r`, then `j = 1`, `a = b` or `j = r`, `a = b + 1`
("`p_ℓ = j p_{ℓ'}` with `1 ≤ j ≤ r` holds only for `ℓ' = ℓ`, `j = 1` and for `ℓ' = ℓ - 1`,
`j = r`", after `app-m-eq:AB`). -/
theorem pow_eq_pow_mul_cases {r a b j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r)
    (h : r ^ a = r ^ b * j) : (j = 1 ∧ a = b) ∨ (j = r ∧ a = b + 1) := by
  have hrpos : 0 < r := by omega
  rcases le_or_gt a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h1 : r ^ d * j = 1 := (Nat.eq_of_mul_eq_mul_left (pow_pos hrpos a) (by rw [mul_one]; exact h)).symm
    have hj' : j = 1 := Nat.eq_one_of_mul_eq_one_left h1
    have hd : r ^ d = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have : d = 0 := by
      by_contra hd0
      have : r ^ 1 ≤ r ^ d := Nat.pow_le_pow_right hrpos (by omega)
      rw [pow_one] at this
      omega
    exact Or.inl ⟨hj', by omega⟩
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
    rw [pow_add] at h
    have h1 : r ^ (d + 1) = j := Nat.eq_of_mul_eq_mul_left (pow_pos hrpos b) h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_add, pow_one] at h1
      exact Or.inr ⟨h1.symm, rfl⟩
    · exfalso
      have h2 : r ^ 2 ≤ r ^ (d + 1) := Nat.pow_le_pow_right hrpos (by omega)
      have h3 : r * 2 ≤ r * r := Nat.mul_le_mul_left r hr
      rw [pow_two] at h2
      omega

/-- **The exponent of the coordinate `η_i`** (Step 2 of Section `app-m-sec:frozen`): for
`1 ≤ ℓ ≤ h - 2` the number `k = N - p_{ℓ+1} + p_ℓ = N - (r-1) p_ℓ` is not in `𝒫`. -/
theorem not_inP_eta {r h ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (hℓh : ℓ + 1 < h) :
    ¬ InP r h (r ^ (h - 1) - r ^ ℓ + r ^ (ℓ - 1)) := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 2 := ⟨h - 2, by omega⟩
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  have hrpos : 0 < r := by omega
  rintro ⟨j, ℓ', hj1, hj, hℓ'1, hℓ', hk⟩
  simp only [Nat.add_sub_cancel] at hk
  have e1 : H + 2 - 1 = H + 1 := by omega
  rw [e1, pow_succ r H, pow_succ r L] at hk
  set M := r ^ H with hM
  set A := r ^ L with hA
  set b := r ^ (ℓ' - 1) with hb
  have hApos : 1 ≤ A := Nat.one_le_pow _ _ hrpos
  have hAM : A * r ≤ M := by
    rw [hA, hM, ← pow_succ]
    exact Nat.pow_le_pow_right hrpos (by omega)
  have hMM : M ≤ M * r := Nat.le_mul_of_pos_right M hrpos
  have hk' : j * b + A * r = M * r + A := by omega
  have h2M : M * 2 ≤ M * r := Nat.mul_le_mul_left M hr
  have h2A : A * 2 ≤ A * r := Nat.mul_le_mul_left A hr
  rcases Nat.lt_or_ge (ℓ' - 1) H with hlt | hge
  · have hbM : b * r ≤ M := by
      rw [hb, hM, ← pow_succ]
      exact Nat.pow_le_pow_right hrpos (by omega)
    have hjb : j * b ≤ r * b := Nat.mul_le_mul_right b hj
    have : r * b = b * r := Nat.mul_comm _ _
    omega
  · have hbM : b = M := by rw [hb, hM]; congr 1; omega
    rw [hbM] at hk'
    rcases Nat.lt_or_ge j r with hjr | hjr
    · have : (j + 1) * M ≤ r * M := Nat.mul_le_mul_right M hjr
      have e : (j + 1) * M = j * M + M := by ring
      have e' : r * M = M * r := Nat.mul_comm _ _
      omega
    · have hjr' : j = r := le_antisymm hj hjr
      rw [hjr'] at hk'
      have e' : r * M = M * r := Nat.mul_comm _ _
      omega

theorem exponent_eta_pos {r h ℓ : ℕ} (hr : 2 ≤ r) :
    r ^ (h - 1) - r ^ ℓ + r ^ (ℓ - 1) ≠ 0 := by
  have : 0 < r ^ (ℓ - 1) := pow_pos (by omega) _
  omega

theorem exponent_eta_le {r h ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (hℓh : ℓ + 1 < h) :
    r ^ (h - 1) - r ^ ℓ + r ^ (ℓ - 1) ≤ r ^ (h - 1) := by
  have h1 : r ^ (ℓ - 1) ≤ r ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : r ^ ℓ ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **The exponent of the coordinate `ω_{ji}`** (Step 2 of Section `app-m-sec:frozen`): the
number `k = (r + 1) p_ℓ` is not in `𝒫`. -/
theorem not_inP_omega {r h ℓ : ℕ} (hr : 2 ≤ r) : ¬ InP r h ((r + 1) * r ^ (ℓ - 1)) := by
  have hrpos : 0 < r := by omega
  rintro ⟨j, ℓ', hj1, hj, -, -, hk⟩
  rcases le_or_gt (ℓ' - 1) (ℓ - 1) with hle | hlt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, ← mul_assoc] at hk
    have h1 : (r + 1) * r ^ d = j := by
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hrpos (ℓ' - 1)) (by rw [← hk]; ring)
    have h2 : 1 ≤ r ^ d := Nat.one_le_pow _ _ hrpos
    have h3 : (r + 1) * 1 ≤ (r + 1) * r ^ d := Nat.mul_le_mul_left _ h2
    omega
  · obtain ⟨d, hd⟩ : ∃ d, ℓ' - 1 = ℓ - 1 + (d + 1) := ⟨ℓ' - 1 - (ℓ - 1) - 1, by omega⟩
    rw [hd, pow_add, ← mul_assoc] at hk
    have h1 : r + 1 = j * r ^ (d + 1) := by
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hrpos (ℓ - 1)) (by rw [hk]; ring)
    have hdvd : r ∣ r + 1 := by
      rw [h1, pow_succ, ← mul_assoc]
      exact Dvd.intro_left _ rfl
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
    have := Nat.le_of_dvd one_pos this
    omega

theorem exponent_omega_le {r h ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (hℓh : ℓ + 1 < h) :
    (r + 1) * r ^ (ℓ - 1) ≤ r ^ (h - 1) := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : r ^ (L + 2) ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (r + 1) * r ^ L ≤ r ^ (L + 2) := by
    rw [pow_add, mul_comm (r ^ L)]
    refine Nat.mul_le_mul_right _ ?_
    rw [pow_two]
    nlinarith
  omega

end exponents

/-! ### Fields which act on the variables of different neurons separately -/

section diag

variable {J : Type*} [Fintype J] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The field on `J → G` which acts by `A i` on the `i`-th variable (the fields
`∑_i A^{(i)}` of Step 1 of Section `app-m-sec:frozen`). -/
def diagField (A : J → G → G) : (J → G) → (J → G) := fun v i => A i (v i)

theorem hasFDerivAt_diagField {A : J → G → G} (hA : ∀ i, Differentiable ℝ (A i))
    (v : J → G) :
    HasFDerivAt (diagField A)
      (ContinuousLinearMap.pi fun i =>
        (fderiv ℝ (A i) (v i)).comp (ContinuousLinearMap.proj i)) v := by
  refine hasFDerivAt_pi.2 fun i => ?_
  exact (hA i (v i)).hasFDerivAt.comp v (hasFDerivAt_apply i v)

theorem contDiff_diagField {A : J → G → G} {n : WithTop ℕ∞} (hA : ∀ i, ContDiff ℝ n (A i)) :
    ContDiff ℝ n (diagField A) :=
  contDiff_pi.2 fun i =>
    (hA i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => G) i).contDiff

/-- **Fields in the variables of different neurons commute**, and the bracket of two fields
which act on every neuron separately is computed neuron by neuron. -/
theorem lieBracket_diagField {A B : J → G → G} (hA : ∀ i, Differentiable ℝ (A i))
    (hB : ∀ i, Differentiable ℝ (B i)) :
    lieBracket ℝ (diagField A) (diagField B) = diagField fun i => lieBracket ℝ (A i) (B i) := by
  funext v i
  simp only [lieBracket, (hasFDerivAt_diagField hA v).fderiv, (hasFDerivAt_diagField hB v).fderiv]
  simp [diagField, lieBracket]

theorem iterate_lieBracket_diagField {A B : J → G → G} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (n : ℕ) :
    (fun Y => lieBracket ℝ (diagField A) Y)^[n] (diagField B)
      = diagField fun i => (fun Y => lieBracket ℝ (A i) Y)^[n] (B i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, lieBracket_diagField
      (fun i => (hA i).differentiable_top)
      (fun i => (contDiff_iterate_lieBracket (hA i) (hB i) n).differentiable_top)]
    congr 1
    funext i
    rw [Function.iterate_succ_apply']

end diag

/-! ### Coefficients of `(a + b t^p)^n` -/

section poly

open Polynomial

theorem lin_pow_eq (a b : ℝ) (p n : ℕ) :
    (C a + C b * X ^ p : ℝ[X]) ^ n
      = ∑ m ∈ Finset.range (n + 1), C (a ^ (n - m) * b ^ m * n.choose m) * X ^ (p * m) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, map_natCast, mul_pow, ← pow_mul]
  ring

/-- The coefficient of `t^k` in `(a + b t^p)^n`. -/
theorem coeff_lin_pow (a b : ℝ) (p n k : ℕ) :
    ((C a + C b * X ^ p : ℝ[X]) ^ n).coeff k
      = ∑ m ∈ Finset.range (n + 1), if k = p * m then a ^ (n - m) * b ^ m * n.choose m else 0 := by
  rw [lin_pow_eq, finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => coeff_C_mul_X_pow _ _ _

/-- The coefficient of `t^k` in `t^p (a + b t^p)^n`. -/
theorem coeff_X_pow_mul_lin_pow (a b : ℝ) (p n k : ℕ) :
    ((X : ℝ[X]) ^ p * (C a + C b * X ^ p) ^ n).coeff k
      = ∑ m ∈ Finset.range (n + 1),
          if k = p * (m + 1) then a ^ (n - m) * b ^ m * n.choose m else 0 := by
  rw [lin_pow_eq, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : (X : ℝ[X]) ^ p * (C (a ^ (n - m) * b ^ m * n.choose m) * X ^ (p * m))
      = C (a ^ (n - m) * b ^ m * n.choose m) * X ^ (p * (m + 1)) := by ring
  rw [this, coeff_C_mul_X_pow]

/-- The coefficient of `t^k` in `(a + b t^p)^n Q(t)`. -/
theorem coeff_lin_pow_mul (a b : ℝ) (p n k : ℕ) (Q : ℝ[X]) :
    ((C a + C b * X ^ p : ℝ[X]) ^ n * Q).coeff k
      = ∑ m ∈ Finset.range (n + 1),
          a ^ (n - m) * b ^ m * n.choose m * (if p * m ≤ k then Q.coeff (k - p * m) else 0) := by
  rw [lin_pow_eq, Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']

theorem natDegree_lin_pow_le (a b : ℝ) (p n : ℕ) :
    ((C a + C b * X ^ p : ℝ[X]) ^ n).natDegree ≤ n * p := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left n ?_)
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le b p))
  rw [natDegree_C]
  exact Nat.zero_le _

/-- The coefficient of `t^p` in `(a + b t^p)^n` is `n a^{n-1} b`. -/
theorem coeff_lin_pow_self (a b : ℝ) {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    ((C a + C b * X ^ p : ℝ[X]) ^ n).coeff p = a ^ (n - 1) * b * n := by
  rw [coeff_lin_pow, Finset.sum_eq_single 1]
  · simp
  · intro m _ hm
    have : ¬ (p = p * m) := by
      intro h0
      have : p * 1 = p * m := by rw [mul_one]; exact h0
      exact hm (Nat.eq_of_mul_eq_mul_left hp this).symm
    simp only [this, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The coefficient of `t^k` in `(a + b t^p)^n` vanishes if `k` is not of the form `p m` with
`m ≤ n`. -/
theorem coeff_lin_pow_eq_zero (a b : ℝ) {p n k : ℕ} (h : ∀ m, m ≤ n → k ≠ p * m) :
    ((C a + C b * X ^ p : ℝ[X]) ^ n).coeff k = 0 := by
  rw [coeff_lin_pow]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := h m (by have := Finset.mem_range.mp hm; omega)
  simp only [this, ↓reduceIte]

end poly

end ConservationLaws
