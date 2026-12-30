/-
Rationality of closed forms and of solutions of affine equations along polynomial fields
(blueprint `polynomial-heavy` §2.2 Lemma RAT and §2.3 Lemma AFF-RAT), via Cramer's rule on a frame of
polynomial fields.

Setting: real polynomial fields `P j` on `σ → ℝ`, a function `φ` of class `C²` on an open set
`O`, and the *affine data* `AffData P A B Q a b` ("`Q φ = a + b φ`", generated from
`P j φ = A j + B j φ` by sums, multiples and brackets with the recursion of §2.3).

* `AffData.fderiv_eq`: along every element of the data, `dφ(Q) = a + b φ` on `O`.
* `cramerForm Z v`: the rational 1-form with values `v a` on a polynomial frame `Z` with
  `Δ = det Z ≠ 0`; it is `Nᵢ / Δ` with polynomial numerators `cramerNum Z v`.
* **RAT** (`exists_closedForm_of_fderiv`): if `dφ(P j) = g j` on `O` and the family has full
  rank, there is a closed rational form `ω = N / Δ` with `ω(P j) = g j`, and `dφ = N / Δ` on
  `O ∩ {Δ ≠ 0}`.
* **AFF-RAT** (`aff_rat`): if `dφ(P j) = A j + B j φ` on `O` and the family has full rank, then
  either `φ` is a quotient of polynomials on a nonempty open subset of `O`, or there is a closed
  rational form `β` with `β(P j) = B j`.

The statements are for exact smooth forms `dφ` (the translation-lift lemma TL produces local
primitives); the open set `O` need not be connected.
-/
import ConservationLaws.ForMathlib.PolyFieldEval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

set_option linter.unusedSectionVars false

open Finset Matrix

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-! ### Polynomials vanishing on open sets -/

/-- A real polynomial that vanishes on a nonempty open set is zero. -/
theorem eq_zero_of_eval_eq_zero_on_open {O : Set (σ → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {p : MvPolynomial σ ℝ} (h : ∀ x ∈ O, eval x p = 0) : p = 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  refine funext_set (fun i => Metric.ball (x i) ε) (fun i => ?_) fun y hy => ?_
  · rw [Real.ball_eq_Ioo]; exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]; apply h; apply hball; rwa [ball_pi x hε]

/-- A nonzero real polynomial does not vanish somewhere on a nonempty open set. -/
theorem exists_eval_ne_zero_of_open {O : Set (σ → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {p : MvPolynomial σ ℝ} (hp : p ≠ 0) : ∃ x ∈ O, eval x p ≠ 0 := by
  by_contra! h
  exact hp (eq_zero_of_eval_eq_zero_on_open hO hne h)

/-- If `N` vanishes on `O ∩ {Δ ≠ 0}` with `Δ ≠ 0`, then `N = 0`. -/
theorem eq_zero_of_eval_eq_zero_on_open_of_ne {O : Set (σ → ℝ)} (hO : IsOpen O)
    (hne : O.Nonempty) {Δ N : MvPolynomial σ ℝ} (hΔ : Δ ≠ 0)
    (h : ∀ x ∈ O, eval x Δ ≠ 0 → eval x N = 0) : N = 0 := by
  have : N * Δ = 0 := eq_zero_of_eval_eq_zero_on_open hO hne fun x hx => by
    by_cases hx' : eval x Δ = 0
    · simp [hx']
    · simp [h x hx hx']
  exact (mul_eq_zero.1 this).resolve_right hΔ

/-- `eval` of `polyDeriv` is the derivative along the evaluated field. -/
theorem evalFDeriv_polyEval (p : MvPolynomial σ ℝ) (Q : σ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    evalFDeriv p x (polyEval Q x) = eval x (polyDeriv Q p) := by
  simp [evalFDeriv_apply, polyDeriv_apply]

/-- A linear form on `σ → ℝ` is the dot product with its values on the unit vectors. -/
theorem clm_apply_eq_dotProduct [DecidableEq σ] (L : (σ → ℝ) →L[ℝ] ℝ) (v : σ → ℝ) :
    L v = (fun i => L (Pi.single i 1)) ⬝ᵥ v := by
  have := LinearMap.pi_apply_eq_sum_univ (L : (σ → ℝ) →ₗ[ℝ] ℝ) v
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [this, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  ext j; simp [Pi.single_apply, eq_comm]

/-! ### Affine data -/

section AffData

variable {J : Type*} (P : J → σ → MvPolynomial σ ℝ) (A B : J → MvPolynomial σ ℝ)

/-- `AffData P A B Q a b`: the polynomial field `Q` is obtained from the `P j` by sums, real
multiples and brackets, and `a, b` are the coefficients of `Q φ = a + b φ` computed from
`P j φ = A j + B j φ` by the recursion of the blueprint `polynomial-heavy` §2.3. -/
inductive AffData : (σ → MvPolynomial σ ℝ) → MvPolynomial σ ℝ → MvPolynomial σ ℝ → Prop
  | gen (j : J) : AffData (P j) (A j) (B j)
  | add {Q Q' a a' b b'} : AffData Q a b → AffData Q' a' b' → AffData (Q + Q') (a + a') (b + b')
  | smul (c : ℝ) {Q a b} : AffData Q a b →
      AffData ((C c : MvPolynomial σ ℝ) • Q) (C c * a) (C c * b)
  | bracket {Q Q' a a' b b'} : AffData Q a b → AffData Q' a' b' →
      AffData (polyBracket Q Q') (polyDeriv Q a' - polyDeriv Q' a + b' * a - b * a')
        (polyDeriv Q b' - polyDeriv Q' b)

variable {P A B}

/-- The algebraic Lie algebra of the fields `P j` is covered by the affine data. -/
theorem FieldLieSpan.exists_affData {Z : σ → FractionRing (MvPolynomial σ ℝ)}
    (hZ : FieldLieSpan (fun j => polyField (P j)) Z) :
    ∃ Q a b, Z = polyField Q ∧ AffData P A B Q a b := by
  induction hZ with
  | gen j => exact ⟨P j, A j, B j, rfl, AffData.gen j⟩
  | add _ _ ihY ihZ =>
    obtain ⟨Q, a, b, rfl, h⟩ := ihY; obtain ⟨Q', a', b', rfl, h'⟩ := ihZ
    exact ⟨Q + Q', a + a', b + b', (polyField_add ℝ Q Q').symm, h.add h'⟩
  | smul c _ ih =>
    obtain ⟨Q, a, b, rfl, h⟩ := ih
    exact ⟨_, _, _, (polyField_C_smul ℝ c Q).symm, h.smul c⟩
  | bracket _ _ ihY ihZ =>
    obtain ⟨Q, a, b, rfl, h⟩ := ihY; obtain ⟨Q', a', b', rfl, h'⟩ := ihZ
    exact ⟨_, _, _, (polyField_polyBracket Q Q').symm, h.bracket h'⟩

/-- With `B = 0` all the `b` vanish. -/
theorem AffData.b_eq_zero (hB : B = 0) {Q a b} (h : AffData P A B Q a b) : b = 0 := by
  induction h with
  | gen j => simp [hB]
  | add _ _ ih ih' => simp [ih, ih']
  | smul c _ ih => simp [ih]
  | bracket _ _ ih ih' => simp [ih, ih']

/-- Along the affine data, `dφ(Q) = a + b φ` on `O` (for `φ` of class `C²` on the open `O`). -/
theorem AffData.fderiv_eq {O : Set (σ → ℝ)} (hO : IsOpen O) {φ : (σ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ O)
    (hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) = eval x (A j) + eval x (B j) * φ x)
    {Q a b} (h : AffData P A B Q a b) :
    ∀ x ∈ O, fderiv ℝ φ x (polyEval Q x) = eval x a + eval x b * φ x := by
  induction h with
  | gen j => exact hgen j
  | add _ _ ih ih' =>
    intro x hx
    rw [polyEval_add, Pi.add_apply, map_add, ih x hx, ih' x hx]; simp; ring
  | @smul c Q a b _ ih =>
    intro x hx
    have : polyEval ((C c : MvPolynomial σ ℝ) • Q) x = c • polyEval Q x := by
      ext i; simp [polyEval]
    rw [this, map_smul, ih x hx]; simp; ring
  | @bracket Q Q' a a' b b' _ _ ih ih' =>
    intro x hx
    have hφx : ContDiffAt ℝ 2 φ x := hφ.contDiffAt (hO.mem_nhds hx)
    have hdφ : DifferentiableAt ℝ φ x := hφx.differentiableAt (by norm_num)
    rw [← lieBracket_polyEval, VectorField.fderiv_apply_lieBracket hφx (by simp)
      ((contDiff_polyEval Q (n := 1)).differentiable (by norm_num) x)
      ((contDiff_polyEval Q' (n := 1)).differentiable (by norm_num) x)]
    have hev : ∀ (R : σ → MvPolynomial σ ℝ) (a b : MvPolynomial σ ℝ),
        (∀ y ∈ O, fderiv ℝ φ y (polyEval R y) = eval y a + eval y b * φ y) →
        fderiv ℝ (fun y => fderiv ℝ φ y (polyEval R y)) x =
          evalFDeriv a x + (eval x b • fderiv ℝ φ x + φ x • evalFDeriv b x) := by
      intro R a b hR
      have hEq : (fun y => fderiv ℝ φ y (polyEval R y)) =ᶠ[nhds x]
          fun y => eval y a + eval y b * φ y :=
        Filter.eventually_of_mem (hO.mem_nhds hx) hR
      rw [hEq.fderiv_eq]
      exact ((hasFDerivAt_eval a x).add ((hasFDerivAt_eval b x).mul hdφ.hasFDerivAt)).fderiv
    rw [hev Q' a' b' ih', hev Q a b ih]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, evalFDeriv_polyEval, ih x hx,
      ih' x hx]
    simp only [map_sub, map_add, map_mul]
    ring

end AffData

/-! ### Cramer's rule on a polynomial frame -/

section Cramer

variable [DecidableEq σ]

/-- The numerators `adj(Z) v` of the Cramer solution of `Z ω = v`. -/
noncomputable def cramerNum (Z : σ → σ → MvPolynomial σ ℝ) (v : σ → MvPolynomial σ ℝ) :
    σ → MvPolynomial σ ℝ :=
  (Matrix.of Z).adjugate *ᵥ v

/-- The rational 1-form with values `v a` on the frame `Z a` (when `det Z ≠ 0`). -/
noncomputable def cramerForm (Z : σ → σ → MvPolynomial σ ℝ) (v : σ → MvPolynomial σ ℝ) :
    σ → FractionRing (MvPolynomial σ ℝ) :=
  fun i => algebraMap _ _ (cramerNum Z v i) / algebraMap _ _ (Matrix.of Z).det

variable (Z : σ → σ → MvPolynomial σ ℝ) (v : σ → MvPolynomial σ ℝ)

theorem cramerForm_dotProduct_polyField (Q : σ → MvPolynomial σ ℝ) :
    cramerForm Z v ⬝ᵥ polyField Q =
      algebraMap _ _ (cramerNum Z v ⬝ᵥ Q) / algebraMap _ _ (Matrix.of Z).det := by
  simp only [cramerForm, dotProduct, polyField_apply, map_sum, map_mul, sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem frame_dotProduct_cramerNum (a : σ) :
    cramerNum Z v ⬝ᵥ Z a = (Matrix.of Z).det * v a := by
  have h := congrFun (congrArg (· *ᵥ v) (Matrix.mul_adjugate (Matrix.of Z))) a
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul] at h
  rw [dotProduct_comm, ← h]
  rfl

theorem cramerForm_dotProduct_frame (hΔ : (Matrix.of Z).det ≠ 0) (a : σ) :
    cramerForm Z v ⬝ᵥ polyField (Z a) = algebraMap _ _ (v a) := by
  have hΔ' : algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) (Matrix.of Z).det
      ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  rw [cramerForm_dotProduct_polyField, frame_dotProduct_cramerNum, map_mul,
    mul_div_cancel_left₀ _ hΔ']

/-- Cramer's rule at a real point: a covector with prescribed values on the frame. -/
theorem cramer_eval {x : σ → ℝ} (ξ w : σ → ℝ) (hξ : ∀ a, ξ ⬝ᵥ polyEval (Z a) x = w a) (i : σ) :
    ξ i * eval x (Matrix.of Z).det = ((Matrix.of Z).adjugate.map (eval x) *ᵥ w) i := by
  set M := (Matrix.of Z).map (eval x)
  have hM : M *ᵥ ξ = w := _root_.funext fun a => by
    rw [← hξ a, dotProduct_comm]; rfl
  have hadj : (Matrix.of Z).adjugate.map (eval x) = M.adjugate :=
    (RingHom.map_adjugate (eval x) (Matrix.of Z))
  have hdet : eval x (Matrix.of Z).det = M.det := RingHom.map_det (eval x) (Matrix.of Z)
  rw [hadj, hdet, ← hM, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem eval_cramerNum (x : σ → ℝ) (i : σ) :
    eval x (cramerNum Z v i) =
      ((Matrix.of Z).adjugate.map (eval x) *ᵥ fun a => eval x (v a)) i := by
  rw [cramerNum, RingHom.map_mulVec]; rfl

end Cramer

/-! ### The frame of a family of full rank -/

section Frame

variable [DecidableEq σ] {J : Type*} {P : J → σ → MvPolynomial σ ℝ} {A B : J → MvPolynomial σ ℝ}

/-- A family of polynomial fields of full rank over `ℝ` has a polynomial frame with nonzero
determinant, carried by affine data. -/
theorem FieldFullRank.exists_affFrame (hX : FieldFullRank (fun j => polyField (P j))) :
    ∃ (Z : σ → σ → MvPolynomial σ ℝ) (va vb : σ → MvPolynomial σ ℝ),
      (∀ a, AffData P A B (Z a) (va a) (vb a)) ∧ (Matrix.of Z).det ≠ 0 := by
  obtain ⟨W, hW, hdet⟩ := hX
  have := fun a => (hW a).exists_affData (A := A) (B := B)
  choose Z va vb hZ hd using this
  refine ⟨Z, va, vb, hd, fun h0 => hdet ?_⟩
  have e : Matrix.of W = (algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))).mapMatrix
      (Matrix.of Z) := by
    ext a i; simp [hZ a]
  rw [e, ← RingHom.map_det, h0, map_zero]

/-- The smooth Cramer formula: `Δ ∂ᵢφ = Nαᵢ + φ Nβᵢ` on `O ∩ {Δ ≠ 0}` (indeed on `O`). -/
theorem AffData.fderiv_single_mul_det {O : Set (σ → ℝ)} (hO : IsOpen O) {φ : (σ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ O)
    (hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) = eval x (A j) + eval x (B j) * φ x)
    {Z : σ → σ → MvPolynomial σ ℝ} {va vb : σ → MvPolynomial σ ℝ}
    (hZ : ∀ a, AffData P A B (Z a) (va a) (vb a)) {x : σ → ℝ} (hx : x ∈ O) (i : σ) :
    fderiv ℝ φ x (Pi.single i 1) * eval x (Matrix.of Z).det =
      eval x (cramerNum Z va i) + φ x * eval x (cramerNum Z vb i) := by
  have := cramer_eval Z (x := x) (fun i => fderiv ℝ φ x (Pi.single i 1))
    (fun a => eval x (va a) + eval x (vb a) * φ x) (fun a => by
      rw [← clm_apply_eq_dotProduct]; exact (hZ a).fderiv_eq hO hφ hgen x hx) i
  rw [this, eval_cramerNum, eval_cramerNum, ← smul_eq_mul (φ x), ← Pi.smul_apply,
    ← Matrix.mulVec_smul, ← Pi.add_apply, ← Matrix.mulVec_add]
  congr 2
  ext a; simp [mul_comm]

/-- Along any affine datum `(Q, a, b)`: `Nα·Q - Δ a + φ (Nβ·Q - Δ b) = 0` on `O`. -/
theorem AffData.eval_relation {O : Set (σ → ℝ)} (hO : IsOpen O) {φ : (σ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ O)
    (hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) = eval x (A j) + eval x (B j) * φ x)
    {Z : σ → σ → MvPolynomial σ ℝ} {va vb : σ → MvPolynomial σ ℝ}
    (hZ : ∀ a, AffData P A B (Z a) (va a) (vb a)) {Q a b} (hQ : AffData P A B Q a b)
    {x : σ → ℝ} (hx : x ∈ O) :
    eval x (cramerNum Z va ⬝ᵥ Q - (Matrix.of Z).det * a) +
      φ x * eval x (cramerNum Z vb ⬝ᵥ Q - (Matrix.of Z).det * b) = 0 := by
  have h1 := hQ.fderiv_eq hO hφ hgen x hx
  rw [clm_apply_eq_dotProduct] at h1
  have h2 : ∀ i, fderiv ℝ φ x (Pi.single i 1) * eval x (Matrix.of Z).det =
      eval x (cramerNum Z va i) + φ x * eval x (cramerNum Z vb i) :=
    AffData.fderiv_single_mul_det hO hφ hgen hZ hx
  have h3 : (∑ i, fderiv ℝ φ x (Pi.single i 1) * eval x (Q i)) * eval x (Matrix.of Z).det =
      ∑ i, (eval x (cramerNum Z va i) + φ x * eval x (cramerNum Z vb i)) * eval x (Q i) := by
    rw [sum_mul]; refine sum_congr rfl fun i _ => ?_; rw [← h2 i]; ring
  simp only [dotProduct, polyEval_apply] at h1
  rw [h1] at h3
  simp only [dotProduct, map_sub, map_mul, map_sum]
  simp only [add_mul, sum_add_distrib] at h3
  have h4 : ∑ i, φ x * eval x (cramerNum Z vb i) * eval x (Q i) =
      φ x * ∑ i, eval x (cramerNum Z vb i) * eval x (Q i) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
  rw [h4] at h3
  linear_combination -h3

/-- Closedness of a form with Cartan-compatible values on a frame. -/
theorem isClosedForm_of_frame_values {ω : σ → FractionRing (MvPolynomial σ ℝ)}
    (Z : σ → σ → MvPolynomial σ ℝ) (hdet : (Matrix.of Z).det ≠ 0) (v : σ → MvPolynomial σ ℝ)
    (hv : ∀ a, ω ⬝ᵥ polyField (Z a) = algebraMap _ _ (v a))
    (hbr : ∀ a b, ω ⬝ᵥ polyField (polyBracket (Z a) (Z b)) =
      algebraMap _ _ (polyDeriv (Z a) (v b) - polyDeriv (Z b) (v a))) :
    IsClosedForm ω := by
  have hdet' : (Matrix.of fun a => polyField (Z a)).det ≠ 0 := by
    have e : (Matrix.of fun a => polyField (Z a)) =
        (algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))).mapMatrix
          (Matrix.of Z) := by ext a i; rfl
    rw [e, ← RingHom.map_det, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact hdet
  refine isClosedForm_of_twoForm_frame _ hdet' fun a b => ?_
  have h := dotProduct_fieldBracket_eq ω (polyField (Z a)) (polyField (Z b))
  rw [← polyField_polyBracket, hbr, hv, hv, fieldDeriv_polyField_algebraMap,
    fieldDeriv_polyField_algebraMap, map_sub] at h
  linear_combination h

end Frame

/-! ### RAT and AFF-RAT -/

section Main

variable [DecidableEq σ] {J : Type*} {P : J → σ → MvPolynomial σ ℝ}

/-- **Lemma AFF-RAT** (blueprint `polynomial-heavy` §2.3). Let the real polynomial fields `P j` have
full rank, and let `φ` be of class `C²` on a nonempty open `O` with `dφ(P j) = A j + B j φ`
there. Then either `φ` is a quotient of polynomials on a nonempty open subset of `O`, or there
is a closed rational form `β` with `β(P j) = B j` for all `j`. -/
theorem aff_rat (hX : FieldFullRank (fun j => polyField (P j))) (A B : J → MvPolynomial σ ℝ)
    {O : Set (σ → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) {φ : (σ → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ O)
    (hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) = eval x (A j) + eval x (B j) * φ x) :
    (∃ U ⊆ O, IsOpen U ∧ U.Nonempty ∧ ∃ p q : MvPolynomial σ ℝ,
        ∀ x ∈ U, eval x q ≠ 0 ∧ φ x = eval x p / eval x q) ∨
      ∃ β : σ → FractionRing (MvPolynomial σ ℝ), IsClosedForm β ∧
        ∀ j, β ⬝ᵥ polyField (P j) = algebraMap _ _ (B j) := by
  obtain ⟨Z, va, vb, hZ, hdet⟩ := hX.exists_affFrame (A := A) (B := B)
  set Δ := (Matrix.of Z).det
  have hΔ' : algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) Δ ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  set β := cramerForm Z vb
  have hβval : ∀ {Q b}, β ⬝ᵥ polyField Q = algebraMap _ _ b ↔ cramerNum Z vb ⬝ᵥ Q - Δ * b = 0 := by
    intro Q b
    rw [cramerForm_dotProduct_polyField, div_eq_iff hΔ', ← map_mul, sub_eq_zero,
      (IsFractionRing.injective _ _).eq_iff, mul_comm]
  by_cases hall : ∀ Q a b, AffData P A B Q a b → cramerNum Z vb ⬝ᵥ Q - Δ * b = 0
  · right
    refine ⟨β, isClosedForm_of_frame_values Z hdet vb (fun a => hβval.2 (hall _ _ _ (hZ a)))
      (fun a b => hβval.2 (hall _ _ _ ((hZ a).bracket (hZ b)))), fun j => hβval.2
        (hall _ _ _ (AffData.gen j))⟩
  · left
    push Not at hall
    obtain ⟨Q, a, b, hQ, hNβ⟩ := hall
    set Nβ := cramerNum Z vb ⬝ᵥ Q - Δ * b
    set Nα := cramerNum Z va ⬝ᵥ Q - Δ * a
    have hrel : ∀ x ∈ O, eval x Nα + φ x * eval x Nβ = 0 := fun x hx =>
      AffData.eval_relation hO hφ hgen hZ hQ hx
    obtain ⟨x₀, hx₀, hx₀'⟩ := exists_eval_ne_zero_of_open hO hne hNβ
    refine ⟨O ∩ {x | eval x Nβ ≠ 0}, Set.inter_subset_left,
      hO.inter (isOpen_ne_fun (MvPolynomial.continuous_eval Nβ) continuous_const),
      ⟨x₀, hx₀, hx₀'⟩, -Nα, Nβ,
      fun x hx => ⟨hx.2, ?_⟩⟩
    rw [map_neg, eq_div_iff hx.2]
    linear_combination hrel x hx.1

/-- **Lemma RAT** (blueprint `polynomial-heavy` §2.2). Let the real polynomial fields `P j` have full
rank, and let `φ` be of class `C²` on a nonempty open `O` with `dφ(P j) = g j` there. Then there
are a polynomial `Δ ≠ 0` and polynomials `N i` such that `ω = N / Δ` is a closed rational form
with `ω(P j) = g j`, and `∂ᵢφ = Nᵢ / Δ` on `O ∩ {Δ ≠ 0}`. -/
theorem exists_closedForm_of_fderiv (hX : FieldFullRank (fun j => polyField (P j)))
    (g : J → MvPolynomial σ ℝ) {O : Set (σ → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {φ : (σ → ℝ) → ℝ} (hφ : ContDiffOn ℝ 2 φ O)
    (hval : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) = eval x (g j)) :
    ∃ (Δ : MvPolynomial σ ℝ) (N : σ → MvPolynomial σ ℝ), Δ ≠ 0 ∧
      IsClosedForm (fun i => algebraMap _ (FractionRing (MvPolynomial σ ℝ)) (N i) /
        algebraMap _ _ Δ) ∧
      (∀ j, (fun i => algebraMap _ (FractionRing (MvPolynomial σ ℝ)) (N i) / algebraMap _ _ Δ)
        ⬝ᵥ polyField (P j) = algebraMap _ _ (g j)) ∧
      ∀ x ∈ O, eval x Δ ≠ 0 → ∀ i, fderiv ℝ φ x (Pi.single i 1) = eval x (N i) / eval x Δ := by
  have hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (P j) x) =
      eval x (g j) + eval x ((0 : J → MvPolynomial σ ℝ) j) * φ x := by
    intro j x hx; simp [hval j x hx]
  obtain ⟨Z, va, vb, hZ, hdet⟩ := hX.exists_affFrame (A := g) (B := 0)
  set Δ := (Matrix.of Z).det
  have hΔ' : algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) Δ ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have hvb : vb = 0 := _root_.funext fun a => (hZ a).b_eq_zero rfl
  have hNβ : cramerNum Z vb = 0 := by simp [cramerNum, hvb]
  -- the values of `α = cramerForm Z va` on all the affine data
  have hval' : ∀ Q a b, AffData P g 0 Q a b →
      cramerForm Z va ⬝ᵥ polyField Q = algebraMap _ _ a := by
    intro Q a b hQ
    have hb := hQ.b_eq_zero rfl
    have hN : cramerNum Z va ⬝ᵥ Q - Δ * a = 0 :=
      eq_zero_of_eval_eq_zero_on_open hO hne fun x hx => by
        have := AffData.eval_relation hO hφ hgen hZ hQ hx
        simpa [hNβ, hb] using this
    rw [cramerForm_dotProduct_polyField, div_eq_iff hΔ', ← map_mul, mul_comm,
      ← sub_eq_zero.1 hN]
  refine ⟨Δ, cramerNum Z va, hdet,
    isClosedForm_of_frame_values Z hdet va (fun a => hval' _ _ _ (hZ a))
      (fun a b => by
        refine (hval' _ _ _ ((hZ a).bracket (hZ b))).trans ?_
        rw [hvb]; simp),
    fun j => hval' _ _ _ (AffData.gen j), fun x hx hxΔ i => ?_⟩
  have := AffData.fderiv_single_mul_det hO hφ hgen hZ hx i
  rw [hNβ] at this
  rw [eq_div_iff hxΔ, this]; simp

end Main

end MvPolynomial
