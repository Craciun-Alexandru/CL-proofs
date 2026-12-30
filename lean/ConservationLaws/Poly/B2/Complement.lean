/-
WP-B5 of the blueprint `polynomial-b2`, §3, second half: Lemma 3.2 (i) and (ii).

Fix a frame `Z` of words with nonzero fast determinant and a covector `λ` constant in `v` which
kills `E_gen`. The form `p ∈ 𝕃^n` is defined by Cramer, `p ⬝ f_{Z_b} = −λ ⬝ g_{Z_b}` (`form`).

* `form_relation` (Lemma 3.2 (i)): `p ⬝ f + λ ⬝ g = 0` for every `(f, g) ∈ 𝒮`, in particular for
  every word.
* `form_closed` (Lemma 3.2 (ii)): `∂_k p_i = ∂_i p_k` (by bracketing two words; the CARTAN
  computation is done by hand because `p` is closed only in the `v`-variables).
-/
import ConservationLaws.Poly.B2.GenSpan

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- The right-hand side `r_b = λ ⬝ g_{Z_b}`. -/
noncomputable def rhs (Z : Fin n → PField n ι) (lam : ι → 𝕃) : Fin n → 𝕃 :=
  fun b => lam ⬝ᵥ (lift (Z b)).2

/-- **The form `p`** (blueprint Lemma 3.2): the solution of `p ⬝ f_{Z_b} = −λ ⬝ g_{Z_b}`. -/
noncomputable def form (Z : Fin n → PField n ι) (lam : ι → 𝕃) : Fin n → 𝕃 :=
  -(((fastMatL Z)ᵀ)⁻¹ *ᵥ rhs Z lam)

theorem transpose_mulVec_eq (Z : Fin n → PField n ι) (x : Fin n → 𝕃) (b : Fin n) :
    ((fastMatL Z)ᵀ *ᵥ x) b = x ⬝ᵥ (lift (Z b)).1 := by
  simp only [mulVec, dotProduct, transpose_apply, fastMatL_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem form_dotProduct {Z : Fin n → PField n ι} (hdet : (fastMat Z).det ≠ 0) (lam : ι → 𝕃)
    (b : Fin n) : form Z lam ⬝ᵥ (lift (Z b)).1 = -(lam ⬝ᵥ (lift (Z b)).2) := by
  have hu : IsUnit ((fastMatL Z)ᵀ).det := by
    rw [det_transpose]; exact isUnit_iff_ne_zero.mpr (det_fastMatL_ne_zero hdet)
  rw [← transpose_mulVec_eq, form, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rfl

/-- The linear form `ℓ(x, y) = p ⬝ x + λ ⬝ y`. -/
noncomputable def ell (p : Fin n → 𝕃) (lam : ι → 𝕃) : ((Fin n → 𝕃) × (ι → 𝕃)) →ₗ[𝕃] 𝕃 where
  toFun X := p ⬝ᵥ X.1 + lam ⬝ᵥ X.2
  map_add' X Y := by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
  map_smul' c X := by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
    RingHom.id_apply]; ring

theorem ell_apply (p : Fin n → 𝕃) (lam : ι → 𝕃) (X : (Fin n → 𝕃) × (ι → 𝕃)) :
    ell p lam X = p ⬝ᵥ X.1 + lam ⬝ᵥ X.2 := rfl

/-- **Lemma 3.2 (i)**: `p ⬝ f + λ ⬝ g = 0` on the span of the words. -/
theorem form_relation {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃}
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {X : (Fin n → 𝕃) × (ι → 𝕃)}
    (hX : X ∈ wordSpan g q) : ell (form Z lam) lam X = 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ, fastMatL Z *ᵥ γ = X.1 := ⟨_, fastMatL_mulVec_inv hdet X.1⟩
  set Y := ∑ b, γ b • lift (Z b)
  have hY1 : Y.1 = X.1 := by
    rw [← hγ]
    funext i
    simp only [Y, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mulVec, dotProduct, fastMatL_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hYZ : ell (form Z lam) lam Y = 0 := by
    simp only [Y, map_sum, map_smul, ell_apply, form_dotProduct hdet, neg_add_cancel, smul_zero,
      Finset.sum_const_zero]
  have hXY : X - Y ∈ wordSpan g q := sub_mem hX (Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (lift_mem_wordSpan (hZ b)))
  have hvert : X - Y = (0, (X - Y).2) := Prod.ext (by simp [hY1]) rfl
  have h2 : lam ⬝ᵥ (X - Y).2 = 0 := hlam _ (by rw [mem_Egen, ← hvert]; exact hXY)
  have h3 : ell (form Z lam) lam (X - Y) = 0 := by
    rw [ell_apply, hvert]; simpa using h2
  rw [map_sub, hYZ, sub_zero] at h3
  exact h3

theorem form_relation_word {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃}
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {W : PField n ι} (hW : IsWord g q W) :
    form Z lam ⬝ᵥ (lift W).1 + lam ⬝ᵥ (lift W).2 = 0 :=
  form_relation hZ hdet hlam (lift_mem_wordSpan hW)

/-! ### Closedness (Lemma 3.2 (ii)) -/

theorem dAlong_sum {κ : Type*} (F : Fin n → 𝕃) (s : Finset κ) (φ : κ → 𝕃) :
    dAlong F (∑ x ∈ s, φ x) = ∑ x ∈ s, dAlong F (φ x) := by
  simp only [dAlong, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem dAlong_dotProduct {κ : Type*} [Fintype κ] (F : Fin n → 𝕃) (x y : κ → 𝕃) :
    dAlong F (x ⬝ᵥ y) = x ⬝ᵥ (fun c => dAlong F (y c)) + y ⬝ᵥ (fun c => dAlong F (x c)) := by
  simp only [dotProduct, dAlong_sum, dAlong_mul, Finset.sum_add_distrib]

/-- The Jacobian `J i k = ∂_k p_i`. -/
noncomputable def jac (p : Fin n → 𝕃) : Matrix (Fin n) (Fin n) 𝕃 := Matrix.of fun i k => dL k (p i)

theorem dotProduct_dAlong (p F G : Fin n → 𝕃) :
    G ⬝ᵥ (fun i => dAlong F (p i)) = G ⬝ᵥ (jac p *ᵥ F) := by
  simp only [dotProduct, dAlong, mulVec, jac, of_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]

/-- The symmetric identity `f₂ ⬝ (J f₁) = f₁ ⬝ (J f₂)` for two words. -/
theorem jac_symm_words {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃} (hc : IsConst lam)
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {W₁ W₂ : PField n ι} (h₁ : IsWord g q W₁)
    (h₂ : IsWord g q W₂) :
    (lift W₂).1 ⬝ᵥ (jac (form Z lam) *ᵥ (lift W₁).1) =
      (lift W₁).1 ⬝ᵥ (jac (form Z lam) *ᵥ (lift W₂).1) := by
  set p := form Z lam
  set F₁ := (lift W₁).1
  set F₂ := (lift W₂).1
  set G₁ := (lift W₁).2
  set G₂ := (lift W₂).2
  have r₁ : p ⬝ᵥ F₁ + lam ⬝ᵥ G₁ = 0 := form_relation_word hZ hdet hlam h₁
  have r₂ : p ⬝ᵥ F₂ + lam ⬝ᵥ G₂ = 0 := form_relation_word hZ hdet hlam h₂
  have r₁₂ := form_relation_word hZ hdet hlam (h₁.bracket h₂)
  rw [← ad_lift] at r₁₂
  have hlc : ∀ F : Fin n → 𝕃, (fun c => dAlong F (lam c)) = 0 := fun F =>
    funext fun c => dAlong_of_const fun j => hc j c
  have d₁ := congrArg (dAlong F₁) r₂
  have d₂ := congrArg (dAlong F₂) r₁
  rw [dAlong_add, dAlong_dotProduct, dAlong_dotProduct, hlc, dotProduct_zero, add_zero,
    dAlong_zero] at d₁ d₂
  have r' : p ⬝ᵥ (fun c => dAlong F₁ (F₂ c)) - p ⬝ᵥ (fun c => dAlong F₂ (F₁ c)) +
      (lam ⬝ᵥ (fun c => dAlong F₁ (G₂ c)) - lam ⬝ᵥ (fun c => dAlong F₂ (G₁ c))) = 0 := by
    rw [← dotProduct_sub, ← dotProduct_sub]; exact r₁₂
  rw [← dotProduct_dAlong, ← dotProduct_dAlong]
  linear_combination d₁ - d₂ - r'

theorem fastMatL_conj_apply (Z : Fin n → PField n ι) (J : Matrix (Fin n) (Fin n) 𝕃) (b c : Fin n) :
    ((fastMatL Z)ᵀ * J * fastMatL Z) b c = (lift (Z b)).1 ⬝ᵥ (J *ᵥ (lift (Z c)).1) := by
  simp only [Matrix.mul_apply, transpose_apply, fastMatL_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Lemma 3.2 (ii)**: the form `p` is closed in `v`: `∂_k p_i = ∂_i p_k`. -/
theorem form_closed {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃} (hc : IsConst lam)
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) (i k : Fin n) :
    dL k (form Z lam i) = dL i (form Z lam k) := by
  set Φ := fastMatL Z
  set J := jac (form Z lam)
  have hΦ : IsUnit Φ := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (det_fastMatL_ne_zero hdet))
  have hΦt : IsUnit Φᵀ := (isUnit_iff_isUnit_det _).mpr (by
    rw [det_transpose]; exact isUnit_iff_ne_zero.mpr (det_fastMatL_ne_zero hdet))
  have key : ∀ b c, (Φᵀ * J * Φ) b c = (Φᵀ * J * Φ) c b := fun b c => by
    rw [fastMatL_conj_apply, fastMatL_conj_apply]
    exact jac_symm_words hZ hdet hc hlam (hZ c) (hZ b)
  have hsym : Φᵀ * J * Φ = Φᵀ * Jᵀ * Φ := by
    have h1 : Φᵀ * J * Φ = (Φᵀ * J * Φ)ᵀ := by ext b c; exact key b c
    rw [h1, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hJ : J = Jᵀ := hΦt.mul_left_cancel (hΦ.mul_right_cancel hsym)
  have := congrFun (congrFun hJ i) k
  simpa [J, jac] using this

end Compl

end PolyB2

end ConservationLaws
