/-
WP-B5 of the blueprint `polynomial-b2`, §3, first half: the generic vertical space `E_gen`
and Lemma 3.1.

Setting (`FastWords.lean`): `A = ℝ[v, y]`, polynomial frozen system `g : Fin n → A`,
`q : ι → A`, words `IsWord g q`. Here `𝕃 = FractionRing A = ℝ(v, y)` and `∂_j` is the partial
derivative in `v_j` on `𝕃` (`fracPderiv ℝ (Sum.inl j)`); "constant in `v`" means killed by all
`∂_j`.

* `wordSpan g q`: the `𝕃`-span `𝒮` of the words, in `𝕃^n × 𝕃^m`.
* `Egen g q = {η : (0, η) ∈ 𝒮}`.
* `ad_mem_wordSpan`: `[Z, X] ∈ 𝒮` for a word `Z` and `X ∈ 𝒮` (the bracket with a polynomial field,
  extended to `𝕃`-vectors by the Leibniz rule).
* `Egen_closed`: given a frame of words with nonzero fast determinant, `E_gen` is closed under every
  `∂_j` (blueprint Lemma 3.1, first part).
* **Lemma 3.1** `Egen_eq_span_const`: `E_gen` is spanned by its vectors constant in `v` (`E_0`).
* `dotProduct_eq_zero_of_E0`: a covector killing `E_0` kills `E_gen`.
* `exists_const_perp`: if `T ∉ E_gen`, some covector constant in `v` kills `E_gen` but not `T`.
-/
import ConservationLaws.Poly.B2.Eval
import ConservationLaws.ForMathlib.ConstSubspace

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type}

/-- The embedding `ℝ[v, y] → ℝ(v, y)`. -/
noncomputable abbrev toL : A n ι →+* FractionRing (A n ι) := algebraMap _ _

/-- The partial derivative in `v_j` on `ℝ(v, y)`. -/
noncomputable abbrev dL (j : Fin n) :
    Derivation ℝ (FractionRing (A n ι)) (FractionRing (A n ι)) :=
  fracPderiv ℝ (Sum.inl j)

local notation "𝕃" => FractionRing (A n ι)

/-- A polynomial field as a vector over `𝕃`. -/
noncomputable def lift (W : PField n ι) : (Fin n → 𝕃) × (ι → 𝕃) :=
  (fun i => toL (W.1 i), fun c => toL (W.2 c))

/-- The `𝕃`-span `𝒮` of the words. -/
noncomputable def wordSpan (g : Fin n → A n ι) (q : ι → A n ι) :
    Submodule 𝕃 ((Fin n → 𝕃) × (ι → 𝕃)) :=
  Submodule.span 𝕃 (lift '' {W | IsWord g q W})

/-- **The generic vertical space** `E_gen = {η : (0, η) ∈ 𝒮}`. -/
noncomputable def Egen (g : Fin n → A n ι) (q : ι → A n ι) : Submodule 𝕃 (ι → 𝕃) :=
  (wordSpan g q).comap (LinearMap.inr 𝕃 _ _)

theorem mem_Egen {g : Fin n → A n ι} {q : ι → A n ι} {η : ι → 𝕃} :
    η ∈ Egen g q ↔ ((0, η) : (Fin n → 𝕃) × (ι → 𝕃)) ∈ wordSpan g q := Iff.rfl

theorem lift_mem_wordSpan {g : Fin n → A n ι} {q : ι → A n ι} {W : PField n ι}
    (hW : IsWord g q W) : lift W ∈ wordSpan g q :=
  Submodule.subset_span ⟨W, hW, rfl⟩

/-- Vectors constant in `v`. -/
def IsConst (η : ι → 𝕃) : Prop := ∀ (j : Fin n) c, dL j (η c) = 0

/-! ### The bracket with a polynomial field -/

/-- The derivation `F(φ) = Σ_k F_k ∂_k φ` along a vector `F ∈ 𝕃^n`. -/
noncomputable def dAlong (F : Fin n → 𝕃) (φ : 𝕃) : 𝕃 := ∑ k, F k * dL k φ

theorem dAlong_add (F : Fin n → 𝕃) (φ ψ : 𝕃) : dAlong F (φ + ψ) = dAlong F φ + dAlong F ψ := by
  simp only [dAlong, map_add, mul_add, Finset.sum_add_distrib]

theorem dAlong_mul (F : Fin n → 𝕃) (φ ψ : 𝕃) :
    dAlong F (φ * ψ) = φ * dAlong F ψ + ψ * dAlong F φ := by
  simp only [dAlong, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

theorem dAlong_zero (F : Fin n → 𝕃) : dAlong F 0 = 0 := by simp [dAlong]

theorem zero_dAlong (φ : 𝕃) : dAlong 0 φ = 0 := by simp [dAlong]

theorem add_dAlong (F G : Fin n → 𝕃) (φ : 𝕃) : dAlong (F + G) φ = dAlong F φ + dAlong G φ := by
  simp only [dAlong, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem smul_dAlong (c : 𝕃) (F : Fin n → 𝕃) (φ : 𝕃) : dAlong (c • F) φ = c * dAlong F φ := by
  simp only [dAlong, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem toL_dv (f : Fin n → A n ι) (p : A n ι) :
    toL (dv f p) = dAlong (fun k => toL (f k)) (toL p) := by
  simp [dv, dAlong, fracPderiv_algebraMap, map_sum, map_mul]

theorem dAlong_of_const {F : Fin n → 𝕃} {φ : 𝕃} (h : ∀ j, dL j φ = 0) : dAlong F φ = 0 := by
  simp [dAlong, h]

/-- The bracket `[Z, X]` of a field `Z = (F, H)` (independent of `η`) with a vector field `X`
whose coefficients are in `𝕃` (also independent of `η`). -/
noncomputable def ad (Z : (Fin n → 𝕃) × (ι → 𝕃)) (X : (Fin n → 𝕃) × (ι → 𝕃)) :
    (Fin n → 𝕃) × (ι → 𝕃) :=
  (fun i => dAlong Z.1 (X.1 i) - dAlong X.1 (Z.1 i),
    fun c => dAlong Z.1 (X.2 c) - dAlong X.1 (Z.2 c))

theorem ad_lift (Z W : PField n ι) : ad (lift Z) (lift W) = lift (bracket Z W) := by
  simp only [ad, lift, bracket, map_sub, toL_dv]

theorem ad_add (Z X Y : (Fin n → 𝕃) × (ι → 𝕃)) : ad Z (X + Y) = ad Z X + ad Z Y := by
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_) <;>
  · simp only [ad, Prod.fst_add, Prod.snd_add, Pi.add_apply, dAlong_add, add_dAlong]
    ring

theorem ad_smul (Z X : (Fin n → 𝕃) × (ι → 𝕃)) (a : 𝕃) :
    ad Z (a • X) = a • ad Z X + dAlong Z.1 a • X := by
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_) <;>
  · simp only [ad, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, dAlong_mul, smul_dAlong]
    ring

theorem ad_zero (Z : (Fin n → 𝕃) × (ι → 𝕃)) : ad Z 0 = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_) <;>
  simp [ad, dAlong_zero, zero_dAlong]

theorem ad_vert (Z : (Fin n → 𝕃) × (ι → 𝕃)) (η : ι → 𝕃) :
    ad Z (0, η) = (0, fun c => dAlong Z.1 (η c)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_) <;>
  simp [ad, dAlong_zero, zero_dAlong]

theorem ad_mem_wordSpan {g : Fin n → A n ι} {q : ι → A n ι} {Z : PField n ι}
    (hZ : IsWord g q Z) {X : (Fin n → 𝕃) × (ι → 𝕃)} (hX : X ∈ wordSpan g q) :
    ad (lift Z) X ∈ wordSpan g q := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨W, hW, rfl⟩ := hX
    rw [ad_lift]
    exact lift_mem_wordSpan (hZ.bracket hW)
  | zero => rw [ad_zero]; exact zero_mem _
  | add X Y _ _ hX hY => rw [ad_add]; exact add_mem hX hY
  | smul a X hX0 hX =>
    rw [ad_smul]
    exact add_mem (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hX0)

/-- `f(η) ∈ E_gen` for `η ∈ E_gen` and every fast word `f`. -/
theorem dAlong_mem_Egen {g : Fin n → A n ι} {q : ι → A n ι} {Z : PField n ι}
    (hZ : IsWord g q Z) {η : ι → 𝕃} (hη : η ∈ Egen g q) :
    (fun c => dAlong (lift Z).1 (η c)) ∈ Egen g q := by
  rw [mem_Egen, ← ad_vert]
  exact ad_mem_wordSpan hZ hη

/-! ### Frames -/

/-- The fast matrix of an `n`-tuple of fields, over `𝕃`: column `b` is the fast part of `Z b`. -/
noncomputable def fastMatL (Z : Fin n → PField n ι) : Matrix (Fin n) (Fin n) 𝕃 :=
  (fastMat Z).map toL

theorem fastMatL_apply (Z : Fin n → PField n ι) (i b : Fin n) :
    fastMatL Z i b = (lift (Z b)).1 i := rfl

theorem det_fastMatL_ne_zero {Z : Fin n → PField n ι} (h : (fastMat Z).det ≠ 0) :
    (fastMatL Z).det ≠ 0 := by
  rw [fastMatL, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact fun h0 => h (IsFractionRing.injective (A n ι) 𝕃 (by rw [h0, map_zero]))

/-- With a frame, every vector of `𝕃^n` is a combination of its columns. -/
theorem fastMatL_mulVec_inv {Z : Fin n → PField n ι} (h : (fastMat Z).det ≠ 0)
    (x : Fin n → 𝕃) : fastMatL Z *ᵥ ((fastMatL Z)⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_fastMatL_ne_zero h)),
    one_mulVec]

/-- **`E_gen` is closed under `∂_j`** (blueprint Lemma 3.1): given a frame of words. -/
theorem Egen_closed {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) (j : Fin n) {η : ι → 𝕃}
    (hη : η ∈ Egen g q) : (fun c => dL j (η c)) ∈ Egen g q := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ, fastMatL Z *ᵥ γ = Pi.single j 1 :=
    ⟨_, fastMatL_mulVec_inv hdet (Pi.single j 1)⟩
  have key : (fun c => dL j (η c)) = ∑ b, γ b • fun c => dAlong (lift (Z b)).1 (η c) := by
    funext c
    have h1 : dL j (η c) = ∑ k, (Pi.single j (1 : 𝕃) : Fin n → 𝕃) k * dL k (η c) := by
      simp [Pi.single_apply]
    rw [h1, ← hγ]
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dAlong,
      Finset.sum_mul, Finset.mul_sum, fastMatL_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (dAlong_mem_Egen (hZ b) hη)

/-! ### Lemma 3.1 and its covector forms -/

variable [Fintype ι]

/-- **Lemma 3.1** (blueprint §3): `E_gen` is spanned by its vectors constant in `v`, i.e.
`E_gen = E_0 ⊗ 𝕃`. -/
theorem Egen_eq_span_const {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) :
    Egen g q = Submodule.span 𝕃 {η | η ∈ Egen g q ∧ IsConst η} :=
  eq_span_vConst (k := ℝ) _ fun j _ hη => Egen_closed hZ hdet j hη

/-- The linear form `η ↦ λ ⬝ᵥ η`. -/
noncomputable def dotL (lam : ι → 𝕃) : (ι → 𝕃) →ₗ[𝕃] 𝕃 where
  toFun η := lam ⬝ᵥ η
  map_add' := dotProduct_add lam
  map_smul' c η := by simp [dotProduct_smul]

/-- **Covector form of Lemma 3.1**: a covector which kills `E_0` (the vectors of `E_gen` constant in
`v`) kills `E_gen`. -/
theorem dotProduct_eq_zero_of_E0 {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) (lam : ι → 𝕃)
    (hlam : ∀ η ∈ Egen g q, IsConst η → lam ⬝ᵥ η = 0) {η : ι → 𝕃} (hη : η ∈ Egen g q) :
    lam ⬝ᵥ η = 0 :=
  dual_eq_zero_of_vConst (k := ℝ) (Egen g q) (fun j _ hη => Egen_closed hZ hdet j hη)
    (dotL lam) (fun η hη hc => hlam η hη hc) η hη

/-- The annihilator of `E_gen`. -/
noncomputable def annE (g : Fin n → A n ι) (q : ι → A n ι) : Submodule 𝕃 (ι → 𝕃) where
  carrier := {lam | ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0}
  add_mem' ha hb η hη := by rw [add_dotProduct, ha η hη, hb η hη, add_zero]
  zero_mem' η _ := zero_dotProduct η
  smul_mem' c lam h η hη := by rw [smul_dotProduct, h η hη, smul_zero]

theorem annE_closed {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) (j : Fin n) {lam : ι → 𝕃}
    (hlam : lam ∈ annE g q) : (fun c => dL j (lam c)) ∈ annE g q := by
  intro η hη
  refine dotProduct_eq_zero_of_E0 hZ hdet _ (fun η hη hc => ?_) hη
  have h0 := congrArg (dL j) (hlam η hη)
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hc j, mul_zero, zero_add,
    map_zero] at h0
  rw [dotProduct, ← h0]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Separation by constant covectors**: if `T ∉ E_gen`, there is a covector `λ` constant in `v`
which kills `E_gen` with `λ ⬝ᵥ T ≠ 0`. -/
theorem exists_const_perp {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {T : ι → 𝕃}
    (hT : T ∉ Egen g q) :
    ∃ lam : ι → 𝕃, IsConst lam ∧ (∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) ∧ lam ⬝ᵥ T ≠ 0 := by
  classical
  obtain ⟨f, hfT, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hT inferInstance
  set lam0 : ι → 𝕃 := fun c => f (Pi.single c 1)
  have hf_eq : ∀ x, f x = lam0 ⬝ᵥ x := fun x => by
    conv_lhs => rw [pi_eq_sum_univ x]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, lam0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hlam0 : lam0 ∈ annE g q := fun η hη => by
    rw [← hf_eq]
    have : f η ∈ (Egen g q).map f := Submodule.mem_map_of_mem hη
    rwa [hf, Submodule.mem_bot] at this
  by_contra hcon
  push Not at hcon
  have := dual_eq_zero_of_vConst (k := ℝ) (annE g q) (fun j _ h => annE_closed hZ hdet j h)
    { toFun := fun lam => lam ⬝ᵥ T, map_add' := fun a b => add_dotProduct a b T,
      map_smul' := fun c a => by simp [smul_dotProduct] }
    (fun lam hlam hc => hcon lam hc hlam) lam0 hlam0
  exact hfT (by rw [hf_eq]; exact this)

end Compl

end PolyB2

end ConservationLaws
