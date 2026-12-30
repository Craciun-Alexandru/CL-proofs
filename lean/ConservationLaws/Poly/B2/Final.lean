/-
The end of the B2 chain (blueprint `polynomial-b2`, §3–§6): the hypothesis
`ComplementPoly` of `Theorem51.lean` from the complement (`ComplementMain.lean`), and the final
theorem `polyTwoPowersFlat_holds`.

* `word_identity`: from the linear data, the polynomial identity `(M v) · f_W + λ · g_W = 0` for
  every word `W` (denominators cleared).
* `exists_rename_of_vfree`: a polynomial free of `v` lies in `ℝ[y]`.
* `not_mem_Egen_of`: the span of `fracVec (pv W)` in `𝕃^{n+m}` and `E_gen`.
* `complementPoly_of`: `ComplementPoly g q τ` from row divisibility, a frame with nonzero
  normalized determinant (B2-F) and PERS (or `n = 1`).
* **`polyTwoPowersFlat_holds`**: `AnalyticStatement.polyTwoPowersFlat`, with no hypothesis
  (inputs from `pers_net`, `Frames.lean`).
-/
import ConservationLaws.Poly.B2.ComplementMain
import ConservationLaws.Poly.B2.Theorem51
import ConservationLaws.Poly.B2.Frames

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

namespace Compl

open MvPolynomial Matrix

variable {n : ℕ} {ι : Type} [Fintype ι]

local notation "𝕃" => FractionRing (A n ι)

/-- The identity `Σ_i (Σ_j v_j M'_{ij}) f_i + Σ_x Λ'_x g_x = 0` for every word. -/
theorem word_identity {g : Fin n → A n ι} {q : ι → A n ι} {Z : Fin n → PField n ι}
    (hZ : ∀ b, IsWord g q (Z b)) (hdet : (fastMat Z).det ≠ 0) {lam : ι → 𝕃}
    (hlam : ∀ η ∈ Egen g q, lam ⬝ᵥ η = 0) {c : A n ι} {M' : Matrix (Fin n) (Fin n) (A n ι)}
    {Λ' : ι → A n ι} (hd : LinData (form Z lam) lam c M' Λ') {W : PField n ι}
    (hW : IsWord g q W) :
    ∑ i, (∑ j, X (Sum.inl j) * M' i j) * W.1 i + ∑ x, Λ' x * W.2 x = 0 := by
  obtain ⟨-, -, -, -, -, hΛ, hp⟩ := hd
  apply IsFractionRing.injective (A n ι) 𝕃
  have hrel := form_relation_word hZ hdet hlam hW
  have h1 := congrArg (· * toL c) hrel
  simp only [zero_mul, add_mul, dotProduct, Finset.sum_mul] at h1
  rw [map_add, map_sum, map_sum, map_zero, ← h1]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hp i]
    simp only [lift]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, ← hΛ x]
    simp only [lift]
    ring

/-- A polynomial free of `v` comes from `ℝ[y]`. -/
theorem exists_rename_of_vfree {P : A n ι} (hP : VFree P) :
    ∃ P₀ : MvPolynomial ι ℝ, rename Sum.inr P₀ = P := by
  refine exists_rename_eq_of_vars_subset_range P Sum.inr Sum.inr_injective fun s hs => ?_
  obtain ⟨m, hm, hs⟩ := (mem_vars_iff_mem_support s).mp hs
  cases s with
  | inl i => exact absurd (vfree_iff_support.mp hP m hm i) (Finsupp.mem_support_iff.mp hs)
  | inr j => exact ⟨j, rfl⟩

/-- The span of the vectors `fracVec (pv W)` contains `fracVec (pv (0, τ))` when `τ ∈ E_gen`. -/
theorem mem_span_of_mem_Egen {g : Fin n → A n ι} {q : ι → A n ι} {τ : ι → A n ι}
    (hτ : (fun x => toL (τ x)) ∈ Egen g q) :
    fracVec (pv ((0 : Fin n → A n ι), τ)) ∈ Submodule.span (LL n ι)
      (Set.range fun W : {W : PField n ι // IsWord g q W} => fracVec (pv W.1)) := by
  set φ : ((Fin n → 𝕃) × (ι → 𝕃)) →ₗ[𝕃] (Fin n ⊕ ι → 𝕃) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) ι 𝕃 𝕃).symm.toLinearMap
  have hφ : ∀ X : (Fin n → 𝕃) × (ι → 𝕃), φ X = Sum.elim X.1 X.2 := fun X => by
    funext s; cases s <;> rfl
  have hle : wordSpan g q ≤ (Submodule.span (LL n ι)
      (Set.range fun W : {W : PField n ι // IsWord g q W} => fracVec (pv W.1))).comap φ := by
    rw [wordSpan, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩
    refine Submodule.subset_span ⟨⟨W, hW⟩, ?_⟩
    show fracVec (pv W) = φ (lift W)
    rw [hφ]
    funext s; cases s <;> rfl
  have := hle (mem_Egen.mp hτ)
  rw [Submodule.mem_comap, hφ] at this
  convert this using 1
  funext s; cases s <;> simp [fracVec, pv]

/-- **`ComplementPoly`** (the input of Theorem 5.1) from the complement. -/
theorem complementPoly_of {g : Fin n → A n ι} {q : ι → A n ι} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hF : ∃ Z : Fin n → PField n ι, (∀ b, IsWord g q (Z b)) ∧ normDet a Z ≠ 0)
    (hpers : n = 1 ∨ PersHyp a g q) (τ : ι → A n ι) : ComplementPoly g q τ := by
  intro hnot
  have hT : (fun x => toL (τ x)) ∉ Egen g q := fun h => hnot (mem_span_of_mem_Egen h)
  obtain ⟨Z, hZ, hnd⟩ := hF
  have hdet := fastMat_det_ne_zero hrow hZ hnd
  obtain ⟨lam, hc, hlam, hlT⟩ := exists_const_perp hZ hdet hT
  obtain ⟨c, M', Λ', hd⟩ := exists_linData hrow hpers hZ hnd hc hlam
  have hwid := fun W (hW : IsWord g q W) => word_identity hZ hdet hlam hd hW
  obtain ⟨hc0, hcv, hMv, hsym, hΛv, hΛ, -⟩ := hd
  choose M₀ hM₀ using fun i j => exists_rename_of_vfree (hMv i j)
  choose L₀ hL₀ using fun x => exists_rename_of_vfree (hΛv x)
  refine ⟨Matrix.of M₀, L₀, fun i k => ?_, fun W hW => ?_, fun h0 => ?_⟩
  · apply rename_injective Sum.inr Sum.inr_injective
    simp only [of_apply]
    rw [hM₀, hM₀]
    exact (congrFun (congrFun hsym.eq i) k).symm
  · rw [← hwid W hW, cexpr]
    simp only [of_apply, hM₀, hL₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have hcL : toL c ≠ 0 := fun h =>
      hc0 (IsFractionRing.injective (A n ι) 𝕃 (by rw [h, map_zero]))
    apply hlT
    simp only [hL₀] at h0
    have h1 := congrArg toL h0
    rw [map_sum, map_zero] at h1
    simp only [map_mul, ← hΛ] at h1
    have h2 : (lam ⬝ᵥ fun x => toL (τ x)) * toL c = 0 := by
      rw [← h1, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.mp h2).resolve_right hcL

end Compl

open AnalyticStatement
open scoped Classical

attribute [-instance] instDecidableFalse

/-- **B2, polynomial case with two powers** (paper: Section `an-fast`, Lemma `an-quad`, bias-free
half; blueprint `polynomial-b2`): `AnalyticStatement.polyTwoPowersFlat`, with no hypothesis. -/
theorem polyTwoPowersFlat_holds : polyTwoPowersFlat :=
  polyTwoPowersFlat_of_complement fun P hP hP1 _h _d hd hd0 hh _hlast h2 _g _q hR _τ _hτ j => by
    obtain ⟨a, hrow, ⟨W, hW, hspec⟩, hpers⟩ := pers_net hd hd0 hh P hP hP1 h2 hR
    exact Compl.complementPoly_of hrow ⟨W, hW, fun h0 => hspec (by rw [h0, map_zero])⟩
      (Or.inr hpers) _

end PolyB2

end ConservationLaws
