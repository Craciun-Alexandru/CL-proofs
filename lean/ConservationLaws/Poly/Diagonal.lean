/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Words
import ConservationLaws.ForMathlib.Krylov

/-!
# Diagonal Lie algebras (blueprint `polynomial-rest`, §1.1)

For a field `Z` on a space `E₁` and `m : ℕ`, the *diagonal* `diag Z` is the field on
`Fin m → E₁` acting on every factor: `(diag Z)(p)_i = Z(p_i)`.

* `lieBracket_diag` (Lemma DG): `[diag Z, diag Y] = diag [Z, Y]`;
* `lieSpan_diag`: the diagonal of every field of `Lie{Z_k}` lies in `Lie{diag Z_k}`;
* `span_vandermonde` (Lemma VdM): for pairwise distinct `φ_i` and nonzero `ψ_i` the vectors
  `(ψ_i φ_i^k)_i`, `k ∈ ℕ`, span `ℝ^m`.
-/

namespace ConservationLaws

namespace Diagonal

set_option linter.unusedSectionVars false

open VectorField
open scoped ContDiff

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {m : ℕ}

/-- The diagonal field: `(diag Z)(p)_i = Z(p_i)`. -/
def diag (m : ℕ) (Z : E₁ → E₁) : (Fin m → E₁) → (Fin m → E₁) := fun p i => Z (p i)

theorem contDiff_diag {Z : E₁ → E₁} (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ (diag m Z) :=
  contDiff_pi.2 fun i => hZ.comp (contDiff_pi.1 contDiff_id i)

theorem hasFDerivAt_diag {Z : E₁ → E₁} (hZ : Differentiable ℝ Z) (p : Fin m → E₁) :
    HasFDerivAt (diag m Z)
      (ContinuousLinearMap.pi fun i => (fderiv ℝ Z (p i)).comp (ContinuousLinearMap.proj i)) p :=
  hasFDerivAt_pi.2 fun i => (hZ (p i)).hasFDerivAt.comp p (hasFDerivAt_apply i p)

theorem fderiv_diag {Z : E₁ → E₁} (hZ : Differentiable ℝ Z) (p v : Fin m → E₁) :
    fderiv ℝ (diag m Z) p v = fun i => fderiv ℝ Z (p i) (v i) := by
  rw [(hasFDerivAt_diag hZ p).fderiv]
  rfl

/-- **Lemma DG**: the bracket of diagonal fields is the diagonal of the bracket. -/
theorem lieBracket_diag {Z Y : E₁ → E₁} (hZ : Differentiable ℝ Z) (hY : Differentiable ℝ Y) :
    lieBracket ℝ (diag m Z) (diag m Y) = diag m (lieBracket ℝ Z Y) := by
  funext p
  show fderiv ℝ (diag m Y) p (diag m Z p) - fderiv ℝ (diag m Z) p (diag m Y p) = _
  rw [fderiv_diag hY, fderiv_diag hZ]
  rfl

theorem diag_add (Z Y : E₁ → E₁) : diag m (Z + Y) = diag m Z + diag m Y := rfl

theorem diag_smul (c : ℝ) (Z : E₁ → E₁) : diag m (c • Z) = c • diag m Z := rfl

/-- The diagonal of every field of `Lie{Z_k}` lies in `Lie{diag Z_k}`. -/
theorem lieSpan_diag {I : Type*} {Z : I → E₁ → E₁} (hZ : ∀ k, ContDiff ℝ ∞ (Z k)) {Y : E₁ → E₁}
    (hY : LieSpan Z Y) : LieSpan (fun k => diag m (Z k)) (diag m Y) := by
  induction hY with
  | gen k => exact LieSpan.gen k
  | add _ _ ihY ihZ => rw [diag_add]; exact ihY.add ihZ
  | smul c _ ih => rw [diag_smul]; exact ih.smul c
  | @bracket Y Y' hY hY' ihY ihY' =>
    rw [← lieBracket_diag ((hY.contDiff hZ).differentiable_top)
      ((hY'.contDiff hZ).differentiable_top)]
    exact ihY.bracket ihY'

/-- The value of a diagonal field of `Lie{Z_k}` lies in the evaluation of `Lie{diag Z_k}`. -/
theorem diag_mem_lieEval {I : Type*} {Z : I → E₁ → E₁} (hZ : ∀ k, ContDiff ℝ ∞ (Z k))
    {Y : E₁ → E₁} (hY : LieSpan Z Y) (p : Fin m → E₁) :
    (fun i => Y (p i)) ∈ lieEval (fun k => diag m (Z k)) p :=
  (lieSpan_diag hZ hY).mem_lieEval p

/-- **Lemma VdM**: for pairwise distinct `φ_i` and nonzero `ψ_i`, the vectors `(ψ_i φ_i^k)_i`
span `ℝ^m`. -/
theorem span_vandermonde (φ ψ : Fin m → ℝ) (hφ : Function.Injective φ) (hψ : ∀ i, ψ i ≠ 0) :
    Submodule.span ℝ (Set.range fun k : ℕ => fun i => ψ i * φ i ^ k) = ⊤ := by
  refine eq_top_of_diag_invariant' φ ψ hφ hψ _ ?_ ?_
  · exact Submodule.subset_span ⟨0, funext fun i => by simp⟩
  · intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨k + 1, funext fun i => by simp [pow_succ]; ring⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

/-- A subspace containing the vectors `(ψ_i φ_i^k)_i` for all `k` is everything. -/
theorem eq_top_of_vandermonde (φ ψ : Fin m → ℝ) (hφ : Function.Injective φ)
    (hψ : ∀ i, ψ i ≠ 0) (S : Submodule ℝ (Fin m → ℝ))
    (hS : ∀ k : ℕ, (fun i => ψ i * φ i ^ k) ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← span_vandermonde φ ψ hφ hψ, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact hS k

end Diagonal

end ConservationLaws
