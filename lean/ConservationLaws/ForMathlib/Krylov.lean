/-
General linear algebra used by the polynomial case (`Poly/`): the dimension of a subspace of
`V × Y` whose first projection is onto (`finrank_eq_add_of_fst_surj`), and the Krylov spaces of
`α diag(a) + c₂ a aᵀ` with `a` injective and without zeros (`eq_top_of_diag_invariant`,
`krylov_top`).
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Polynomial.Roots

namespace ConservationLaws

open Finset Module Polynomial

/-! ### Dimension of a subspace with onto projection -/

/-- If the first projection of a subspace `W ≤ V × Y` is onto, then
`dim W = dim V + dim {η : (0, η) ∈ W}`. -/
theorem finrank_eq_add_of_fst_surj {V Y : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (W : Submodule ℝ (V × Y)) (hW : ∀ a : V, ∃ η : Y, (a, η) ∈ W) :
    finrank ℝ W = finrank ℝ V + finrank ℝ (W.comap (LinearMap.inr ℝ V Y)) := by
  let f : W →ₗ[ℝ] V := (LinearMap.fst ℝ V Y).comp W.subtype
  have hf : LinearMap.range f = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun a => ?_
    obtain ⟨η, hη⟩ := hW a
    exact ⟨⟨(a, η), hη⟩, rfl⟩
  let g : W.comap (LinearMap.inr ℝ V Y) →ₗ[ℝ] W :=
    { toFun := fun η => ⟨(0, η.1), η.2⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  have hg : Function.Injective g := fun a b e => by
    have := congrArg (fun w : W => (w : V × Y).2) e
    exact Subtype.ext this
  have hrg : LinearMap.range g = LinearMap.ker f := by
    ext w
    constructor
    · rintro ⟨η, rfl⟩; simp [f, g]
    · intro hw
      have h1 : (w : V × Y).1 = 0 := hw
      refine ⟨⟨(w : V × Y).2, ?_⟩, ?_⟩
      · show ((0 : V), (w : V × Y).2) ∈ W
        have : ((0 : V), (w : V × Y).2) = (w : V × Y) := Prod.ext h1.symm rfl
        rw [this]; exact w.2
      · exact Subtype.ext (Prod.ext h1.symm rfl)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hf, finrank_top, ← hrg, LinearMap.finrank_range_of_inj hg] at h1
  exact h1.symm

/-! ### Krylov spaces of `α diag(a) + c₂ a aᵀ` -/

section krylov

variable {m : ℕ}

/-- A subspace containing `a`, invariant under `x ↦ a ⊙ x`, with `a` injective and without
zeros, is everything. -/
theorem eq_top_of_diag_invariant (a : Fin m → ℝ) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (W : Submodule ℝ (Fin m → ℝ)) (hW : a ∈ W) (hD : ∀ w ∈ W, a * w ∈ W) : W = ⊤ := by
  have hp : ∀ p : ℝ[X], (fun k => p.eval (a k) * a k) ∈ W := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      have : (fun k => (C c).eval (a k) * a k) = c • a := by funext k; simp
      rw [this]; exact W.smul_mem c hW
    | add p q hp hq =>
      have : (fun k => (p + q).eval (a k) * a k)
          = (fun k => p.eval (a k) * a k) + fun k => q.eval (a k) * a k := by
        funext k; simp [add_mul]
      rw [this]; exact W.add_mem hp hq
    | monomial n c ih =>
      have : (fun k => (C c * X ^ (n + 1)).eval (a k) * a k)
          = a * fun k => (C c * X ^ n).eval (a k) * a k := by
        funext k; simp [pow_succ]; ring
      rw [this]; exact hD _ ih
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  set p : ℝ[X] := ∏ k ∈ univ.erase i, (X - C (a k))
  have hpi : p.eval (a i) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro k hk
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun e => (mem_erase.mp hk).1 (ha e).symm
  have hval : (fun k => p.eval (a k) * a k) = (p.eval (a i) * a i) • Pi.basisFun ℝ (Fin m) i := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · have : p.eval (a k) = 0 := by
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨hk, mem_univ k⟩) (by simp)
      simp [this, hk]
  have := W.smul_mem (p.eval (a i) * a i)⁻¹ (hp p)
  rwa [hval, smul_smul, inv_mul_cancel₀ (mul_ne_zero hpi (ha0 i)), one_smul] at this

/-- **The Krylov condition for `L = α diag(a) + c₂ a aᵀ`, `e = c a`.** -/
theorem krylov_top (a : Fin m → ℝ) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (α c₂ c : ℝ) (hα : α ≠ 0) (hc : c ≠ 0)
    (hL : ∀ x, L x = α • (a * x) + (c₂ * ∑ j, a j * x j) • a) :
    Submodule.span ℝ (Set.range fun j : ℕ => ((-L) ^ j) (c • a)) = ⊤ := by
  set W := Submodule.span ℝ (Set.range fun j : ℕ => ((-L) ^ j) (c • a))
  have hinv : ∀ w ∈ W, L w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have : L (((-L) ^ j) (c • a)) = -(((-L) ^ (j + 1)) (c • a)) := by
        rw [pow_succ']; simp
      rw [this]
      exact W.neg_mem (Submodule.subset_span ⟨j + 1, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact W.smul_mem r hx
  have hca : c • a ∈ W := Submodule.subset_span ⟨0, by simp⟩
  have haW : a ∈ W := by
    have := W.smul_mem c⁻¹ hca
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  refine eq_top_of_diag_invariant a ha ha0 W haW fun w hw => ?_
  have e : a * w = α⁻¹ • (L w - (c₂ * ∑ j, a j * w j) • a) := by
    rw [hL, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα, one_smul]
  rw [e]
  exact W.smul_mem _ (W.sub_mem (hinv w hw) (W.smul_mem _ haW))

end krylov

/-- A subspace containing `u` (without zeros), invariant under `x ↦ b ⊙ x` with `b` injective,
is everything. -/
theorem eq_top_of_diag_invariant' {m : ℕ} (b u : Fin m → ℝ) (hb : Function.Injective b)
    (hu : ∀ i, u i ≠ 0) (W : Submodule ℝ (Fin m → ℝ)) (hW : u ∈ W)
    (hD : ∀ w ∈ W, b * w ∈ W) : W = ⊤ := by
  have hp : ∀ p : ℝ[X], (fun k => p.eval (b k) * u k) ∈ W := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      have : (fun k => (C c).eval (b k) * u k) = c • u := by funext k; simp
      rw [this]; exact W.smul_mem c hW
    | add p q hp hq =>
      have : (fun k => (p + q).eval (b k) * u k)
          = (fun k => p.eval (b k) * u k) + fun k => q.eval (b k) * u k := by
        funext k; simp [add_mul]
      rw [this]; exact W.add_mem hp hq
    | monomial n c ih =>
      have : (fun k => (C c * X ^ (n + 1)).eval (b k) * u k)
          = b * fun k => (C c * X ^ n).eval (b k) * u k := by
        funext k; simp [pow_succ]; ring
      rw [this]; exact hD _ ih
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin m)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  set p : ℝ[X] := ∏ k ∈ univ.erase i, (X - C (b k))
  have hpi : p.eval (b i) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro k hk
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun e => (mem_erase.mp hk).1 (hb e).symm
  have hval : (fun k => p.eval (b k) * u k) = (p.eval (b i) * u i) • Pi.basisFun ℝ (Fin m) i := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · have : p.eval (b k) = 0 := by
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨hk, mem_univ k⟩) (by simp)
      simp [this, hk]
  have := W.smul_mem (p.eval (b i) * u i)⁻¹ (hp p)
  rwa [hval, smul_smul, inv_mul_cancel₀ (mul_ne_zero hpi (hu i)), one_smul] at this

end ConservationLaws
