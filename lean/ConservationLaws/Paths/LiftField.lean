/-
Fields on `ℝ^{n+1} = ℝ × ℝⁿ` (first coordinate `s₀`, tail `q`) built from fields on the tail
(blueprint `paths`, B4, in logarithmic coordinates):

* `liftF A (s₀, q) = (0, A q)`: the lift of a field `A` on the tail;
* `H0f (s₀, q) = (exp(-2 s₀), 0)`: the field `e^{-2 s₀} ∂_{s₀}` (the derivative `∂_t` in the
  coordinate `t = e^{2 s₀}/2`).

Brackets: `[liftF A, liftF B] = liftF [A, B]` (`lieBracket_liftF`) and `[H0f, liftF A] = 0`
(`lieBracket_H0f_liftF`).
-/
import ConservationLaws.Paths.ChainField
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace ConservationLaws

namespace Paths

open VectorField
open scoped ContDiff

variable {n : ℕ}

theorem finCons_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (fs : E →L[ℝ] (Fin n → ℝ)) (x : E) :
    (f.finCons fs : E →L[ℝ] (Fin (n + 1) → ℝ)) x = Fin.cons (f x) (fs x) := rfl

/-- The tail `s ↦ (s₁, …, s_n)` as a continuous linear map. -/
noncomputable def tailL (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

@[simp] theorem tailL_apply (v : Fin (n + 1) → ℝ) : tailL n v = Fin.tail v := rfl

/-- `v ↦ (0, v)` as a continuous linear map. -/
noncomputable def consZero (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (0 : (Fin n → ℝ) →L[ℝ] ℝ).finCons (ContinuousLinearMap.id ℝ (Fin n → ℝ))

@[simp] theorem consZero_apply (v : Fin n → ℝ) : consZero n v = Fin.cons 0 v := by
  rw [consZero, finCons_apply']; rfl

theorem consZero_injective : Function.Injective (consZero n) := by
  intro v w h
  simp only [consZero_apply] at h
  exact (Fin.cons_injective2 h).2

/-- The lift `(s₀, q) ↦ (0, A q)` of a field on the tail. -/
def liftF (A : (Fin n → ℝ) → (Fin n → ℝ)) : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
  fun s => Fin.cons 0 (A (Fin.tail s))

theorem liftF_apply (A : (Fin n → ℝ) → (Fin n → ℝ)) (s : Fin (n + 1) → ℝ) :
    liftF A s = consZero n (A (Fin.tail s)) := by
  simp [liftF]

/-- The field `e^{-2 s₀} ∂_{s₀}`. -/
noncomputable def H0f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
  fun s => Fin.cons (Real.exp (-2 * s 0)) 0

theorem hasFDerivAt_liftF {A : (Fin n → ℝ) → (Fin n → ℝ)} {s : Fin (n + 1) → ℝ}
    (hA : DifferentiableAt ℝ A (Fin.tail s)) :
    HasFDerivAt (liftF A) ((0 : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).finCons
      ((fderiv ℝ A (Fin.tail s)).comp (tailL n))) s := by
  have h1 : HasFDerivAt (fun s : Fin (n + 1) → ℝ => A (Fin.tail s))
      ((fderiv ℝ A (Fin.tail s)).comp (tailL n)) s :=
    hA.hasFDerivAt.comp s (tailL n).hasFDerivAt
  exact (hasFDerivAt_const (0 : ℝ) s).finCons h1

theorem fderiv_liftF_apply {A : (Fin n → ℝ) → (Fin n → ℝ)} {s : Fin (n + 1) → ℝ}
    (hA : DifferentiableAt ℝ A (Fin.tail s)) (v : Fin (n + 1) → ℝ) :
    fderiv ℝ (liftF A) s v = Fin.cons 0 (fderiv ℝ A (Fin.tail s) (Fin.tail v)) := by
  rw [(hasFDerivAt_liftF hA).fderiv, finCons_apply']
  simp

theorem hasFDerivAt_H0f (s : Fin (n + 1) → ℝ) :
    HasFDerivAt (H0f (n := n)) ((Real.exp (-2 * s 0) • ((-2 : ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)).finCons 0) s := by
  have h1 : HasFDerivAt (fun s : Fin (n + 1) → ℝ => Real.exp (-2 * s 0))
      (Real.exp (-2 * s 0) • ((-2 : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)) s :=
    ((hasFDerivAt_apply 0 s).const_smul (-2 : ℝ)).exp
  exact h1.finCons (hasFDerivAt_const 0 s)

theorem fderiv_H0f_apply (s v : Fin (n + 1) → ℝ) :
    fderiv ℝ (H0f (n := n)) s v = Fin.cons (Real.exp (-2 * s 0) * (-2 * v 0)) 0 := by
  rw [(hasFDerivAt_H0f s).fderiv, finCons_apply']
  simp

theorem contDiff_liftF {A : (Fin n → ℝ) → (Fin n → ℝ)} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (liftF A) := by
  have : liftF A = fun s => consZero n (A (tailL n s)) := by
    funext s; rw [liftF_apply]; rfl
  rw [this]
  exact (consZero n).contDiff.comp (hA.comp (tailL n).contDiff)

theorem contDiff_H0f : ContDiff ℝ ∞ (H0f (n := n)) := by
  unfold H0f
  exact contDiff_pi.mpr fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using contDiff_exp_coord (-2) 0
    · simpa using contDiff_const

/-- `[liftF A, liftF B] = liftF [A, B]`. -/
theorem lieBracket_liftF {A B : (Fin n → ℝ) → (Fin n → ℝ)} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) :
    lieBracket ℝ (liftF A) (liftF B) = liftF (lieBracket ℝ A B) := by
  funext s
  rw [lieBracket, fderiv_liftF_apply (hB _), fderiv_liftF_apply (hA _)]
  simp only [liftF, Fin.tail_cons, lieBracket]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- `[H0f, liftF A] = 0`. -/
theorem lieBracket_H0f_liftF {A : (Fin n → ℝ) → (Fin n → ℝ)} (hA : Differentiable ℝ A) :
    lieBracket ℝ H0f (liftF A) = 0 := by
  funext s
  rw [lieBracket, fderiv_liftF_apply (hA _), fderiv_H0f_apply]
  have ht : Fin.tail (H0f s : Fin (n + 1) → ℝ) = 0 := by simp [H0f]
  rw [ht, map_zero]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftF]

/-- `[H0f + liftF S, liftF A] = liftF [S, A]`. -/
theorem lieBracket_G1_liftF {S A : (Fin n → ℝ) → (Fin n → ℝ)} (hS : Differentiable ℝ S)
    (hA : Differentiable ℝ A) :
    lieBracket ℝ (H0f + liftF S) (liftF A) = liftF (lieBracket ℝ S A) := by
  funext s
  rw [lieBracket_add_left (contDiff_H0f.differentiable (by simp) s)
    ((hasFDerivAt_liftF (hS _)).differentiableAt)]
  rw [lieBracket_H0f_liftF hA, lieBracket_liftF hS hA]
  simp

end Paths

end ConservationLaws
