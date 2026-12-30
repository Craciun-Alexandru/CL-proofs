/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomial vector fields on `ℝ^k`

A family `F : Fin k → MvPolynomial (Fin k) ℝ` defines the vector field
`vf F x = (eval x (F j))_j` on `Fin k → ℝ`. We compute its derivative with the partial
derivatives `pderiv` and show that the Lie bracket of two polynomial fields is the polynomial
field `br F G`, `(br F G)_j = ∑_i (F_i ∂_i G_j − G_i ∂_i F_j)`. This turns bracket computations of
explicit polynomial fields into identities in `MvPolynomial`.
-/

namespace MvPolyField

open MvPolynomial VectorField
open scoped ContDiff

variable {k : ℕ}

@[simp] theorem pderiv_ofNat (i : Fin k) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : MvPolynomial (Fin k) ℝ) = 0 := by
  rw [← Nat.cast_ofNat]; exact (pderiv i).map_natCast n

/-- **The derivative of a polynomial function**: `D (eval · f)(x) = ∑_i (∂_i f)(x) dx_i`. -/
theorem hasFDerivAt_eval (f : MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun y => eval y f)
      (∑ i, eval x (pderiv i f) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)
      x := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasFDerivAt_const (eval x (C a) : ℝ) x
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    convert this using 1
  | mul_X p n hp =>
    have hX : HasFDerivAt (fun y : Fin k → ℝ => y n)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) n) x :=
      hasFDerivAt_apply n x
    have := hp.mul hX
    simp only [eval_mul, eval_X]
    convert this using 1
    ext v
    simp [Pi.single_apply, Finset.sum_add_distrib, add_mul, Finset.mul_sum, apply_ite, ite_mul]
    ring_nf

theorem differentiable_eval (f : MvPolynomial (Fin k) ℝ) :
    Differentiable ℝ fun y : Fin k → ℝ => eval y f :=
  fun x => (hasFDerivAt_eval f x).differentiableAt

theorem contDiff_eval (f : MvPolynomial (Fin k) ℝ) :
    ContDiff ℝ ∞ fun y : Fin k → ℝ => eval y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (contDiff_pi.1 contDiff_id n)

/-- The polynomial vector field with components `F j`. -/
noncomputable def vf (F : Fin k → MvPolynomial (Fin k) ℝ) : (Fin k → ℝ) → (Fin k → ℝ) :=
  fun x j => eval x (F j)

theorem contDiff_vf (F : Fin k → MvPolynomial (Fin k) ℝ) : ContDiff ℝ ∞ (vf F) :=
  contDiff_pi.2 fun j => contDiff_eval (F j)

theorem fderiv_vf (F : Fin k → MvPolynomial (Fin k) ℝ) (x v : Fin k → ℝ) :
    fderiv ℝ (vf F) x v = fun j => ∑ i, eval x (pderiv i (F j)) * v i := by
  have h : HasFDerivAt (vf F)
      (ContinuousLinearMap.pi fun j => ∑ i, eval x (pderiv i (F j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) x :=
    hasFDerivAt_pi.2 fun j => hasFDerivAt_eval (F j) x
  rw [h.fderiv]
  funext j
  simp

/-- The bracket of polynomial fields: `(br F G)_j = ∑_i (F_i ∂_i G_j − G_i ∂_i F_j)`. -/
noncomputable def br (F G : Fin k → MvPolynomial (Fin k) ℝ) : Fin k → MvPolynomial (Fin k) ℝ :=
  fun j => ∑ i, (F i * pderiv i (G j) - G i * pderiv i (F j))

/-- **The Lie bracket of polynomial fields is a polynomial field.** -/
theorem lieBracket_vf (F G : Fin k → MvPolynomial (Fin k) ℝ) :
    lieBracket ℝ (vf F) (vf G) = vf (br F G) := by
  funext x
  rw [lieBracket_eq]
  simp only [fderiv_vf]
  funext j
  simp only [Pi.sub_apply, vf, br, map_sum, map_sub, map_mul, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem vf_add (F G : Fin k → MvPolynomial (Fin k) ℝ) : vf (F + G) = vf F + vf G := by
  funext x j; simp [vf]

theorem vf_smul (c : ℝ) (F : Fin k → MvPolynomial (Fin k) ℝ) :
    vf (fun j => C c * F j) = c • vf F := by
  funext x j; simp [vf]

theorem vf_apply (F : Fin k → MvPolynomial (Fin k) ℝ) (x : Fin k → ℝ) (j : Fin k) :
    vf F x j = eval x (F j) := rfl

end MvPolyField
