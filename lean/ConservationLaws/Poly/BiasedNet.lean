/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.AssembleTargets
import ConservationLaws.Poly.PipelineExc

/-!
# The lifted tail gradients for the network with biases (exceptional activation)

Instantiation of `PipelineExc.lifted_mem_vertSp_ι` to the layered network with biases, any
depth: for `σ = a X^n + c`, at a slow point `y = (b, ϑ)` with all `b_i ≠ 0`, a constant frame
(`Frm`) and the nondegeneracy conditions `Gne`, every lifted tail gradient
`T_A(y) = ((n (A_i − c) G_i(A; ϑ) / b_i)_i, ∇_ϑ G(A; ϑ))` lies in the vertical space `E(0, y)`
(`net_lifted_mem_vertSp`). Blueprint `polynomial-heavy` §4.3 (WP-P), blueprint `polynomial-rest`
§2.2.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBiasedNet

open PolySplit PolyFrame PolyNet PolyRead Graph Finset Module Polynomial PipelineExc
open scoped Classical ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop} (hwb : wb)

/-- The first biases of the network with biases are indexed by `FB d wb ≃ Fin d_1` (when `wb`
holds; `wb` is kept generic to avoid decidability-instance clashes for `True`). -/
def eB : FB d wb ≃ Fin (dt d 0) := Equiv.subtypeUnivEquiv fun _ => hwb

theorem eB_apply (r : FB d wb) : eB hwb r = r.1 := rfl

theorem bfull_eq (b : FB d wb → ℝ) : bfull b = bv (eB (d := d) hwb) b := by
  funext i; simp [bfull, bv, eB, hwb]

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- The functions `G_i(A; ϑ)` of the tail. -/
noncomputable def GiT (i : Fin (dt d 0)) (A : Fin (dt d 0) → ℝ)
    (ϑ : (layered (dt d) wb).Param) : ℝ :=
  Gi hd (σP P) ϑ (tin A) i

/-- The parameter gradient `∇_ϑ G(A; ϑ)` of the tail. -/
noncomputable def gradT (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    (layered (dt d) wb).Param :=
  ((layered (dt d) wb).family (σP P) ∅).field ϑ (tin A) (outT hd hh)

theorem fieldForm_net : FieldFormι P 1 1 (GiT hd P) (gradT hd hh P) (eB hwb)
    (gN (wb := wb) hd hd0 hh (σP P)) (qN (wb := wb) hd hd0 hh (σP P)) := by
  constructor
  · intro v y
    rw [gN_eq hd hd0 hh (Polynomial.differentiable P)]
    funext i
    simp only [bfull_eq hwb, Polynomial.deriv, one_mul, GiT]
    rfl
  · intro v y
    rw [qN_eq hd hd0 hh (Polynomial.differentiable P)]
    have hr : ∀ r : FB d wb, bfull y.1 r.1 = y.1 r := fun r => by simp [bfull, hwb]
    have hS : (fun j => eval (v j + bfull y.1 j) P) = Reading.Sv P (bv (eB hwb) y.1) v := by
      rw [bfull_eq hwb]; rfl
    simp only [Polynomial.deriv, one_mul, hr]
    refine Prod.ext ?_ ?_
    · funext r
      show _ * Gi hd (σP P) y.2 (tin (fun j => eval (v j + bfull y.1 j) P)) r.1 = _
      rw [hS]; rfl
    · show ((layered (dt d) wb).family (σP P) ∅).field y.2
        (tin (fun j => eval (v j + bfull y.1 j) P)) (outT hd hh) = _
      rw [hS]; rfl

/-- **The lifted tail gradients lie in the vertical space** (network with biases, any depth,
`σ = a X^n + c`). -/
theorem net_lifted_mem_vertSp {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hn2 : 2 ≤ n)
    (hP : P = C a * X ^ n + C c) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0)
    (hF : Frm hd hd0 hh P y) (hG : Gne hd P y.2) (A : Fin (dt d 0) → ℝ) :
    liftedTailι (eB hwb) n c 1 (GiT hd P) (gradT hd hh P) A y ∈
      TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
        (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y := by
  have hdeg : P.natDegree = n := by
    rw [hP, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  refine lifted_mem_vertSp_ι P 1 1 (GiT hd P) (gradT hd hh P) (eB hwb) (dt_pos hd 0) ha hn2 hP
    one_ne_zero one_ne_zero (fieldForm_net hwb hd hd0 hh P) (analyticOnNhd_gN hd hd0 hh P)
    (analyticOnNhd_qN hd hd0 hh P) y hb hF (fun i => sepPoly_Gi hd P y.2 i)
    (fun ℓ => sepPoly_R hd hh P y.2 ℓ) hG.1 (fun hn => hG.2 (hdeg.trans hn)) A

end PolyBiasedNet

end ConservationLaws
