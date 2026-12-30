/-
Logarithmic coordinates on the positive chamber of the scalar chain `(1, …, 1)` without biases.

The parameter space of the chain with `h` weight layers is identified with `ℝʰ` by
`ofParam θ = (w_{h-1}, …, w₀)` (the **last** weight first, `chartL`), and the logarithmic chart
`expChart s = chartL (exp s₀, …, exp s_{h-1})` parametrizes the chamber of positive weights.
Its derivative is invertible, and the pullback of a vector field `V` on the parameter space is
`(expChart^* V)(s)_i = exp(-s_i) · w_{rev i}(V(expChart s))` (`pullback_expChart`).
The weights of a gradient are partial derivatives (`wseq_gradient`).
-/
import ConservationLaws.OnePowerChain
import ConservationLaws.SubNetwork
import ConservationLaws.Paths.Pullback
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ConservationLaws

namespace Paths

open OnePower VectorField
open scoped ContDiff Gradient RealInnerProductSpace Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} (hd1 : ∀ ℓ, d ℓ = 1)

/-- The parameter with weight `ξ (rev k)` on the edge of layer `k`. -/
noncomputable def toParam (ξ : Fin h → ℝ) : (layered d False).Param :=
  Graph.paramOf (G := layered d False)
    (fun a _ => if hk : a.1.val < h then ξ (Fin.rev ⟨a.1.val, hk⟩) else 0) (fun _ => 0)

/-- The weights of a parameter, the last weight first. -/
noncomputable def ofParam (θ : (layered d False).Param) : Fin h → ℝ :=
  fun i => wseq hd1 θ (Fin.rev i)

theorem wseq_eq_weight (θ : (layered d False).Param) {k : ℕ} (hk : k < h) :
    wseq hd1 θ k = Graph.weight θ (vx hd1 k hk.le) (vx hd1 (k + 1) hk) := by
  simp [wseq, hk]

theorem wseq_toParam (ξ : Fin h → ℝ) {k : ℕ} (hk : k < h) :
    wseq hd1 (toParam ξ) k = ξ (Fin.rev ⟨k, hk⟩) := by
  rw [wseq_eq_weight hd1 _ hk, toParam, Graph.weight_paramOf,
    if_pos (show (layered d False).adj (vx hd1 k hk.le) (vx hd1 (k + 1) hk) from rfl)]
  simp [vx, hk]

theorem ofParam_toParam (ξ : Fin h → ℝ) : ofParam hd1 (toParam ξ) = ξ := by
  funext i
  rw [ofParam, wseq_toParam hd1 ξ (Fin.rev i).isLt]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

theorem toParam_ofParam (θ : (layered d False).Param) : toParam (ofParam hd1 θ) = θ := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [toParam, Graph.weight_paramOf]
    split_ifs with hadj hk
    · have h1 : a.1.val + 1 = v.1.val := hadj
      rw [ofParam, Fin.rev_rev, wseq_eq_weight hd1 θ hk]
      have hv : v = vx hd1 (a.1.val + 1) hk :=
        (eq_vx hd1 v).trans (vx_congr hd1 h1.symm _ _)
      rw [hv, ← eq_vx hd1 a]
    · exfalso
      have h1 : a.1.val + 1 = v.1.val := hadj
      have := v.1.2
      omega
    · exact (Graph.weight_of_not_adj θ hadj).symm
  · rw [Graph.bias_of_not_biased _ (not_biased _), Graph.bias_of_not_biased _ (not_biased _)]

theorem ofParam_add (θ ξ : (layered d False).Param) :
    ofParam hd1 (θ + ξ) = ofParam hd1 θ + ofParam hd1 ξ := by
  funext i
  simp only [ofParam, Pi.add_apply, wseq_eq_weight hd1 _ (Fin.rev i).isLt, Graph.weight_add]

theorem ofParam_smul (c : ℝ) (θ : (layered d False).Param) :
    ofParam hd1 (c • θ) = c • ofParam hd1 θ := by
  funext i
  simp only [ofParam, Pi.smul_apply, wseq_eq_weight hd1 _ (Fin.rev i).isLt, Graph.weight_smul,
    smul_eq_mul]

/-- The linear chart `ℝʰ ≃ Param` (the last weight first). -/
noncomputable def chartLin : (layered d False).Param ≃ₗ[ℝ] (Fin h → ℝ) where
  toFun := ofParam hd1
  map_add' := ofParam_add hd1
  map_smul' := ofParam_smul hd1
  invFun := toParam
  left_inv := toParam_ofParam hd1
  right_inv := ofParam_toParam hd1

/-- The linear chart `ℝʰ ≃ Param` (the last weight first), as a continuous equivalence. -/
noncomputable def chartL : (Fin h → ℝ) ≃L[ℝ] (layered d False).Param :=
  (LinearEquiv.toContinuousLinearEquiv (chartLin hd1)).symm

theorem chartL_symm_apply (θ : (layered d False).Param) : (chartL hd1).symm θ = ofParam hd1 θ :=
  rfl

theorem chartL_apply (ξ : Fin h → ℝ) : chartL hd1 ξ = toParam ξ := rfl

/-- The diagonal map `ξ ↦ (exp(s_i) ξ_i)_i`. -/
noncomputable def dexp (s : Fin h → ℝ) : (Fin h → ℝ) →L[ℝ] (Fin h → ℝ) :=
  ContinuousLinearMap.pi fun i => Real.exp (s i) • ContinuousLinearMap.proj i

theorem dexp_apply (s ξ : Fin h → ℝ) : dexp s ξ = fun i => Real.exp (s i) * ξ i := by
  funext i; simp [dexp]

/-- The diagonal map as an equivalence. -/
noncomputable def dexpE (s : Fin h → ℝ) : (Fin h → ℝ) ≃L[ℝ] (Fin h → ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (dexp s) (dexp (-s))
    (ContinuousLinearMap.ext fun ξ => by
      funext i
      show dexp s (dexp (-s) ξ) i = ξ i
      rw [dexp_apply, dexp_apply]
      simp only [Pi.neg_apply, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul])
    (ContinuousLinearMap.ext fun ξ => by
      funext i
      show dexp (-s) (dexp s ξ) i = ξ i
      rw [dexp_apply, dexp_apply]
      simp only [Pi.neg_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        one_mul])

/-- **The logarithmic chart** of the chamber of positive weights. -/
noncomputable def expChart (s : Fin h → ℝ) : (layered d False).Param :=
  chartL hd1 fun i => Real.exp (s i)

theorem hasFDerivAt_expChart (s : Fin h → ℝ) :
    HasFDerivAt (expChart hd1) (((dexpE s).trans (chartL hd1) : (Fin h → ℝ) ≃L[ℝ] _) :
      (Fin h → ℝ) →L[ℝ] (layered d False).Param) s := by
  have h1 : HasFDerivAt (fun s : Fin h → ℝ => fun i => Real.exp (s i)) (dexp s) s := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have := (hasFDerivAt_apply i s).exp
    simpa [dexp] using this
  have h2 := (chartL hd1).hasFDerivAt.comp s h1
  exact h2

theorem contDiff_expChart : ContDiff ℝ ∞ (expChart (d := d) hd1) := by
  have h1 : ContDiff ℝ ∞ (fun s : Fin h → ℝ => fun i => Real.exp (s i)) :=
    contDiff_pi.mpr fun i => Real.contDiff_exp.comp (by fun_prop)
  exact (chartL hd1).contDiff.comp h1

theorem wseq_expChart (s : Fin h → ℝ) : ∀ k, wseq hd1 (expChart hd1 s) k ≠ 0 := by
  intro k
  unfold wseq
  split_ifs with hk
  · rw [← wseq_eq_weight hd1 _ hk, expChart, chartL_apply, wseq_toParam hd1 _ hk]
    exact (Real.exp_pos _).ne'
  · exact one_ne_zero

theorem wseq_expChart_rev (s : Fin h → ℝ) (i : Fin h) :
    wseq hd1 (expChart hd1 s) (Fin.rev i) = Real.exp (s i) := by
  rw [expChart, chartL_apply, wseq_toParam hd1 _ (Fin.rev i).isLt]
  congr 2
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- **The pullback by the logarithmic chart**: `(expChart^* V)(s)_i = exp(-s_i) w_{rev i}(V)`. -/
theorem pullback_expChart (V : (layered d False).Param → (layered d False).Param)
    (s : Fin h → ℝ) :
    pullback ℝ (expChart hd1) V s
      = fun i => Real.exp (-s i) * wseq hd1 (V (expChart hd1 s)) (Fin.rev i) := by
  rw [pullback, (hasFDerivAt_expChart hd1 s).fderiv, ContinuousLinearMap.inverse_equiv]
  funext i
  simp only [ContinuousLinearEquiv.symm_trans_apply, chartL_symm_apply]
  show dexp (-s) _ i = _
  rw [dexp_apply]
  rfl

/-- The unit parameter on the edge of layer `k`. -/
noncomputable def unitP {k : ℕ} (hk : k < h) : (layered d False).Param :=
  EuclideanSpace.single (Sum.inl ⟨(vx hd1 k hk.le, vx hd1 (k + 1) hk),
    (show (layered d False).adj (vx hd1 k hk.le) (vx hd1 (k + 1) hk) from rfl)⟩) 1

theorem wdseq_unitP {k : ℕ} (hk : k < h) (j : ℕ) :
    wdseq hd1 (unitP hd1 hk) j = if j = k then 1 else 0 := by
  unfold wdseq
  split_ifs with hj hjk hjk
  · subst hjk
    rw [Graph.weight, dif_pos (show (layered d False).adj (vx hd1 j hj.le) (vx hd1 (j + 1) hj)
      from rfl)]
    simp [unitP]
  · rw [Graph.weight, dif_pos (show (layered d False).adj (vx hd1 j hj.le) (vx hd1 (j + 1) hj)
      from rfl)]
    simp only [unitP, PiLp.single_apply]
    rw [if_neg]
    intro he
    apply hjk
    have := congrArg (fun e : (layered d False).Index => match e with
      | Sum.inl e => e.1.1.1.val | Sum.inr _ => 0) he
    simpa [vx] using this
  · exact absurd hk (by omega)
  · rfl

/-- The weights of a gradient are the partial derivatives. -/
theorem wseq_gradient (g : (layered d False).Param → ℝ) (θ : (layered d False).Param) {k : ℕ}
    (hk : k < h) : wseq hd1 (∇ g θ) k = fderiv ℝ g θ (unitP hd1 hk) := by
  rw [wseq_eq_weight hd1 _ hk, gradient, ← InnerProductSpace.toDual_symm_apply, unitP,
    EuclideanSpace.inner_single_right, Graph.weight,
    dif_pos (show (layered d False).adj (vx hd1 k hk.le) (vx hd1 (k + 1) hk) from rfl)]
  simp

end Paths

end ConservationLaws
