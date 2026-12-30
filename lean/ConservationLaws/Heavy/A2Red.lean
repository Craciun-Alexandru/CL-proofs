/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.BiasedPowerTwo
import ConservationLaws.Paths.Pullback
import ConservationLaws.Paths.FirstIntegral
import ConservationLaws.FunctionMultiple

/-!
# Lemma A2-red: the biased class A2 from the lift statement L(G)

Blueprint `polynomial-heavy` §4.3 and §4.5 ("A2(h) follows from Lemma A2-red"),
blueprint `polynomial-rest` §2.2 (Lemma A2-red). Paper: Section `an-bias`, "Biased case with `c ≠ 0`".

For the layered network `(1, d_1, …, d_h, 1)` with biases and `σ = a X^n + c` (`a c ≠ 0`,
`n ≥ 2`), the vertical space contains the lifted tail gradients
`T_A(b, ϑ) = ((n (A_i − c) G_i(A; ϑ) / b_i)_i, ∇_ϑ G(A; ϑ))`
(`PolyBiasedNet.net_lifted_mem_vertSp`). In the coordinates
`τ_i = b_i² / (2n) − ½ ‖W_{:,i}‖²` (`W` the first weight matrix of the tail) the fields `T_A`
become the translation lifts `T̃_A(ϑ, τ) = (∇_ϑ G(A; ϑ), −c (G_i(A; ϑ))_i)` (`liftF`); this is
`dτ_i(T_A) = (A_i − c) G_i − A_i G_i` with `∑_t W_{t,i} ∂_{W_{t,i}} G = A_i G_i`
(`sum_weight_gradT`). The change of coordinates is a local diffeomorphism on `{b_i ≠ 0}`, so
`T_A` is the pullback of `T̃_A` and the two Lie ranks agree (`lieDim_pullback_eq`).

The statement L(G) is kept as the named hypothesis `LiftFull` (the lifted fields have full
rank on a dense set of tail parameters); `a2_red` proves full rank of the network from it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open VectorField Module Set Filter
open scoped Topology ContDiff

/-! ### Pullbacks by a local diffeomorphism preserve the rank -/

section pullback

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {I : Type*}

/-- The pullback of an element of `Lie{B k}` lies in `Lie{f^* B k}`. -/
theorem LieSpan.pullback_mem {f : E → F} (hf : ContDiff ℝ 2 f) {B : I → F → F}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) {Y : F → F} (hY : LieSpan B Y) :
    LieSpan (fun k => pullback ℝ f (B k)) (pullback ℝ f Y) := by
  induction hY with
  | gen k => exact .gen k
  | @add Y Z hY hZ ih₁ ih₂ =>
    have e : pullback ℝ f (Y + Z) = pullback ℝ f Y + pullback ℝ f Z :=
      funext fun x => by simp [pullback, map_add]
    rw [e]; exact ih₁.add ih₂
  | @smul c Y hY ih =>
    have e : pullback ℝ f (c • Y) = c • pullback ℝ f Y :=
      funext fun x => by simp [pullback, map_smul]
    rw [e]; exact ih.smul c
  | @bracket Y Z hY hZ ih₁ ih₂ =>
    have e : pullback ℝ f (lieBracket ℝ Y Z) = lieBracket ℝ (pullback ℝ f Y) (pullback ℝ f Z) :=
      funext fun x => pullback_lieBracket (n := 2) (by simp) hf.contDiffAt
        ((hY.contDiff hB).differentiable (by simp) _) ((hZ.contDiff hB).differentiable (by simp) _)
    rw [e]; exact ih₁.bracket ih₂

/-- **Pullbacks by a local diffeomorphism preserve the rank**: if `Df(x)` is invertible, then
`dim ev_x Lie{f^* B k} = dim ev_{f x} Lie{B k}`. -/
theorem lieDim_pullback_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F}
    (hf : ContDiff ℝ 2 f) {B : I → F → F} (hB : ∀ k, ContDiff ℝ ∞ (B k)) {x : E}
    (M : E ≃L[ℝ] F) (hM : (M : E →L[ℝ] F) = fderiv ℝ f x) :
    lieDim (fun k => pullback ℝ f (B k)) x = lieDim B (f x) := by
  refine le_antisymm (lieDim_pullback_le hf hB x) ?_
  have hle : (lieEval B (f x)).map ((M.symm : F →L[ℝ] E) : F →ₗ[ℝ] E)
      ≤ lieEval (fun k => pullback ℝ f (B k)) x := by
    rw [lieEval, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    have := (hY.pullback_mem hf hB).mem_lieEval x
    rwa [pullback_eq_of_fderiv_eq hM] at this
  unfold lieDim
  calc finrank ℝ (lieEval B (f x))
      = finrank ℝ ((lieEval B (f x)).map ((M.symm : F →L[ℝ] E) : F →ₗ[ℝ] E)) :=
        (LinearEquiv.finrank_map_eq M.symm.toLinearEquiv _).symm
    _ ≤ _ := Submodule.finrank_mono hle

end pullback

theorem hasFDerivAt_sq_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : E →L[ℝ] ℝ) (y : E) : HasFDerivAt (fun y => (ℓ y) ^ 2) ((2 * ℓ y) • ℓ) y := by
  have := (ℓ.hasFDerivAt (x := y)).mul (ℓ.hasFDerivAt (x := y))
  convert this using 1
  · funext z; simp [sq]
  · ext v; simp; ring

namespace HeavyA2

open PolySplit PolyFrame PolyNet PolyRead PolyWitness PolyChain Graph Finset Polynomial
  PipelineExc PolyBiasedNet
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop} (hwb : wb) (hd : ∀ ℓ, 0 < d ℓ)
  (hh : 0 < h) (P : ℝ[X]) (n : ℕ) (κ c : ℝ)

/-- The tail parameters `ϑ`. -/
abbrev Th (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := (layered (dt d) wb).Param

/-- The lifted space `(ϑ, τ)`. -/
abbrev Lsp (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := Th d wb × (Fin (dt d 0) → ℝ)

/-- **The lifted tail fields** `T̃_A(ϑ, τ) = (∇_ϑ G(A; ϑ), κ (G_i(A; ϑ))_i)`
(blueprint `polynomial-heavy` §4.5, `κ = −c` in the normalization of `tauC`). -/
noncomputable def liftF (A : Fin (dt d 0) → ℝ) (p : Lsp d wb) : Lsp d wb :=
  (gradT hd hh P A p.1, fun i => κ * GiT hd P i A p.1)

/-- **Statement L(G)** (blueprint `polynomial-heavy` §4.5), as a named hypothesis: the lifted tail
fields have full rank at tail parameters arbitrarily close to any given one. -/
def LiftFull : Prop :=
  ∀ V : Set (Th d wb), IsOpen V → V.Nonempty →
    ∃ ϑ ∈ V, finrank ℝ (Lsp d wb) ≤ lieDim (liftF (wb := wb) hd hh P κ) (ϑ, 0)

theorem contDiff_GiT (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    ContDiff ℝ ∞ fun ϑ : Th d wb => GiT hd P i A ϑ := by
  unfold GiT Gi
  refine ContDiff.sum fun t _ => ?_
  have hw : ContDiff ℝ ∞ fun θ : Th d wb => weight θ ⟨0, i⟩ t := by
    rw [weight_eq_weightL]; exact (weightL (G := layered (dt d) wb) _ t).contDiff
  exact hw.mul (Graph.contDiff_back (analyticOnNhd_poly P).contDiff _ _ _)

theorem contDiff_gradT (A : Fin (dt d 0) → ℝ) :
    ContDiff ℝ ∞ fun ϑ : Th d wb => gradT hd hh P A ϑ :=
  (layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) _ _

theorem contDiff_liftF (A : Fin (dt d 0) → ℝ) : ContDiff ℝ ∞ (liftF (wb := wb) hd hh P κ A) :=
  ((contDiff_gradT hd hh P A).comp contDiff_fst).prodMk
    (contDiff_pi.2 fun i => contDiff_const.mul ((contDiff_GiT hd P A i).comp contDiff_fst))

/-- The lifted fields do not depend on `τ`. -/
theorem lieDim_liftF_tau (p : Lsp d wb) :
    lieDim (liftF (wb := wb) hd hh P κ) p = lieDim (liftF (wb := wb) hd hh P κ) (p.1, 0) := by
  have := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ (Lsp d wb)) ((0 : Th d wb), p.2)
    (fun A => contDiff_liftF hd hh P κ A) (fun A => contDiff_liftF hd hh P κ A)
    (fun A q => by simp [liftF]) (p.1, 0)
  simpa using this

/-- **Euler's relation for the first layer of the tail**:
`∑_t W_{t,i} ∂_{W_{t,i}} G(A; ϑ) = A_i G_i(A; ϑ)`. -/
theorem sum_weight_gradT (A : Fin (dt d 0) → ℝ) (ϑ : Th d wb) (i : Fin (dt d 0)) :
    ∑ t, weight ϑ ⟨0, i⟩ t * weight (gradT hd hh P A ϑ) ⟨0, i⟩ t = A i * GiT hd P i A ϑ := by
  unfold GiT Gi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gradT, weight_field (Polynomial.differentiable P)]
  split_ifs with hadj
  · rw [layered.act_layer_zero (dt_pos hd) _ _ _ _ rfl]
    simp only [tin, dite_true]
    rw [show (outT hd hh : LayeredVertex (dt d)) = oT hd from rfl]
    simp only [Fin.cast_eq_self]
    ring
  · simp [weight, hadj]

/-! ### The coordinates `τ` -/

/-- `τ_i = b_i² / (2n) − ½ ∑_t W_{t,i}²`. -/
noncomputable def tauC (y : Yt d wb) : Fin (dt d 0) → ℝ := fun i =>
  y.1 ((eB hwb).symm i) ^ 2 / (2 * n) - 1 / 2 * ∑ t, weight y.2 ⟨0, i⟩ t ^ 2

/-- The change of coordinates `(b, ϑ) ↦ (ϑ, τ)`. -/
noncomputable def psiC (y : Yt d wb) : Lsp d wb := (y.2, tauC hwb n y)

/-- The derivative of `psiC`. -/
noncomputable def dpsi (y : Yt d wb) : Yt d wb →L[ℝ] Lsp d wb :=
  (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    (y.1 ((eB hwb).symm i) / n) • ((ContinuousLinearMap.proj ((eB hwb).symm i)).comp
      (ContinuousLinearMap.fst ℝ (FB d wb → ℝ) (Th d wb)))
    - ∑ t, weight y.2 ⟨0, i⟩ t • ((weightL (G := layered (dt d) wb) ⟨0, i⟩ t).comp
      (ContinuousLinearMap.snd ℝ (FB d wb → ℝ) (Th d wb))))

theorem dpsi_apply (y δ : Yt d wb) : dpsi hwb n y δ = (δ.2, fun i =>
    y.1 ((eB hwb).symm i) / n * δ.1 ((eB hwb).symm i)
      - ∑ t, weight y.2 ⟨0, i⟩ t * weight δ.2 ⟨0, i⟩ t) := by
  simp [dpsi]

theorem hasFDerivAt_psiC (y : Yt d wb) : HasFDerivAt (psiC hwb n) (dpsi hwb n y) y := by
  refine hasFDerivAt_snd.prodMk (hasFDerivAt_pi'' fun i => ?_)
  have h1 := (hasFDerivAt_sq_clm ((ContinuousLinearMap.proj ((eB hwb).symm i)).comp
    (ContinuousLinearMap.fst ℝ (FB d wb → ℝ) (Th d wb))) y).mul_const ((2 * n : ℝ)⁻¹)
  have h2 := (HasFDerivAt.sum (u := Finset.univ) fun t _ => hasFDerivAt_sq_clm
    ((weightL (G := layered (dt d) wb) ⟨0, i⟩ t).comp
      (ContinuousLinearMap.snd ℝ (FB d wb → ℝ) (Th d wb))) y).const_mul (1 / 2)
  convert h1.sub h2 using 1
  · funext z; simp [tauC, weightL_apply, div_eq_mul_inv]
  · ext v
    · simp [dpsi, weightL_apply]; ring
    · simp [dpsi, weightL_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring

theorem dpsi_injective (hn : n ≠ 0) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0) :
    Function.Injective (dpsi hwb n y) := by
  refine (injective_iff_map_eq_zero (dpsi hwb n y)).2 fun δ hδ => ?_
  rw [dpsi_apply, Prod.ext_iff] at hδ
  obtain ⟨h1, h2⟩ := hδ
  simp only [Prod.fst_zero] at h1
  refine Prod.ext (funext fun r => ?_) h1
  have := congrFun h2 (eB hwb r)
  have hw : ∀ t, weight (0 : Th d wb) ⟨0, eB hwb r⟩ t = 0 := fun t => by simp [weight]
  have key : y.1 r / n * δ.1 r = 0 := by simpa [h1, hw] using this
  rcases mul_eq_zero.1 key with h | h
  · rcases div_eq_zero_iff.1 h with h | h
    · exact absurd h (hb r)
    · exact absurd (by exact_mod_cast h) hn
  · exact h

include hwb in
theorem finrank_Yt_Lsp : finrank ℝ (Yt d wb) = finrank ℝ (Lsp d wb) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_congr (eB hwb), add_comm]

/-- The derivative of `psiC` as an isomorphism (all `b_i ≠ 0`). -/
noncomputable def dpsiEquiv (hn : n ≠ 0) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0) :
    Yt d wb ≃L[ℝ] Lsp d wb :=
  (LinearMap.linearEquivOfInjective ((dpsi hwb n y : Yt d wb →L[ℝ] Lsp d wb) :
    Yt d wb →ₗ[ℝ] Lsp d wb) (dpsi_injective hwb n hn y hb) (finrank_Yt_Lsp (d := d) hwb)).toContinuousLinearEquiv

theorem dpsiEquiv_eq (hn : n ≠ 0) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0) :
    (dpsiEquiv hwb n hn y hb : Yt d wb →L[ℝ] Lsp d wb) = fderiv ℝ (psiC hwb n) y := by
  rw [(hasFDerivAt_psiC hwb n y).fderiv]
  ext v <;> rfl

theorem contDiff_b1 (r : FB d wb) : ContDiff ℝ ∞ fun x : Yt d wb => x.1 r :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FB d wb => ℝ) r).comp
    (ContinuousLinearMap.fst ℝ _ (Th d wb))).contDiff

theorem contDiff_psiC : ContDiff ℝ ∞ (psiC (d := d) hwb n) := by
  refine contDiff_snd.prodMk (contDiff_pi.2 fun i => ?_)
  have hb : ContDiff ℝ ∞ fun x : Yt d wb => x.1 ((eB hwb).symm i) :=
    contDiff_b1 _
  refine ((hb.pow 2).div_const _).sub
    (contDiff_const.mul (ContDiff.sum fun t _ => ?_))
  have hw : ContDiff ℝ ∞ fun θ : Th d wb => weight θ ⟨0, i⟩ t := by
    rw [weight_eq_weightL]; exact (weightL (G := layered (dt d) wb) _ t).contDiff
  exact (hw.comp contDiff_snd).pow 2

/-- **The lifted tail gradient is the pullback of the translation lift** (`κ = −c`). -/
theorem pullback_liftF (hn : n ≠ 0) (A : Fin (dt d 0) → ℝ) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0) :
    pullback ℝ (psiC hwb n) (liftF hd hh P (-c) A) y =
      liftedTailι (eB hwb) n c 1 (GiT hd P) (gradT hd hh P) A y := by
  rw [pullback_eq_of_fderiv_eq (dpsiEquiv_eq hwb n hn y hb), ContinuousLinearEquiv.symm_apply_eq]
  show liftF hd hh P (-c) A (psiC hwb n y) = dpsi hwb n y _
  rw [dpsi_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [liftF, psiC, liftedTailι, Equiv.apply_symm_apply]
  rw [sum_weight_gradT hd hh P A y.2 i]
  have hbi := hb ((eB hwb).symm i)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

/-! ### Smooth targets -/

/-- The smooth targets `(∏_r b_r) T_A`. -/
noncomputable def Tg (A : Fin (dt d 0) → ℝ) (y : Yt d wb) : Yt d wb :=
  (fun r => (n : ℝ) * (A (eB hwb r) - c) * GiT hd P (eB hwb r) A y.2 *
      ∏ r' ∈ Finset.univ.erase r, y.1 r', (∏ r', y.1 r') • gradT hd hh P A y.2)

theorem contDiff_Tg (A : Fin (dt d 0) → ℝ) : ContDiff ℝ ∞ (Tg hwb hd hh P n c A) := by
  refine (contDiff_pi.2 fun r => ?_).prodMk ?_
  · exact (contDiff_const.mul ((contDiff_GiT hd P A _).comp contDiff_snd)).mul
      (contDiff_prod fun r' _ => contDiff_b1 r')
  · exact (contDiff_prod fun r' _ => contDiff_b1 r').smul
      ((contDiff_gradT hd hh P A).comp contDiff_snd)

theorem Tg_eq (A : Fin (dt d 0) → ℝ) (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0) :
    Tg hwb hd hh P n c A y =
      (∏ r', y.1 r') • liftedTailι (eB hwb) n c 1 (GiT hd P) (gradT hd hh P) A y := by
  refine Prod.ext (funext fun r => ?_) rfl
  simp only [Tg, liftedTailι, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun r' => y.1 r') (Finset.mem_univ r)]
  field_simp [hb r]

/-! ### Assembly: Lemma A2-red -/

theorem isOpen_bne : IsOpen {y : Yt d wb | ∀ r, y.1 r ≠ 0} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun r => isOpen_ne_fun (contDiff_b1 r).continuous continuous_const

variable (hd0 : d 0 = 1) (hdl : d (Fin.last (h + 1)) = 1) {a : ℝ}

include hwb hd0 hdl in
/-- **Lemma A2-red** (blueprint `polynomial-rest` §2.2, blueprint `polynomial-heavy` §4.5; paper: Section
`an-bias`, "Biased case with `c ≠ 0`"): for `σ = a X^n + c` (`a c ≠ 0`, `n ≥ 2`) and the layered
network `(1, d_1, …, d_h, 1)` with biases, the statement L(G) for its tail (`LiftFull`) gives
full Lie rank at some parameter. -/
theorem a2_red (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n)
    (hL : LiftFull (wb := wb) hd hh (C a * X ^ n + C c) (-c)) :
    ∃ θ : (layered d wb).Param, ((layered d wb).family (σP (C a * X ^ n + C c)) ∅).lieRank θ =
      finrank ℝ (layered d wb).Param := by
  set P : ℝ[X] := C a * X ^ n + C c with hP
  have hdeg : P.natDegree = n := by
    rw [hP, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hn0 : n ≠ 0 := by omega
  set U0 : Set (Yt d wb) := {y | Kry hd hd0 hh P y ∧ Gne hd P y.2 ∧ ∀ r, y.1 r ≠ 0} with hU0
  have hU0o : IsOpen U0 := by
    refine IsOpen.and ?_ (IsOpen.and (PolyStep.isOpen_Gne hd P) (isOpen_bne (d := d)))
    exact isOpen_krylov (analyticOnNhd_gN (wb := wb) hd hd0 hh P).contDiff
  obtain ⟨β, hβ0, h1, h2, h3⟩ := PolyBiasedTwo.exists_beta' (d := d) hd P (by omega)
  have hy0 : ystar (d := d) (wb := wb) 1 β ∈ U0 :=
    ⟨kry_ystar hd hd0 hh P 1 β (Or.inl hwb) one_ne_zero h1 h2 h3,
      gne_chain hd hh P 1 one_pos (by omega), fun r => hβ0⟩
  set V : Set (Th d wb) := {ϑ | ((ystar (d := d) (wb := wb) 1 β).1, ϑ) ∈ U0} with hV
  have hVo : IsOpen V := hU0o.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ϑ₁, hϑ₁V, hϑ₁⟩ := hL V hVo ⟨(ystar (d := d) (wb := wb) 1 β).2, hy0⟩
  set Uf : Set (Yt d wb) :=
    {y | finrank ℝ (Lsp d wb) ≤ lieDim (liftF (wb := wb) hd hh P (-c)) (y.2, 0)} with hUf
  have hUfo : IsOpen Uf :=
    (isOpen_setOf_le_lieDim (fun A => contDiff_liftF hd hh P (-c) A) _).preimage
      (continuous_snd.prodMk continuous_const)
  have hψ2 : ContDiff ℝ 2 (psiC (d := d) hwb n) := contDiff_infty.1 (contDiff_psiC hwb n) 2
  refine PolyStep.exists_fullRank_of_targets hd hd0 hh P hdl (U := U0 ∩ Uf) (hU0o.inter hUfo)
    ⟨((ystar (d := d) (wb := wb) 1 β).1, ϑ₁), hϑ₁V, hϑ₁⟩
    (fun y hy => frm_of_kry hd hd0 hh P y hy.1.1) (Tg hwb hd hh P n c)
    (fun A => contDiff_Tg hwb hd hh P n c A) ?_ ?_
  · intro y hy A
    rw [Tg_eq hwb hd hh P n c A y hy.1.2.2]
    exact Submodule.smul_mem _ _ (net_lifted_mem_vertSp hwb hd hd0 hh P ha hn2 hP y hy.1.2.2
      (frm_of_kry hd hd0 hh P y hy.1.1) hy.1.2.1 A)
  · intro y hy
    have hb := hy.1.2.2
    have hprod : (∏ r', y.1 r') ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => hb r
    refine le_antisymm (Submodule.finrank_le _) ?_
    have hφ : ContDiffOn ℝ ∞ (fun y : Yt d wb => (∏ r', y.1 r')⁻¹) {y | ∀ r, y.1 r ≠ 0} :=
      (contDiff_prod fun r' _ => contDiff_b1 r').contDiffOn.inv fun y hy =>
        Finset.prod_ne_zero_iff.2 fun r _ => hy r
    have hC : ∀ A, ∀ y ∈ {y : Yt d wb | ∀ r, y.1 r ≠ 0},
        pullback ℝ (psiC hwb n) (liftF hd hh P (-c) A) y =
          (∏ r', y.1 r')⁻¹ • Tg hwb hd hh P n c A y := by
      intro A y hy
      have hp : (∏ r', y.1 r') ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => hy r
      rw [pullback_liftF hwb hd hh P n c hn0 A y hy, Tg_eq hwb hd hh P n c A y hy, smul_smul,
        inv_mul_cancel₀ hp, one_smul]
    calc finrank ℝ (Yt d wb) = finrank ℝ (Lsp d wb) := finrank_Yt_Lsp hwb
      _ ≤ lieDim (liftF (wb := wb) hd hh P (-c)) (y.2, 0) := hy.2
      _ = lieDim (liftF (wb := wb) hd hh P (-c)) (psiC hwb n y) :=
          (lieDim_liftF_tau hd hh P (-c) (psiC hwb n y)).symm
      _ = lieDim (fun A => pullback ℝ (psiC hwb n) (liftF hd hh P (-c) A)) y :=
          (lieDim_pullback_eq hψ2 (fun A => contDiff_liftF hd hh P (-c) A)
            (dpsiEquiv hwb n hn0 y hb) (dpsiEquiv_eq hwb n hn0 y hb)).symm
      _ ≤ lieDim (Tg hwb hd hh P n c) y :=
          Submodule.finrank_mono (lieEval_le_of_eq_smul_on (fun A => contDiff_Tg hwb hd hh P n c A)
            (isOpen_bne (d := d)) (fun _ => hφ) hC hb)

end HeavyA2

end ConservationLaws
