/-
The full rank of the fields `app-bias-eq:s` on `ℝ × Θ_{F'}` (Appendix E, proof of Theorem
`app-bias-thm`, the case `c ≠ 0`), for a scalar network `F'` of depth at least two, from smooth
fields with values in the vertical space `E_{F'}` (the induction hypothesis).

The rescaling `w' = ε v`, `x = t / ε`, `τ = ε τ̃` (with `τ = σ - n c ⟨w', b'⟩`) identifies the
fields `Sa` with `ε^{-2}` times the two-scale fields of the augmented system of
`Poly/BiasFrozen` (`fderiv_Ψa_Sa`), and Lemma `app-bias-lem:freeze` (c)
(`TwoScale.eventually_le_lieDim_zField`) applied to the fields `T_j` and `∂_τ̃` gives
`dim = d_2 + dim y' + 1`, the full dimension (`exists_lieEval_Sa_eq_top`).
-/
import ConservationLaws.Poly.BiasFrozen

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter
open scoped Classical Topology ContDiff

/-! ### The derivative of `⟨w', b'⟩` -/

section gen

variable {k : ℕ} {e : Fin (k + 1) → ℕ} {wb : Prop} (he : ∀ ℓ, 0 < e ℓ)

theorem hasFDerivAt_wbiasE (θ : (layered e wb).Param) :
    HasFDerivAt (fun η : (layered e wb).Param => wbiasE he η η)
      (∑ t, (weight θ (vI he) t • biasL (G := layered e wb) t
        + bias θ t • weightL (G := layered e wb) (vI he) t)) θ := by
  have e1 : (fun η : (layered e wb).Param => wbiasE he η η) = fun η =>
      ∑ t, weightL (G := layered e wb) (vI he) t η * biasL (G := layered e wb) t η := by
    funext η; simp [wbiasE]
  rw [e1]
  refine HasFDerivAt.fun_sum fun t _ => ?_
  have h1 := (weightL (G := layered e wb) (vI he) t).hasFDerivAt (x := θ)
  have h2 := (biasL (G := layered e wb) t).hasFDerivAt (x := θ)
  convert h1.mul h2 using 1
  simp

theorem finrank_prod_top {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (W : Submodule ℝ M) : finrank ℝ (W.prod (⊤ : Submodule ℝ ℝ)) = finrank ℝ W + 1 := by
  rw [(Submodule.prodEquiv W ⊤).finrank_eq, Module.finrank_prod, finrank_top, Module.finrank_self]

end gen

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section step

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

include hd0 in
/-- The sum over the vertices fed by the input is the sum over the first layer. -/
theorem sum_vI (θ : (layered d wb).Param) (f : LayeredVertex d → ℝ) :
    ∑ t, weight θ (vI hd) t * f t = ∑ i, wt hd0 θ i * f (ι d ⟨0, i⟩) := by
  symm
  refine Fintype.sum_of_injective (fun i : Fin (dt d 0) => ι d ⟨0, i⟩)
    (fun i j hij => ι0_eq_iff.mp hij) _ _ (fun t ht => ?_) (fun i => rfl)
  by_cases ha : (layered d wb).adj (vI hd) t
  · exfalso
    have hv : t.1.val = 1 := by
      have h' : (vI hd : LayeredVertex d).1.val + 1 = t.1.val := ha
      simp only [vI, Fin.val_zero] at h'
      omega
    obtain ⟨u, rfl⟩ := mem_range_ι.mpr (fun h0 : t.1 = 0 => by rw [h0] at hv; simp at hv)
    have hu0 : u.1 = 0 := by
      apply Fin.ext
      rw [Fin.val_zero]
      have : (ι d u).1.val = u.1.val + 1 := rfl
      omega
    refine ht ⟨⟨u.2.val, lt_of_lt_of_eq u.2.isLt (by rw [hu0])⟩, ?_⟩
    exact congrArg (ι d) (vx_ext hu0.symm rfl)
  · rw [weight_of_not_adj _ ha, zero_mul]

include hd hd0 hh in
/-- With biases, the first-bias part of the gradient at input `1` equals its first-weight
part: `∇_{b_i} F'(1) = ∇_{w_i} F'(1)`. -/
theorem bfull_qN (hwb : wb) (p : Vt d × Yt d wb) :
    bfull (qN hd hd0 hh (σP P) p).1 = gN hd hd0 hh (σP P) p := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  simp only [qN, gN, F]
  rw [← bt_eq_bfull, bt_field hd hd0 hh hσ, wt_field hd hd0 hh hσ]
  funext i
  simp [hwb]

include hd hd0 hh in
/-- The Krylov condition forces `g(0, y) ≠ 0`. -/
theorem gN_ne_zero_of_kry (y : Yt d wb) (hK : Kry hd hd0 hh P y) :
    gN hd hd0 hh (σP P) (0, y) ≠ 0 := by
  intro h0
  unfold Kry at hK
  rw [h0] at hK
  have hbot : Submodule.span ℝ (range fun j : ℕ =>
      ((-fderiv ℝ (fun w => gN hd hd0 hh (σP P) (w, y)) 0) ^ j) (0 : Vt d)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨j, rfl⟩
    exact map_zero _
  rw [hbot] at hK
  have hmem : (Pi.single ⟨0, dt_pos hd 0⟩ (1 : ℝ) : Vt d) ∈ (⊥ : Submodule ℝ (Vt d)) := by
    rw [hK]; exact Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  have := congrFun hmem ⟨0, dt_pos hd 0⟩
  simp at this

/-- **The rescaled coordinates** `(σ, θ') ↦ (ε⁻¹ w', y', ε⁻¹ (σ + κ ⟨w', b'⟩))`. -/
noncomputable def Ψa (κ ε : ℝ) (p : ℝ × (layered d wb).Param) : Vt d × (Yt d wb × ℝ) :=
  (ε⁻¹ • wt hd0 p.2, ((btY p.2, tP p.2), ε⁻¹ * (p.1 + κ * wbiasE hd p.2 p.2)))

theorem fderiv_Ψa_apply (κ ε : ℝ) (p v : ℝ × (layered d wb).Param) :
    fderiv ℝ (Ψa hd hd0 κ ε) p v = (ε⁻¹ • wt hd0 v.2, ((btY v.2, tP v.2),
      ε⁻¹ * (v.1 + κ * (wbiasE hd v.2 p.2 + wbiasE hd p.2 v.2)))) := by
  have h1 : HasFDerivAt (fun p : ℝ × (layered d wb).Param => ε⁻¹ • wt hd0 p.2)
      ((ε⁻¹ • wtL (wb := wb) hd0).comp (ContinuousLinearMap.snd ℝ ℝ _)) p :=
    ((ε⁻¹ • wtL (wb := wb) hd0).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × (layered d wb).Param => (btY p.2, tP p.2))
      (((btYL (d := d) (wb := wb)).prod tPL).comp (ContinuousLinearMap.snd ℝ ℝ _)) p :=
    (((btYL (d := d) (wb := wb)).prod tPL).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt
  have h3 := ((hasFDerivAt_fst (p := p)).add
    (((hasFDerivAt_wbiasE hd p.2).comp p hasFDerivAt_snd).const_mul κ)).const_mul ε⁻¹
  have hfull := h1.prodMk (h2.prodMk h3)
  rw [(hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => rfl) :
    HasFDerivAt (Ψa hd hd0 κ ε) _ p).fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · simp [btYL, tPL_apply]
  · simp [wbiasE, Finset.mul_sum, mul_add]
    ring_nf
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem contDiff_Ψa (κ ε : ℝ) : ContDiff ℝ ∞ (Ψa (wb := wb) hd hd0 κ ε) := by
  have hw : ContDiff ℝ ∞ fun η : (layered d wb).Param => wbiasE hd η η := by
    have e1 : (fun η : (layered d wb).Param => wbiasE hd η η) = fun η =>
        ∑ t, weightL (G := layered d wb) (vI hd) t η * biasL (G := layered d wb) t η := by
      funext η; simp [wbiasE]
    rw [e1]
    exact ContDiff.sum fun t _ =>
      ((weightL (G := layered d wb) (vI hd) t).contDiff (n := ∞)).mul
        ((biasL (G := layered d wb) t).contDiff (n := ∞))
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact ((ε⁻¹ • wtL (wb := wb) hd0).contDiff).comp contDiff_snd
  · exact (((btYL (d := d) (wb := wb)).prod tPL).contDiff).comp contDiff_snd
  · exact contDiff_const.mul (contDiff_fst.add (contDiff_const.mul (hw.comp contDiff_snd)))

variable (hdl : d (Fin.last (h + 1)) = 1)

include hdl in
/-- **The rescaling** `w' = ε v`, `x = t / ε`, `τ = ε τ̃`: in the coordinates `Ψa` the field
`Sa_x` is `ε^{-2}` times the two-scale field `Z^{ε²}_{ε x}` of the augmented system. -/
theorem fderiv_Ψa_Sa (hwb : wb) {ε : ℝ} (hε : ε ≠ 0) (c x : ℝ) (p : ℝ × (layered d wb).Param) :
    fderiv ℝ (Ψa hd hd0 (-((P.natDegree : ℝ) * c)) ε) p (Sa hd (Nat.succ_pos h) P c x p)
      = (ε⁻¹ ^ 2) • TwoScale.zField (Pa (gN hd hd0 hh (σP P)))
          (Qa (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) (-((P.natDegree : ℝ) * c))) (ε ^ 2)
          (ε * x) (Ψa hd hd0 (-((P.natDegree : ℝ) * c)) ε p) := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  obtain ⟨s, θ⟩ := p
  have hF : ((layered d wb).family (σP P) ∅).field θ (fun _ => x) (oI hd (Nat.succ_pos h))
      = F hd hh (σP P) θ x := by
    rw [outF_eq hd hh hdl (oI hd (Nat.succ_pos h))]; rfl
  have hrel := related hd hd0 hh P hdl hε (xs x, outF hd hh) θ
  have hgens : ((layered d wb).family (σP P) ∅).gens (xs x, outF hd hh) θ = F hd hh (σP P) θ x :=
    rfl
  rw [hgens, add_zero] at hrel
  have hc := coords_field hd hd0 hh hσ θ x
  rw [ρ0_apply] at hc
  rw [fderiv_Ψa_apply]
  simp only [Sa]
  rw [hF]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have := congrArg Prod.fst hrel
    simpa [ρε_apply, TwoScale.zField, Pa, Ψa, xs] using this
  · have := congrArg (fun z => z.2) hrel
    simpa [ρε_apply, TwoScale.zField, Qa, Ψa, xs] using this
  · -- the coordinate `τ̃`
    simp only [TwoScale.zField, Qa, Ψa, Prod.smul_snd, smul_eq_mul]
    have hbt : ∀ i, bias (F hd hh (σP P) θ x) (ι d ⟨0, i⟩)
        = gN hd hd0 hh (σP P) (x • wt hd0 θ, (btY θ, tP θ)) i := by
      intro i
      have h1 : bias (F hd hh (σP P) θ x) (ι d ⟨0, i⟩) = bt (F hd hh (σP P) θ x) i := rfl
      rw [h1, bt_eq_bfull]
      have h2 : btY (F hd hh (σP P) θ x) = (qN hd hd0 hh (σP P) (x • wt hd0 θ, (btY θ, tP θ))).1 :=
        congrArg (fun z => z.2.1) hc
      rw [h2, bfull_qN hd hd0 hh P hwb]
    have e1 : (ε * x) • ε⁻¹ • wt hd0 θ = x • wt hd0 θ := by
      rw [smul_smul]; congr 1; field_simp
    rw [e1]
    have hW2 : wbiasE hd θ (F hd hh (σP P) θ x)
        = ∑ i, wt hd0 θ i * gN hd hd0 hh (σP P) (x • wt hd0 θ, (btY θ, tP θ)) i := by
      unfold wbiasE
      rw [sum_vI hd hd0 θ (fun t => bias (F hd hh (σP P) θ x) t)]
      simp only [hbt]
    have key : ∑ i, (ε⁻¹ • wt hd0 θ) i * gN hd hd0 hh (σP P) (x • wt hd0 θ, (btY θ, tP θ)) i
        = ε⁻¹ * ∑ i, wt hd0 θ i * gN hd hd0 hh (σP P) (x • wt hd0 θ, (btY θ, tP θ)) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hW2, key]
    field_simp
    ring

end step

end PolyBias

end ConservationLaws
