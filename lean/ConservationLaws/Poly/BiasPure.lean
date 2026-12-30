/-
Theorem `app-bias-thm` (Appendix E, Section `app-bias-sec`) for the pure powers `σ(z) = a z^n`,
`n ≥ 2`, networks with one input and one output: the lower bound `K ≥ D - S`, by the route of
the paper.

The induction step (`PolyBias.exists_le_lieRank_add_card_step`): by Lemma `app-bias-lem:E`
(`PolyRead.lam_targets_power` with `c = 0`) the fields `app-bias-eq:Y` have values in `E_F`
(`PolyBias.Yf_mem_EF`); their projection to `ϑ` is the gradient of the tail `G`, so they
generate a Lie algebra of dimension at least `K_G` (`PolyBias.lieRank_le_lieDim_Yf`), and
`app-bias-eq:lower` (`PolyBias.exists_le_lieRank_of_vert`) gives `K ≥ m + K_G`. With
`K_G ≥ D_G - (S - m)` this is `K ≥ D - S`. The bound for `G`, which has `m` inputs, comes from
the induction hypothesis and the reduction to one input and one output
(`layered.exists_le_lieRank_of_scalar`).

The final statement `LimitBias.exists_le_lieRank_of_widths_unified` has the statement of
`LimitBias.exists_le_lieRank_of_widths`.
-/
import ConservationLaws.Poly.BiasClaim
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Base
import ConservationLaws.LimitBias

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-! ### Counting parameters and hidden neurons -/

section count

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)

include hd hd0 in
/-- `D = d_1 + dim y`: the coordinates `θ ↦ (w, y)` are a linear isomorphism. -/
theorem finrank_param_eq :
    finrank ℝ (layered d wb).Param = finrank ℝ (Vt d) + finrank ℝ (Yt d wb) := by
  have hinj := ρ0_injective (wb := wb) hd0 hd
  have hsurj : Function.Surjective (ρ0 (wb := wb) hd0) := fun p => ⟨Φ hd0 p.1 p.2, by
    rw [ρ0_apply, wt_Φ, btY_Φ, tP_Φ hd hd0]⟩
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    ((ρ0 (wb := wb) hd0 : (layered d wb).Param →L[ℝ] Vt d × Yt d wb) :
      (layered d wb).Param →ₗ[ℝ] Vt d × Yt d wb) ⟨hinj, hsurj⟩)

include hd in
/-- `S = d_1 + S_G`: the hidden neurons are the first hidden layer and those of the tail. -/
theorem card_hidden_eq (hh : 0 < h) :
    Fintype.card (layered d wb).Hidden
      = dt d 0 + Fintype.card (layered (dt d) wb).Hidden := by
  have hdt := dt_pos (d := d) hd
  rw [Fintype.card_subtype, Fintype.card_subtype]
  set L1 : Finset (LayeredVertex d) := univ.image fun k : Fin (dt d 0) => ι d ⟨0, k⟩ with hL1
  set T : Finset (LayeredVertex d) :=
    (univ.filter fun u => (layered (dt d) wb).IsHidden u).image (ι d) with hT
  have hS : univ.filter (fun v => (layered d wb).IsHidden v) = L1 ∪ T := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hL1, hT,
      Finset.mem_image, layered.isHidden_iff hd, layered.isHidden_iff hdt]
    constructor
    · rintro ⟨h1, h2⟩
      have hv0 : v.1 ≠ 0 := fun e => by rw [e] at h1; simp at h1
      obtain ⟨u, rfl⟩ := mem_range_ι.mpr hv0
      by_cases hu : u.1.val = 0
      · left
        obtain ⟨ℓ, k⟩ := u
        have hℓ : ℓ = 0 := Fin.ext hu
        subst hℓ
        exact ⟨k, rfl⟩
      · right
        refine ⟨u, ⟨Nat.pos_of_ne_zero hu, ?_⟩, rfl⟩
        have : (ι d u).1.val = u.1.val + 1 := by simp [ι]
        omega
    · rintro (⟨k, rfl⟩ | ⟨u, ⟨h1, h2⟩, rfl⟩)
      · show 0 < ((0 : Fin (h + 1)).succ : ℕ) ∧ ((0 : Fin (h + 1)).succ : ℕ) < h + 1
        simp only [Fin.val_succ, Fin.val_zero]
        omega
      · have : (ι d u).1.val = u.1.val + 1 := by simp [ι]
        omega
  have hdisj : Disjoint L1 T := by
    rw [Finset.disjoint_left]
    rintro v hv1 hv2
    simp only [hL1, hT, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      layered.isHidden_iff hdt] at hv1 hv2
    obtain ⟨k, rfl⟩ := hv1
    obtain ⟨u, ⟨h1, -⟩, hu⟩ := hv2
    have h3 : u.1 = 0 := Fin.succ_injective _ (congrArg (fun v : LayeredVertex d => v.1) hu)
    rw [h3] at h1
    simp at h1
  rw [hS, Finset.card_union_of_disjoint hdisj, hL1, hT,
    Finset.card_image_of_injective _ ι_injective,
    Finset.card_image_of_injective _ (fun k k' e => by
      have := ι_injective e
      simpa using this)]
  simp

theorem finrank_FB (hwb : wb) : finrank ℝ (FB d wb → ℝ) = dt d 0 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => hwb),
    Fintype.card_fin]

end count

/-! ### The induction step -/

section step

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (hwb : wb)

include hd hd0 hh hwb in
/-- **Theorem `app-bias-thm`, pure powers, induction step** (proof of Theorem `app-bias-thm`,
the case `c = 0`). Let `σ(z) = a z^n`, `a ≠ 0`, `n ≥ 2`, and let `f` be the network
`(1, d_1, …, d_{h+1})` with biases, `d_{h+1} = 1`, `h ≥ 1`. If the tail `G = (d_1, …, d_{h+1})`
has a parameter with `K_G ≥ D_G - S_G`, then `f` has a parameter with `K ≥ D - S`. -/
theorem exists_le_lieRank_add_card_step (hdl : d (Fin.last (h + 1)) = 1) {a : ℝ} (ha : a ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n) (ϑ₁ : (layered (dt d) wb).Param)
    (hϑ₁ : finrank ℝ (layered (dt d) wb).Param
      ≤ ((layered (dt d) wb).family (σP (C a * X ^ n)) ∅).lieRank ϑ₁
        + Fintype.card (layered (dt d) wb).Hidden) :
    ∃ θ : (layered d wb).Param,
      finrank ℝ (layered d wb).Param
        ≤ ((layered d wb).family (σP (C a * X ^ n)) ∅).lieRank θ
          + Fintype.card (layered d wb).Hidden := by
  set P : ℝ[X] := C a * X ^ n with hPdef
  have hPn : P.natDegree = n := natDegree_C_mul_X_pow n a ha
  have hn2' : 2 ≤ P.natDegree := hPn ▸ hn2
  have hP : P = C a * X ^ P.natDegree + C 0 := by rw [hPn, C_0, add_zero]
  have hσa := analyticOnNhd_poly P
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  -- the tail is generic on a dense set
  obtain ⟨G0, hG0a, hG0, hG0le⟩ := (layered (dt d) wb).exists_analytic_le_lieRank hσa ϑ₁
  -- the open set of slow points with the Krylov condition and the nondegeneracy conditions
  set W := {y : Yt d wb | Kry hd hd0 hh P y ∧ Gne hd P y.2} with hW
  have hWo : IsOpen W := (isOpen_krylov hg).inter (isOpen_Gne hd P)
  obtain ⟨yw, hyw⟩ := PolyWitness.exists_witness (wb := wb) hd hd0 hh P hwb hn2'
  -- a point of `W` where the tail is generic and all first biases are nonzero
  set g : Yt d wb → ℝ := fun y => G0 y.2 * ∏ i : Fin (dt d 0), y.1 ⟨i, hwb⟩ with hgdef
  have hga : AnalyticOnNhd ℝ g univ := by
    intro y _
    refine ((hG0a y.2 (mem_univ _)).comp analyticAt_snd).mul ?_
    have := Finset.analyticAt_prod (𝕜 := ℝ) (A := ℝ) (c := y)
      (f := fun (i : Fin (dt d 0)) (y : Yt d wb) => y.1 ⟨i, hwb⟩) Finset.univ fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FB d wb => ℝ) ⟨i, hwb⟩).analyticAt
      _).comp analyticAt_fst
    convert this using 1
    funext z
    simp [Finset.prod_apply]
  have hg0 : g ((fun _ => 1), ϑ₁) ≠ 0 := by simp [hgdef, hG0]
  obtain ⟨y₂, hy₂W, hy₂g⟩ :=
    (dense_setOf_ne_zero_of_analytic hga hg0).inter_open_nonempty W hWo ⟨yw, hyw⟩
  have hy₂b : ∀ i : Fin (dt d 0), y₂.1 ⟨i, hwb⟩ ≠ 0 := fun i => by
    have h1 : ∏ i : Fin (dt d 0), y₂.1 ⟨i, hwb⟩ ≠ 0 := right_ne_zero_of_mul hy₂g
    exact Finset.prod_ne_zero_iff.mp h1 _ (Finset.mem_univ _)
  choose ψ hψ δ hδ hψeq using fun i => exists_contDiff_eq_inv (hy₂b i)
  set U := W ∩ {y | g y ≠ 0} ∩ {y : Yt d wb | ∀ i, |y.1 ⟨i, hwb⟩ - y₂.1 ⟨i, hwb⟩| < δ i}
    with hU
  have hUo : IsOpen U := by
    refine (hWo.inter (isOpen_ne_fun hga.continuous continuous_const)).inter ?_
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    exact (continuous_abs.comp (((continuous_apply _).comp continuous_fst).sub continuous_const))
  have hgood : ∀ y ∈ U, Frm hd hd0 hh P y ∧
      ∀ A, Yf (wb := wb) hd hh P 0 ψ A y ∈ EF hd hd0 hh P y := by
    rintro y ⟨⟨⟨hK, hG⟩, hgy⟩, hδy⟩
    refine ⟨frm_of_kry hd hd0 hh P y hK, fun A => Yf_mem_EF hd hh P hwb hd0 hn2' hP y
      (frm_of_kry hd hd0 hh P y hK) hG (fun i => ?_) A⟩
    have h1 : ∏ i : Fin (dt d 0), y.1 ⟨i, hwb⟩ ≠ 0 := right_ne_zero_of_mul hgy
    have hne : y.1 ⟨i, hwb⟩ ≠ 0 := Finset.prod_ne_zero_iff.mp h1 _ (Finset.mem_univ _)
    rw [hψeq i _ (hδy i), inv_mul_cancel₀ hne]
  have hy₂U : y₂ ∈ U := ⟨⟨hy₂W, hy₂g⟩, fun i => by simpa using hδ i⟩
  have hk : ((layered (dt d) wb).family (σP P) ∅).lieRank ϑ₁ ≤ lieDim (Yf (wb := wb) hd hh P 0 ψ) y₂ := by
    have hG2 : G0 y₂.2 ≠ 0 := left_ne_zero_of_mul hy₂g
    exact (hG0le y₂.2 hG2).trans (lieRank_le_lieDim_Yf hd hh P hwb hdl 0 hψ y₂)
  obtain ⟨θ, hθ⟩ := exists_le_lieRank_of_vert hd hd0 hh P hdl (contDiff_Yf hd hh P hwb 0 hψ) hUo
    hgood ⟨y₂, hy₂U, hk⟩
  refine ⟨θ, ?_⟩
  have e1 := finrank_param_eq (wb := wb) hd hd0
  have e2 := card_hidden_eq (wb := wb) hd hh
  have e3 : finrank ℝ (Yt d wb)
      = finrank ℝ (FB d wb → ℝ) + finrank ℝ (layered (dt d) wb).Param := Module.finrank_prod
  have e4 := finrank_FB (d := d) hwb
  have eV : finrank ℝ (Vt d) = dt d 0 := by simp [Vt]
  omega

end step

end PolyBias

namespace LimitBias

open PolySplit PolyNet PolyRead Module Polynomial
open scoped Classical

/-- **The lower bound in Theorem `app-bias-thm` for the pure powers, one input and one output**
(the statement of `LimitBias.exists_le_lieRank_of_widths`, proved by the route of Section
`app-bias-sec`: equation `app-bias-eq:lower`, Lemma `app-bias-lem:E` and the projection of the
fields `app-bias-eq:Y` to `θ`). For the architecture `d = (1, d_1, …, d_{h-1}, 1)` with biases,
`h ≥ 1`, and the activation `c z^r`, `c ≠ 0`, `r = s + 2 ≥ 2`, there is a parameter with
`K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_of_widths_unified {cc : ℝ} (hcc : cc ≠ 0) (s : ℕ) {h : ℕ}
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  have hσeq : (fun z : ℝ => cc * z ^ (s + 2)) = σP (C cc * X ^ (s + 2)) := by
    funext z; simp [σP]
  rw [hσeq]
  have hσa := analyticOnNhd_poly (C cc * X ^ (s + 2))
  have hH : PropertyH (σP (C cc * X ^ (s + 2))) 1 0 ((s + 2 : ℕ) : ℝ) := by
    have := propertyH_pow cc 0 (n := s + 2) (by omega)
    rw [← hσeq]
    simpa using this
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h1 : h = 0
    · subst h1
      refine ⟨0, ?_⟩
      rw [PolyBase.lieRank_one_layer hd _ (Polynomial.differentiable _) 0]
      omega
    · have hh' : 0 < h := Nat.pos_of_ne_zero h1
      obtain ⟨θ', hθ'⟩ := ih (by omega) (layered.sc (dt d)) (layered.sc_zero _)
        (layered.sc_last _) (layered.sc_pos (dt_pos hd))
      obtain ⟨ϑ₁, hϑ₁⟩ := layered.exists_le_lieRank_of_scalar (dt d) (dt_pos hd) hh' hσa hH
        one_ne_zero θ' hθ'
      exact PolyBias.exists_le_lieRank_add_card_step hd h0 hh' trivial hlast hcc (by omega) ϑ₁
        hϑ₁

end LimitBias

end ConservationLaws
