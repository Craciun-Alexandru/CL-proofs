/-
**Lemma TL, the algebra of the translation lift** (blueprint `polynomial-deep` §1.4;
blueprint `polynomial-heavy` §2.1).

For the translation lift `X̃_k(b, τ) = (X_k(b), φ_k(b))` (`transLift`):

* `LieSpan.lift_props`: every element `Y` of `Lie{X̃}` is smooth, does not depend on `τ`, and its
  first component `Z = Y(·, 0).1` belongs to `Lie{X}`; conversely every `Z ∈ Lie{X}` is a first
  component (`exists_lift`). So `ev_{(b,0)} Lie{X̃}` projects onto `ev_b Lie{X}`
  (`map_fst_liftEval`), and `dim ev_{(b,0)} Lie{X̃} = dim E + dim 𝒱(b)` when `X` has full rank at
  `b`, where `𝒱(b) = {η : (0, η) ∈ ev_{(b,0)} Lie{X̃}}` is the vertical space (`finrank_liftEval`).
* Cramer sections: for a frame `Ỹ_1, …, Ỹ_N` of lifted elements (first components `Z_i`) with
  `Δ = det(Z_i)` and `a_Y = adj · Z` (`coef`), the vector
  `s_Y = Δ c − Σ_i (a_Y)_i c_i` (`sec`) lies in `𝒱(b)` (`sec_mem`), and so do its derivatives
  in the directions `Z_j(b)` (`fderiv_sec_mem`), because `(0, s_Y) = Δ Y − Σ (a_Y)_i Ỹ_i` and
  `[Ỹ_j, (0, s_Y)] = (0, ds_Y · Z_j)`.
-/
import ConservationLaws.Lift.GaugeLift
import ConservationLaws.Poly.TwoScale
import ConservationLaws.FrozenLemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter
open scoped Topology ContDiff Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Type*} {X : I → E → E} {φ : I → E → F}

/-- Every vector of `ev_p Lie{B}` is the value of an element of `Lie{B}`. -/
theorem exists_lieSpan_of_mem [Nonempty I] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : I → G → G} {p x : G} (hx : x ∈ lieEval B p) : ∃ Y, LieSpan B Y ∧ Y p = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    obtain ⟨k⟩ := ‹Nonempty I›
    exact ⟨(0 : ℝ) • B k, (LieSpan.gen k).smul 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, hW, rfl⟩ := hx
    obtain ⟨W', hW', rfl⟩ := hy
    exact ⟨W + W', hW.add hW', rfl⟩
  | smul a x _ hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    exact ⟨a • W, hW.smul a, rfl⟩

theorem contDiff_transLift (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (k : I) : ContDiff ℝ ∞ (transLift X φ k) :=
  ((hX k).comp contDiff_fst).prodMk ((hφ k).comp contDiff_fst)

/-- The elements of `Lie{X̃}`: smooth, independent of `τ`, with first component in `Lie{X}`. -/
theorem _root_.ConservationLaws.LieSpan.lift_props (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    {Y : E × F → E × F} (hY : LieSpan (transLift X φ) Y) :
    ContDiff ℝ ∞ Y ∧ (∀ p q, Y p = Y (p.1, q)) ∧ LieSpan X fun v => (Y (v, 0)).1 := by
  induction hY with
  | gen k => exact ⟨contDiff_transLift hX hφ k, fun _ _ => rfl, LieSpan.gen k⟩
  | add _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.add ih₂.1, fun p q => ?_, ih₁.2.2.add ih₂.2.2⟩
    simp only [Pi.add_apply]
    rw [ih₁.2.1 p q, ih₂.2.1 p q]
  | smul c _ ih =>
    refine ⟨ih.1.const_smul c, fun p q => ?_, ih.2.2.smul c⟩
    simp only [Pi.smul_apply]
    rw [ih.2.1 p q]
  | @bracket Y Z _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.lieBracket_vectorField ih₂.1 (by simp),
      lieBracket_fstOnly_congr ih₁.1.differentiable_top ih₂.1.differentiable_top ih₁.2.1 ih₂.2.1,
      ?_⟩
    have e : (fun v => (lieBracket ℝ Y Z (v, 0)).1)
        = lieBracket ℝ (fun v => (Y (v, 0)).1) (fun v => (Z (v, 0)).1) := by
      funext v
      rw [lieBracket_fstOnly ih₁.1.differentiable_top ih₂.1.differentiable_top ih₁.2.1 ih₂.2.1
        0 (v, 0)]
    rw [e]
    exact ih₁.2.2.bracket ih₂.2.2

/-- Every element of `Lie{X}` is the first component of an element of `Lie{X̃}`. -/
theorem exists_lift (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    {Z : E → E} (hZ : LieSpan X Z) :
    ∃ Y, LieSpan (transLift X φ) Y ∧ (fun v => (Y (v, 0)).1) = Z := by
  induction hZ with
  | gen k => exact ⟨transLift X φ k, LieSpan.gen k, rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨Y, hY, rfl⟩ := ih₁
    obtain ⟨Y', hY', rfl⟩ := ih₂
    exact ⟨Y + Y', hY.add hY', rfl⟩
  | smul c _ ih =>
    obtain ⟨Y, hY, rfl⟩ := ih
    exact ⟨c • Y, hY.smul c, rfl⟩
  | bracket _ _ ih₁ ih₂ =>
    obtain ⟨Y, hY, rfl⟩ := ih₁
    obtain ⟨Y', hY', rfl⟩ := ih₂
    have h := hY.lift_props hX hφ
    have h' := hY'.lift_props hX hφ
    refine ⟨lieBracket ℝ Y Y', hY.bracket hY', funext fun v => ?_⟩
    rw [lieBracket_fstOnly h.1.differentiable_top h'.1.differentiable_top h.2.1 h'.2.1 0 (v, 0)]

/-- `S(b) = ev_{(b,0)} Lie{X̃}`. -/
noncomputable def liftEval (X : I → E → E) (φ : I → E → F) (b : E) : Submodule ℝ (E × F) :=
  lieEval (transLift X φ) (b, 0)

/-- The vertical space `𝒱(b) = {η : (0, η) ∈ S(b)}`. -/
noncomputable def vertL (X : I → E → E) (φ : I → E → F) (b : E) : Submodule ℝ F :=
  (liftEval X φ b).comap (LinearMap.inr ℝ E F)

theorem map_fst_liftEval (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (b : E) :
    (liftEval X φ b).map (LinearMap.fst ℝ E F) = lieEval X b := by
  unfold liftEval lieEval
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact ⟨_, (hY.lift_props hX hφ).2.2, rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨Y, hY, e⟩ := exists_lift hX hφ (φ := φ) hZ
    exact ⟨Y (b, 0), ⟨Y, hY, rfl⟩, by rw [← e]; rfl⟩

/-- **`dim S(b) = dim E + dim 𝒱(b)`** when `X` has full rank at `b`. -/
theorem finrank_liftEval [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) {b : E}
    (hfull : lieEval X b = ⊤) :
    finrank ℝ (liftEval X φ b) = finrank ℝ E + finrank ℝ (vertL X φ b) := by
  set S := liftEval X φ b
  let f : S →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp S.subtype
  have hrange : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_fst_liftEval hX hφ, hfull]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top] at h1
  have hker : (LinearMap.ker f).map S.subtype = (vertL X φ b).map (LinearMap.inr ℝ E F) := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, vertL,
      Submodule.map_comap_eq, LinearMap.ker_fst, inf_comm]
  have h2 : finrank ℝ (LinearMap.ker f) = finrank ℝ (vertL X φ b) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker f)]
    rw [show Submodule.map S.subtype (LinearMap.ker f)
        = (vertL X φ b).map (LinearMap.inr ℝ E F) from hker]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).symm
  omega

/-! ### Cramer sections -/

section cramer

variable [FiniteDimensional ℝ E] {N : ℕ} (b0 : Basis (Fin N) ℝ E)
  (Yf : Fin N → E × F → E × F)

/-- The first components `Z_i(b)` of the frame. -/
def Zf (i : Fin N) (b : E) : E := (Yf i (b, 0)).1

/-- The second components `c_i(b)` of the frame. -/
def cf (i : Fin N) (b : E) : F := (Yf i (b, 0)).2

/-- The matrix of the `Z_i(b)` in the basis `b0`. -/
noncomputable def Mf (b : E) : Matrix (Fin N) (Fin N) ℝ := b0.toMatrix fun i => Zf Yf i b

/-- `Δ(b) = det M(b)`. -/
noncomputable def Δf (b : E) : ℝ := (Mf b0 Yf b).det

/-- Cramer coefficients of the first component of `Y`: `Σ_i a_i Z_i = Δ Z`. -/
noncomputable def coef (Y : E × F → E × F) (b : E) : Fin N → ℝ :=
  (Mf b0 Yf b).adjugate *ᵥ ⇑(b0.repr (Y (b, 0)).1)

/-- The vertical section `s_Y = Δ c − Σ_i a_i c_i`. -/
noncomputable def sec (Y : E × F → E × F) (b : E) : F :=
  Δf b0 Yf b • (Y (b, 0)).2 - ∑ i, coef b0 Yf Y b i • cf Yf i b

theorem sum_coef_smul (Y : E × F → E × F) (b : E) :
    ∑ i, coef b0 Yf Y b i • Zf Yf i b = Δf b0 Yf b • (Y (b, 0)).1 :=
  TwoScale.sum_adjugate_mulVec_smul b0 (fun i => Zf Yf i b) _

variable {Yf}

theorem contDiff_Zf (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) (i : Fin N) : ContDiff ℝ ∞ (Zf Yf i) :=
  contDiff_fst.comp ((hYf i).comp (contDiff_id.prodMk contDiff_const))

theorem contDiff_cf (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) (i : Fin N) : ContDiff ℝ ∞ (cf Yf i) :=
  contDiff_snd.comp ((hYf i).comp (contDiff_id.prodMk contDiff_const))

theorem contDiff_Mf (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) (i j : Fin N) :
    ContDiff ℝ ∞ fun b => Mf b0 Yf b i j := by
  simp only [Mf, Basis.toMatrix_apply]
  exact (b0.coord i).toContinuousLinearMap.contDiff.comp (contDiff_Zf hYf j)

theorem contDiff_Δf (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) : ContDiff ℝ ∞ (Δf b0 Yf) :=
  TwoScale.contDiff_det (contDiff_Mf b0 hYf)

theorem contDiff_coef (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) {Y : E × F → E × F}
    (hY : ContDiff ℝ ∞ Y) (i : Fin N) : ContDiff ℝ ∞ fun b => coef b0 Yf Y b i := by
  refine TwoScale.contDiff_mulVec (M := fun b => (Mf b0 Yf b).adjugate)
    (TwoScale.contDiff_adjugate (contDiff_Mf b0 hYf)) (fun j => ?_) i
  exact (b0.coord j).toContinuousLinearMap.contDiff.comp
    (contDiff_fst.comp (hY.comp (contDiff_id.prodMk contDiff_const)))

theorem contDiff_sec (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) {Y : E × F → E × F}
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (sec b0 Yf Y) :=
  ((contDiff_Δf b0 hYf).smul (contDiff_snd.comp (hY.comp (contDiff_id.prodMk contDiff_const)))).sub
    (ContDiff.sum fun i _ => (contDiff_coef b0 hYf hY i).smul (contDiff_cf hYf i))

variable (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) [Nonempty I]
  (hYf : ∀ i, LieSpan (transLift X φ) (Yf i))
include hX hφ hYf

/-- The field `W_Y = Δ Y − Σ_i a_i Ỹ_i = (0, s_Y)`, a smooth combination of elements of
`Lie{X̃}`. -/
theorem locSpan_W {Y : E × F → E × F} (hY : LieSpan (transLift X φ) Y) :
    LocSpan (transLift X φ) univ fun q => (0, sec b0 Yf Y q.1) := by
  have hYs := hY.lift_props hX hφ
  have hYfs := fun i => (hYf i).lift_props hX hφ
  have hfr : ∀ i, ContDiff ℝ ∞ (Yf i) := fun i => (hYfs i).1
  refine .add (Y₁ := fun q => Δf b0 Yf q.1 • Y q)
    (.of ((contDiff_Δf b0 hfr).comp contDiff_fst).contDiffOn hY fun _ _ => rfl)
    (TwoScale.locSpan_sum (Y := fun q => ∑ i, (-coef b0 Yf Y q.1 i) • Yf i q) Finset.univ
      (fun i => ((contDiff_coef b0 hfr hYs.1 i).comp contDiff_fst).neg.contDiffOn) hYf
      fun _ _ => rfl) fun q _ => ?_
  have e1 : Y q = ((Y (q.1, 0)).1, (Y (q.1, 0)).2) := hYs.2.1 q 0
  have e2 : ∀ i, Yf i q = (Zf Yf i q.1, cf Yf i q.1) := fun i => (hYfs i).2.1 q 0
  simp only [e2]
  rw [e1]
  rw [Prod.ext_iff]
  constructor
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    simp only [neg_smul, Finset.sum_neg_distrib, sum_coef_smul]
    simp
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    simp only [sec, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- **The sections `s_Y` are vertical.** -/
theorem sec_mem {Y : E × F → E × F} (hY : LieSpan (transLift X φ) Y) (b : E) :
    sec b0 Yf Y b ∈ vertL X φ b :=
  (locSpan_W b0 hX hφ hYf hY).mem_lieEval (p := (b, 0)) (mem_univ _)

/-- **The derivatives of `s_Y` in the frame directions are vertical.** -/
theorem fderiv_sec_mem {Y : E × F → E × F} (hY : LieSpan (transLift X φ) Y) (b : E)
    (j : Fin N) : fderiv ℝ (sec b0 Yf Y) b (Zf Yf j b) ∈ vertL X φ b := by
  have hYfs := fun i => (hYf i).lift_props hX hφ
  have hfr : ∀ i, ContDiff ℝ ∞ (Yf i) := fun i => (hYfs i).1
  have hs := contDiff_sec b0 hfr (hY.lift_props hX hφ).1
  have hW := locSpan_W b0 hX hφ hYf hY
  have hYj : LocSpan (transLift X φ) univ (Yf j) :=
    .of (ψ := fun _ => 1) contDiffOn_const (hYf j) fun _ _ => by simp
  have hbr := (hYj.bracket (fun k => contDiff_transLift hX hφ k) isOpen_univ hW).mem_lieEval
    (p := (b, 0)) (mem_univ _)
  have eYj : Yf j = fun q : E × F => (Zf Yf j q.1, (fun q : E × F => cf Yf j q.1) q) :=
    funext fun q => (hYfs j).2.1 q 0
  have eW : (fun q : E × F => ((0 : E), sec b0 Yf Y q.1))
      = fun q : E × F => ((fun _ : E => (0 : E)) q.1, (fun q : E × F => sec b0 Yf Y q.1) q) :=
    rfl
  have key : ∀ {g : E → F}, Differentiable ℝ g → ∀ (p w : E × F),
      fderiv ℝ (fun q : E × F => g q.1) p w = fderiv ℝ g p.1 w.1 := by
    intro g hg p w
    have := ((hg p.1).hasFDerivAt.comp p hasFDerivAt_fst).fderiv
    have e : (g ∘ fun q : E × F => q.1) = fun q : E × F => g q.1 := rfl
    rw [e] at this
    rw [this]
    rfl
  rw [eYj, eW, lieBracket_prod (A := Zf Yf j) (B := fun _ : E => (0 : E))
    (P := fun q : E × F => cf Yf j q.1) (Q := fun q : E × F => sec b0 Yf Y q.1)
    (contDiff_Zf hfr j).differentiable_top
    (differentiable_const _) ((contDiff_cf hfr j).differentiable_top.comp differentiable_fst)
    (hs.differentiable_top.comp differentiable_fst), key hs.differentiable_top,
    key (contDiff_cf hfr j).differentiable_top] at hbr
  simp only [map_zero, sub_zero] at hbr
  have hz : lieBracket ℝ (Zf Yf j) (fun _ : E => (0 : E)) = 0 := lieBracket_zero_right
  rw [hz, Pi.zero_apply] at hbr
  exact hbr

end cramer

end LiftTL

end ConservationLaws
