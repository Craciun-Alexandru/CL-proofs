/-
**Frames of the vertical space and propagation along a level set** (for Lemma `app-m-lem:forms`,
Appendix D).

Let `X̃_k(b, τ) = (X_k(b), ψ_k(b))` be the translation lift (`transLift`) on `E × F`, let
`S(b) = ev_{(b,0)} Lie{X̃}` (`liftEval`) and `𝒱(b) = {η : (0, η) ∈ S(b)}` (`vertL`).

* `finrank_liftEval_eq_add`: `dim S(b) = dim ev_b Lie{X} + dim 𝒱(b)`.
* `exists_vertL_frame` (local frames at constant rank): if `dim ev_b Lie{X}` and `dim S(b)` are
  constant near `b₀`, there are smooth sections `s_1, …, s_d` (`d = dim 𝒱(b₀)`) which form a
  basis of `𝒱(b)` for `b` near `b₀`, whose derivatives in the directions of `ev_b Lie{X}` lie in
  `𝒱(b)`, and such that each `(0, s_j)` is near `b₀` a combination of elements of `Lie{X̃}` with
  smooth coefficients. The sections are Cramer sections: if `Ỹ_1, …, Ỹ_k` are elements of
  `Lie{X̃}` whose first components `Z_i` form a basis of `ev_{b₀} Lie{X}`, and `Ỹ'_j` has the
  value `(0, f_j)` at `(b₀, 0)`, then `s_j = Δ c'_j − Σ_i a_{ji} c_i`, where `Δ` and `a_{ji}` are
  the determinant and the Cramer coefficients of the first component `Z'_j` of `Ỹ'_j` with
  respect to the `Z_i`.
* `exists_forall_eq_sum_smul` and `exists_contDiff_eventually_eq_sum_smul` (all forms): if moreover
  `𝒱(b₀) = F`, then every `(0, φ)` is near `b₀` a combination of values of elements of `Lie{X̃}`,
  with coefficients smooth near `b₀` (respectively smooth everywhere).
* `eventually_forall_vertL_eq_zero` (propagation): if `ev_b Lie{X} = ker dΛ(b)` near `b₀` for a
  smooth submersion `Λ`, and `dim S(b)` is constant near `b₀`, then a linear form which vanishes
  on `𝒱(b₀)` vanishes on `𝒱(b)` for every `b` near `b₀` with `Λ(b) = Λ(b₀)`. The level set is
  straightened by the inverse function theorem, and the frame is transported to the linear slice,
  where the Gronwall argument of `eventually_forall_mem_eq_zero` applies.
-/
import ConservationLaws.Lift.TLBasic
import ConservationLaws.Lift.ConstSub
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter
open scoped Topology ContDiff Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Type*} {X : I → E → E} {ψ : I → E → F}

/-- **`dim S(b) = dim ev_b Lie{X} + dim 𝒱(b)`.** -/
theorem finrank_liftEval_eq_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) (b : E) :
    finrank ℝ (liftEval X ψ b) = lieDim X b + finrank ℝ (vertL X ψ b) := by
  set S := liftEval X ψ b
  let f : S →ₗ[ℝ] E := (LinearMap.fst ℝ E F).comp S.subtype
  have hrange : LinearMap.range f = lieEval X b := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_fst_liftEval hX hψ]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at h1
  have hker : (LinearMap.ker f).map S.subtype = (vertL X ψ b).map (LinearMap.inr ℝ E F) := by
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, vertL,
      Submodule.map_comap_eq, LinearMap.ker_fst, inf_comm]
  have h2 : finrank ℝ (LinearMap.ker f) = finrank ℝ (vertL X ψ b) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker f)]
    rw [show Submodule.map S.subtype (LinearMap.ker f)
        = (vertL X ψ b).map (LinearMap.inr ℝ E F) from hker]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).symm
  unfold lieDim
  omega

/-! ### Cramer's rule for a family and a linear map to `ℝ^r` -/

section frameMat

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}

/-- The matrix `(μ(u_i))_l` of a family `u_1, …, u_r` under a linear map `μ : V → ℝ^r`. -/
def frameMat (μ : V →ₗ[ℝ] (Fin r → ℝ)) (u : Fin r → V) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun l i => μ (u i) l

theorem map_sum_smul_eq_frameMat_mulVec (μ : V →ₗ[ℝ] (Fin r → ℝ)) (u : Fin r → V)
    (c : Fin r → ℝ) : μ (∑ i, c i • u i) = frameMat μ u *ᵥ c := by
  funext l
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, frameMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Cramer's rule**: for `w` in the span of the `u_i`,
`Σ_i (adj M · μ(w))_i u_i = det M • w`, where `M = (μ(u_i))_l`. -/
theorem sum_adjugate_smul_of_mem_span (μ : V →ₗ[ℝ] (Fin r → ℝ)) (u : Fin r → V) {w : V}
    (hw : w ∈ Submodule.span ℝ (range u)) :
    ∑ i, ((frameMat μ u).adjugate *ᵥ μ w) i • u i = (frameMat μ u).det • w := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [map_sum_smul_eq_frameMat_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

theorem linearIndependent_of_det_frameMat_ne_zero (μ : V →ₗ[ℝ] (Fin r → ℝ)) (u : Fin r → V)
    (h : (frameMat μ u).det ≠ 0) : LinearIndependent ℝ u := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have h1 : (frameMat μ u).adjugate *ᵥ (frameMat μ u *ᵥ c) = (frameMat μ u).det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← map_sum_smul_eq_frameMat_mulVec, hc, map_zero, Matrix.mulVec_zero] at h1
  have := congr_fun h1 i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this.symm).resolve_left h

end frameMat

theorem contDiff_frameMat {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : ℕ}
    (μ : V →ₗ[ℝ] (Fin r → ℝ)) {u : Fin r → G → V} (hu : ∀ i, ContDiff ℝ ∞ (u i)) (l i : Fin r) :
    ContDiff ℝ ∞ fun y => frameMat μ (fun i => u i y) l i :=
  TwoScale.contDiff_linearMap_comp ((LinearMap.proj l).comp μ) (hu i)

/-! ### Cramer sections of the vertical space -/

section sections

variable [FiniteDimensional ℝ E] {k d : ℕ} (μ : E →ₗ[ℝ] (Fin k → ℝ))
  (Yb : Fin k → E × F → E × F) (Yv : Fin d → E × F → E × F)

/-- The matrix of the first components `Z_i(b)` of the `Yb i` under `μ`. -/
noncomputable def baseMat (b : E) : Matrix (Fin k) (Fin k) ℝ :=
  frameMat μ fun i => Zf Yb i b

/-- The Cramer coefficients of the first component of `Yv j` with respect to the `Z_i`. -/
noncomputable def vcoef (j : Fin d) (b : E) : Fin k → ℝ :=
  (baseMat μ Yb b).adjugate *ᵥ μ (Zf Yv j b)

/-- The first component `Δ Z'_j − Σ_i a_{ji} Z_i`; it vanishes where `Δ ≠ 0` and the rank of
`X` is `k`. -/
noncomputable def vbase (j : Fin d) (b : E) : E :=
  (baseMat μ Yb b).det • Zf Yv j b - ∑ i, vcoef μ Yb Yv j b i • Zf Yb i b

/-- The vertical section `s_j = Δ c'_j − Σ_i a_{ji} c_i`. -/
noncomputable def vsec (j : Fin d) (b : E) : F :=
  (baseMat μ Yb b).det • cf Yv j b - ∑ i, vcoef μ Yb Yv j b i • cf Yb i b

variable {Yb Yv}

theorem contDiff_det_baseMat (hYb : ∀ i, ContDiff ℝ ∞ (Yb i)) :
    ContDiff ℝ ∞ fun b => (baseMat μ Yb b).det :=
  TwoScale.contDiff_det fun l i => contDiff_frameMat μ (contDiff_Zf hYb) l i

theorem contDiff_vcoef (hYb : ∀ i, ContDiff ℝ ∞ (Yb i)) (hYv : ∀ j, ContDiff ℝ ∞ (Yv j))
    (j : Fin d) (i : Fin k) : ContDiff ℝ ∞ fun b => vcoef μ Yb Yv j b i :=
  TwoScale.contDiff_mulVec (M := fun b => (baseMat μ Yb b).adjugate)
    (TwoScale.contDiff_adjugate fun l i => contDiff_frameMat μ (contDiff_Zf hYb) l i)
    (fun l => TwoScale.contDiff_linearMap_comp ((LinearMap.proj l).comp μ) (contDiff_Zf hYv j)) i

theorem contDiff_vbase (hYb : ∀ i, ContDiff ℝ ∞ (Yb i)) (hYv : ∀ j, ContDiff ℝ ∞ (Yv j))
    (j : Fin d) : ContDiff ℝ ∞ (vbase μ Yb Yv j) :=
  ((contDiff_det_baseMat μ hYb).smul (contDiff_Zf hYv j)).sub
    (ContDiff.sum fun i _ => (contDiff_vcoef μ hYb hYv j i).smul (contDiff_Zf hYb i))

theorem contDiff_vsec (hYb : ∀ i, ContDiff ℝ ∞ (Yb i)) (hYv : ∀ j, ContDiff ℝ ∞ (Yv j))
    (j : Fin d) : ContDiff ℝ ∞ (vsec μ Yb Yv j) :=
  ((contDiff_det_baseMat μ hYb).smul (contDiff_cf hYv j)).sub
    (ContDiff.sum fun i _ => (contDiff_vcoef μ hYb hYv j i).smul (contDiff_cf hYb i))

variable (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) [Nonempty I]
  (hYb : ∀ i, LieSpan (transLift X ψ) (Yb i)) (hYv : ∀ j, LieSpan (transLift X ψ) (Yv j))
include hX hψ hYb hYv

/-- The value of `Δ Ỹ'_j − Σ_i a_{ji} Ỹ_i` at `(b, τ)`. -/
theorem vbase_vsec_eq (j : Fin d) (q : E × F) :
    (vbase μ Yb Yv j q.1, vsec μ Yb Yv j q.1)
      = (baseMat μ Yb q.1).det • Yv j q - ∑ i, vcoef μ Yb Yv j q.1 i • Yb i q := by
  have e1 : Yv j q = (Zf Yv j q.1, cf Yv j q.1) := ((hYv j).lift_props hX hψ).2.1 q 0
  have e2 : ∀ i, Yb i q = (Zf Yb i q.1, cf Yb i q.1) := fun i =>
    ((hYb i).lift_props hX hψ).2.1 q 0
  simp only [e2, e1]
  ext
  · simp [vbase, Prod.fst_sum]
  · simp [vsec, Prod.snd_sum]

/-- The field `(b, τ) ↦ (vbase(b), s_j(b))` is a smooth combination of elements of `Lie{X̃}`. -/
theorem locSpan_vfield (j : Fin d) :
    LocSpan (transLift X ψ) univ fun q => (vbase μ Yb Yv j q.1, vsec μ Yb Yv j q.1) := by
  have hfb : ∀ i, ContDiff ℝ ∞ (Yb i) := fun i => ((hYb i).lift_props hX hψ).1
  have hfv : ∀ j, ContDiff ℝ ∞ (Yv j) := fun j => ((hYv j).lift_props hX hψ).1
  refine .add (Y₁ := fun q => (baseMat μ Yb q.1).det • Yv j q)
    (.of ((contDiff_det_baseMat μ hfb).comp contDiff_fst).contDiffOn (hYv j) fun _ _ => rfl)
    (TwoScale.locSpan_sum (Y := fun q => ∑ i, (-vcoef μ Yb Yv j q.1 i) • Yb i q) Finset.univ
      (fun i => ((contDiff_vcoef μ hfb hfv j i).comp contDiff_fst).neg.contDiffOn) hYb
      fun _ _ => rfl) fun q _ => ?_
  rw [vbase_vsec_eq μ hX hψ hYb hYv j q]
  simp only [neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Where `Δ ≠ 0` and `dim ev_b Lie{X} ≤ k`, the first component `vbase` vanishes. -/
theorem vbase_eq_zero {b : E} (hΔ : (baseMat μ Yb b).det ≠ 0) (hdim : lieDim X b ≤ k)
    (j : Fin d) : vbase μ Yb Yv j b = 0 := by
  have hli := linearIndependent_of_det_frameMat_ne_zero μ (fun i => Zf Yb i b) hΔ
  have hle : Submodule.span ℝ (range fun i => Zf Yb i b) ≤ lieEval X b := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ((hYb i).lift_props hX hψ).2.2.mem_lieEval b
  have heq : Submodule.span ℝ (range fun i => Zf Yb i b) = lieEval X b :=
    Submodule.eq_of_le_of_finrank_le hle (by
      rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hdim)
  have hmem : Zf Yv j b ∈ Submodule.span ℝ (range fun i => Zf Yb i b) :=
    heq ▸ ((hYv j).lift_props hX hψ).2.2.mem_lieEval b
  rw [vbase, vcoef, baseMat, sum_adjugate_smul_of_mem_span μ _ hmem, sub_self]

/-- Where `vbase` vanishes, `s_j` is vertical. -/
theorem vsec_mem {b : E} {j : Fin d} (hz : vbase μ Yb Yv j b = 0) :
    vsec μ Yb Yv j b ∈ vertL X ψ b := by
  have h := (locSpan_vfield μ hX hψ hYb hYv j).mem_lieEval (p := (b, 0)) (mem_univ _)
  simp only [hz] at h
  exact h

/-- Where `vbase` vanishes near `b`, the derivative of `s_j` in the direction of the first
component of an element of `Lie{X̃}` is vertical: the bracket of this element with the field
`(vbase, s_j)` is `(0, ds_j · Z)` at `(b, 0)`. -/
theorem fderiv_vsec_mem {b : E} {j : Fin d} (hz : ∀ᶠ b' in 𝓝 b, vbase μ Yb Yv j b' = 0)
    {W : E × F → E × F} (hW : LieSpan (transLift X ψ) W) :
    fderiv ℝ (vsec μ Yb Yv j) b (W (b, 0)).1 ∈ vertL X ψ b := by
  have hfb : ∀ i, ContDiff ℝ ∞ (Yb i) := fun i => ((hYb i).lift_props hX hψ).1
  have hfv : ∀ j, ContDiff ℝ ∞ (Yv j) := fun j => ((hYv j).lift_props hX hψ).1
  have hWs := hW.lift_props hX hψ
  have hV := locSpan_vfield μ hX hψ hYb hYv j
  have hWl : LocSpan (transLift X ψ) univ W :=
    .of (ψ := fun _ => 1) contDiffOn_const hW fun _ _ => by simp
  have hbr := (hWl.bracket (fun k => contDiff_transLift hX hψ k) isOpen_univ hV).mem_lieEval
    (p := (b, 0)) (mem_univ _)
  have hVd : Differentiable ℝ fun q : E × F => (vbase μ Yb Yv j q.1, vsec μ Yb Yv j q.1) :=
    (((contDiff_vbase μ hfb hfv j).comp contDiff_fst).prodMk
      ((contDiff_vsec μ hfb hfv j).comp contDiff_fst)).differentiable_top
  rw [lieBracket_fstOnly hWs.1.differentiable_top hVd hWs.2.1 (fun _ _ => rfl) 0 (b, 0)] at hbr
  have h0 : vbase μ Yb Yv j b = 0 := hz.self_of_nhds
  have hd0 : fderiv ℝ (vbase μ Yb Yv j) b = 0 := by
    have hz' : vbase μ Yb Yv j =ᶠ[𝓝 b] fun _ => (0 : E) := hz
    rw [hz'.fderiv_eq]
    exact fderiv_const_apply _
  have e1 : lieBracket ℝ (fun v => (W (v, 0)).1) (vbase μ Yb Yv j) b = 0 := by
    simp [lieBracket_eq, hd0, h0]
  simp only [e1, h0, map_zero, sub_zero] at hbr
  exact hbr

/-- The derivatives of `s_j` in the directions of `ev_b Lie{X}` are vertical. -/
theorem fderiv_vsec_mem_of_mem_lieEval {b : E} {j : Fin d}
    (hz : ∀ᶠ b' in 𝓝 b, vbase μ Yb Yv j b' = 0) {v : E} (hv : v ∈ lieEval X b) :
    fderiv ℝ (vsec μ Yb Yv j) b v ∈ vertL X ψ b := by
  rw [← map_fst_liftEval hX hψ (φ := ψ)] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    exact fderiv_vsec_mem μ hX hψ hYb hYv hz hW
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [LinearMap.fst_apply, map_add] at hx hy ⊢
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    simp only [LinearMap.fst_apply, map_smul] at hx ⊢
    exact Submodule.smul_mem _ a hx

end sections

/-! ### Local frames at constant rank -/

/-- **Local frames of the vertical space at constant rank.** If `dim ev_b Lie{X}` and
`dim S(b)` are constant near `b₀`, there are an open `U ∋ b₀` and smooth sections
`s_1, …, s_d`, `d = dim 𝒱(b₀)`, which form a basis of `𝒱(b)` for `b ∈ U`, whose derivatives
in the directions of `ev_b Lie{X}` lie in `𝒱(b)`, and such that on `U` each `(0, s_j)` is a
combination of the values of finitely many elements of `Lie{X̃}` with smooth coefficients. -/
theorem exists_vertL_frame [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty I]
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) {b₀ : E}
    (hrk : ∀ᶠ b in 𝓝 b₀, lieDim X b = lieDim X b₀)
    (hrk' : ∀ᶠ b in 𝓝 b₀, finrank ℝ (liftEval X ψ b) = finrank ℝ (liftEval X ψ b₀)) :
    ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧
      ∃ s : Fin (finrank ℝ (vertL X ψ b₀)) → E → F, (∀ j, ContDiff ℝ ∞ (s j)) ∧
        (∀ b ∈ U, LinearIndependent ℝ (fun j => s j b) ∧
          Submodule.span ℝ (range fun j => s j b) = vertL X ψ b) ∧
        (∀ b ∈ U, ∀ v ∈ lieEval X b, ∀ j, fderiv ℝ (s j) b v ∈ vertL X ψ b) ∧
        ∃ (M : ℕ) (Y : Fin M → E × F → E × F)
          (c : Fin (finrank ℝ (vertL X ψ b₀)) → Fin M → E → ℝ),
          (∀ a, LieSpan (transLift X ψ) (Y a)) ∧ (∀ j a, ContDiff ℝ ∞ (c j a)) ∧
          ∀ b ∈ U, ∀ j, ((0 : E), s j b) = ∑ a, c j a b • Y a (b, 0) := by
  classical
  -- a basis of `ev_{b₀} Lie{X}` made of first components of elements of `Lie{X̃}`
  let eB := Module.finBasis ℝ (lieEval X b₀)
  choose Zb hZb hZbv using fun i => exists_lieSpan_of_mem (B := X) (p := b₀) (eB i).2
  choose Yb hYb hYbe using fun i => exists_lift hX hψ (φ := ψ) (hZb i)
  -- elements of `Lie{X̃}` with values `(0, f_j)`, `f` a basis of `𝒱(b₀)`
  let eV := Module.finBasis ℝ (vertL X ψ b₀)
  have hV : ∀ j, ((0 : E), (eV j : F)) ∈ lieEval (transLift X ψ) (b₀, 0) := fun j => (eV j).2
  choose Yv hYv hYve using fun j => exists_lieSpan_of_mem (hV j)
  have hfb : ∀ i, ContDiff ℝ ∞ (Yb i) := fun i => ((hYb i).lift_props hX hψ).1
  have hfv : ∀ j, ContDiff ℝ ∞ (Yv j) := fun j => ((hYv j).lift_props hX hψ).1
  have hZf : ∀ i b, Zf Yb i b = Zb i b := fun i b => congr_fun (hYbe i) b
  -- the dual map `μ` and `Δ(b₀) = 1`
  have hZli : LinearIndependent ℝ fun i => Zb i b₀ := by
    have := eB.linearIndependent.map' _ (Submodule.ker_subtype (lieEval X b₀))
    convert this using 1
    funext i
    exact hZbv i
  obtain ⟨μ, hμ⟩ := TwoScale.exists_dual_of_linearIndependent hZli
  have hM0 : baseMat μ Yb b₀ = 1 := by
    ext l i
    simp only [baseMat, frameMat, Matrix.of_apply, hZf, hμ, Pi.single_apply, Matrix.one_apply]
  have hΔ0 : (baseMat μ Yb b₀).det = 1 := by rw [hM0, Matrix.det_one]
  -- the sections at `b₀`
  have hZv0 : ∀ j, Zf Yv j b₀ = 0 := fun j => by simp [Zf, hYve]
  have hs0 : ∀ j, vsec μ Yb Yv j b₀ = eV j := fun j => by
    simp [vsec, vcoef, hZv0, hΔ0, cf, hYve]
  have hli0 : LinearIndependent ℝ fun j => vsec μ Yb Yv j b₀ := by
    have := eV.linearIndependent.map' _ (Submodule.ker_subtype (vertL X ψ b₀))
    convert this using 1
    funext j
    exact hs0 j
  have hsd : ∀ j, ContDiff ℝ ∞ (vsec μ Yb Yv j) := contDiff_vsec μ hfb hfv
  have hliev : ∀ᶠ b in 𝓝 b₀, LinearIndependent ℝ fun j => vsec μ Yb Yv j b :=
    ((continuous_pi fun j => (hsd j).continuous).tendsto b₀).eventually hli0.eventually
  have hΔev : ∀ᶠ b in 𝓝 b₀, (baseMat μ Yb b).det ≠ 0 :=
    (contDiff_det_baseMat μ hfb).continuous.continuousAt.eventually_ne (by rw [hΔ0]; simp)
  obtain ⟨U, hUsub, hUo, hb₀U⟩ := eventually_nhds_iff.mp (hrk.and (hrk'.and (hliev.and hΔev)))
  have hz : ∀ b ∈ U, ∀ j, vbase μ Yb Yv j b = 0 := fun b hb j =>
    vbase_eq_zero μ hX hψ hYb hYv (hUsub b hb).2.2.2 (le_of_eq (hUsub b hb).1) j
  have hzev : ∀ b ∈ U, ∀ j, ∀ᶠ b' in 𝓝 b, vbase μ Yb Yv j b' = 0 := fun b hb j =>
    Filter.eventually_of_mem (hUo.mem_nhds hb) fun b' hb' => hz b' hb' j
  -- the combination, reindexed from `Fin k ⊕ Fin d`
  let e := Fintype.equivFin (Fin (finrank ℝ (lieEval X b₀)) ⊕ Fin (finrank ℝ (vertL X ψ b₀)))
  let Y : Fin (Fintype.card _) → E × F → E × F := fun a => Sum.elim Yb Yv (e.symm a)
  let c₀ : Fin (finrank ℝ (vertL X ψ b₀)) → (Fin (finrank ℝ (lieEval X b₀)) ⊕
      Fin (finrank ℝ (vertL X ψ b₀))) → E → ℝ := fun j =>
    Sum.elim (fun i b => -vcoef μ Yb Yv j b i)
      fun j' b => if j' = j then (baseMat μ Yb b).det else 0
  refine ⟨U, hUo, hb₀U, vsec μ Yb Yv, hsd, fun b hb => ⟨(hUsub b hb).2.2.1, ?_⟩,
    fun b hb v hv j => fderiv_vsec_mem_of_mem_lieEval μ hX hψ hYb hYv (hzev b hb j) hv,
    _, Y, fun j a => c₀ j (e.symm a), fun a => ?_, fun j a => ?_, fun b hb j => ?_⟩
  · -- the sections span `𝒱(b)`
    have hli := (hUsub b hb).2.2.1
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact vsec_mem μ hX hψ hYb hYv (hz b hb j)
    · rw [finrank_span_eq_card hli, Fintype.card_fin]
      have e1 := finrank_liftEval_eq_add hX hψ b
      have e2 := finrank_liftEval_eq_add hX hψ b₀
      have e3 := (hUsub b hb).1
      have e4 := (hUsub b hb).2.1
      omega
  · show LieSpan _ (Sum.elim Yb Yv (e.symm a))
    rcases e.symm a with i | j
    exacts [hYb i, hYv j]
  · show ContDiff ℝ ∞ (c₀ j (e.symm a))
    rcases e.symm a with i | j'
    · exact (contDiff_vcoef μ hfb hfv j i).neg
    · by_cases h : j' = j
      · simp only [c₀, Sum.elim_inr, h, ite_true]
        exact contDiff_det_baseMat μ hfb
      · simp only [c₀, Sum.elim_inr, h, ite_false]
        exact contDiff_const
  · have h1 := vbase_vsec_eq μ hX hψ hYb hYv j (b, 0)
    rw [hz b hb j] at h1
    rw [h1, e.symm.sum_comp (fun x => c₀ j x b • Sum.elim Yb Yv x (b, 0)),
      Fintype.sum_sum_type]
    simp [c₀, sub_eq_add_neg, add_comm]

/-! ### All forms -/

section forms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty I]

/-- If `𝒱(b₀) = F` and the ranks are constant near `b₀`, then `𝒱(b) = F` near `b₀`. -/
theorem eventually_vertL_eq_top (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    {b₀ : E} (hrk : ∀ᶠ b in 𝓝 b₀, lieDim X b = lieDim X b₀)
    (hrk' : ∀ᶠ b in 𝓝 b₀, finrank ℝ (liftEval X ψ b) = finrank ℝ (liftEval X ψ b₀))
    (htop : vertL X ψ b₀ = ⊤) : ∀ᶠ b in 𝓝 b₀, vertL X ψ b = ⊤ := by
  filter_upwards [hrk, hrk'] with b h1 h2
  refine Submodule.eq_top_of_finrank_eq ?_
  have e1 := finrank_liftEval_eq_add hX hψ b
  have e2 := finrank_liftEval_eq_add hX hψ b₀
  rw [htop, finrank_top] at e2
  omega

/-- A function which is smooth on an open set `U`, multiplied by a smooth function whose
topological support lies in `U`, is smooth. -/
private theorem contDiff_mul_of_tsupport_subset {χ g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hg : ContDiffOn ℝ ∞ g U) (hsupp : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ fun b => χ b * g b := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
  · have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hsupp h)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h0.mono fun y hy => by simp [hy])

/-- **All forms.** If the ranks are constant near `b₀` and `𝒱(b₀) = F`, then for every
`φ ∈ F` the vector `(0, φ)` is, near `b₀`, a combination of the values at `(b, 0)` of finitely
many elements of `Lie{X̃}`, with coefficients which are smooth near `b₀`. -/
theorem exists_forall_eq_sum_smul (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) {b₀ : E} (hrk : ∀ᶠ b in 𝓝 b₀, lieDim X b = lieDim X b₀)
    (hrk' : ∀ᶠ b in 𝓝 b₀, finrank ℝ (liftEval X ψ b) = finrank ℝ (liftEval X ψ b₀))
    (htop : vertL X ψ b₀ = ⊤) (φ : F) :
    ∃ (N : ℕ) (Y : Fin N → E × F → E × F) (U : Set E) (c : Fin N → E → ℝ),
      (∀ a, LieSpan (transLift X ψ) (Y a)) ∧ IsOpen U ∧ b₀ ∈ U ∧
      (∀ a, ContDiffOn ℝ ∞ (c a) U) ∧ ∀ b ∈ U, ∑ a, c a b • Y a (b, 0) = ((0 : E), φ) := by
  classical
  obtain ⟨U, hUo, hb₀U, s, hs, hbasis, -, M, Y, c, hY, hc, hcomb⟩ :=
    exists_vertL_frame hX hψ hrk hrk'
  have htopU : ∀ b ∈ U, φ ∈ Submodule.span ℝ (range fun j => s j b) := by
    intro b hb
    have hV : vertL X ψ b = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [← (hbasis b hb).2, finrank_span_eq_card (hbasis b hb).1, Fintype.card_fin, htop,
        finrank_top])
    rw [(hbasis b hb).2, hV]
    exact Submodule.mem_top
  -- Cramer coefficients of `φ` in the frame `s`
  obtain ⟨μ, hμ⟩ := TwoScale.exists_dual_of_linearIndependent (hbasis b₀ hb₀U).1
  set G : E → Matrix _ _ ℝ := fun b => frameMat μ fun j => s j b with hG
  have hGs : ∀ l j, ContDiff ℝ ∞ fun b => G b l j := contDiff_frameMat μ hs
  have hG0 : (G b₀).det = 1 := by
    have : G b₀ = 1 := by
      ext l j
      simp only [hG, frameMat, Matrix.of_apply, hμ, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
  set U' := U ∩ {b | (G b).det ≠ 0} with hU'
  have hU'o : IsOpen U' :=
    hUo.inter (isOpen_ne_fun (TwoScale.contDiff_det hGs).continuous continuous_const)
  set γ : _ → E → ℝ := fun j b => ((G b).det)⁻¹ * ((G b).adjugate *ᵥ μ φ) j with hγ
  have hγs : ∀ j, ContDiffOn ℝ ∞ (γ j) U' := fun j =>
    ((TwoScale.contDiff_det hGs).contDiffOn.inv fun b (hb : b ∈ U') => hb.2).mul
      (TwoScale.contDiff_mulVec (M := fun b => (G b).adjugate) (u := fun _ => μ φ)
        (TwoScale.contDiff_adjugate hGs) (fun _ => contDiff_const) j).contDiffOn
  refine ⟨M, Y, U', fun a b => ∑ j, γ j b * c j a b, hY, hU'o,
    ⟨hb₀U, show (G b₀).det ≠ 0 by rw [hG0]; exact one_ne_zero⟩,
    fun a => ContDiffOn.sum fun j _ => (hγs j).mul (hc j a).contDiffOn, fun b hb => ?_⟩
  have hφ : φ = ∑ j, γ j b • s j b := by
    have h := sum_adjugate_smul_of_mem_span μ (fun j => s j b) (htopU b hb.1)
    simp only [hγ, mul_smul, ← Finset.smul_sum]
    rw [h, smul_smul, inv_mul_cancel₀ hb.2, one_smul]
  have h0 : ((0 : E), φ) = ∑ j, γ j b • ((0 : E), s j b) := by
    conv_lhs => rw [hφ]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h0]
  simp only [hcomb b hb.1, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- **All forms, with globally smooth coefficients.** As `exists_forall_eq_sum_smul`, but the
coefficients are smooth on `E` (they are multiplied by a smooth bump function which is `1` near
`b₀`), and the identity holds near `b₀`. -/
theorem exists_contDiff_eventually_eq_sum_smul (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) {b₀ : E} (hrk : ∀ᶠ b in 𝓝 b₀, lieDim X b = lieDim X b₀)
    (hrk' : ∀ᶠ b in 𝓝 b₀, finrank ℝ (liftEval X ψ b) = finrank ℝ (liftEval X ψ b₀))
    (htop : vertL X ψ b₀ = ⊤) (φ : F) :
    ∃ (N : ℕ) (Y : Fin N → E × F → E × F) (c : Fin N → E → ℝ),
      (∀ a, LieSpan (transLift X ψ) (Y a)) ∧ (∀ a, ContDiff ℝ ∞ (c a)) ∧
      ∀ᶠ b in 𝓝 b₀, ∑ a, c a b • Y a (b, 0) = ((0 : E), φ) := by
  obtain ⟨N, Y, U, c, hY, hUo, hb₀U, hc, hsum⟩ :=
    exists_forall_eq_sum_smul hX hψ hrk hrk' htop φ
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo b₀ hb₀U
  let χ : ContDiffBump b₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp [χ]; linarith)).trans hεU
  refine ⟨N, Y, fun a b => χ b * c a b, hY,
    fun a => contDiff_mul_of_tsupport_subset hUo χ.contDiff (hc a) hsupp, ?_⟩
  filter_upwards [χ.eventuallyEq_one, hUo.mem_nhds hb₀U] with b h1 hb
  simp only [h1, Pi.one_apply, one_mul]
  exact hsum b hb

end forms

/-! ### Propagation along the level set of a submersion -/

section propagate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty I] {r : ℕ}

/-- Surjectivity of the derivative of a `C¹` map to `ℝ^r` is an open condition. -/
theorem eventually_surjective_fderiv {Λ : E → (Fin r → ℝ)} (hΛ : ContDiff ℝ 1 Λ) {b₀ : E}
    (hsurj : Function.Surjective (fderiv ℝ Λ b₀)) :
    ∀ᶠ b in 𝓝 b₀, Function.Surjective (fderiv ℝ Λ b) := by
  have hcont : Continuous (fderiv ℝ Λ) := hΛ.continuous_fderiv one_ne_zero
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := Fin r → ℝ) r
  have hrank : ∀ f : E →L[ℝ] (Fin r → ℝ),
      ((f : E →ₗ[ℝ] (Fin r → ℝ)).rank : Cardinal)
        = finrank ℝ (LinearMap.range (f : E →ₗ[ℝ] (Fin r → ℝ))) := by
    intro f
    rw [LinearMap.rank, Module.finrank_eq_rank]
  have h0 : fderiv ℝ Λ b₀ ∈ {f : E →L[ℝ] (Fin r → ℝ) | ↑r ≤ (f : E →ₗ[ℝ] (Fin r → ℝ)).rank} := by
    show (r : Cardinal) ≤ _
    rw [hrank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  filter_upwards [hcont.continuousAt.eventually (hopen.mem_nhds h0)] with b hb
  have hb' : (r : Cardinal) ≤ _ := hb
  rw [hrank, Nat.cast_le] at hb'
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (le_antisymm ?_ ?_))
  · exact Submodule.finrank_le _
  · rwa [Module.finrank_fin_fun]

/-- The kernel of a surjective linear map `E → ℝ^r` has dimension `dim E − r`. -/
theorem finrank_ker_of_surjective {f : E →L[ℝ] (Fin r → ℝ)} (hf : Function.Surjective f) :
    finrank ℝ (LinearMap.ker (f : E →ₗ[ℝ] (Fin r → ℝ))) + r = finrank ℝ E := by
  have h := LinearMap.finrank_range_add_finrank_ker (f : E →ₗ[ℝ] (Fin r → ℝ))
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fin_fun] at h
  omega

/-- **Propagation of linear forms along the level set of the balances.** Let `Λ : E → ℝ^r` be
smooth with `dΛ(b₀)` surjective, and suppose that `ev_b Lie{X} = ker dΛ(b)` and that
`dim S(b)` is constant near `b₀`. If a linear form `l` vanishes on `𝒱(b₀)`, then it vanishes
on `𝒱(b)` for every `b` near `b₀` with `Λ(b) = Λ(b₀)`. -/
theorem eventually_forall_vertL_eq_zero (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) {Λ : E → (Fin r → ℝ)} (hΛ : ContDiff ℝ ∞ Λ) {b₀ : E}
    (hsurj : Function.Surjective (fderiv ℝ Λ b₀))
    (hker : ∀ᶠ b in 𝓝 b₀, lieEval X b = LinearMap.ker (fderiv ℝ Λ b : E →ₗ[ℝ] (Fin r → ℝ)))
    (hrk' : ∀ᶠ b in 𝓝 b₀, finrank ℝ (liftEval X ψ b) = finrank ℝ (liftEval X ψ b₀))
    (l : F →L[ℝ] ℝ) (hl : ∀ φ ∈ vertL X ψ b₀, l φ = 0) :
    ∀ᶠ b in 𝓝 b₀, Λ b = Λ b₀ → ∀ φ ∈ vertL X ψ b, l φ = 0 := by
  classical
  have hΛ1 : ContDiff ℝ 1 Λ := hΛ.of_le (by simp)
  -- the rank of `X` is constant near `b₀`
  have hrk : ∀ᶠ b in 𝓝 b₀, lieDim X b = lieDim X b₀ := by
    have h₀ : lieDim X b₀ + r = finrank ℝ E := by
      unfold lieDim
      rw [hker.self_of_nhds]
      exact finrank_ker_of_surjective hsurj
    filter_upwards [hker, eventually_surjective_fderiv hΛ1 hsurj] with b h1 h2
    have := finrank_ker_of_surjective h2
    unfold lieDim at h₀ ⊢
    rw [h1]
    omega
  -- the frame
  obtain ⟨U, hUo, hb₀U, s, hs, hbasis, hder, -⟩ := exists_vertL_frame hX hψ hrk hrk'
  have hmemV : ∀ b ∈ U, ∀ j, s j b ∈ vertL X ψ b := fun b hb j => by
    rw [← (hbasis b hb).2]; exact Submodule.subset_span ⟨j, rfl⟩
  -- the chart `Φ = (Λ, π)`, `π` a projection onto `K = ker dΛ(b₀)`
  let K := LinearMap.ker (fderiv ℝ Λ b₀ : E →ₗ[ℝ] (Fin r → ℝ))
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π : E →L[ℝ] K := LinearMap.toContinuousLinearMap π₀
  have hπK : ∀ v : K, π v = v := fun v => LinearMap.congr_fun hπ₀ v
  let L : E →L[ℝ] (Fin r → ℝ) × K := (fderiv ℝ Λ b₀).prod π
  have hLinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun v hv => ?_
    have h1 : fderiv ℝ Λ b₀ v = 0 := congrArg Prod.fst hv
    have h2 : π v = 0 := congrArg Prod.snd hv
    have h3 : π v = ⟨v, h1⟩ := hπK ⟨v, h1⟩
    rw [h2] at h3
    exact congrArg Subtype.val h3.symm
  have hLsurj : Function.Surjective L := by
    rintro ⟨y, w⟩
    obtain ⟨v₁, hv₁⟩ := hsurj y
    refine ⟨v₁ + ((w - π v₁ : K) : E), ?_⟩
    have hK : fderiv ℝ Λ b₀ ((w - π v₁ : K) : E) = 0 := (w - π v₁).2
    ext1
    · show fderiv ℝ Λ b₀ _ = y
      rw [map_add, hK, add_zero, hv₁]
    · show π _ = w
      rw [map_add, hπK]
      abel
  let L' : E ≃L[ℝ] (Fin r → ℝ) × K := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLinj) (LinearMap.range_eq_top.mpr hLsurj)
  let Φ : E → (Fin r → ℝ) × K := fun b => (Λ b, π b)
  have hΦ' : HasFDerivAt Φ (L' : E →L[ℝ] (Fin r → ℝ) × K) b₀ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hΛ.differentiable_top b₀).hasFDerivAt.prodMk π.hasFDerivAt
  have hΦc : ContDiffAt ℝ 1 Φ b₀ := (hΛ1.prodMk π.contDiff).contDiffAt
  -- the local inverse `g`
  let g := hΦc.localInverse hΦ' one_ne_zero
  have hst := hΦc.hasStrictFDerivAt hΦ' one_ne_zero
  have hgc : ContDiffAt ℝ 1 g (Φ b₀) := hΦc.to_localInverse hΦ' one_ne_zero
  have hgev : ∀ᶠ y in 𝓝 (Φ b₀), ContDiffAt ℝ 1 g y := hgc.eventually (by simp)
  have hright : ∀ᶠ y in 𝓝 (Φ b₀), Φ (g y) = y := hst.eventually_right_inverse
  have hleft : ∀ᶠ b in 𝓝 b₀, g (Φ b) = b := hst.eventually_left_inverse
  have hg0 : g (Φ b₀) = b₀ := hΦc.localInverse_apply_image hΦ' one_ne_zero
  have hgt : Tendsto g (𝓝 (Φ b₀)) (𝓝 b₀) := by
    have := hgc.continuousAt.tendsto
    rwa [hg0] at this
  have hQ : ∀ᶠ y in 𝓝 (Φ b₀), ContDiffAt ℝ 1 g y ∧ (∀ᶠ y' in 𝓝 y, Φ (g y') = y') ∧
      g y ∈ U ∧ lieEval X (g y) = LinearMap.ker (fderiv ℝ Λ (g y) : E →ₗ[ℝ] (Fin r → ℝ)) :=
    hgev.and (hright.eventually_nhds.and (hgt.eventually ((show ∀ᶠ b in 𝓝 b₀, b ∈ U from hUo.mem_nhds hb₀U).and hker)))
  -- the slice `ι(u) = (Λ(b₀), u)` of the level set
  let ι : K → (Fin r → ℝ) × K := fun u => (Λ b₀, u)
  have hιc : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_id
  have hQ' : ∀ᶠ u in 𝓝 (π b₀), ContDiffAt ℝ 1 g (ι u) ∧ (∀ᶠ y' in 𝓝 (ι u), Φ (g y') = y') ∧
      g (ι u) ∈ U ∧
      lieEval X (g (ι u)) = LinearMap.ker (fderiv ℝ Λ (g (ι u)) : E →ₗ[ℝ] (Fin r → ℝ)) :=
    (hιc.continuous.tendsto (π b₀)).eventually hQ
  obtain ⟨V, hVsub, hVo, hu₀⟩ := eventually_nhds_iff.mp hQ'
  have hg0' : g (ι (π b₀)) = b₀ := hg0
  have key := eventually_forall_mem_eq_zero (Vs := fun u => vertL X ψ (g (ι u)))
    (s := fun j u => s j (g (ι u))) hVo hu₀
    (fun j u hu => (((hs j).of_le (by simp)).contDiffAt.comp u
      ((hVsub u hu).1.comp u (hιc.contDiffAt.of_le (by simp)))).contDiffWithinAt)
    (fun u hu j => hmemV _ (hVsub u hu).2.2.1 j)
    (fun u hu => by
      rw [← (hbasis _ (hVsub u hu).2.2.1).2, finrank_span_eq_card (hbasis _ (hVsub u hu).2.2.1).1,
        Fintype.card_fin])
    (fun u hu j w => by
      obtain ⟨hgd, hev, hU, hkerU⟩ := hVsub u hu
      have hgd' : DifferentiableAt ℝ g (ι u) := hgd.differentiableAt one_ne_zero
      have hιd : HasFDerivAt ι ((0 : K →L[ℝ] (Fin r → ℝ)).prod (ContinuousLinearMap.id ℝ K)) u :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id u)
      have hcomp := ((hs j).differentiable_top (g (ι u))).hasFDerivAt.comp u
        (hgd'.hasFDerivAt.comp u hιd)
      rw [show (fun u => s j (g (ι u))) = s j ∘ g ∘ ι from rfl, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply]
      refine hder _ hU _ ?_ j
      rw [hkerU, LinearMap.mem_ker]
      have hΛg : (fun y' => Λ (g y')) =ᶠ[𝓝 (ι u)] Prod.fst :=
        hev.mono fun y' hy' => congrArg Prod.fst hy'
      have hc : HasFDerivAt (fun y' => Λ (g y')) ((fderiv ℝ Λ (g (ι u))).comp (fderiv ℝ g (ι u)))
          (ι u) := (hΛ.differentiable_top (g (ι u))).hasFDerivAt.comp (ι u) hgd'.hasFDerivAt
      have hfst : HasFDerivAt (fun y' => Λ (g y'))
          (ContinuousLinearMap.fst ℝ (Fin r → ℝ) K) (ι u) :=
        hasFDerivAt_fst.congr_of_eventuallyEq hΛg
      have h := DFunLike.congr_fun (hc.unique hfst) ((0 : Fin r → ℝ), w)
      simpa using h)
    (by
      show LinearIndependent ℝ fun j => s j (g (ι (π b₀)))
      rw [hg0']
      exact (hbasis b₀ hb₀U).1)
    l (fun j => by
      show l (s j (g (ι (π b₀)))) = 0
      rw [hg0']
      exact hl _ (hmemV b₀ hb₀U j))
  filter_upwards [(π.continuous.tendsto b₀).eventually key, hleft] with b h1 h2 hΛb
  have e : ι (π b) = Φ b := by
    show (Λ b₀, π b) = (Λ b, π b)
    rw [hΛb]
  rw [e, h2] at h1
  exact h1

end propagate

end LiftTL

end ConservationLaws
