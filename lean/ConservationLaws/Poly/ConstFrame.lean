/-
Lemma CF ("constant frame") of the blueprint `polynomial`.

Paper: `sections/appendix/c2-analytic.tex`, Section `an-fast`, paragraph "Freezing the slow
parameters" (the vertical space `E(y)` of the auxiliary system and the fast complement `p` of a
covector `λ` annihilating it, equation (8)) and the first half of Lemma `an-quad` with a constant
fast frame ("the auxiliary brackets giving constant fast columns have linear vertical parts. Thus
`p` is linear").

Setting: analytic fields `A_k` on `V × Y` which do not depend on the second variable,
`A_k(v, η) = (a_k(v), b_k(v))`. The *vertical space* at `v` is
`vert A v = {η : (0, η) ∈ ev_{(v,0)} Lie{A}}`. Suppose that `Lie{A}` contains fields
`C_j(v, η) = (c_j, Ω_j v)` with a basis `(c_j)` of `V` and linear maps `Ω_j : V → Y`. Then

* `vert_eq`: the vertical space does not depend on `v`;
* `exists_symm`: for every linear form `λ` vanishing on `vert A v₀` there is a symmetric bilinear
  form `B` on `V` with `B(v, a_k(v)) + λ(b_k(v)) = 0` for all `k` and all `v`.

The paper obtains `p` as a closed rational 1-form, homogeneous of degree one. With a constant
frame none of this is needed: `p(v) = B(v, ·)`. The proof: for `W ∈ Lie{A}` put
`e_W(v) = W_v(v) - Σ_j α_j(W_f(v)) Ω_j v` (`α` the coordinates in the basis `c`); then
`e_W(v) ∈ vert A v`, and along `C_u = Σ u_j C_j` one has
`∂_u e_W = e_{[C_u, W]} - Σ_j α_j(W_f) ω_{u,j}` with constant vertical vectors `ω_{u,j}`.
For `λ` vanishing on `vert A v₀` all derivatives of `s ↦ λ(e_W(v₀ + s u))` at `0` vanish, so
this analytic function is zero.
-/
import ConservationLaws.FrozenLemmas
import ConservationLaws.Generic
import Mathlib.Analysis.Analytic.Order
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace ConstFrame

open Set Module VectorField Filter
open scoped Topology ContDiff

/-! ### An analytic function of one variable with all derivatives zero at a point -/

/-- An analytic function on `ℝ` all of whose derivatives vanish at `0` is zero. -/
theorem eq_zero_of_iteratedDeriv_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {h : ℝ → F} (ha : AnalyticOnNhd ℝ h univ)
    (hd : ∀ m, iteratedDeriv m h 0 = 0) (s : ℝ) : h s = 0 := by
  have htop : analyticOrderAt h 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun m => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0 (mem_univ 0))).mpr
      fun i _ => hd i
  have hev : h =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp htop
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hev
    (mem_univ s)

/-- The bracket of analytic vector fields on a complete space is analytic (as
`analyticOnNhd_lieBracket` of `Generic.lean`, without an inner product). -/
theorem analyticOnNhd_lieBracket' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V W : E → E} (hV : AnalyticOnNhd ℝ V univ)
    (hW : AnalyticOnNhd ℝ W univ) : AnalyticOnNhd ℝ (lieBracket ℝ V W) univ := by
  intro x _
  have key : ∀ {V W : E → E}, AnalyticOnNhd ℝ V univ → AnalyticOnNhd ℝ W univ →
      AnalyticAt ℝ (fun x => fderiv ℝ W x (V x)) x := by
    intro V W hV hW
    have hb := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear (fderiv ℝ W x, V x)
    exact AnalyticAt.comp (g := fun q : (E →L[ℝ] E) × E => q.1 q.2)
      (f := fun x => (fderiv ℝ W x, V x)) hb ((hW.fderiv x (mem_univ x)).prod (hV x (mem_univ x)))
  exact (key hV hW).sub (key hW hV)

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {I : Type*}

/-- The vertical space `{η : (0, η) ∈ ev_{(v,0)} Lie{B}}`. -/
noncomputable def vert (B : I → V × Y → V × Y) (v : V) : Submodule ℝ Y :=
  (lieEval B (v, 0)).comap (LinearMap.inr ℝ V Y)

/-- Analytic fields on `V × Y` which do not depend on the second variable. -/
def Good (W : V × Y → V × Y) : Prop := AnalyticOnNhd ℝ W univ ∧ ∀ p q, W p = W (p.1, q)

theorem Good.differentiable {W : V × Y → V × Y} (h : Good W) : Differentiable ℝ W :=
  fun p => (h.1 p (mem_univ p)).differentiableAt

theorem Good.bracket {W W' : V × Y → V × Y} (h : Good W) (h' : Good W') :
    Good (lieBracket ℝ W W') := by
  refine ⟨analyticOnNhd_lieBracket' h.1 h'.1, ?_⟩
  intro p q
  exact lieBracket_fstOnly_congr (E₁ := V) (E₂ := Y) h.differentiable h'.differentiable h.2 h'.2 p q

theorem LieSpan.good {A : I → V × Y → V × Y} (hA : ∀ k, Good (A k)) {W : V × Y → V × Y}
    (hW : LieSpan A W) : Good W := by
  induction hW with
  | gen k => exact hA k
  | add _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.add ih₂.1, fun p q => by simp only [Pi.add_apply]; rw [ih₁.2 p q, ih₂.2 p q]⟩
  | smul c _ ih =>
    exact ⟨fun p hp => (ih.1 p hp).const_smul, fun p q => by
      simp only [Pi.smul_apply]; rw [ih.2 p q]⟩
  | bracket _ _ ih₁ ih₂ => exact ih₁.bracket ih₂

/-! ### The frame -/

variable {ι : Type*} [Fintype ι] (c : Basis ι ℝ V) (Ω : ι → V →L[ℝ] Y)

/-- The coordinate `α_j` in the basis `c`, as a continuous linear form. -/
noncomputable def coord (j : ι) : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (c.equivFunL : V →L[ℝ] ι → ℝ)

theorem coord_apply (j : ι) (x : V) : coord c j x = c.equivFun x j := by
  simp [coord]

theorem sum_coord_smul (x : V) : ∑ j, coord c j x • c j = x := by
  simp only [coord_apply]
  exact c.sum_equivFun x

/-- `Ω_u = Σ_j α_j(u) Ω_j`. -/
noncomputable def omegaU (u : V) : V →L[ℝ] Y := ∑ j, coord c j u • Ω j

/-- The frame field `C_j(v, η) = (c_j, Ω_j v)`. -/
noncomputable def frameField (j : ι) : V × Y → V × Y := fun p => (c j, Ω j p.1)

/-- The field `C_u(v, η) = (u, Ω_u v) = Σ_j α_j(u) C_j`. -/
noncomputable def frameU (u : V) : V × Y → V × Y := fun p => (u, omegaU c Ω u p.1)

theorem frameU_eq_sum (u : V) : frameU c Ω u = ∑ j, coord c j u • frameField c Ω j := by
  funext p
  simp only [frameU, frameField, Finset.sum_apply, Pi.smul_apply, omegaU]
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst]
    exact (sum_coord_smul c u).symm
  · simp [Prod.snd_sum]

theorem good_frameU (u : V) : Good (frameU c Ω u) := by
  refine ⟨?_, fun p q => rfl⟩
  have : frameU c Ω u = fun p : V × Y => (u, (omegaU c Ω u).comp
      (ContinuousLinearMap.fst ℝ V Y) p) := rfl
  rw [this]
  intro p _
  exact analyticAt_const.prod (ContinuousLinearMap.analyticAt _ _)

/-- The vertical vector `e_W(v) = W_v(v) - Σ_j α_j(W_f(v)) Ω_j v`. -/
noncomputable def eW (W : V × Y → V × Y) (v : V) : Y :=
  (W (v, 0)).2 - ∑ j, coord c j (W (v, 0)).1 • Ω j v

/-- `ω_{u,j} = Ω_j u - Ω_u c_j`, the vertical part of `[C_u, C_j]`. -/
noncomputable def omega (u : V) (j : ι) : Y := Ω j u - omegaU c Ω u (c j)

variable {A : I → V × Y → V × Y}

section frame

variable (hC : ∀ j, LieSpan A (frameField c Ω j))
include hC

theorem lieSpan_frameU [Nonempty ι] (u : V) : LieSpan A (frameU c Ω u) := by
  rw [frameU_eq_sum]
  exact LieSpan.sum Finset.univ Finset.univ_nonempty fun j _ => (hC j).smul _

/-- `e_W(v)` is a vertical vector. -/
theorem eW_mem {W : V × Y → V × Y} (hW : LieSpan A W) (v : V) : eW c Ω W v ∈ vert A v := by
  show (0, eW c Ω W v) ∈ lieEval A (v, 0)
  have hsum : ∑ j, coord c j (W (v, 0)).1 • frameField c Ω j (v, 0) ∈ lieEval A (v, 0) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((hC j).mem_lieEval _)
  have hmem := Submodule.sub_mem _ (hW.mem_lieEval (v, 0)) hsum
  convert hmem using 1
  ext
  · simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, frameField]
    rw [sum_coord_smul, sub_self]
  · simp only [eW, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, frameField]

/-- `ω_{u,j}` is a vertical vector at every point. -/
theorem omega_mem [Nonempty ι] (hA : ∀ k, Good (A k)) (u : V) (j : ι) (v : V) :
    omega c Ω u j ∈ vert A v := by
  show (0, omega c Ω u j) ∈ lieEval A (v, 0)
  have hmem := ((lieSpan_frameU c Ω hC u).bracket (hC j)).mem_lieEval (v, 0)
  have hgj : Good (frameField c Ω j) := LieSpan.good hA (hC j)
  convert hmem using 1
  rw [lieBracket_fstOnly (good_frameU c Ω u).differentiable hgj.differentiable
    (good_frameU c Ω u).2 hgj.2 0 (v, 0)]
  simp only [frameU, frameField]
  ext
  · simp [lieBracket_eq]
  · simp only [omega]
    rw [(Ω j).fderiv, (omegaU c Ω u).fderiv]

end frame

/-! ### Derivative of `e_W` along a line -/

section deriv

variable {W : V × Y → V × Y}

theorem analyticOnNhd_eW (hW : Good W) : AnalyticOnNhd ℝ (eW c Ω W) univ := by
  intro v _
  have hg : AnalyticAt ℝ (fun v : V => W (v, 0)) v :=
    AnalyticAt.comp (g := W) (f := fun v : V => (v, (0 : Y))) (hW.1 _ (mem_univ _))
      (analyticAt_id.prod analyticAt_const)
  unfold eW
  refine (((ContinuousLinearMap.snd ℝ V Y).analyticAt _).comp hg).sub
    (Finset.analyticAt_fun_sum _ fun j _ => ?_)
  exact (((coord c j).analyticAt _).comp
    (((ContinuousLinearMap.fst ℝ V Y).analyticAt _).comp hg)).smul ((Ω j).analyticAt v)

/-- **The derivative formula (∗)**: along `u`,
`∂_u e_W = e_{[C_u, W]} - Σ_j α_j(W_f) ω_{u,j}`. -/
theorem hasDerivAt_eW_line (hW : Good W) (v₀ u : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => eW c Ω W (v₀ + s • u))
      (eW c Ω (lieBracket ℝ (frameU c Ω u) W) (v₀ + s • u)
        - ∑ j, coord c j (W (v₀ + s • u, 0)).1 • omega c Ω u j) s := by
  set g : V → V × Y := fun v => W (v, 0) with hg
  have hgd : Differentiable ℝ g := hW.differentiable.comp (differentiable_id.prodMk
    (differentiable_const _))
  have hline : HasDerivAt (fun s : ℝ => v₀ + s • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add v₀
  have hgl : HasDerivAt (fun s : ℝ => g (v₀ + s • u)) (fderiv ℝ g (v₀ + s • u) u) s :=
    HasFDerivAt.comp_hasDerivAt (l := g) s (hgd _).hasFDerivAt hline
  have h1 : HasDerivAt (fun s : ℝ => (g (v₀ + s • u)).2) (fderiv ℝ g (v₀ + s • u) u).2 s :=
    (ContinuousLinearMap.snd ℝ V Y).hasFDerivAt.comp_hasDerivAt s hgl
  have h1' : HasDerivAt (fun s : ℝ => (g (v₀ + s • u)).1) (fderiv ℝ g (v₀ + s • u) u).1 s :=
    (ContinuousLinearMap.fst ℝ V Y).hasFDerivAt.comp_hasDerivAt s hgl
  have h2 : ∀ j, HasDerivAt (fun s : ℝ => coord c j (g (v₀ + s • u)).1 • Ω j (v₀ + s • u))
      (coord c j (g (v₀ + s • u)).1 • Ω j u
        + coord c j (fderiv ℝ g (v₀ + s • u) u).1 • Ω j (v₀ + s • u)) s := by
    intro j
    have ha := (coord c j).hasFDerivAt.comp_hasDerivAt s h1'
    have hb := (Ω j).hasFDerivAt.comp_hasDerivAt s hline
    exact ha.smul hb
  have h3 := h1.sub (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h2 j)
  set v := v₀ + s • u with hv
  set D := fderiv ℝ g v with hD
  refine h3.congr_deriv ?_
  -- compute the bracket
  have hfst : fderiv ℝ (fun v => (W (v, 0)).1) v = (ContinuousLinearMap.fst ℝ V Y).comp D :=
    (hgd v).hasFDerivAt.fst.fderiv
  have hsnd : fderiv ℝ (fun v => (W (v, 0)).2) v = (ContinuousLinearMap.snd ℝ V Y).comp D :=
    (hgd v).hasFDerivAt.snd.fderiv
  have hbr := lieBracket_fstOnly (good_frameU c Ω u).differentiable hW.differentiable
    (good_frameU c Ω u).2 hW.2 0 (v, 0)
  have hsplit : omegaU c Ω u (W (v, 0)).1
      = ∑ j, coord c j (W (v, 0)).1 • omegaU c Ω u (c j) := by
    conv_lhs => rw [← sum_coord_smul c (W (v, 0)).1]
    simp [map_sum, map_smul]
  simp only [eW, hbr, frameU, lieBracket_eq, fderiv_const_apply, hfst, hsnd, (omegaU c Ω u).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    omega, hsplit, smul_sub, Finset.sum_sub_distrib]
  simp only [hg, Finset.sum_add_distrib, IsZeroApply.zero_apply, smul_zero, add_zero]
  abel

end deriv

/-! ### The main statements -/

section main

variable [Nonempty ι] (hA : ∀ k, Good (A k)) (hC : ∀ j, LieSpan A (frameField c Ω j))
include hA hC

/-- `s ↦ λ(e_W(v₀ + s u))`. -/
noncomputable def lineFun (lam : Y →L[ℝ] ℝ) (W : V × Y → V × Y) (v₀ u : V) : ℝ → ℝ :=
  fun s => lam (eW c Ω W (v₀ + s • u))

omit hA hC in
theorem deriv_lineFun (lam : Y →L[ℝ] ℝ) (hlam : ∀ u j, lam (omega c Ω u j) = 0)
    {W : V × Y → V × Y} (hW : Good W) (v₀ u : V) :
    deriv (lineFun c Ω lam W v₀ u) = lineFun c Ω lam (lieBracket ℝ (frameU c Ω u) W) v₀ u := by
  funext s
  have h := lam.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_eW_line c Ω hW v₀ u s)
  have e : deriv (lineFun c Ω lam W v₀ u) s = _ := h.deriv
  rw [e]
  simp [lineFun, map_sub, map_sum, map_smul, hlam]

theorem iteratedDeriv_lineFun (lam : Y →L[ℝ] ℝ) (hlam : ∀ u j, lam (omega c Ω u j) = 0)
    (v₀ u : V) (m : ℕ) : ∀ {W : V × Y → V × Y}, LieSpan A W →
      iteratedDeriv m (lineFun c Ω lam W v₀ u)
        = lineFun c Ω lam ((fun Z => lieBracket ℝ (frameU c Ω u) Z)^[m] W) v₀ u := by
  induction m with
  | zero => intro W _; rfl
  | succ m ih =>
    intro W hW
    rw [iteratedDeriv_succ', deriv_lineFun c Ω lam hlam (LieSpan.good hA hW),
      ih ((lieSpan_frameU c Ω hC u).bracket hW), Function.iterate_succ_apply]

/-- **The vertical vectors `e_W(v)` are annihilated by every `λ` vanishing on `vert A v₀`.** -/
theorem lam_eW_eq_zero (v₀ : V) (lam : Y →L[ℝ] ℝ) (hlam : ∀ η ∈ vert A v₀, lam η = 0)
    {W : V × Y → V × Y} (hW : LieSpan A W) (v : V) : lam (eW c Ω W v) = 0 := by
  have hω : ∀ u j, lam (omega c Ω u j) = 0 := fun u j =>
    hlam _ (omega_mem c Ω hC hA u j v₀)
  have han : AnalyticOnNhd ℝ (lineFun c Ω lam W v₀ (v - v₀)) univ := by
    intro s _
    have hl : AnalyticAt ℝ (fun s : ℝ => v₀ + s • (v - v₀)) s :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (lam.analyticAt _).comp
      ((analyticOnNhd_eW c Ω (LieSpan.good hA hW) _ (mem_univ _)).comp hl)
  have h := eq_zero_of_iteratedDeriv_eq_zero han (fun m => by
    rw [iteratedDeriv_lineFun c Ω hA hC lam hω v₀ (v - v₀) m hW]
    simp only [lineFun, zero_smul, add_zero]
    refine hlam _ (eW_mem c Ω hC ?_ v₀)
    induction m with
    | zero => exact hW
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (lieSpan_frameU c Ω hC _).bracket ih) 1
  simpa [lineFun] using h

omit hA in
/-- Every vector of `ev_p Lie{A}` is the value of an element of `Lie{A}`. -/
theorem exists_of_mem_lieEval {p : V × Y} {x : V × Y} (hx : x ∈ lieEval A p) :
    ∃ W, LieSpan A W ∧ W p = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨(0 : ℝ) • frameField c Ω j, (hC j).smul 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, hW, rfl⟩ := hx
    obtain ⟨W', hW', rfl⟩ := hy
    exact ⟨W + W', hW.add hW', rfl⟩
  | smul a x _ hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    exact ⟨a • W, hW.smul a, rfl⟩

theorem vert_le (v v₀ : V) : vert A v ≤ vert A v₀ := by
  intro η hη
  by_contra hn
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  set lam : Y →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hlam : ∀ ζ ∈ vert A v₀, lam ζ = 0 := by
    intro ζ hζ
    have : f ζ ∈ (vert A v₀).map f := Submodule.mem_map_of_mem hζ
    rw [hmap] at this
    simpa [lam] using this
  obtain ⟨W, hW, hWv⟩ := exists_of_mem_lieEval c Ω hC (show (0, η) ∈ lieEval A (v, 0) from hη)
  have he : eW c Ω W v = η := by
    simp [eW, hWv]
  have := lam_eW_eq_zero c Ω hA hC v₀ lam hlam hW v
  rw [he] at this
  exact hf (by simpa [lam] using this)

/-- **Lemma CF (1)**: the vertical space does not depend on the point. -/
theorem vert_eq (v v' : V) : vert A v = vert A v' :=
  le_antisymm (vert_le c Ω hA hC v v') (vert_le c Ω hA hC v' v)

/-- **Lemma CF (2)**: the fast complement of a covector `λ` annihilating the vertical space is
`v ↦ B(v, ·)` for a symmetric bilinear form `B` (the paper's `p = Mv`, `φ = v·p/2`, (8)). -/
theorem exists_symm (v₀ : V) (lam : Y →L[ℝ] ℝ) (hlam : ∀ η ∈ vert A v₀, lam η = 0) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ u w, B u w = B w u) ∧
      ∀ k v, B v (A k (v, 0)).1 + lam (A k (v, 0)).2 = 0 := by
  have hω : ∀ u j, lam (omega c Ω u j) = 0 := fun u j =>
    hlam _ (omega_mem c Ω hC hA u j v₀)
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun v a => -∑ j, coord c j a * lam (Ω j v))
    (fun v₁ v₂ a => by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun r v a => by
      simp [Finset.mul_sum]; try (exact Finset.sum_congr rfl fun _ _ => by ring))
    (fun v a₁ a₂ => by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun r v a => by
      simp [Finset.mul_sum]; try (exact Finset.sum_congr rfl fun _ _ => by ring))
  refine ⟨B, fun u w => ?_, fun k v => ?_⟩
  · -- `λ(Ω_u w)` computed in two ways
    have h1 : lam (omegaU c Ω u w) = ∑ j, coord c j u * lam (Ω j w) := by
      simp [omegaU]
    have h2 : lam (omegaU c Ω u w) = ∑ j, coord c j w * lam (omegaU c Ω u (c j)) := by
      conv_lhs => rw [← sum_coord_smul c w]
      simp
    have h3 : ∑ j, coord c j w * lam (omega c Ω u j) = 0 := by simp [hω]
    simp only [omega, map_sub, mul_sub, Finset.sum_sub_distrib] at h3
    simp only [B, LinearMap.mk₂_apply]
    linarith
  · have := lam_eW_eq_zero c Ω hA hC v₀ lam hlam (LieSpan.gen k) v
    simp only [eW, map_sub, map_sum, map_smul, smul_eq_mul] at this
    simp only [B, LinearMap.mk₂_apply]
    linarith

end main

end ConstFrame

end ConservationLaws
