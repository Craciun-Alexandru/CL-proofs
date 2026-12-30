/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Lift.TL
import ConservationLaws.Lift.Reindex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# One scale variable in front of a base family (the Lie part of Theorems C-thin and B2-thin)

Blueprint `polynomial-heavy` §6.1 (`FR_h(1, 0)`) and
blueprint `polynomial-deep` §§2.2, 4.1. The fields of a network `(1, 1, d_2, …, 1)`
without biases, in the coordinates `(ϑ, v)` (`ϑ` the tail, `v` the first weight), have the form

  `X_x(ϑ, v) = (B_{vx}(ϑ), φ_{vx}(ϑ) / v)`   (`v ≠ 0`),

where `B_z` and `φ_z` are polynomial in `z`. We show: if the base `{B_z}` has full rank on an open
set `O` and no relation `δ · B_z(ϑ) = m φ_z(ϑ)` (all `z`) with `m ≠ 0` holds at the points of
`O`, then `{X_x}` has full rank at some point `(ϑ, 2)` (`exists_lieDim_eq`).

Proof: on `{v > 1}` the coefficient fields in `x` are the re-indexed coefficient fields of the
gauged lift `Y_z(ϑ, v) = (B_z(ϑ), g(v) φ_z(ϑ))`, `g(v) = 1/v` (Lemma REIDX, `lieEval_reindex`, with
`c = 0`, `h(ϑ, v) = v`); Lemma GL (`lieDim_gaugeLift_eq`) passes to the translation lift; a
deficient translation lift gives, by Lemma TL (`exists_primitive_gen`), a closed form `dΦ` with
`dΦ(B_z) = l φ_z`, excluded by hypothesis. The gauge `1/v` is replaced by a smooth positive
function `gt` equal to `1/v` for `v ≥ 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace ThinLie

open LiftTL Set Module VectorField
open scoped ContDiff Topology

/-! ### A smooth positive function equal to `v` for `v ≥ 1` -/

/-- `Dg v = T v + (1 − T)` with `T = smoothTransition (2v − 1)`. -/
noncomputable def Dg (v : ℝ) : ℝ :=
  Real.smoothTransition (2 * v - 1) * v + (1 - Real.smoothTransition (2 * v - 1))

theorem Dg_pos (v : ℝ) : 0 < Dg v := by
  unfold Dg
  have h0 := Real.smoothTransition.nonneg (2 * v - 1)
  have h1 := Real.smoothTransition.le_one (2 * v - 1)
  by_cases hv : 1 / 2 ≤ v
  · nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num

theorem Dg_of_one_le {v : ℝ} (hv : 1 ≤ v) : Dg v = v := by
  unfold Dg
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_Dg : ContDiff ℝ ∞ Dg := by
  have hT : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 * v - 1) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (hT.mul contDiff_id).add (contDiff_const.sub hT)

/-- The gauge: smooth, nonzero, equal to `1/v` for `v ≥ 1`. -/
noncomputable def gt (v : ℝ) : ℝ := (Dg v)⁻¹

theorem contDiff_gt : ContDiff ℝ ∞ gt :=
  contDiff_Dg.inv fun v => (Dg_pos v).ne'

theorem gt_ne_zero (v : ℝ) : gt v ≠ 0 := inv_ne_zero (Dg_pos v).ne'

theorem gt_of_one_le {v : ℝ} (hv : 1 ≤ v) : gt v = v⁻¹ := by
  rw [gt, Dg_of_one_le hv]

/-! ### The skeleton -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : ℝ → E → E} {φ : ℝ → E → ℝ} {K : ℕ}
  (hBs : ∀ z, ContDiff ℝ ∞ (B z)) (hφs : ∀ z, ContDiff ℝ ∞ (φ z))
  (hBp : ∀ b, ∃ c : Fin (K + 1) → E, ∀ z, B z b = ∑ k : Fin (K + 1), z ^ (k : ℕ) • c k)
  (hφp : ∀ b, ∃ c : Fin (K + 1) → ℝ, ∀ z, φ z b = ∑ k : Fin (K + 1), z ^ (k : ℕ) • c k)

/-- The coefficient fields of `z ↦ B_z`. -/
noncomputable def Bc (B : ℝ → E → E) (K : ℕ) : Fin (K + 1) → E → E := coeffField B K

/-- The coefficients of `z ↦ φ_z`. -/
noncomputable def φc (φ : ℝ → E → ℝ) (K : ℕ) : Fin (K + 1) → E → ℝ := interp K φ

include hBp in
theorem B_eq (z : ℝ) (b : E) : B z b = ∑ k : Fin (K + 1), z ^ (k : ℕ) • Bc B K k b := by
  obtain ⟨c, hc⟩ := hBp b
  rw [hc]
  congr 1; funext k
  rw [Bc, coeffField_apply_eq hc]

include hφp in
theorem φ_eq (z : ℝ) (b : E) : φ z b = ∑ k : Fin (K + 1), z ^ (k : ℕ) • φc φ K k b := by
  obtain ⟨c, hc⟩ := hφp b
  rw [hc]
  congr 1; funext k
  rw [φc, interp_apply, interp_eq hc]

include hBs in
theorem contDiff_Bc (k : Fin (K + 1)) : ContDiff ℝ ∞ (Bc B K k) := contDiff_coeffField hBs K k

include hφs in
theorem contDiff_φc (k : Fin (K + 1)) : ContDiff ℝ ∞ (φc φ K k) := by
  have e : φc φ K k = fun b => ∑ j : Fin (K + 1), (nodeMatrix K)⁻¹ k j * φ ((j : ℕ) : ℝ) b := by
    funext b
    simp [φc, interp, Finset.sum_apply]
  rw [e]
  exact ContDiff.sum fun j _ => contDiff_const.mul (hφs _)

/-- The coefficient fields of the gauged lift. -/
noncomputable def Yc (B : ℝ → E → E) (φ : ℝ → E → ℝ) (K : ℕ) : Fin (K + 1) → E × ℝ → E × ℝ :=
  gaugeLift (Bc B K) (φc φ K) gt

include hBp hφp in
theorem gauge_eq (z : ℝ) : gaugeLift B φ gt z = ∑ k : Fin (K + 1), z ^ (k : ℕ) • Yc B φ K k := by
  funext q
  simp only [gaugeLift, Yc, Finset.sum_apply, Pi.smul_apply]
  rw [B_eq hBp, φ_eq hφp]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

include hBs hφs in
theorem contDiff_Yc (k : Fin (K + 1)) : ContDiff ℝ ∞ (Yc B φ K k) :=
  ((contDiff_Bc hBs k).comp contDiff_fst).prodMk
    ((contDiff_gt.comp contDiff_snd).mul ((contDiff_φc hφs k).comp contDiff_fst))

include hBp hφp in
theorem lieEval_gauge_eq (p : E × ℝ) :
    lieEval (gaugeLift B φ gt) p = lieEval (Yc B φ K) p := by
  refine le_antisymm (lieEval_mono (fun z => ?_) p) (lieEval_mono (fun k => ?_) p)
  · rw [gauge_eq hBp hφp z]
    exact LieSpan.sum _ Finset.univ_nonempty fun k _ => (LieSpan.gen k).smul _
  · have e : Yc B φ K k = coeffField (gaugeLift B φ gt) K k := by
      funext q
      refine (coeffField_apply_eq (P := gaugeLift B φ gt) (x := q)
        (c := fun k => Yc B φ K k q) (fun z => ?_) k).symm
      have hg := congrFun (gauge_eq hBp hφp z) q
      simp only [Finset.sum_apply, Pi.smul_apply] at hg
      exact hg
    rw [e]
    exact lieSpan_coeffField (fun z => LieSpan.gen z) K k

/-- The re-indexed coefficient fields (`c = 0`, `h(ϑ, v) = v`). -/
noncomputable def Rf (B : ℝ → E → E) (φ : ℝ → E → ℝ) (K : ℕ) : Fin (K + 1) → E × ℝ → E × ℝ :=
  reindex (Yc B φ K) (fun q => q.2) 0

include hBs hφs in
theorem contDiff_Rf (j : Fin (K + 1)) : ContDiff ℝ ∞ (Rf B φ K j) := by
  unfold Rf reindex
  exact ContDiff.sum fun k _ => (contDiff_reidxMat contDiff_snd 0 j k).smul (contDiff_Yc hBs hφs k)

variable {X : ℝ → E × ℝ → E × ℝ} (hXs : ∀ x, ContDiff ℝ ∞ (X x))
  (hXrel : ∀ x q, q.2 ≠ 0 → X x q = (B (q.2 * x) q.1, φ (q.2 * x) q.1 / q.2))

include hBp hφp hXrel in
theorem X_eq_sum (x : ℝ) {q : E × ℝ} (hq : 1 < q.2) :
    X x q = ∑ j : Fin (K + 1), x ^ (j : ℕ) • Rf B φ K j q := by
  rw [Rf, sum_pow_smul_reindex]
  have hg := congrFun (gauge_eq hBp hφp (0 + x * q.2)) q
  simp only [Finset.sum_apply, Pi.smul_apply] at hg
  rw [← hg, hXrel x q (by linarith)]
  simp only [gaugeLift, zero_add, gt_of_one_le hq.le]
  refine Prod.ext ?_ ?_
  · simp [mul_comm]
  · simp only
    rw [mul_comm x q.2, div_eq_inv_mul]

include hBs hφs hBp hφp hXs hXrel in
theorem lieEval_X_eq (q : E × ℝ) (hq : 1 < q.2) : lieEval X q = lieEval (Yc B φ K) q := by
  set U : Set (E × ℝ) := {q | 1 < q.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_snd
  have h1 : lieEval X q = lieEval (Rf B φ K) q := by
    refine lieEval_eq_of_locSpan (contDiff_Rf hBs hφs) hXs hU (fun x => ?_) (fun j => ?_) hq
    · exact TwoScale.locSpan_sum Finset.univ (fun _ => contDiffOn_const)
        (fun j => LieSpan.gen j) fun q' hq' => X_eq_sum hBp hφp hXrel x hq'
    · refine LocSpan.of (ψ := fun _ => 1) contDiffOn_const
        (lieSpan_coeffField (fun x => LieSpan.gen x) K j) fun q' hq' => ?_
      rw [one_smul]
      exact (coeffField_apply_eq (fun x => X_eq_sum hBp hφp hXrel x hq') j).symm
  rw [h1, Rf, lieEval_reindex (contDiff_Yc hBs hφs) contDiff_snd 0 (by simp; linarith)]

include hBs hφs hBp hφp hXs hXrel in
/-- On `{v > 1}`: `dim ev Lie{X} = dim ev Lie{translation lift}` at `(ϑ, 0)`. -/
theorem lieDim_X_eq (b : E) {v : ℝ} (hv : 1 < v) :
    lieDim X (b, v) = lieDim (transLift B φ) (b, 0) := by
  have hT : ∀ z, ContDiff ℝ ∞ (transLift B φ z) := fun z =>
    ((hBs z).comp contDiff_fst).prodMk ((hφs z).comp contDiff_fst)
  have htr := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ (E × ℝ)) ((0 : E), v) hT hT
    (fun z p => by simp [transLift]) (b, 0)
  simp only [ContinuousLinearEquiv.refl_apply, Prod.mk_add_mk, add_zero, zero_add] at htr
  rw [← htr, ← lieDim_gaugeLift_eq hBs hφs contDiff_gt (gt_ne_zero v)]
  unfold lieDim
  rw [lieEval_X_eq hBs hφs hBp hφp hXs hXrel (b, v) hv, lieEval_gauge_eq hBp hφp]

include hBs hφs hBp hφp hXs hXrel in
/-- **The skeleton of Theorems C-thin and B2-thin.** If the base `{B_z}` has full rank on a
nonempty open set `O` and at every point of `O` there is no relation `δ · B_z = m φ_z` (all `z`)
with `m ≠ 0`, then `{X_x}` has full rank at some point `(ϑ, 2)`, `ϑ ∈ O`. -/
theorem exists_lieDim_eq {O : Set E} (hO : IsOpen O) (hOne : O.Nonempty)
    (hfull : ∀ b ∈ O, lieDim B b = finrank ℝ E)
    (hRd : ∀ b ∈ O, ∀ (δ : E →L[ℝ] ℝ) (m : ℝ), (∀ z, δ (B z b) = m * φ z b) → m = 0) :
    ∃ b ∈ O, lieDim X (b, 2) = finrank ℝ (E × ℝ) := by
  by_contra hne
  push Not at hne
  have hdef : ∀ b ∈ O, lieDim (transLift B φ) (b, 0) < finrank ℝ E + finrank ℝ ℝ := by
    intro b hb
    rw [← lieDim_X_eq hBs hφs hBp hφp hXs hXrel b (by norm_num : (1 : ℝ) < 2),
      ← Module.finrank_prod]
    exact lt_of_le_of_ne (Submodule.finrank_le _) (hne b hb)
  obtain ⟨O', hO'O, hO'ne, -, l, hl, Φ, -, h⟩ := exists_primitive_gen hBs hφs hO hOne hfull hdef
  obtain ⟨b, hb⟩ := hO'ne
  have hm := hRd b (hO'O hb) (fderiv ℝ Φ b) (l 1) fun z => by
    rw [h z b hb]
    have : φ z b = φ z b • (1 : ℝ) := by simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
    simp
  apply hl
  ext
  simp [hm]

end ThinLie

end ConservationLaws
