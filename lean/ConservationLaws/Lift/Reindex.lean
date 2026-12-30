/-
**Lemma REIDX (re-indexing of coefficient fields)** (blueprint
blueprint `polynomial-heavy`, §2.6; paper `sections/appendix/c2-analytic.tex`,
Section `an-onepower`, the change of the index `s = c + t h`).

Let `X̂_s = Σ_k s^k X̂^{(k)}` (`k ≤ K`) be smooth fields, `h` a smooth function and `c ∈ ℝ`. The
coefficient fields of `X_t := X̂_{c + t h}` are
`X^{(j)} = h^j Σ_{k ≥ j} C(k, j) c^{k−j} X̂^{(k)}` (`reindex`, `sum_pow_smul_reindex`).
Where `h ≠ 0` the two families have the same Lie evaluation (`lieEval_reindex`): each family is a
combination of the other with coefficients smooth on `{h ≠ 0}` (the matrix is triangular with
diagonal `h^j`; Cramer's rule), and `TwoScale.lieEval_le_of_locSpan` applies both ways
(`lieEval_eq_of_locSpan`).
-/
import ConservationLaws.Poly.TwoScale

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two families which are smooth combinations of each other on an open set have the same Lie
evaluation there. -/
theorem lieEval_eq_of_locSpan {J K : Type*} {B : J → E → E} {C : K → E → E}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hC : ∀ k, ContDiff ℝ ∞ (C k)) {U : Set E} (hU : IsOpen U)
    (hCB : ∀ k, LocSpan B U (C k)) (hBC : ∀ k, LocSpan C U (B k)) {p : E} (hp : p ∈ U) :
    lieEval C p = lieEval B p :=
  le_antisymm (TwoScale.lieEval_le_of_locSpan hB hU hCB hp)
    (TwoScale.lieEval_le_of_locSpan hC hU hBC hp)

variable {K : ℕ}

/-- The matrix of the re-indexing: `M_{jk} = h^j C(k, j) c^{k−j}` for `j ≤ k`, else `0`. -/
noncomputable def reidxMat (h : E → ℝ) (c : ℝ) (b : E) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.of fun j k => if (j : ℕ) ≤ k then h b ^ (j : ℕ) * ((k : ℕ).choose j : ℝ) * c ^ ((k : ℕ) - j)
    else 0

/-- **The coefficient fields of `X̂_{c + t h}`**: `X^{(j)} = Σ_k M_{jk} X̂^{(k)}`. -/
noncomputable def reindex (Xh : Fin (K + 1) → E → E) (h : E → ℝ) (c : ℝ) (j : Fin (K + 1)) :
    E → E :=
  fun b => ∑ k, reidxMat h c b j k • Xh k b

/-- `X̂_{c + t h} = Σ_j t^j X^{(j)}`. -/
theorem sum_pow_smul_reindex (Xh : Fin (K + 1) → E → E) (h : E → ℝ) (c t : ℝ) (b : E) :
    ∑ j : Fin (K + 1), t ^ (j : ℕ) • reindex Xh h c j b
      = ∑ k : Fin (K + 1), (c + t * h b) ^ (k : ℕ) • Xh k b := by
  simp only [reindex, reidxMat, Matrix.of_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hk : (k : ℕ) ≤ K := Nat.lt_succ_iff.mp k.2
  have e1 := Fin.sum_univ_eq_sum_range (fun j : ℕ => t ^ j * (if j ≤ (k : ℕ) then
      h b ^ j * ((k : ℕ).choose j : ℝ) * c ^ ((k : ℕ) - j) else 0)) (K + 1)
  rw [e1, show c + t * h b = t * h b + c from add_comm _ _, add_pow]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (K + 1)).filter (fun j => j ≤ (k : ℕ)) = Finset.range ((k : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

theorem det_reidxMat (h : E → ℝ) (c : ℝ) (b : E) :
    (reidxMat (K := K) h c b).det = ∏ j : Fin (K + 1), h b ^ (j : ℕ) := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [reidxMat]
  · intro i j hij
    have : ¬ (i : ℕ) ≤ j := by simp only [id] at hij; omega
    simp only [reidxMat, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun h => absurd h this

theorem contDiff_reidxMat {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (j k : Fin (K + 1)) :
    ContDiff ℝ ∞ fun b => reidxMat h c b j k := by
  simp only [reidxMat, Matrix.of_apply]
  split_ifs
  · exact ((hh.pow _).mul contDiff_const).mul contDiff_const
  · exact contDiff_const

/-- **Lemma REIDX.** Where `h ≠ 0`, the coefficient fields of `X̂_{c + t h}` and those of `X̂_s`
have the same Lie evaluation. -/
theorem lieEval_reindex {Xh : Fin (K + 1) → E → E} (hXh : ∀ k, ContDiff ℝ ∞ (Xh k)) {h : E → ℝ}
    (hh : ContDiff ℝ ∞ h) (c : ℝ) {p : E} (hp : h p ≠ 0) :
    lieEval (reindex Xh h c) p = lieEval Xh p := by
  classical
  set U : Set E := {b | h b ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hh.continuous continuous_const
  have hM := contDiff_reidxMat (K := K) hh c
  have hC : ∀ j, ContDiff ℝ ∞ (reindex Xh h c j) := fun j =>
    ContDiff.sum fun k _ => (hM j k).smul (hXh k)
  refine lieEval_eq_of_locSpan hXh hC hU (fun j => ?_) (fun k => ?_) hp
  · exact TwoScale.locSpan_sum Finset.univ (fun k => (hM j k).contDiffOn)
      (fun k => LieSpan.gen k) fun _ _ => rfl
  · refine TwoScale.locSpan_sum (B := reindex Xh h c) Finset.univ
      (ψ := fun j b => ((reidxMat (K := K) h c b).det)⁻¹ * (reidxMat (K := K) h c b).adjugate k j)
      (fun j => ?_) (fun j => LieSpan.gen j) fun b hb => ?_
    · exact ((TwoScale.contDiff_det hM).contDiffOn.inv fun b hb => by
        rw [det_reidxMat]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hb).mul
        (TwoScale.contDiff_adjugate hM k j).contDiffOn
    · have hdet : (reidxMat (K := K) h c b).det ≠ 0 := by
        rw [det_reidxMat]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hb
      simp only [reindex, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have e : ∀ k', ∑ j, (((reidxMat (K := K) h c b).det)⁻¹
          * (reidxMat (K := K) h c b).adjugate k j) * reidxMat h c b j k'
          = if k = k' then 1 else 0 := by
        intro k'
        have := congr_fun (congr_fun (Matrix.adjugate_mul (reidxMat (K := K) h c b)) k) k'
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
        simp only [mul_assoc, ← Finset.mul_sum, this]
        split_ifs <;> field_simp
      simp only [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end LiftTL

end ConservationLaws
