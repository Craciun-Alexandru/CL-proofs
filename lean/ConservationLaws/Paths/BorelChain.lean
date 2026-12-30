/-
**The chain lemma for `M` affine or `M` fixing `0`** (Section `an-rad`, lemma "Each scalar chain
for this `M` has full generic Lie rank", case "If `M` fixes zero or infinity"; blueprint B3, E5):
the bias-free chain `(1, 1, …, 1)` with `h ≥ 1` weight layers has full Lie rank at the parameter
with all weights `1` (`fullRank_chain_borel`).
-/
import ConservationLaws.Paths.Borel

namespace ConservationLaws

namespace Paths

open VectorField Module Mobius OnePower
open scoped ContDiff Classical

variable {m : ℕ} {a b c d : ℝ}

theorem tail_diag {n : ℕ} (σ : ℝ) : Fin.tail (diag σ : Fin (n + 1) → ℝ) = diag σ := rfl

theorem expSum_succ (i : ℕ) (κ ρ μ σ : ℝ) :
    expSum (i + 1) (fun j => κ * ρ ^ j) (fun j => (j + 1) * μ) σ
      = Real.exp (μ * σ) * (ρ * expSum i (fun j => κ * ρ ^ j) (fun j => (j + 1) * μ) σ + κ) := by
  simp only [expSum, Finset.sum_range_succ', Finset.mul_sum, mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [show ((j : ℝ) + 1 + 1) * μ * σ = μ * σ + ((j : ℝ) + 1) * μ * σ by ring, Real.exp_add]
    ring
  · simp [mul_comm]

/-! ### `M` affine: `c = 0` -/

theorem coef_affine (hΔ : a * d - b * 0 ≠ 0) :
    ∀ (n : ℕ) (s : Fin n → ℝ) (i : Fin n), coef m a b 0 d n s i 1 = 1 ∧ coef m a b 0 d n s i 2 = 0
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => by
    refine Fin.cases ⟨rfl, rfl⟩ (fun j => ?_) i
    obtain ⟨h1, h2⟩ := coef_affine hΔ n (Fin.tail s) j
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    rw [coef_succ]
    constructor
    · simp [dil, push_one, h1, h2, ha, hd]
    · simp [dil, push_two, h1, h2]

theorem coef_affine_diag (hΔ : a * d - b * 0 ≠ 0) (σ : ℝ) :
    ∀ (n : ℕ) (i : Fin n), coef m a b 0 d n (diag σ) i 0
      = expSum i (fun j => -(b / d) * (a / d) ^ j) (fun j => (j + 1) * m) σ
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.cases (by simp [expSum, H]) (fun j => ?_) i
    have ih := coef_affine_diag hΔ σ n j
    have h1 := (coef_affine (m := m) hΔ n (diag σ) j).1
    have h2 := (coef_affine (m := m) hΔ n (diag σ) j).2
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    rw [coef_succ, tail_diag, Fin.val_succ, expSum_succ]
    simp only [dil, Matrix.cons_val_zero, push_zero, h1, h2, ih]
    simp only [diag]
    field_simp
    ring

/-! ### `M` fixing `0`: `b = 0` -/

theorem coef_fix0 (hΔ : a * d - 0 * c ≠ 0) :
    ∀ (n : ℕ) (s : Fin n → ℝ) (i : Fin n), coef m a 0 c d n s i 0 = 0 ∧ coef m a 0 c d n s i 1 = 1
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => by
    refine Fin.cases ⟨rfl, rfl⟩ (fun j => ?_) i
    obtain ⟨h0, h1⟩ := coef_fix0 hΔ n (Fin.tail s) j
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    rw [coef_succ]
    constructor
    · simp [dil, push_zero, h0, h1]
    · simp [dil, push_one, h0, h1, ha, hd]

theorem coef_fix0_diag (hΔ : a * d - 0 * c ≠ 0) (σ : ℝ) :
    ∀ (n : ℕ) (i : Fin n), coef m a 0 c d n (diag σ) i 2
      = expSum i (fun j => -(c / a) * (d / a) ^ j) (fun j => (j + 1) * (-(m : ℝ))) σ
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    refine Fin.cases (by simp [expSum, H]) (fun j => ?_) i
    have ih := coef_fix0_diag hΔ σ n j
    have h0 := (coef_fix0 (m := m) hΔ n (diag σ) j).1
    have h1 := (coef_fix0 (m := m) hΔ n (diag σ) j).2
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    rw [coef_succ, tail_diag, Fin.val_succ, expSum_succ]
    simp only [dil, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, push_two, h0, h1, ih]
    simp only [diag]
    rw [show -(m : ℝ) * σ = -(m * σ) by ring, Real.exp_neg]
    field_simp
    ring

/-! ### Full rank of the chain fields and of the network -/

theorem chainField_one_of (n : ℕ) (h1 : ∀ s i, coef m a b c d n s i 1 = 1) :
    chainField m a b c d n 1 = G0 := by
  funext s i; simp [chainField, G0, h1]

/-- **Full rank of the chain fields** in the Borel cases, at the origin. -/
theorem lieDim_chainField_borel (hσ : a * d - b * c ≠ 0) (hm : 1 ≤ m)
    (hB : (c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c ≠ 0)) (N : ℕ) :
    lieDim (chainField m a b c d (N + 1)) 0 = N + 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rcases hB with ⟨rfl, hb⟩ | ⟨rfl, hc⟩
  · have hd : d ≠ 0 := by rintro rfl; simp at hσ
    have ha : a ≠ 0 := by rintro rfl; simp at hσ
    refine lieDim_eq_of_borel _ 0 (chainField_one_of _ fun s i => (coef_affine hσ _ s i).1)
      (fun i s => coef m a b 0 d (N + 1) s i 0) (fun i => contDiff_coef _ i 0) rfl
      (κ := -(b / d)) (ρ := a / d) (μ := m) (neg_ne_zero.mpr (div_ne_zero hb hd))
      (div_ne_zero ha hd) hm' fun i => ?_
    funext σ
    exact coef_affine_diag hσ σ _ i
  · have hd : d ≠ 0 := by rintro rfl; simp at hσ
    have ha : a ≠ 0 := by rintro rfl; simp at hσ
    refine lieDim_eq_of_borel _ 2 (chainField_one_of _ fun s i => (coef_fix0 hσ _ s i).2)
      (fun i s => coef m a 0 c d (N + 1) s i 2) (fun i => contDiff_coef _ i 2) rfl
      (κ := -(c / a)) (ρ := d / a) (μ := -(m : ℝ)) (neg_ne_zero.mpr (div_ne_zero hc ha))
      (div_ne_zero hd ha) (neg_ne_zero.mpr hm') fun i => ?_
    funext σ
    exact coef_fix0_diag hσ σ _ i

theorem finrank_chain_param {h : ℕ} {dd : Fin (h + 1) → ℕ} (hd1 : ∀ ℓ, dd ℓ = 1) :
    finrank ℝ (layered dd False).Param = h := by
  rw [← (chartL hd1).toLinearEquiv.finrank_eq]
  simp

/-- **The chain lemma, Borel cases** (Section `an-rad`, lemma "Each scalar chain for this `M` has
full generic Lie rank", case "If `M` fixes zero or infinity"; blueprint B3/E5). Let `σ` be
real-analytic with `σ(z)^m = M(z^m)`, `M(t) = (at + b)/(ct + d)`, `ad - bc ≠ 0`, where `M` is
affine and not linear (`c = 0`, `b ≠ 0`) or fixes `0` and is not affine (`b = 0`, `c ≠ 0`). Then
the bias-free chain `(1, …, 1)` with `h ≥ 1` weight layers has full Lie rank `K = D = h` at the
parameter with all weights `1`. -/
theorem fullRank_chain_borel {σ : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hσ : MobiusNormal σ m a b c d) (hB : (c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c ≠ 0))
    {h : ℕ} {dd : Fin (h + 1) → ℕ} (hd1 : ∀ ℓ, dd ℓ = 1) (hh : 0 < h) :
    ((layered dd False).family σ ∅).lieRank (expChart hd1 0)
      = finrank ℝ (layered dd False).Param := by
  obtain ⟨N, rfl⟩ : ∃ N, h = N + 1 := ⟨h - 1, by omega⟩
  refine le_antisymm (Submodule.finrank_le _) ?_
  have h1 := lieDim_chainField_le_lieRank hd1 hσ hσa hh 0
  rw [lieDim_chainField_borel hσ.det_ne hσ.one_le hB N] at h1
  rw [finrank_chain_param hd1]
  exact h1

end Paths

end ConservationLaws
