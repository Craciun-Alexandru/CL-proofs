/-
**The chain lemma in the general case and for all Möbius activations** (Section `an-rad`, lemma
"Each scalar chain for this `M` has full generic Lie rank"; blueprint
blueprint `paths`, B4 and Part E6).

* `lieDim_chainField_of_b_ne_zero`: for `b ≠ 0` (this contains the paper's general case
  `b c ≠ 0`, both sub-cases `a c ≠ 0` and `a = 0`, and also the affine case `c = 0`) the chain
  fields of every length `N + 1` have full rank `N + 1` at some point. Induction on the length
  with the full-rank step `exists_lieDim_ghat` (`Paths/FullStep.lean`, Frobenius and the
  implicit function theorem); the obstruction `T_tail ψ = M⁻¹_* H` is excluded by Step 1 of the
  auxiliary assertion (`stepOne`, `Paths/StepOne.lean`), because the `∂_Y`-coefficient of
  `M⁻¹_* H` is `bd/(ad - bc) ≠ 0`.
* `fullRank_chain_mobius`: under the hypotheses of `AnalyticStatement.algRadMobiusUnbiased`
  that are used (`σ` real-analytic, `(c z^m + d) σ(z)^m = a z^m + b`, `m ≥ 1`, `ad - bc ≠ 0`,
  `(b, c) ≠ (0, 0)`), every bias-free scalar chain `(1, …, 1)` has full Lie rank at some
  parameter (with `fullRank_chain_borel` for `b = 0`).

*Difference from the paper:* the paper proves the full-rank step with the complete auxiliary
assertion "`Tφ = C` constant implies `C ∈ ℝH` and `φ = C_H t₁ + const`" (with the cases `p`
integral or not, `ac ≠ 0`, `a = 0`, and the assertion at lengths `n - 1` and `n - 2`). Only its
first step (the coefficient of the negative power vanishes) is needed: the constant
`M⁻¹_* H` (in the coordinates here) has a nonzero coefficient exactly there.
-/
import ConservationLaws.Paths.FullStep
import ConservationLaws.Paths.StepOne
import ConservationLaws.Paths.BorelChain

namespace ConservationLaws

namespace Paths

open Mobius VectorField Filter Topology Module Set OnePower
open scoped ContDiff Classical

variable {m : ℕ} {a b c d : ℝ}

/-- The tail fields lie in the Lie algebra of the `S_k`. -/
theorem lieDim_chainField_le_Sf (hΔ : a * d - b * c ≠ 0) (n : ℕ) (q : Fin n → ℝ) :
    lieDim (chainField m a b c d n) q ≤ lieDim (Sf m a b c d n) q := by
  refine Submodule.finrank_mono (lieEval_mono (fun l => ?_) q)
  have e : chainField m a b c d n l = ∑ k, pushMat d (-b) (-c) a l k • Sf m a b c d n k := by
    funext q'
    rw [chainField_eq_sum_Sf hΔ, Finset.sum_apply]
    rfl
  rw [e]
  exact LieSpan.sum _ Finset.univ_nonempty fun k _ => (LieSpan.gen k).smul _

/-- `ghat (S)` is obtained from the chain fields of the next length by the factors `λ^{∓1}`. -/
theorem lieDim_ghat_le_chainField (n : ℕ) (x : Fin (n + 1) → ℝ) :
    lieDim (ghat (Sf m a b c d n)) x ≤ lieDim (chainField m a b c d (n + 1)) x := by
  have hexp : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun s : Fin (n + 1) → ℝ => Real.exp (r * s 0)) univ :=
    fun r => (contDiff_exp_coord r 0).contDiffOn
  have hloc : ∀ k, LocSpan (chainField m a b c d (n + 1)) univ
      (ghat (Sf m a b c d n) k) := by
    intro k
    fin_cases k
    · refine .of (hexp (-(m : ℝ))) (.gen 0) fun s _ => ?_
      rw [chainField_succ_zero]
      simp only [smul_smul]
      rw [← Real.exp_add, show -(m : ℝ) * s 0 + m * s 0 = 0 by ring, Real.exp_zero, one_smul]
      rfl
    · refine .of (ψ := fun _ => 1) contDiffOn_const (.gen 1) fun s _ => ?_
      rw [chainField_succ_one, one_smul]
      rfl
    · refine .of (hexp (m : ℝ)) (.gen 2) fun s _ => ?_
      rw [chainField_succ_two]
      simp only [smul_smul]
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]
      rfl
  exact Submodule.finrank_mono (TwoScale.lieEval_le_of_locSpan (contDiff_chainField _)
    isOpen_univ hloc (mem_univ x))

/-- **The obstruction is excluded** (Step 1 of the auxiliary assertion): for `b, d ≠ 0` there
is no local function `ψ` on `ℝ^{N+1}` with `Sψ = H`, i.e. `T_tail ψ = M⁻¹_* H`. -/
theorem no_local_solution (hm : 1 ≤ m) (hb : b ≠ 0) (hd : d ≠ 0) (hΔ : a * d - b * c ≠ 0)
    (N : ℕ) (q₀ : Fin (N + 1) → ℝ) (ψ : (Fin (N + 1) → ℝ) → ℝ) :
    ¬ ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ ψ q ∧ fderiv ℝ ψ q (Sf m a b c d (N + 1) 0 q) = 0
      ∧ fderiv ℝ ψ q (Sf m a b c d (N + 1) 1 q) = 1
      ∧ fderiv ℝ ψ q (Sf m a b c d (N + 1) 2 q) = 0 := by
  intro h
  have hval : ∀ q, fderiv ℝ ψ q (Sf m a b c d (N + 1) 0 q) = 0 →
      fderiv ℝ ψ q (Sf m a b c d (N + 1) 1 q) = 1 →
      fderiv ℝ ψ q (Sf m a b c d (N + 1) 2 q) = 0 → ∀ l,
      fderiv ℝ ψ q (chainField m a b c d (N + 1) l q) = pushMat d (-b) (-c) a l 1 := by
    intro q h0 h1 h2 l
    rw [chainField_eq_sum_Sf hΔ, map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, h0, h1, h2]
    ring
  have h0 := stepOne hm (φ := ψ) (x₀ := q₀) (C0 := pushMat d (-b) (-c) a 0 1)
    (C1 := pushMat d (-b) (-c) a 1 1) (by
      filter_upwards [h] with q hq
      obtain ⟨hq, e0, e1, e2⟩ := hq
      exact ⟨hq.of_le (by simp), hval q e0 e1 e2 0, hval q e0 e1 e2 1⟩)
  rw [pushMat_inv_zero_one] at h0
  exact mul_ne_zero (inv_ne_zero hΔ) (mul_ne_zero hb hd) h0

theorem lieDim_le_card {n : ℕ} (B : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    lieDim B x ≤ n :=
  (Submodule.finrank_le _).trans (by simp)

/-- **The chain lemma for `b ≠ 0`** (the paper's general case `bc ≠ 0` with its sub-cases
`ac ≠ 0` and `a = 0`, and the affine case `c = 0`): the chain fields of length `N + 1` have full
rank at some point. -/
theorem lieDim_chainField_of_b_ne_zero (hm : 1 ≤ m) (hb : b ≠ 0) (hd : d ≠ 0)
    (hΔ : a * d - b * c ≠ 0) :
    ∀ N : ℕ, ∃ s, lieDim (chainField m a b c d (N + 1)) s = N + 1
  | 0 => by
    refine ⟨0, le_antisymm (lieDim_le_card _ _) ?_⟩
    have hv := (LieSpan.gen (B := chainField m a b c d 1) 1).mem_lieEval 0
    have hne : chainField m a b c d 1 1 0 ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [chainField, H] at this
    show 1 ≤ lieDim _ _
    rw [lieDim, Submodule.one_le_finrank_iff]
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv
    exact hne hv
  | N + 1 => by
    obtain ⟨s, hs⟩ := lieDim_chainField_of_b_ne_zero hm hb hd hΔ N
    have hfull : ∃ q, lieDim (Sf m a b c d (N + 1)) q = N + 1 :=
      ⟨s, le_antisymm (lieDim_le_card _ _) (hs.symm.le.trans (lieDim_chainField_le_Sf hΔ _ s))⟩
    obtain ⟨x, hx⟩ := exists_lieDim_ghat (fun k => contDiff_Sf (N + 1) k) hfull
      (no_local_solution hm hb hd hΔ N)
    exact ⟨x, le_antisymm (lieDim_le_card _ _) (hx.symm.le.trans (lieDim_ghat_le_chainField _ x))⟩

/-- **The chain lemma, `b ≠ 0`, for the network**: the bias-free chain `(1, …, 1)` with
`h ≥ 1` weight layers has full Lie rank `K = D = h` at some positive parameter. -/
theorem fullRank_chain_of_b_ne_zero {σ : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ univ)
    (hσ : MobiusNormal σ m a b c d) (hb : b ≠ 0) {h : ℕ} {dd : Fin (h + 1) → ℕ}
    (hd1 : ∀ ℓ, dd ℓ = 1) (hh : 0 < h) :
    ∃ s, ((layered dd False).family σ ∅).lieRank (expChart hd1 s)
      = finrank ℝ (layered dd False).Param := by
  obtain ⟨N, rfl⟩ : ∃ N, h = N + 1 := ⟨h - 1, by omega⟩
  obtain ⟨s, hs⟩ := lieDim_chainField_of_b_ne_zero hσ.one_le hb hσ.d_ne hσ.det_ne N
  refine ⟨s, le_antisymm (Submodule.finrank_le _) ?_⟩
  have h1 := lieDim_chainField_le_lieRank hd1 hσ hσa hh s
  rw [hs] at h1
  rw [finrank_chain_param hd1]
  exact h1

/-- **The chain lemma** (Section `an-rad`, lemma "Each scalar chain for this `M` has full generic
Lie rank"): let `σ` be real-analytic with `(c z^m + d) σ(z)^m = a z^m + b` for all real `z`,
`m ≥ 1`, `ad - bc ≠ 0` and `M` not a dilation (`b ≠ 0 ∨ c ≠ 0`). Then every bias-free scalar
chain `(1, …, 1)` with `h ≥ 1` weight layers has full Lie rank `K = D = h` at some parameter.

These are the hypotheses of `AnalyticStatement.algRadMobiusUnbiased` on `σ` except `¬ IsRat σ`,
the minimality of `m`, `m ≥ 2` (only `m ≥ 1` is used) and `d ≠ 0` (a consequence). -/
theorem fullRank_chain_mobius {σ : ℝ → ℝ} (hσa : AnalyticOnNhd ℝ σ univ) (hm : 1 ≤ m)
    (hΔ : a * d - b * c ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0)
    (heq : ∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) {h : ℕ} {dd : Fin (h + 1) → ℕ}
    (hd1 : ∀ ℓ, dd ℓ = 1) (hh : 0 < h) :
    ∃ θ, ((layered dd False).family σ ∅).lieRank θ = finrank ℝ (layered dd False).Param := by
  have hσ := MobiusNormal.of_eq hm hΔ heq
  by_cases hb : b = 0
  · have hc : c ≠ 0 := hbc.resolve_left (not_not.mpr hb)
    exact ⟨_, fullRank_chain_borel hσa hσ (.inr ⟨hb, hc⟩) hd1 hh⟩
  · obtain ⟨s, hs⟩ := fullRank_chain_of_b_ne_zero hσa hσ hb hd1 hh
    exact ⟨_, hs⟩

end Paths

end ConservationLaws
