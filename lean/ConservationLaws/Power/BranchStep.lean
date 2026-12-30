/-
The one-variable core of Lemma `app-lem:goodstep` (sections/appendix/g-other.tex): at a simple
zero `τ` of `W`, an identity `c · W(t)^ρ · Ψ(t) = G(t)` for `t > τ`, with `Ψ`, `G` analytic and
`ρ` not an integer, forces `Ψ = 0`, and then `Ψ = 0` on every preconnected set on which `Ψ` is
analytic and which contains `τ`.

The paper divides by `v^m_n` and works with the meromorphic `Φ^m_{j,n}`; we keep the cleared
function `Ψ = v Φ`, which is analytic, and use the exponent `ρ = r - 1` in Lemma
`app-lem:branch` (`ConservationLaws.branch`).
-/
import ConservationLaws.Branch
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace ConservationLaws

open scoped Topology ContDiff
open Filter Set

/-- `y ↦ y^ρ` is analytic at every `x > 0`. -/
theorem analyticAt_rpow_const_of_pos {x ρ : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun y : ℝ => y ^ ρ) x :=
  (Real.contDiffAt_rpow_const_of_ne (n := ω) (p := ρ) hx.ne').analyticAt

/-- `t ↦ f(t)^ρ` is analytic where `f` is analytic and positive. -/
theorem AnalyticAt.rpow_const_of_pos {f : ℝ → ℝ} {x ρ : ℝ} (hf : AnalyticAt ℝ f x)
    (hx : 0 < f x) : AnalyticAt ℝ (fun t => f t ^ ρ) x :=
  AnalyticAt.comp (g := fun y : ℝ => y ^ ρ) (f := f) (analyticAt_rpow_const_of_pos hx) hf

/-- **The step of Lemma `app-lem:goodstep` at one zero.** Let `W` be analytic at `τ` with
`W(τ) = 0` and `W'(τ) > 0`, let `G` be analytic at `τ`, `Ψ` analytic on a preconnected set `J`
containing `τ`, `c ≠ 0`, and `ρ` not an integer. If `c W(t)^ρ Ψ(t) = G(t)` for `t > τ` near
`τ`, then `Ψ = 0` on `J`. -/
theorem eqOn_zero_of_rpow_branch {J : Set ℝ} (hJ : IsPreconnected J) {τ : ℝ} (hτ : τ ∈ J)
    {Ψ W G : ℝ → ℝ} (hΨ : AnalyticOnNhd ℝ Ψ J) (hW : AnalyticAt ℝ W τ) (hW0 : W τ = 0)
    (hWd : 0 < deriv W τ) (hG : AnalyticAt ℝ G τ) {c ρ : ℝ} (hc : c ≠ 0)
    (hρ : ∀ n : ℤ, ρ ≠ n) (h : ∀ᶠ t in 𝓝[>] τ, c * W t ^ ρ * Ψ t = G t) : EqOn Ψ 0 J := by
  set e := dslope W τ with he
  have hea : AnalyticAt ℝ e τ := hW.dslope τ
  have heτ : 0 < e τ := by rw [he, dslope_same]; exact hWd
  have hWe : ∀ t, W t = (t - τ) * e t := fun t => by
    have := sub_smul_dslope W τ t
    rw [hW0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hepos : ∀ᶠ t in 𝓝 τ, 0 < e t := hea.continuousAt.eventually (lt_mem_nhds heτ)
  set M : ℝ → ℝ := fun t => c * e t ^ ρ * Ψ t with hM
  have hMa : AnalyticAt ℝ M τ :=
    (analyticAt_const.mul (AnalyticAt.rpow_const_of_pos hea heτ)).mul (hΨ τ hτ)
  have hI : ∀ᶠ t in 𝓝[>] τ, (t - τ) ^ ρ * M t = G t := by
    filter_upwards [h, nhdsWithin_le_nhds hepos, self_mem_nhdsWithin] with t ht hpos htτ
    have htτ' : 0 ≤ t - τ := sub_nonneg.mpr (le_of_lt htτ)
    rw [← ht, hWe t, Real.mul_rpow htτ' hpos.le]
    simp only [hM]
    ring
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hI
  have hε : 0 < u - τ := sub_pos.mpr hu
  obtain ⟨hM0, -⟩ := branch (τ := τ) (ε := u - τ) hρ hε hMa.meromorphicAt hG.meromorphicAt
    (fun t ht => hsub (by simpa using ht))
  have hΨ0 : ∀ᶠ t in 𝓝[≠] τ, Ψ t = 0 := by
    filter_upwards [hM0, nhdsWithin_le_nhds hepos] with t ht hpos
    simp only [hM] at ht
    rcases mul_eq_zero.mp ht with h1 | h1
    · exact absurd h1 (mul_ne_zero hc (Real.rpow_pos_of_pos hpos ρ).ne')
    · exact h1
  exact hΨ.eqOn_zero_of_preconnected_of_frequently_eq_zero hJ hτ hΨ0.frequently

end ConservationLaws
