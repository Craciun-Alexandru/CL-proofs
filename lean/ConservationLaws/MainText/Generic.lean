/-
Generic parameters of a network on a graph: the complement of the zero set of one real-analytic
function which is not identically zero. Two such conditions combine into one by multiplying the
functions; here the condition "no zero coordinate" is absorbed in this way.
-/
import ConservationLaws.DagRank

namespace ConservationLaws.MainText.FC

open Set
open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- A coordinate of the parameter is a real-analytic function of the parameter. -/
theorem analyticOnNhd_coord (i : G.Index) : AnalyticOnNhd ℝ (fun θ : G.Param => θ i) univ :=
  fun θ _ => (EuclideanSpace.proj i : G.Param →L[ℝ] ℝ).analyticAt θ

/-- If `g` is real-analytic and not identically zero, then so is `θ ↦ g(θ) ∏ᵢ θᵢ`, and where it
does not vanish, `g` does not vanish and no coordinate is zero. -/
theorem exists_analytic_ne_zero_and_coord {g : G.Param → ℝ} (hg : AnalyticOnNhd ℝ g univ)
    (hg0 : ∃ θ, g θ ≠ 0) :
    ∃ g' : G.Param → ℝ, AnalyticOnNhd ℝ g' univ ∧ (∃ θ, g' θ ≠ 0) ∧
      ∀ θ, g' θ ≠ 0 → g θ ≠ 0 ∧ ∀ i, θ i ≠ 0 := by
  refine ⟨fun θ => g θ * ∏ i, θ i, fun θ _ => (hg θ (mem_univ θ)).fun_mul
    (Finset.analyticAt_fun_prod _ fun i _ => analyticOnNhd_coord i θ (mem_univ θ)), ?_, ?_⟩
  · obtain ⟨θ₀, hθ₀⟩ := hg0
    have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ =>
      (hg θ (mem_univ θ)).continuousAt
    have hd0 := Graph.dense_setOf_ne_zero (G := G) (κ := Empty) (fun j _ => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    have hd : Dense {θ : G.Param | ∀ i : G.Index, θ i ≠ 0} := by
      refine hd0.mono ?_
      intro θ hθ
      exact hθ.1
    obtain ⟨θ, hθ1, hθ2⟩ := hd.inter_open_nonempty {θ | g θ ≠ 0}
      (isOpen_ne_fun hgc continuous_const) ⟨θ₀, hθ₀⟩
    exact ⟨θ, mul_ne_zero hθ1 (Finset.prod_ne_zero_iff.mpr fun i _ => hθ2 i)⟩
  · intro θ hθ
    rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hθ
    exact ⟨hθ.1, fun i => hθ.2 i (Finset.mem_univ i)⟩

end ConservationLaws.MainText.FC
