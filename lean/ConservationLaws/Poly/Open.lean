/-
Openness and dimension facts used in the genericity argument of Step N4 of
blueprint `polynomial`: the backward values are continuous in the parameter, the Krylov
condition and the nondegeneracy conditions of Lemma R are open in the slow point, and a
subspace of `V × Y` whose projection to `V` is onto has dimension `dim V + dim (vertical part)`.
-/
import ConservationLaws.Poly.Read
import ConservationLaws.ForMathlib.Krylov

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

open Set Module Filter
open scoped Topology ContDiff Classical

/-! ### Continuity of the backward values -/

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The backward values are continuous in the parameter when `σ` and `σ'` are continuous. -/
theorem continuous_back {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ' : Continuous (deriv σ))
    (x : G.Input → ℝ) (o v : V) : Continuous (fun θ : G.Param => G.back σ θ x o v) := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = o
    · subst hvo; simp only [Graph.back_self]; exact continuous_const
    have e : (fun θ : G.Param => G.back σ θ x o v) = fun θ => deriv σ (G.pre σ θ x v)
        * ∑ s, if G.adj v s then weight θ v s * G.back σ θ x o s else 0 := by
      funext θ; rw [Graph.back_eq_ite]; simp only [hvo, ↓reduceIte]
    rw [e]
    refine (hσ'.comp (continuous_pre hσ x v)).mul (continuous_finsetSum _ fun s _ => ?_)
    by_cases h : G.adj v s
    · simp only [h, ↓reduceIte]
      have hw : Continuous fun θ : G.Param => weight θ v s := by
        rw [weight_eq_weightL]; exact (weightL (G := G) v s).continuous
      exact hw.mul (ih s h)
    · simp only [h, ↓reduceIte]; exact continuous_const

end Graph

/-! ### Openness of the Krylov condition -/

section krylov

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fderiv_partial_eq {g : V × Y → V} (hg : Differentiable ℝ g) (y : Y) :
    fderiv ℝ (fun w => g (w, y)) 0 = (fderiv ℝ g (0, y)).comp (ContinuousLinearMap.inl ℝ V Y) :=
  ((hg (0, y)).hasFDerivAt.comp (0 : V) (hasFDerivAt_prodMk_left (0 : V) y)).fderiv

theorem continuous_krylov {g : V × Y → V} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    Continuous fun y : Y => ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j) (g (0, y)) := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hL : Continuous fun y : Y => fderiv ℝ (fun w => g (w, y)) 0 := by
    simp_rw [fderiv_partial_eq hd]
    exact ((hg.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  exact ((hL.neg).pow j).clm_apply (hg.continuous.comp (continuous_const.prodMk continuous_id))

/-- **The Krylov condition is open** in the slow point. -/
theorem isOpen_krylov {g : V × Y → V} (hg : ContDiff ℝ ∞ g) :
    IsOpen {y : Y | Submodule.span ℝ (range fun j : ℕ =>
      ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j) (g (0, y))) = ⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro y₀ hy₀
  set u : Y → ℕ → V := fun y j => ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j) (g (0, y)) with hu
  obtain ⟨F, hli, hsp⟩ := TwoScale.exists_fin_linearIndependent (u y₀)
  have hr : finrank ℝ (Submodule.span ℝ (range (u y₀))) = finrank ℝ V := by
    rw [show Submodule.span ℝ (range (u y₀)) = ⊤ from hy₀, finrank_top]
  have hc : Continuous fun y => (fun k => u y (F k)) :=
    continuous_pi fun k => continuous_krylov hg (F k)
  have hev := hc.continuousAt.eventually (LinearIndependent.eventually hli)
  filter_upwards [hev] with y hy
  have htop := hy.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hr])
  refine eq_top_iff.mpr (htop.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨k, rfl⟩
  exact ⟨F k, rfl⟩

end krylov

end ConservationLaws
