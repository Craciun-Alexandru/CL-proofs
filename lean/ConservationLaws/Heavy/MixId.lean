/-
**MIX(1; 1, d²)** (blueprint `polynomial-heavy` §4.1): for the identity tail `F = Z` the AN-fields are
`X_s = s ∂_B + d² ∂_D`; the two fields `X_0 = d² ∂_D` and `X_1 = ∂_B + d² ∂_D` span the plane.
-/
import ConservationLaws.Heavy.MixStmt

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Module

theorem polyEval_anField_idTail (δ s : ℝ) (p : AnVar (Fin 1) Empty → ℝ) :
    polyEval (anField idTail 1 (δ ^ 2) s) p = Sum.elim (fun _ => s) (Sum.elim (fun _ => δ ^ 2)
      (fun e => e.elim)) := by
  funext v
  rcases v with m | m | e
  · rw [Subsingleton.elim m 0]
    simp [polyEval, anField, Jg, idTail, pderiv_X, shiftAt]
  · rw [Subsingleton.elim m 0]
    simp [polyEval, anField, Jg, idTail, pderiv_X, shiftAt]
  · exact e.elim

/-- **MIX(1; 1, d²)**: the identity tail. -/
theorem mixId : MixIdStmt := by
  intro δ hδ
  refine ⟨0, ?_⟩
  set B := fun s : ℝ => polyEval (anField idTail 1 (δ ^ 2) s)
  have hmem : ∀ s, Sum.elim (fun _ => s) (Sum.elim (fun _ => δ ^ 2) (fun e => e.elim)) ∈
      lieEval B (0 : AnVar (Fin 1) Empty → ℝ) := fun s => by
    have := (LieSpan.gen (B := B) s).mem_lieEval 0
    simpa [B, polyEval_anField_idTail] using this
  have htop : lieEval B (0 : AnVar (Fin 1) Empty → ℝ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x (Sum.inl 0)) • (Sum.elim (fun _ => (1 : ℝ)) (Sum.elim (fun _ => δ ^ 2)
          (fun e => e.elim)) - Sum.elim (fun _ => (0 : ℝ)) (Sum.elim (fun _ => δ ^ 2)
          (fun e => e.elim))) + (x (Sum.inr (Sum.inl 0)) / δ ^ 2) • Sum.elim (fun _ => (0 : ℝ))
          (Sum.elim (fun _ => δ ^ 2) (fun e => e.elim)) := by
      funext v
      rcases v with m | m | e
      · rw [Subsingleton.elim m 0]; simp
      · rw [Subsingleton.elim m 0]; simp; field_simp
      · exact e.elim
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 1) (hmem 0)))
      (Submodule.smul_mem _ _ (hmem 0))
  rw [lieDim, htop, finrank_top, Module.finrank_fintype_fun_eq_card]

end Heavy

end ConservationLaws
