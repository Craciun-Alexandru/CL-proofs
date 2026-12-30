/-
The exchange lemma in indexed form.

Let `A` be a subspace of dimension `n`, let `v₁, …, vₙ` be linearly independent vectors of `A`
(hence a basis of `A`) and let `(w_b)_{b ∈ β}` be linearly independent vectors of `A`. Then one
can choose `n` vectors among the `w_b` and the `v_j`, including all of the `w_b`, which are
linearly independent (hence again a basis of `A`).

The statement is independent of the project.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Function Module Submodule

namespace LinearIndependent

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The exchange lemma.** If `A` has dimension `n`, `v : Fin n → V` is a linearly independent
family in `A`, and `w : β → V` is a linearly independent family in `A`, then there is an
injective choice `c : Fin n → β ⊕ Fin n` of `n` members of the joint family `Sum.elim w v`,
containing every `w_b`, which is linearly independent. -/
theorem exists_injective_sumElim_comp {A : Submodule K V} [FiniteDimensional K A] {n : ℕ}
    (hA : finrank K A = n) {v : Fin n → V} (hv : LinearIndependent K v) (hvA : ∀ j, v j ∈ A)
    {β : Type*} [Fintype β] {w : β → V} (hw : LinearIndependent K w) (hwA : ∀ b, w b ∈ A) :
    ∃ c : Fin n → β ⊕ Fin n, Injective c ∧ (∀ b, ∃ j, c j = Sum.inl b) ∧
      LinearIndependent K (Sum.elim w v ∘ c) := by
  -- the `v_j` span `A`
  have hspanA : span K (Set.range v) = A := by
    have hle : span K (Set.range v) ≤ A := span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hvA j)
    refine eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hv, Fintype.card_fin, hA]
  set W := span K (Set.range w) with hW
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (W.mkQ ∘ v)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  -- the joint family `w`, `v ∘ a` is linearly independent
  set f : β → W := fun b => ⟨w b, subset_span ⟨b, rfl⟩⟩ with hf
  have hfli : LinearIndependent K f := LinearIndependent.of_comp W.subtype hw
  have hind : LinearIndependent K (Sum.elim w (v ∘ a)) := by
    have := LinearIndependent.sumElim_of_quotient hfli (v ∘ a) hli
    convert this using 1
  -- it spans `A`
  have hspan : span K (Set.range (Sum.elim w (v ∘ a))) = A := by
    set S := span K (Set.range (Sum.elim w (v ∘ a)))
    have hWS : W ≤ S := span_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    have hvaS : span K (Set.range (v ∘ a)) ≤ S :=
      span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inr k, rfl⟩)
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨b | k, rfl⟩
      · exact hwA b
      · exact hvA (a k)
    · rw [← hspanA]
      refine span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have h1 : W.mkQ (v j) ∈ span K (Set.range (W.mkQ ∘ v ∘ a)) := by
        rw [show W.mkQ ∘ v ∘ a = (W.mkQ ∘ v) ∘ a from rfl, hsp]
        exact subset_span ⟨j, rfl⟩
      rw [Set.range_comp, ← Submodule.map_span] at h1
      have h2 : v j ∈ Submodule.comap W.mkQ (Submodule.map W.mkQ (span K (Set.range (v ∘ a)))) := h1
      rw [Submodule.comap_map_mkQ] at h2
      exact (sup_le hWS hvaS) h2
  have hcard : Fintype.card (β ⊕ κ) = n := by
    have := finrank_span_eq_card hind
    rw [hspan, hA] at this
    exact this.symm
  set e : β ⊕ κ ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨Sum.map id a ∘ e.symm, (Sum.map_injective.mpr ⟨injective_id, ha⟩).comp e.symm.injective,
    fun b => ⟨e (Sum.inl b), by simp⟩, ?_⟩
  rw [← Function.comp_assoc, Sum.elim_comp_map, Function.comp_id]
  exact hind.comp _ e.symm.injective

end LinearIndependent
