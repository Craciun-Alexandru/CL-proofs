/-
The base of the depth induction of the blueprint `polynomial`: a layered network with one
layer of weights, `(d_0, d_1)`, has full Lie rank at every parameter, for every differentiable
activation: its output is affine in the parameter and the gradients at the inputs `0` and `e_a`
give all coordinate vectors (`lieRank_one_layer`).
-/
import ConservationLaws.Layered
import ConservationLaws.Backprop
import ConservationLaws.Words

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyBase

open Graph Finset Module
open scoped Classical

variable {e : Fin 2 → ℕ} {wb : Prop}

theorem layer_one_of_adj {a v : LayeredVertex e} (h : (layered e wb).adj a v) :
    a.1.val = 0 ∧ v.1.val = 1 := by
  have : a.1.val + 1 = v.1.val := h
  have := v.1.isLt
  omega

theorem layer_one_of_biased {v : LayeredVertex e} (h : (layered e wb).biased v) : v.1.val = 1 := by
  obtain ⟨-, a, ha⟩ := h
  have := v.1.isLt
  omega

variable (he : ∀ ℓ, 0 < e ℓ) (σ : ℝ → ℝ)

theorem back_out (θ : (layered e wb).Param) (x : (layered e wb).Input → ℝ)
    (o : (layered e wb).Output) {v : LayeredVertex e} (hv : v.1.val = 1) :
    (layered e wb).back σ θ x o v = if v = o.1 then 1 else 0 := by
  by_cases h : v = o.1
  · subst h; simp
  · rw [Graph.back_eq_ite, if_neg h, if_neg h]
    have : ∀ t : LayeredVertex e, ¬ (layered e wb).adj v t := fun t ht => by
      have : v.1.val + 1 = t.1.val := ht
      have := t.1.isLt
      omega
    simp [this]

include he in
theorem isOutput_of_one {v : LayeredVertex e} (hv : v.1.val = 1) : (layered e wb).IsOutput v :=
  (layered.isOutput_iff he (by omega) v).mpr hv

variable (hσ : Differentiable ℝ σ)
include hσ

theorem field_edge (θ : (layered e wb).Param) (x : (layered e wb).Input → ℝ)
    (o : (layered e wb).Output) (ed : (layered e wb).Edge) :
    ((layered e wb).family σ ∅).field θ x o (Sum.inl ed)
      = (if ed.1.2 = o.1 then 1 else 0) * x ⟨ed.1.1, (layered.isInput_iff he _).mpr
          (layer_one_of_adj ed.2).1⟩ := by
  rw [field_apply_edge hσ, back_out σ θ x o (layer_one_of_adj ed.2).2,
    layered.act_layer_zero he σ θ x _ (layer_one_of_adj ed.2).1]

theorem field_bias (θ : (layered e wb).Param) (x : (layered e wb).Input → ℝ)
    (o : (layered e wb).Output) (b : (layered e wb).Bias) :
    ((layered e wb).family σ ∅).field θ x o (Sum.inr b) = if b.1 = o.1 then 1 else 0 := by
  have := bias_field hσ θ x o b.1
  unfold bias at this
  rw [dif_pos b.2, if_pos b.2, back_out σ θ x o (layer_one_of_biased b.2)] at this
  exact this

include he in
/-- **A network with one layer of weights has full Lie rank everywhere.** -/
theorem lieRank_one_layer (θ : (layered e wb).Param) :
    ((layered e wb).family σ ∅).lieRank θ = finrank ℝ (layered e wb).Param := by
  set F := (layered e wb).family σ ∅
  rw [Family.lieRank_eq]
  have hmem : ∀ k : ((layered e wb).Input → ℝ) × (layered e wb).Output, F.field θ k.1 k.2 ∈ lieEval F.gens θ := fun k =>
    (LieSpan.gen (B := F.gens) k).mem_lieEval θ
  have hsingle : ∀ i : (layered e wb).Index,
      EuclideanSpace.single i (1 : ℝ) ∈ lieEval F.gens θ := by
    intro i
    rcases i with ed | b
    · set o : (layered e wb).Output := ⟨ed.1.2, isOutput_of_one he (layer_one_of_adj ed.2).2⟩
      set x : (layered e wb).Input → ℝ := fun u => if u.1 = ed.1.1 then 1 else 0
      have e1 : EuclideanSpace.single (Sum.inl ed) (1 : ℝ) = F.field θ x o - F.field θ 0 o := by
        ext i
        rcases i with ed' | b'
        · rw [PiLp.sub_apply, field_edge he σ hσ, field_edge he σ hσ]
          simp only [EuclideanSpace.single, Pi.zero_apply, mul_zero, sub_zero, x, o]
          by_cases h1 : ed' = ed
          · subst h1; simp
          · by_cases h2 : ed'.1.2 = ed.1.2
            · have : ed'.1.1 ≠ ed.1.1 := fun h3 => h1 (Subtype.ext (Prod.ext h3 h2))
              simp [h1, h2, this]
            · simp [h1, h2]
        · rw [PiLp.sub_apply, field_bias σ hσ, field_bias σ hσ, sub_self]
          simp [EuclideanSpace.single]
      rw [e1]
      exact sub_mem (hmem (x, o)) (hmem (0, o))
    · set o : (layered e wb).Output := ⟨b.1, isOutput_of_one he (layer_one_of_biased b.2)⟩
      have e1 : EuclideanSpace.single (Sum.inr b) (1 : ℝ) = F.field θ 0 o := by
        ext i
        rcases i with ed' | b'
        · rw [field_edge he σ hσ]
          simp [EuclideanSpace.single]
        · rw [field_bias σ hσ]
          simp only [EuclideanSpace.single, o]
          by_cases h1 : b' = b
          · subst h1; simp
          · have h2 : (b' : LayeredVertex e) ≠ b := fun h2 => h1 (Subtype.ext h2)
            simp [h1, h2]
      rw [e1]
      exact hmem (0, o)
  have htop : lieEval F.gens θ = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (layered e wb).Index ℝ).toBasis.span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simpa using hsingle i
  unfold lieDim
  rw [htop, finrank_top]

end PolyBase

end ConservationLaws
