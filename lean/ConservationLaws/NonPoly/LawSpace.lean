/-
The space used for Lemma `na-lem:sep` in the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, paragraph after equation `na-eq:law`).

The paper applies Lemma `na-lem:sep` to the row of `u_i` in equation `na-eq:law`, "with a space
`V` which contains `V_{h-1}` and the constants". In that relation the coefficient of `σ(u_i)` is
`∂_{v_i} Φ`, the coefficient of `σ'(u_i)` is `v_i F_i^x Φ ∈ V_{h-1}`, and the remaining term is
`∂_β Φ + Σ_{j ≠ i} (σ(u_j) ∂_{v_j} Φ + v_j σ'(u_j) F_j^x Φ)`. This term lies in
`ℝ + Σ_{j ≠ i} (ℝ σ(u_j) + σ'(u_j) V_{h-1})`, which does not depend on the row of `u_i`, but
in general not in `ℝ + V_{h-1}`. The space for the row of `u_i` must therefore be
`ℝ + V_{h-1} + Σ_{j ≠ i} (ℝ σ(u_j) + σ'(u_j) V_{h-1})`.

The smallest instance: a network with biases whose layer `1 = h - 1` has two neurons, for
example the widths `(1, 2, 1)`. Then `V_1` is spanned by `x` and `1`, and
`sigma_not_mem_layer_one` shows that `σ(u_2)` is not of the form `c + y` with `y` a variation of
`u_1`, as soon as `σ` is not affine and the weight of `u_2` is not zero.

* `pa_one`: `u_v = (Σ w) x + b` for a neuron `v` of the first layer.
* `not_affine_comp`: `σ(w x + b)` is not affine in `x` if `σ` is not affine and `w ≠ 0`.
* `sigma_not_mem_layer_one`: the witness.
-/
import ConservationLaws.NonPoly.Exact

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- A pre-activation of the first layer: `u_v = (Σ w) x + b`. -/
theorem pa_one (σ : ℝ → ℝ) (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param) (x : ℝ)
    (hk : 1 < h + 1) (j : Fin (d ⟨1, hk⟩)) :
    pa σ θ x ⟨⟨1, hk⟩, j⟩
      = (∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨⟨1, hk⟩, j⟩) * x
        + Graph.bias θ ⟨⟨1, hk⟩, j⟩ := by
  unfold pa
  rw [layered.pre_eq_layer σ _ _ (ℓ' := 0) rfl, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff hd _).mpr rfl)]

/-- `σ(w x + b)` is not affine in `x` if `σ` is not affine and `w ≠ 0`. -/
theorem not_affine_comp {σ : ℝ → ℝ} (hσ : ¬ ∃ p q : ℝ, ∀ z, σ z = p * z + q) {w b : ℝ}
    (hw : w ≠ 0) : ¬ ∃ c₀ c₁ : ℝ, ∀ x, σ (w * x + b) = c₀ + c₁ * x := by
  rintro ⟨c₀, c₁, hc⟩
  refine hσ ⟨c₁ / w, c₀ - c₁ * b / w, fun z => ?_⟩
  have := hc ((z - b) / w)
  rw [show w * ((z - b) / w) + b = z by field_simp; ring] at this
  rw [this]
  field_simp
  ring

/-- **The space `ℝ + V_{h-1}` is too small for Lemma `na-lem:sep`.** For two neurons `u_j`,
`u_{j'}` of the first layer, `σ(u_j)` is not the sum of a constant and a variation of
`u_{j'}`, if `σ` is not affine and the weight of `u_j` is not zero. In a network with widths
`(1, 2, 1)` and biases, `σ(u_2)` enters the relation of `na-eq:law` for the row of `u_1` with
the coefficient `∂_{v_2} Φ`. -/
theorem sigma_not_mem_layer_one {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ)
    (hσ : ¬ ∃ p q : ℝ, ∀ z, σ z = p * z + q) (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param)
    (hk : 1 < h + 1) (j j' : Fin (d ⟨1, hk⟩))
    (hw : (∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨⟨1, hk⟩, j⟩) ≠ 0) :
    ¬ ∃ c : ℝ, ∃ y ∈ varSp σ θ ⟨⟨1, hk⟩, j'⟩, ∀ x, σ (pa σ θ x ⟨⟨1, hk⟩, j⟩) = c + y x := by
  rintro ⟨c, _, ⟨g, rfl⟩, hy⟩
  apply not_affine_comp hσ hw (b := Graph.bias θ ⟨⟨1, hk⟩, j⟩)
  refine ⟨c + Graph.bias g ⟨⟨1, hk⟩, j'⟩,
    ∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ ⟨⟨1, hk⟩, j'⟩, fun x => ?_⟩
  have := hy x
  rw [pa_one σ hd θ x hk j] at this
  rw [this]
  show c + fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨1, hk⟩, j'⟩) θ g = _
  rw [fderiv_pa_one hσd hd θ g x hk j']
  ring

end NonPoly

end ConservationLaws
