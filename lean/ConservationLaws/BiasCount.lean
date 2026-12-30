/-
Theorem `app-m-thm:ext` (ii) (sections/appendix/e-monomial-proof.tex): the count with biases,
for `σ(z) = c (z - z_0)^r`, `r ≥ 2`, `c ≠ 0`, and **any** architecture with biases. This is the
case of monomials of degree at least two of Theorem `thm:complete` of the main text.

* `Graph.lieRank_shift`: replacing every hidden bias `b` by `b - z_0` (an isometry of the
  parameter space) reduces `σ(z) = σ_0(z - z_0)` to `σ_0` (first sentence of the proof).
* `layered.exists_le_lieRank_bias`: `K(θ) ≥ D - S` at some parameter.
* `layered.monomial_bias`: `K(θ) = D - S` off the zero set of a real-analytic function which is
  not identically zero.
-/
import ConservationLaws.LimitBias
import ConservationLaws.ScalarReduction

namespace ConservationLaws

open scoped Classical ContDiff
open Module Set

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The vector which has the entry `-z_0` at the bias of every hidden neuron. -/
noncomputable def shiftVec (z₀ : ℝ) : G.Param :=
  paramOf (fun _ _ => 0) (fun v => if G.IsHidden v then -z₀ else 0)

theorem weight_shift (z₀ : ℝ) (θ : G.Param) (a v : V) :
    weight (θ + G.shiftVec z₀) a v = weight θ a v := by
  rw [weight_add, shiftVec, weight_paramOf]; simp

theorem bias_shift (z₀ : ℝ) (hb : ∀ v, G.IsHidden v → G.biased v) (θ : G.Param) (v : V) :
    bias (θ + G.shiftVec z₀) v = bias θ v + if G.IsHidden v then -z₀ else 0 := by
  rw [bias_add, shiftVec, bias_paramOf]
  by_cases h : G.IsHidden v
  · simp [h, hb v h]
  · simp [h]

/-- The forward pass for `σ_0(· - z_0)` at `θ` is the forward pass for `σ_0` at the parameter
with shifted hidden biases. -/
theorem pre_shift (σ₀ : ℝ → ℝ) (z₀ : ℝ) (hb : ∀ v, G.IsHidden v → G.biased v) (θ : G.Param)
    (x : G.Input → ℝ) (v : V) :
    G.pre (fun z => σ₀ (z - z₀)) θ x v
      = G.pre σ₀ (θ + G.shiftVec z₀) x v + if G.IsHidden v then z₀ else 0 := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [pre_eq_sum_ite, pre_eq_sum_ite, bias_shift z₀ hb]
    have hsum : ∀ a ∈ (Finset.univ : Finset V),
        (if G.adj a v then weight θ a v * G.act (fun z => σ₀ (z - z₀)) θ x a else 0)
          = if G.adj a v then weight (θ + G.shiftVec z₀) a v
              * G.act σ₀ (θ + G.shiftVec z₀) x a else 0 := by
      intro a _
      by_cases h : G.adj a v
      · simp only [h, ↓reduceIte, weight_shift]
        congr 1
        by_cases ha : G.IsInput a
        · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ha]
        · have hhid : G.IsHidden a := by
            refine ⟨?_, v, h⟩
            by_contra hne
            exact ha fun a' ha' => hne ⟨a', ha'⟩
          rw [act_of_not_isInput _ _ _ ha, act_of_not_isInput _ _ _ ha, ih a h]
          simp [hhid]
      · simp [h]
    rw [Finset.sum_congr rfl hsum]
    by_cases hv : G.IsHidden v
    · simp only [hv, ↓reduceIte]; ring
    · simp [hv]

/-- **The shift of the biases** (proof of Theorem `app-m-thm:ext` (ii), first sentence): the
number `K(θ)` for `σ_0(· - z_0)` is the number `K` for `σ_0` at the parameter with all hidden
biases shifted by `-z_0`. -/
theorem lieRank_shift {σ₀ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ₀ univ) (z₀ : ℝ)
    (hb : ∀ v, G.IsHidden v → G.biased v) (θ : G.Param) :
    (G.family (fun z => σ₀ (z - z₀)) ∅).lieRank θ
      = (G.family σ₀ ∅).lieRank (θ + G.shiftVec z₀) := by
  have hσ1 : AnalyticOnNhd ℝ (fun z => σ₀ (z - z₀)) univ := fun z _ =>
    AnalyticAt.comp (g := σ₀) (f := fun z : ℝ => z - z₀) (hσ (z - z₀) (mem_univ _))
      ((analyticAt_id (𝕜 := ℝ) (z := z)).sub analyticAt_const)
  have hout : ∀ o : G.Output, ¬ G.IsHidden o.1 := fun o h => by
    obtain ⟨t, ht⟩ := h.2
    exact o.2.2 t ht
  have hfield : ∀ (x : G.Input → ℝ) (o : G.Output) (p : G.Param),
      (G.family (fun z => σ₀ (z - z₀)) ∅).field p x o
        = (G.family σ₀ ∅).field (p + G.shiftVec z₀) x o := by
    intro x o p
    have hf : (fun θ' => (G.family (fun z => σ₀ (z - z₀)) ∅).f θ' x o)
        = fun θ' => (fun q => (G.family σ₀ ∅).f q x o) (θ' + G.shiftVec z₀) := by
      funext θ'
      show G.pre (fun z => σ₀ (z - z₀)) θ' x o = G.pre σ₀ (θ' + G.shiftVec z₀) x o
      rw [pre_shift σ₀ z₀ hb]; simp [hout o]
    unfold Family.field gradient
    rw [hf]
    congr 1
    exact fderiv_comp_add_right (f := fun q => (G.family σ₀ ∅).f q x o) (G.shiftVec z₀)
  have h := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ G.Param) (G.shiftVec z₀)
    (B := (G.family (fun z => σ₀ (z - z₀)) ∅).gens) (B' := (G.family σ₀ ∅).gens)
    (fun k => G.contDiff_field hσ1 k.1 k.2) (fun k => G.contDiff_field hσ k.1 k.2)
    (fun k p => hfield k.1 k.2 p) θ
  rw [Family.lieRank_eq, Family.lieRank_eq, ← h]
  rfl

end Graph

namespace layered

variable {h : ℕ}

theorem biased_of_isHidden (d : Fin (h + 1) → ℕ) (v : LayeredVertex d)
    (hv : (layered d True).IsHidden v) : (layered d True).biased v :=
  ⟨trivial, hv.1⟩

/-- The lower bound of Theorem `app-m-thm:ext` (ii) for `z_0 = 0`. -/
theorem exists_le_lieRank_bias₀ {cc : ℝ} (hcc : cc ≠ 0) (s : ℕ) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  obtain ⟨θ', hθ'⟩ := LimitBias.exists_le_lieRank_of_widths hcc s hh (sc d) (sc_zero d)
    (sc_last d) (sc_pos hd)
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * z ^ (s + 2)) univ :=
    fun z _ => analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ) (z := z)).pow (s + 2))
  have hH : PropertyH (fun z : ℝ => cc * z ^ (s + 2)) 1 0 ((s + 2 : ℕ) : ℝ) := by
    have := propertyH_pow cc 0 (n := s + 2) (by omega)
    simpa using this
  exact exists_le_lieRank_of_scalar d hd (by omega) hσ hH one_ne_zero θ' hθ'

/-- **The lower bound of Theorem `app-m-thm:ext` (ii)**: for `σ(z) = c (z - z_0)^r`, `c ≠ 0`,
`r ≥ 2`, and any architecture with biases there is a parameter with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_bias {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r)
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_le_lieRank_bias₀ hcc s hh d hd
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * z ^ (s + 2)) univ :=
    fun z _ => analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ) (z := z)).pow (s + 2))
  refine ⟨θ - (layered d True).shiftVec z₀, ?_⟩
  have := Graph.lieRank_shift (G := layered d True) hσ z₀ (biased_of_isHidden d)
    (θ - (layered d True).shiftVec z₀)
  rw [sub_add_cancel] at this
  rw [this]
  exact hθ

/-- **Theorem `app-m-thm:ext` (ii)** (the case of monomials of degree at least two of Theorem
`thm:complete`). Let `σ(z) = c (z - z_0)^r` with `c ≠ 0` and an integer `r ≥ 2`, and let
`d = (d_0, …, d_h)` be any architecture with biases (`h ≥ 1` layers of weights, positive
widths). Then there is a real-analytic function `g` on the parameter space, not identically
zero, such that `K(θ) + S = D` for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_bias {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden = finrank ℝ (layered d True).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * (z - z₀) ^ r) univ := fun z _ =>
    analyticAt_const.mul (((analyticAt_id (𝕜 := ℝ) (z := z)).sub analyticAt_const).pow r)
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_bias hcc z₀ hr hh d hd
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d True).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d True) hσ
    (propertyH_pow cc z₀ (n := r) (by omega)) (Or.inl (biased_of_isHidden d)) θ
  have := hgK θ hθ
  omega

end layered

end ConservationLaws
