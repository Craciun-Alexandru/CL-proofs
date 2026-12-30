/-
Feature inputs for the first layer of a network.
Paper: Proposition `prop:glue` (c), proof ("Follow the proof of the kernel theorem (i) with the
functions `h_i(α, ·)` in place of the input coordinates").

Let `G` be a network on a directed acyclic graph which receives the input `y = h(α, x)`, and let
`1, φ_1, …, φ_r` be functions of `x` such that the pre-activation parts `∑_i w_{iv} y_i + b_v` of
the vertices `v` with an input antecedent (the *first layer*), and their first-order changes,
are combinations of `1, φ_1, …, φ_r`. The graph `liftGraph G r` has the vertices of `G` which are
not inputs, and `r` new inputs, one for each `φ_i`, with an edge from every new input to every
vertex of the first layer; the vertices of the first layer are biased. Its pre-activations and
their variations agree with those of `G` (`pre_liftGraph`, `dpre_liftGraph`); in the lifted
graph the inputs `φ_i(x)` are linearly independent, as the descent requires.

* `Blocks.tvar`: the first-order change of the pre-activations of `G` when the parameter moves
  in the direction `dη` and the input `y` moves in the direction `dy`.
-/
import ConservationLaws.Blocks.RowParam

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Blocks

open Graph
open scoped Topology Classical
open Finset

variable {V : Type*} [Fintype V] (G : Graph V)

/-- A vertex of the *first layer*: it has an input antecedent. -/
def IsFirst (v : V) : Prop := ∃ a, G.adj a v ∧ G.IsInput a

/-- The vertices of the lifted graph: the vertices of `G` which are not inputs, and `r` new
inputs. -/
abbrev LiftV (r : ℕ) : Type _ := {v : V // ¬ G.IsInput v} ⊕ Fin r

/-- The edges of the lifted graph: the edges of `G` between vertices which are not inputs, and
an edge from every new input to every vertex of the first layer. -/
def liftAdj (r : ℕ) : LiftV G r → LiftV G r → Prop
  | Sum.inl a, Sum.inl v => G.adj a.1 v.1
  | Sum.inr _, Sum.inl v => IsFirst G v.1
  | _, Sum.inr _ => False

/-- The rank used for the acyclicity of the lifted graph. -/
noncomputable def liftRank (r : ℕ) : LiftV G r → ℕ
  | Sum.inl v => G.height v.1 + 1
  | Sum.inr _ => 0

theorem liftRank_lt (r : ℕ) {x y : LiftV G r} (h : liftAdj G r x y) :
    liftRank G r x < liftRank G r y := by
  rcases x with a | i <;> rcases y with v | j
  · exact Nat.succ_lt_succ (height_lt (G := G) h)
  · exact absurd h id
  · exact Nat.succ_pos _
  · exact absurd h id

/-- **The lifted graph**: the vertices of `G` which are not inputs, `r` new inputs feeding the
first layer, the edges of `G` between non-inputs; the biased vertices are those of `G` and the
vertices of the first layer. -/
noncomputable def liftGraph (r : ℕ) (hr : 0 < r) : Graph (LiftV G r) where
  adj := liftAdj G r
  acyclic := Subrelation.wf (r := InvImage (· < ·) (liftRank G r)) (fun h => liftRank_lt G r h)
    (InvImage.wf _ Nat.lt_wfRel.wf)
  biased := fun x => match x with
    | Sum.inl v => G.biased v.1 ∨ IsFirst G v.1
    | Sum.inr _ => False
  biased_not_input := by
    intro x hx
    rcases x with v | i
    · by_cases hf : IsFirst G v.1
      · exact ⟨Sum.inr ⟨0, hr⟩, hf⟩
      · have hb : G.biased v.1 := hx.resolve_right hf
        obtain ⟨a, ha⟩ := G.biased_not_input v.1 hb
        have hai : ¬ G.IsInput a := fun hai => hf ⟨a, ha, hai⟩
        exact ⟨Sum.inl ⟨a, hai⟩, ha⟩
    · exact absurd hx id

variable {G} {r : ℕ} {hr : 0 < r}

theorem liftGraph_adj_inl {a v : {v : V // ¬ G.IsInput v}} :
    (liftGraph G r hr).adj (Sum.inl a) (Sum.inl v) ↔ G.adj a.1 v.1 := Iff.rfl

theorem liftGraph_adj_inr {i : Fin r} {v : {v : V // ¬ G.IsInput v}} :
    (liftGraph G r hr).adj (Sum.inr i) (Sum.inl v) ↔ IsFirst G v.1 := Iff.rfl

theorem liftGraph_not_adj_inr {x : LiftV G r} {j : Fin r} :
    ¬ (liftGraph G r hr).adj x (Sum.inr j) := by
  rcases x with a | i <;> exact id

theorem liftGraph_isInput_inr (i : Fin r) : (liftGraph G r hr).IsInput (Sum.inr i) :=
  fun _ => liftGraph_not_adj_inr

theorem liftGraph_not_isInput_inl (v : {v : V // ¬ G.IsInput v}) :
    ¬ (liftGraph G r hr).IsInput (Sum.inl v) := by
  intro h
  by_cases hf : IsFirst G v.1
  · exact h (Sum.inr ⟨0, hr⟩) hf
  · have hv := v.2
    unfold Graph.IsInput at hv
    push Not at hv
    obtain ⟨a, ha⟩ := hv
    have hai : ¬ G.IsInput a := fun hai => hf ⟨a, ha, hai⟩
    exact h (Sum.inl ⟨a, hai⟩) ha

theorem liftGraph_isInput_iff (x : LiftV G r) :
    (liftGraph G r hr).IsInput x ↔ ∃ i, x = Sum.inr i := by
  rcases x with v | i
  · simp only [reduceCtorEq, exists_false, iff_false]
    exact liftGraph_not_isInput_inl v
  · exact ⟨fun _ => ⟨i, rfl⟩, fun _ => liftGraph_isInput_inr i⟩

theorem liftGraph_biased_inl (v : {v : V // ¬ G.IsInput v}) :
    (liftGraph G r hr).biased (Sum.inl v) ↔ G.biased v.1 ∨ IsFirst G v.1 := Iff.rfl

/-- The input of the lifted graph with the values `z_i` at the new inputs. -/
def liftIn (z : Fin r → ℝ) : (liftGraph G r hr).Input → ℝ := fun x => match x with
  | ⟨Sum.inr i, _⟩ => z i
  | ⟨Sum.inl _, _⟩ => 0

theorem act_liftGraph_inr (σ : ℝ → ℝ) (ζ : (liftGraph G r hr).Param) (z : Fin r → ℝ)
    (i : Fin r) : (liftGraph G r hr).act σ ζ (liftIn z) (Sum.inr i) = z i := by
  rw [act_of_isInput σ ζ _ (liftGraph_isInput_inr i)]
  rfl

theorem act_liftGraph_inl (σ : ℝ → ℝ) (ζ : (liftGraph G r hr).Param) (z : Fin r → ℝ)
    (v : {v : V // ¬ G.IsInput v}) : (liftGraph G r hr).act σ ζ (liftIn z) (Sum.inl v)
      = σ ((liftGraph G r hr).pre σ ζ (liftIn z) (Sum.inl v)) :=
  act_of_not_isInput σ ζ _ (liftGraph_not_isInput_inl v)

/-! ### The forward pass -/

/-- The input part `∑_{a input} w_{av} y_a` of the pre-activation of `v`. -/
noncomputable def inPart (η : G.Param) (y : G.Input → ℝ) (v : V) : ℝ :=
  ∑ a : G.Input, weight η a.1 v * y a

/-- The pre-activation splits into the input part and the part of the non-input antecedents. -/
theorem pre_eq_inPart (σ : ℝ → ℝ) (η : G.Param) (y : G.Input → ℝ) (v : V) :
    G.pre σ η y v = inPart η y v
      + ∑ a : {a : V // ¬ G.IsInput a}, weight η a.1 v * σ (G.pre σ η y a.1) + bias η v := by
  rw [pre_eq, ← Fintype.sum_subtype_add_sum_subtype G.IsInput, inPart]
  congr 2
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_of_isInput σ η y a.2]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_of_not_isInput σ η y a.2]

theorem inPart_of_not_isFirst {η : G.Param} (y : G.Input → ℝ) {v : V} (hv : ¬ IsFirst G v) :
    inPart η y v = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [weight_of_not_adj η fun h => hv ⟨a.1, h, a.2⟩, zero_mul]

variable (G r hr) in
/-- **The forward relation** between a parameter `η` of `G` at the input `y` and a parameter
`ζ` of the lifted graph at the input values `z`: equal weights between non-inputs, equal biases
off the first layer, and on the first layer
`∑_{a input} w_{av} y_a + b_v = ∑_i ζ_{iv} z_i + ζ_{b_v}`. -/
structure LiftRel (η : G.Param) (y : G.Input → ℝ) (ζ : (liftGraph G r hr).Param)
    (z : Fin r → ℝ) : Prop where
  weight_eq : ∀ a v : {v : V // ¬ G.IsInput v},
    weight ζ (Sum.inl a) (Sum.inl v) = weight η a.1 v.1
  first : ∀ v : {v : V // ¬ G.IsInput v}, IsFirst G v.1 →
    inPart η y v.1 + bias η v.1 = ∑ i, weight ζ (Sum.inr i) (Sum.inl v) * z i + bias ζ (Sum.inl v)
  bias_eq : ∀ v : {v : V // ¬ G.IsInput v}, ¬ IsFirst G v.1 → bias ζ (Sum.inl v) = bias η v.1

theorem sum_liftV (f : LiftV G r → ℝ) :
    ∑ x, f x = ∑ a : {v : V // ¬ G.IsInput v}, f (Sum.inl a) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type f

/-- **The pre-activations of the lifted graph are those of `G`.** -/
theorem pre_liftGraph (σ : ℝ → ℝ) {η : G.Param} {y : G.Input → ℝ}
    {ζ : (liftGraph G r hr).Param} {z : Fin r → ℝ} (h : LiftRel G r hr η y ζ z)
    (v : {v : V // ¬ G.IsInput v}) :
    (liftGraph G r hr).pre σ ζ (liftIn z) (Sum.inl v) = G.pre σ η y v.1 := by
  obtain ⟨v, hv⟩ := v
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [pre_eq, sum_liftV, pre_eq_inPart]
    have hhid : ∑ a : {v : V // ¬ G.IsInput v},
        weight ζ (Sum.inl a) (Sum.inl ⟨v, hv⟩)
          * (liftGraph G r hr).act σ ζ (liftIn z) (Sum.inl a)
        = ∑ a : {a : V // ¬ G.IsInput a}, weight η a.1 v * σ (G.pre σ η y a.1) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h.weight_eq, act_liftGraph_inl]
      by_cases hav : G.adj a.1 v
      · rw [ih a.1 hav a.2]
      · rw [weight_of_not_adj η hav, zero_mul, zero_mul]
    rw [hhid]
    simp only [act_liftGraph_inr]
    by_cases hf : IsFirst G v
    · have := h.first ⟨v, hv⟩ hf
      linarith
    · rw [inPart_of_not_isFirst y hf, h.bias_eq ⟨v, hv⟩ hf]
      have : ∑ i : Fin r, weight ζ (Sum.inr i) (Sum.inl ⟨v, hv⟩) * z i = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [weight_of_not_adj ζ (mt liftGraph_adj_inr.mp hf), zero_mul]
      linarith

/-! ### The variations -/

variable (G) in
/-- **The total variation** of the pre-activations of `G` when the parameter moves in the
direction `dη` and the input in the direction `dy`:
`u̇_v = ∑_a (ẇ_{av} a_a + w_{av} ȧ_a) + ḃ_v`, where `ȧ_a = dy_a` for an input and
`ȧ_a = σ'(u_a) u̇_a` otherwise. -/
noncomputable def tvar (σ : ℝ → ℝ) (η : G.Param) (y : G.Input → ℝ) (dη : G.Param)
    (dy : G.Input → ℝ) : V → ℝ :=
  G.acyclic.fix fun v rec =>
    (∑ a, if h : G.adj a v then weight dη a v * G.act σ η y a + weight η a v *
        (if ha : G.IsInput a then dy ⟨a, ha⟩ else deriv σ (G.pre σ η y a) * rec a h) else 0)
      + bias dη v

theorem tvar_eq (σ : ℝ → ℝ) (η : G.Param) (y : G.Input → ℝ) (dη : G.Param)
    (dy : G.Input → ℝ) (v : V) :
    tvar G σ η y dη dy v = (∑ a, (weight dη a v * G.act σ η y a + weight η a v *
        (if ha : G.IsInput a then dy ⟨a, ha⟩ else deriv σ (G.pre σ η y a) * tvar G σ η y dη dy a)))
      + bias dη v := by
  rw [tvar, WellFounded.fix_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.adj a v
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, weight_of_not_adj dη h, weight_of_not_adj η h, zero_mul, add_zero]

/-- The input part of the total variation:
`∑_{a input} (ẇ_{av} y_a + w_{av} dy_a)`. -/
noncomputable def inPartVar (η : G.Param) (y : G.Input → ℝ) (dη : G.Param) (dy : G.Input → ℝ)
    (v : V) : ℝ :=
  ∑ a : G.Input, (weight dη a.1 v * y a + weight η a.1 v * dy a)

theorem tvar_eq_inPartVar (σ : ℝ → ℝ) (η : G.Param) (y : G.Input → ℝ) (dη : G.Param)
    (dy : G.Input → ℝ) (v : V) :
    tvar G σ η y dη dy v = inPartVar η y dη dy v
      + ∑ a : {a : V // ¬ G.IsInput a}, (weight dη a.1 v * σ (G.pre σ η y a.1)
          + weight η a.1 v * (deriv σ (G.pre σ η y a.1) * tvar G σ η y dη dy a.1))
      + bias dη v := by
  rw [tvar_eq, ← Fintype.sum_subtype_add_sum_subtype G.IsInput, inPartVar]
  congr 2
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_of_isInput σ η y a.2]
    simp only [a.2, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [act_of_not_isInput σ η y a.2]
    simp only [a.2, ↓reduceDIte]

theorem inPartVar_of_not_isFirst {η dη : G.Param} (y dy : G.Input → ℝ) {v : V}
    (hv : ¬ IsFirst G v) : inPartVar η y dη dy v = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  have hna : ¬ G.adj a.1 v := fun h => hv ⟨a.1, h, a.2⟩
  rw [weight_of_not_adj η hna, weight_of_not_adj dη hna]
  ring

variable (G r hr) in
/-- **The variation relation**: the variation `dζ` of the lifted graph corresponds to the
variation `(dη, dy)` of `G`: equal weights between non-inputs, equal biases off the first layer,
and on the first layer `∑_{a input} (ẇ_{av} y_a + w_{av} dy_a) + ḃ_v = ∑_i dζ_{iv} z_i + dζ_{b_v}`. -/
structure LiftVarRel (η : G.Param) (y : G.Input → ℝ) (dη : G.Param) (dy : G.Input → ℝ)
    (dζ : (liftGraph G r hr).Param) (z : Fin r → ℝ) : Prop where
  weight_eq : ∀ a v : {v : V // ¬ G.IsInput v},
    weight dζ (Sum.inl a) (Sum.inl v) = weight dη a.1 v.1
  first : ∀ v : {v : V // ¬ G.IsInput v}, IsFirst G v.1 →
    inPartVar η y dη dy v.1 + bias dη v.1
      = ∑ i, weight dζ (Sum.inr i) (Sum.inl v) * z i + bias dζ (Sum.inl v)
  bias_eq : ∀ v : {v : V // ¬ G.IsInput v}, ¬ IsFirst G v.1 →
    bias dζ (Sum.inl v) = bias dη v.1

/-- **The variations of the lifted graph are the total variations of `G`.** -/
theorem dpre_liftGraph {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {η : G.Param} {y : G.Input → ℝ}
    {ζ : (liftGraph G r hr).Param} {z : Fin r → ℝ} (h : LiftRel G r hr η y ζ z)
    {dη : G.Param} {dy : G.Input → ℝ} {dζ : (liftGraph G r hr).Param}
    (hd : LiftVarRel G r hr η y dη dy dζ z) (v : {v : V // ¬ G.IsInput v}) :
    (liftGraph G r hr).dpre σ ζ (liftIn z) dζ (Sum.inl v) = tvar G σ η y dη dy v.1 := by
  obtain ⟨v, hv⟩ := v
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [dpre, fderiv_pre_eq hσ, sum_liftV, tvar_eq_inPartVar]
    have hhid : ∑ a : {v : V // ¬ G.IsInput v},
        (weight dζ (Sum.inl a) (Sum.inl ⟨v, hv⟩)
            * (liftGraph G r hr).act σ ζ (liftIn z) (Sum.inl a)
          + weight ζ (Sum.inl a) (Sum.inl ⟨v, hv⟩)
            * (if (liftGraph G r hr).IsInput (Sum.inl a) then 0
              else deriv σ ((liftGraph G r hr).pre σ ζ (liftIn z) (Sum.inl a))
                * fderiv ℝ (fun ζ' => (liftGraph G r hr).pre σ ζ' (liftIn z) (Sum.inl a)) ζ dζ))
        = ∑ a : {a : V // ¬ G.IsInput a}, (weight dη a.1 v * σ (G.pre σ η y a.1)
          + weight η a.1 v * (deriv σ (G.pre σ η y a.1) * tvar G σ η y dη dy a.1)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hd.weight_eq, h.weight_eq, act_liftGraph_inl, pre_liftGraph σ h,
        ite_eq_right_of_eq_false _ _ (eq_false (liftGraph_not_isInput_inl (hr := hr) a))]
      by_cases hav : G.adj a.1 v
      · have := ih a.1 hav a.2
        rw [dpre] at this
        rw [this]
      · rw [weight_of_not_adj η hav, weight_of_not_adj dη hav]
        ring
    rw [hhid]
    simp only [act_liftGraph_inr, liftGraph_isInput_inr, ↓reduceIte, mul_zero, add_zero]
    by_cases hf : IsFirst G v
    · have := hd.first ⟨v, hv⟩ hf
      linarith
    · rw [inPartVar_of_not_isFirst y dy hf, hd.bias_eq ⟨v, hv⟩ hf]
      have : ∑ i : Fin r, weight dζ (Sum.inr i) (Sum.inl ⟨v, hv⟩) * z i = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [weight_of_not_adj dζ (mt liftGraph_adj_inr.mp hf), zero_mul]
      linarith

end Blocks

end ConservationLaws
