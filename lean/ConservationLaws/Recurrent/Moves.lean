/-
Moves of the feedforward parameter which leave the hidden layer alone, for the proof of
Theorem `thm:recurrent`.

* `edgeVec h` is the unit vector of the weight of the edge `a → t`.
* `pre_hidden`: in a network with one hidden layer, `u_{1,v} = ∑_a U[v, a] x_a + b_v`.
* `hid_congr`: the states `h_t` and the pre-activations `u_t` depend on the feedforward
  parameter only through the pre-activations `U x + b` of the hidden neurons.
* `eq_add_of_fderiv_eq_zero`: a `C¹` function whose derivative in the direction `c` vanishes
  takes the same value at `y` and `y + c` if the segment lies in its domain.
-/
import ConservationLaws.Recurrent.Slice

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The unit vector of the weight of the edge `a → t`. -/
noncomputable def edgeVec {a t : V} (h : G.adj a t) : G.Param :=
  EuclideanSpace.single (Sum.inl ⟨(a, t), h⟩ : G.Index) 1

theorem weight_edgeVec {a t : V} (h : G.adj a t) (a' t' : V) :
    Graph.weight (edgeVec h) a' t' = if a' = a ∧ t' = t then 1 else 0 := by
  unfold Graph.weight edgeVec
  split_ifs with h1 h2 h2
  · simp [PiLp.single_apply, h2.1, h2.2]
  · simp only [PiLp.single_apply]
    rw [ite_eq_right_iff]
    intro he
    simp only [Sum.inl.injEq, Subtype.ext_iff, Prod.ext_iff] at he
    exact absurd he h2
  · exact absurd (h2.1 ▸ h2.2 ▸ h) h1
  · rfl

theorem bias_edgeVec {a t : V} (h : G.adj a t) (v : V) : Graph.bias (edgeVec h) v = 0 := by
  unfold Graph.bias edgeVec
  split_ifs <;> simp

/-- In a network with one hidden layer, `u_{1,v} = ∑_a U[v, a] x_a + b_v` for a hidden `v`. -/
theorem pre_hidden (hG : HiddenOfInput G) (σ : ℝ → ℝ) (η : G.Param) (x : G.Input → ℝ)
    {v : V} (hv : G.IsHidden v) :
    G.pre σ η x v = ∑ a : G.Input, Graph.weight η a v * x a + Graph.bias η v := by
  rw [Graph.pre_eq]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype G.IsInput]
  have h0 : ∑ a : {a : V // ¬ G.IsInput a}, Graph.weight η a v * G.act σ η x a = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ G.adj a v := fun h => a.2 (hG a v hv h)
    rw [Graph.weight_of_not_adj _ this, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Graph.act_of_isInput σ _ _ a.2]

/-- The states and pre-activations depend on the feedforward parameter only through the
pre-activations of the hidden neurons. -/
theorem hid_congr {σ : ℝ → ℝ} {θ θ' : RParam G} {xs : ℕ → G.Input → ℝ}
    (hW : wpart θ = wpart θ')
    (hpre : ∀ (t : ℕ) (v : G.Hidden), G.pre σ (eta θ) (xs t) v = G.pre σ (eta θ') (xs t) v)
    (t : ℕ) : hid G σ θ xs t = hid G σ θ' xs t ∧ preR G σ θ xs t = preR G σ θ' xs t := by
  have hW' : ∀ i, θ (Sum.inr i) = θ' (Sum.inr i) := fun i => by
    have := congrArg (fun w : WSpace G => w i) hW
    simpa using this
  induction t with
  | zero =>
    refine ⟨rfl, funext fun v => ?_⟩
    simp [preR, hpre 0 v]
  | succ t ih =>
    have hp : preR G σ θ xs t = preR G σ θ' xs t := ih.2
    refine ⟨funext fun v => ?_, funext fun v => ?_⟩
    · rw [hid_succ, hid_succ, hp]
    · have hh : hid G σ θ xs (t + 1) = hid G σ θ' xs (t + 1) := funext fun v => by
        rw [hid_succ, hid_succ, hp]
      simp only [preR, hh, hW', hpre (t + 1) v]

/-- The input `e_{j₀}`: `1` at the input `j₀`, `0` elsewhere. -/
noncomputable def unitInput (j₀ : G.Input) : G.Input → ℝ := fun a => if a = j₀ then 1 else 0

/-- `u_{1,v} = U[v, j₀] + b_v` at the input `e_{j₀}`. -/
theorem pre_unitInput (hG : HiddenOfInput G) (σ : ℝ → ℝ) (η : G.Param) (j₀ : G.Input)
    {v : V} (hv : G.IsHidden v) :
    G.pre σ η (unitInput j₀) v = Graph.weight η j₀ v + Graph.bias η v := by
  rw [pre_hidden hG σ η _ hv]
  simp [unitInput]

/-- A function with a vanishing derivative in the direction `c` along a segment takes the same
values at its ends. -/
theorem eq_add_of_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {H : E → ℝ} (hH : DifferentiableOn ℝ H Ω) {c y : E}
    (hc : ∀ z ∈ Ω, fderiv ℝ H z c = 0) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • c ∈ Ω) :
    H (y + c) = H y := by
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => H (y + s • c)) 0 s := by
    intro s hs
    have h1 : HasFDerivAt H (fderiv ℝ H (y + s • c)) (y + s • c) :=
      ((hH _ (hseg s hs)).differentiableAt (hΩ.mem_nhds (hseg s hs))).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => y + s • c) c s := by
      simpa using ((hasDerivAt_id s).smul_const c).const_add y
    have := h1.comp_hasDerivAt s h2
    rwa [hc _ (hseg s hs)] at this
  have hcont : ContinuousOn (fun s : ℝ => H (y + s • c)) (Icc 0 1) := fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt
  have := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1
    (right_mem_Icc.mpr zero_le_one)
  simpa using this

end Recurrent

end ConservationLaws
