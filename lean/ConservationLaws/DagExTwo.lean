/-
Example `dag-ex:three` (2) of the paper (sections/appendix/h-dag.tex): a single neuron at depth
two, and no additional law.

Inputs `0, 1` (`x_1, x_2`); `v_1, v_2` (vertices `2, 3`) with antecedents `{x_1, x_2}`; `v_3`
(vertex `4`) with `{v_1, v_2}`; `v_4` (vertex `5`) with `{v_1, v_3}`; `v_5` (vertex `6`) with
`{v_2, v_3}`; the output (vertex `7`) with `{v_4, v_5}`. The paper states `D = 12`, `S = 5` and
`K = 7 = D - S` (computed for `r = 2, 3`). Proved here for `r = 2` and `r = 3`: `K ≤ D - S = 7`
always, and at an explicit parameter `θ₂` the components of `X_x(θ₂)` at seven edges are linearly
independent functions of `x` (checked at seven inputs), so `K(θ₂) ≥ 7`.
-/
import ConservationLaws.RankLower
import ConservationLaws.BalanceIff

namespace ConservationLaws

open scoped Classical
open Module

/-- The edges of the graph of Example `dag-ex:three` (2). -/
def exTwoAdj (a b : Fin 8) : Prop :=
  (a, b) ∈ ([(0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4), (2, 5), (4, 5), (3, 6), (4, 6),
    (5, 7), (6, 7)] : List (Fin 8 × Fin 8))

instance : DecidableRel exTwoAdj := fun a b => by unfold exTwoAdj; infer_instance

/-- The graph of Example `dag-ex:three` (2), without biases. -/
def exTwo : Graph (Fin 8) where
  adj := exTwoAdj
  acyclic := Subrelation.wf (r := (· < ·))
    (fun {a b} h => (by decide : ∀ a b : Fin 8, exTwoAdj a b → a < b) a b h) wellFounded_lt
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

namespace exTwo

theorem nb (v : Fin 8) : ¬ exTwo.biased v := fun h => h

/-- `D = 12`. -/
theorem card_edge : Fintype.card exTwo.Edge = 12 := by
  have h : Fintype.card {e : Fin 8 × Fin 8 // exTwoAdj e.1 e.2} = 12 := by decide
  convert h
  exact Iff.rfl

/-- `S = 5`. -/
theorem card_hidden : Fintype.card exTwo.Hidden = 5 := by
  have h : Fintype.card
      {v : Fin 8 // (∃ a, exTwoAdj a v) ∧ ∃ t, exTwoAdj v t} = 5 := by decide
  convert h
  exact Iff.rfl

theorem card_param : finrank ℝ exTwo.Param = 12 := by
  rw [Graph.finrank_param, card_edge]
  have : IsEmpty exTwo.Bias := ⟨fun b => b.2⟩
  rw [Fintype.card_eq_zero]

theorem isInput_of (v : Fin 8) (hv : v = 0 ∨ v = 1) : exTwo.IsInput v := fun a h =>
  (by decide : ∀ a v : Fin 8, (v = 0 ∨ v = 1) → ¬ exTwoAdj a v) a v hv h

theorem not_isInput (v : Fin 8) (hv : 2 ≤ v) : ¬ exTwo.IsInput v := fun h => by
  obtain ⟨a, ha⟩ := (by decide : ∀ v : Fin 8, 2 ≤ v → ∃ a, exTwoAdj a v) v hv
  exact h a ha

theorem isOutput7 : exTwo.IsOutput 7 :=
  ⟨⟨5, (by decide : exTwoAdj 5 7)⟩, fun t h => (by decide : ∀ t, ¬ exTwoAdj 7 t) t h⟩

/-- The output. -/
def out : exTwo.Output := ⟨7, isOutput7⟩

/-- The weights of the parameter `θ₂`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) = (0, 3) then 2 else
  if (a, b) ∈ ([(2, 4), (3, 4), (2, 5), (4, 5), (5, 7)] : List (Fin 8 × Fin 8)) then -1 else 1

/-- The parameter `θ₂`. -/
noncomputable def θ2 : exTwo.Param := Graph.paramOf wt (fun _ => 0)

theorem w2 (a b : Fin 8) : Graph.weight θ2 a b = if exTwoAdj a b then wt a b else 0 := by
  rw [θ2, Graph.weight_paramOf]
  by_cases h : exTwoAdj a b
  · rw [if_pos (show exTwo.adj a b from h), if_pos h]
  · rw [if_neg (show ¬ exTwo.adj a b from h), if_neg h]

variable (r : ℕ) (x : exTwo.Input → ℝ)

/-- The two inputs. -/
def X0 : ℝ := x ⟨0, isInput_of 0 (Or.inl rfl)⟩
def X1 : ℝ := x ⟨1, isInput_of 1 (Or.inr rfl)⟩

local notation "A" v => exTwo.act (fun z : ℝ => z ^ r) θ2 x v
local notation "U" v => exTwo.pre (fun z : ℝ => z ^ r) θ2 x v
local notation "B" v => exTwo.back (fun z : ℝ => z ^ r) θ2 x 7 v

theorem act0 : (A 0) = X0 x := Graph.act_of_isInput _ _ _ _
theorem act1 : (A 1) = X1 x := Graph.act_of_isInput _ _ _ _

theorem act_hid (v : Fin 8) (hv : 2 ≤ v) : (A v) = (U v) ^ r :=
  Graph.act_of_not_isInput _ _ _ (not_isInput v hv)

theorem pre_eq' (v : Fin 8) :
    (U v) = ∑ a : Fin 8, (if exTwoAdj a v then wt a v else 0) * A a := by
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
  simp only [w2]

theorem pre2 : (U 2) = X0 x + X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt, act0, act1]
theorem pre3 : (U 3) = 2 * X0 x + X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt, act0, act1]
theorem pre4 : (U 4) = -(A 2) - (A 3) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]; ring
theorem pre5 : (U 5) = -(A 2) - (A 4) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]; ring
theorem pre6 : (U 6) = (A 3) + (A 4) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]

theorem back_eq' (v : Fin 8) (hv : v ≠ 7) :
    (B v) = r * (U v) ^ (r - 1)
      * ∑ t : Fin 8, (if exTwoAdj v t then wt v t else 0) * B t := by
  rw [Graph.back_eq _ _ _ hv, (hasDerivAt_pow r _).deriv]
  simp only [w2]

theorem back5 : (B 5) = r * (U 5) ^ (r - 1) * (-1) := by
  rw [back_eq' r x 5 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem back6 : (B 6) = r * (U 6) ^ (r - 1) * 1 := by
  rw [back_eq' r x 6 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem back4 : (B 4) = r * (U 4) ^ (r - 1) * (-(B 5) + (B 6)) := by
  rw [back_eq' r x 4 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem back2 : (B 2) = r * (U 2) ^ (r - 1) * (-(B 4) - (B 5)) := by
  rw [back_eq' r x 2 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]; ring
theorem back3 : (B 3) = r * (U 3) ^ (r - 1) * (-(B 4) + (B 6)) := by
  rw [back_eq' r x 3 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]

theorem field_comp (a b : Fin 8) :
    Graph.weight ((exTwo.family (fun z => z ^ r) ∅).field θ2 x out) a b
      = if exTwoAdj a b then (B b) * (A a) else 0 := by
  rw [Graph.weight_field (σ := fun z : ℝ => z ^ r) (fun z => differentiableAt_id.pow r)]
  by_cases h : exTwoAdj a b
  · rw [if_pos (show exTwo.adj a b from h), if_pos h]; rfl
  · rw [if_neg (show ¬ exTwo.adj a b from h), if_neg h]

/-- The seven edges. -/
def edges : Fin 7 → Fin 8 × Fin 8 := ![(0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 4), (4, 5)]

theorem comp_eq (i : Fin 7) :
    Graph.weight ((exTwo.family (fun z => z ^ r) ∅).field θ2 x out) (edges i).1 (edges i).2
      = ![(B 2) * X0 x, (B 2) * X1 x, (B 3) * X0 x, (B 3) * X1 x, (B 4) * (A 2), (B 4) * (A 3),
          (B 5) * (A 4)] i := by
  rw [field_comp]
  fin_cases i <;> simp [edges, exTwoAdj, act0, act1]

/-- The values of the forward and backward pass at the input `(p, q)`, in closed form. -/
noncomputable def vals (p q : ℝ) : Fin 7 → ℝ :=
  let a2 := (p + q) ^ r
  let a3 := (2 * p + q) ^ r
  let u4 := -a2 - a3
  let a4 := u4 ^ r
  let u5 := -a2 - a4
  let u6 := a3 + a4
  let b5 := r * u5 ^ (r - 1) * (-1)
  let b6 := r * u6 ^ (r - 1) * 1
  let b4 := r * u4 ^ (r - 1) * (-b5 + b6)
  let b2 := r * (p + q) ^ (r - 1) * (-b4 - b5)
  let b3 := r * (2 * p + q) ^ (r - 1) * (-b4 + b6)
  ![b2 * p, b2 * q, b3 * p, b3 * q, b4 * a2, b4 * a3, b5 * a4]

/-- The input `(p, q)`. -/
def pt (p q : ℝ) : exTwo.Input → ℝ := fun i => if i.1 = 0 then p else q

theorem X0_pt (p q : ℝ) : X0 (pt p q) = p := by simp [X0, pt]
theorem X1_pt (p q : ℝ) : X1 (pt p q) = q := by simp [X1, pt]

theorem comp_pt (p q : ℝ) (i : Fin 7) :
    Graph.weight ((exTwo.family (fun z => z ^ r) ∅).field θ2 (pt p q) out)
      (edges i).1 (edges i).2 = vals r p q i := by
  rw [comp_eq]
  fin_cases i <;>
    simp [vals, back2, back3, back4, back5, back6, pre2, pre3, pre4, pre5, pre6,
      act_hid r _ 2 (by decide), act_hid r _ 3 (by decide), act_hid r _ 4 (by decide),
      X0_pt, X1_pt]

/-- **`K(θ₂) ≥ 7`** for `r = 2` and `r = 3`. -/
theorem seven_le_lieRank (hr : r = 2 ∨ r = 3) :
    7 ≤ (exTwo.family (fun z => z ^ r) ∅).lieRank θ2 := by
  have hli : LinearIndependent ℝ fun i : Fin 7 => fun x : exTwo.Input → ℝ =>
      Graph.weight ((exTwo.family (fun z => z ^ r) ∅).field θ2 x out)
        (edges i).1 (edges i).2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hev : ∀ p q : ℝ, ∑ i : Fin 7, c i * vals r p q i = 0 := fun p q => by
      have := congrFun hc (pt p q)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simpa [comp_pt] using this
    have e1 := hev 1 0
    have e2 := hev 0 1
    have e3 := hev 1 1
    have e4 := hev 1 (-1)
    have e5 := hev 1 2
    have e6 := hev 2 1
    have e7 := hev 1 (-2)
    simp only [Fin.sum_univ_seven, vals] at e1 e2 e3 e4 e5 e6 e7
    rcases hr with rfl | rfl <;> norm_num at e1 e2 e3 e4 e5 e6 e7 <;>
      intro i <;> fin_cases i <;> simp <;> linarith
  have := Graph.card_le_lieRank_of_linearIndependent θ2 out edges hli
  simpa using this

/-- **Example `dag-ex:three` (2): `K = 7 = D - S`** for `σ(z) = z^r`, `r ∈ {2, 3}`: `D = 12`,
`S = 5`, `K(θ) ≤ 7` at every parameter, and `K = 7` at the parameter `θ₂` (hence outside the zero
set of an analytic function which is not identically zero). -/
theorem lieRank_eq (hr : r = 2 ∨ r = 3) :
    Fintype.card exTwo.Edge = 12 ∧ Fintype.card exTwo.Hidden = 5 ∧
      (∀ θ, (exTwo.family (fun z => z ^ r) ∅).lieRank θ ≤ 7) ∧
      (exTwo.family (fun z => z ^ r) ∅).lieRank θ2 = 7 := by
  have hle : ∀ θ, (exTwo.family (fun z => z ^ r) ∅).lieRank θ ≤ 7 := fun θ => by
    have := Graph.lieRank_add_card_hidden_le (G := exTwo) (σ := fun z : ℝ => z ^ r)
      (fun z _ => analyticAt_id.pow r) (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    rw [card_hidden, card_param] at this
    omega
  exact ⟨card_edge, card_hidden, hle, le_antisymm (hle θ2) (seven_le_lieRank r hr)⟩

/-- **Example `dag-ex:three` (2), no additional law**: near a generic parameter every
conservation law is a function of the balances (`r ∈ {2, 3}`). -/
theorem balances (hr : r = 2 ∨ r = 3) : exTwo.BalanceComplete (fun z => z ^ r) 1 0 r := by
  refine (Graph.balances_iff (σ := fun z : ℝ => z ^ r) (fun _ _ => analyticAt_id.pow _)
    (propertyH₀_monomial (by omega)) (Or.inr rfl)).mp ⟨θ2, ?_⟩
  rw [(lieRank_eq r hr).2.2.2, card_hidden, card_param]

end exTwo

end ConservationLaws
