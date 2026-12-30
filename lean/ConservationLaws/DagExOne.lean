/-
Example `dag-ex:three` (1): the exact rank `K = 5`.

The graph is `exampleOne` (`DagExamples.lean`): inputs `0, 1`, hidden neurons `2, …, 6`, output
`7`. `DagExamples.lean` proves `D = 11`, `S = 5`, a private module of value `1` and `K ≤ 5` at every
parameter. Here `K = 5` is proved for `r = 2` and `r = 3` (the values of the paper): at an explicit
parameter `θ₁` the components of the fields `X_x(θ₁)` at five edges, as functions of `x`, are
linearly independent (checked at five inputs), so `K(θ₁) ≥ 5`
(`Graph.card_le_lieRank_of_linearIndependent`).
-/
import ConservationLaws.DagExamples
import ConservationLaws.RankLower

namespace ConservationLaws

open scoped Classical
open Module

namespace exampleOne

theorem nb (v : Fin 8) : ¬ exampleOne.biased v := fun h => h

theorem isInput_of (v : Fin 8) (hv : v = 0 ∨ v = 1) : exampleOne.IsInput v := fun a h =>
  (by decide : ∀ a v : Fin 8, (v = 0 ∨ v = 1) → ¬ exampleOneAdj a v) a v hv h

theorem not_isInput (v : Fin 8) (hv : 2 ≤ v) : ¬ exampleOne.IsInput v := fun h => by
  obtain ⟨a, ha⟩ := (by decide : ∀ v : Fin 8, 2 ≤ v → ∃ a, exampleOneAdj a v) v hv
  exact h a ha

theorem isOutput7 : exampleOne.IsOutput 7 :=
  ⟨⟨4, (by decide : exampleOneAdj 4 7)⟩, fun t h => (by decide : ∀ t, ¬ exampleOneAdj 7 t) t h⟩

/-- The output. -/
def out : exampleOne.Output := ⟨7, isOutput7⟩

/-- The weights of the parameter `θ₁`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) = (0, 3) then 2 else
  if (a, b) ∈ ([(2, 4), (2, 5), (2, 6), (3, 6), (6, 7)] : List (Fin 8 × Fin 8)) then -1 else 1

/-- The parameter `θ₁`. -/
noncomputable def θ1 : exampleOne.Param := Graph.paramOf wt (fun _ => 0)

theorem w1 (a b : Fin 8) : Graph.weight θ1 a b = if exampleOneAdj a b then wt a b else 0 := by
  rw [θ1, Graph.weight_paramOf]
  by_cases h : exampleOneAdj a b
  · rw [if_pos (show exampleOne.adj a b from h), if_pos h]
  · rw [if_neg (show ¬ exampleOne.adj a b from h), if_neg h]

variable (r : ℕ) (x : exampleOne.Input → ℝ)

/-- The two inputs. -/
def X0 : ℝ := x ⟨0, isInput_of 0 (Or.inl rfl)⟩
def X1 : ℝ := x ⟨1, isInput_of 1 (Or.inr rfl)⟩

local notation "A" v => exampleOne.act (fun z : ℝ => z ^ r) θ1 x v
local notation "U" v => exampleOne.pre (fun z : ℝ => z ^ r) θ1 x v
local notation "B" v => exampleOne.back (fun z : ℝ => z ^ r) θ1 x 7 v

theorem act0 : (A 0) = X0 x := Graph.act_of_isInput _ _ _ _
theorem act1 : (A 1) = X1 x := Graph.act_of_isInput _ _ _ _

theorem act_hid (v : Fin 8) (hv : 2 ≤ v) : (A v) = (U v) ^ r :=
  Graph.act_of_not_isInput _ _ _ (not_isInput v hv)

theorem pre_eq' (v : Fin 8) : (U v) = ∑ a : Fin 8, (if exampleOneAdj a v then wt a v else 0) * A a := by
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
  simp only [w1]

theorem pre2 : (U 2) = X0 x + X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt, act0, act1]
theorem pre3 : (U 3) = 2 * X0 x + X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt, act0, act1]
theorem pre4 : (U 4) = -(A 2) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem pre5 : (U 5) = -(A 2) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem pre6 : (U 6) = -(A 2) - (A 3) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt]; ring

theorem back_eq' (v : Fin 8) (hv : v ≠ 7) :
    (B v) = r * (U v) ^ (r - 1) * ∑ t : Fin 8, (if exampleOneAdj v t then wt v t else 0) * B t := by
  rw [Graph.back_eq _ _ _ hv, (hasDerivAt_pow r _).deriv]
  simp only [w1]

theorem back4 : (B 4) = r * (U 4) ^ (r - 1) := by
  rw [back_eq' r x 4 (by decide)]; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem back6 : (B 6) = -(r * (U 6) ^ (r - 1)) := by
  rw [back_eq' r x 6 (by decide)]; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem back5 : (B 5) = r * (U 5) ^ (r - 1) := by
  rw [back_eq' r x 5 (by decide)]; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem back2 : (B 2) = r * (U 2) ^ (r - 1) * (-(B 4) - (B 5) - (B 6)) := by
  rw [back_eq' r x 2 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exampleOneAdj, wt]; ring
theorem back3 : (B 3) = r * (U 3) ^ (r - 1) * (-(B 6)) := by
  rw [back_eq' r x 3 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exampleOneAdj, wt]

theorem field_comp (a b : Fin 8) :
    Graph.weight ((exampleOne.family (fun z => z ^ r) ∅).field θ1 x out) a b
      = if exampleOneAdj a b then (B b) * (A a) else 0 := by
  rw [Graph.weight_field (σ := fun z : ℝ => z ^ r) (fun z => differentiableAt_id.pow r)]
  by_cases h : exampleOneAdj a b
  · rw [if_pos (show exampleOne.adj a b from h), if_pos h]; rfl
  · rw [if_neg (show ¬ exampleOne.adj a b from h), if_neg h]

/-- The five edges. -/
def edges : Fin 5 → Fin 8 × Fin 8 := ![(0, 2), (1, 2), (0, 3), (1, 3), (2, 4)]

/-- The component at an edge, in closed form. -/
theorem comp_eq (i : Fin 5) :
    Graph.weight ((exampleOne.family (fun z => z ^ r) ∅).field θ1 x out) (edges i).1 (edges i).2
      = ![(B 2) * X0 x, (B 2) * X1 x, (B 3) * X0 x, (B 3) * X1 x, (B 4) * (A 2)] i := by
  rw [field_comp]
  fin_cases i <;> simp [edges, exampleOneAdj, act0, act1]

/-- The input `(p, q)`. -/
def pt (p q : ℝ) : exampleOne.Input → ℝ := fun i => if i.1 = 0 then p else q

theorem X0_pt (p q : ℝ) : X0 (pt p q) = p := by simp [X0, pt]
theorem X1_pt (p q : ℝ) : X1 (pt p q) = q := by simp [X1, pt]

theorem comp_pt (p q : ℝ) (i : Fin 5) :
    Graph.weight ((exampleOne.family (fun z => z ^ r) ∅).field θ1 (pt p q) out)
      (edges i).1 (edges i).2
      = ![r * (p + q) ^ (r - 1) * (-(r * (-((p + q) ^ r)) ^ (r - 1))
            - r * (-((p + q) ^ r)) ^ (r - 1)
            + r * (-((p + q) ^ r) - (2 * p + q) ^ r) ^ (r - 1)) * p,
          r * (p + q) ^ (r - 1) * (-(r * (-((p + q) ^ r)) ^ (r - 1))
            - r * (-((p + q) ^ r)) ^ (r - 1)
            + r * (-((p + q) ^ r) - (2 * p + q) ^ r) ^ (r - 1)) * q,
          r * (2 * p + q) ^ (r - 1) * (r * (-((p + q) ^ r) - (2 * p + q) ^ r) ^ (r - 1)) * p,
          r * (2 * p + q) ^ (r - 1) * (r * (-((p + q) ^ r) - (2 * p + q) ^ r) ^ (r - 1)) * q,
          r * (-((p + q) ^ r)) ^ (r - 1) * (p + q) ^ r] i := by
  rw [comp_eq]
  fin_cases i <;>
    simp [back2, back3, back4, back5, back6, pre2, pre3, pre4, pre5, pre6,
      act_hid r _ 2 (by decide), act_hid r _ 3 (by decide), X0_pt, X1_pt] <;> ring

/-- **`K(θ₁) ≥ 5`** for `r = 2` and `r = 3`. -/
theorem five_le_lieRank (hr : r = 2 ∨ r = 3) :
    5 ≤ (exampleOne.family (fun z => z ^ r) ∅).lieRank θ1 := by
  have hli : LinearIndependent ℝ fun i : Fin 5 => fun x : exampleOne.Input → ℝ =>
      Graph.weight ((exampleOne.family (fun z => z ^ r) ∅).field θ1 x out)
        (edges i).1 (edges i).2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hev : ∀ p q : ℝ, ∑ i : Fin 5, c i * Graph.weight
        ((exampleOne.family (fun z => z ^ r) ∅).field θ1 (pt p q) out)
          (edges i).1 (edges i).2 = 0 := fun p q => by
      have := congrFun hc (pt p q)
      simpa [Finset.sum_apply] using this
    have e1 := hev 1 0
    have e2 := hev 0 1
    have e3 := hev 1 1
    have e4 := hev 1 (-1)
    have e5 := hev 1 2
    simp only [comp_pt, Fin.sum_univ_five] at e1 e2 e3 e4 e5
    rcases hr with rfl | rfl <;> norm_num at e1 e2 e3 e4 e5 <;>
      intro i <;> fin_cases i <;> simp <;> linarith
  have := Graph.card_le_lieRank_of_linearIndependent θ1 out edges hli
  simpa using this

/-- **Example `dag-ex:three` (1): `K = 5 < D - S = 6`** for `σ(z) = z^r`, `r ∈ {2, 3}`: `K ≤ 5` at
every parameter, and `K = 5` at the parameter `θ₁` (hence outside the zero set of an analytic
function which is not identically zero). -/
theorem lieRank_eq (hr : r = 2 ∨ r = 3) :
    (∀ θ, (exampleOne.family (fun z => z ^ r) ∅).lieRank θ ≤ 5) ∧
      (exampleOne.family (fun z => z ^ r) ∅).lieRank θ1 = 5 := by
  have hr0 : r ≠ 0 := by omega
  exact ⟨lieRank_le r hr0, le_antisymm (lieRank_le r hr0 θ1) (five_le_lieRank r hr)⟩

end exampleOne

end ConservationLaws
