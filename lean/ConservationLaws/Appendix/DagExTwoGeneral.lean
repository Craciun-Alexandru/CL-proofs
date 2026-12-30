/-
Example `dag-ex:three` (2) for every integer `r ≥ 2` (sections/appendix/h-dag.tex).

The graph is `exTwo` (`DagExTwo.lean`): inputs `x_1, x_2` (vertices `0, 1`); `v_1, v_2`
(vertices `2, 3`) with antecedents `{x_1, x_2}`; `v_3` (vertex `4`) with `{v_1, v_2}`; `v_4`
(vertex `5`) with `{v_1, v_3}`; `v_5` (vertex `6`) with `{v_2, v_3}`; the output `7` with
`{v_4, v_5}`. `D = 12`, `S = 5`, and `K ≤ D - S = 7` at every parameter.

Here `K = 7` is proved for every `r ≥ 2` at the parameter `θ₂'` whose weights are `1` except
`w(x_2 → v_1) = w(x_1 → v_2) = w(v_2 → v_3) = w(v_1 → v_4) = w(v_3 → v_5) = 0`. There the
pre-activations are monomials, and the components of `X_x(θ₂')` at the edges `x_1 → v_1`,
`x_2 → v_1`, `x_1 → v_2`, `x_2 → v_2`, `v_2 → v_3`, `v_1 → v_4`, `v_3 → v_5` are nonzero multiples
of the monomials `x_1^{r³}`, `x_1^{r³-1} x_2`, `x_1 x_2^{r²-1}`, `x_2^{r²}`, `x_1^{r³-r} x_2^r`,
`x_1^{r³-r²+r}`, `x_1^{r²} x_2^{r²-r}`, which are linearly independent. Hence the balances are
complete near a generic parameter, as Conjecture `dag-conj:count` predicts.
-/
import ConservationLaws.DagExTwo
import ConservationLaws.Appendix.DagGenericCount
import ConservationLaws.ForMathlib.PowProdIndep

namespace ConservationLaws

namespace Appendix

namespace DagExTwoGeneral

open scoped Classical Topology ContDiff Gradient RealInnerProductSpace
open Module exTwo

/-- The weights of the parameter `θ₂'`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) ∈ ([(1, 2), (0, 3), (3, 4), (2, 5), (4, 6)] : List (Fin 8 × Fin 8)) then 0 else 1

/-- The parameter `θ₂'`. -/
noncomputable def θm : exTwo.Param := Graph.paramOf wt (fun _ => 0)

theorem wm (a b : Fin 8) : Graph.weight θm a b = if exTwoAdj a b then wt a b else 0 := by
  rw [θm, Graph.weight_paramOf]
  by_cases h : exTwoAdj a b
  · rw [ite_eq_left (show exTwo.adj a b from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ exTwo.adj a b from h), ite_eq_right h]

variable (r : ℕ) (x : exTwo.Input → ℝ)

local notation "A" v => exTwo.act (fun z : ℝ => z ^ r) θm x v
local notation "U" v => exTwo.pre (fun z : ℝ => z ^ r) θm x v
local notation "B" v => exTwo.back (fun z : ℝ => z ^ r) θm x 7 v

theorem act0 : (A 0) = X0 x := Graph.act_of_isInput _ _ _ _
theorem act1 : (A 1) = X1 x := Graph.act_of_isInput _ _ _ _

theorem act_hid (v : Fin 8) (hv : 2 ≤ v) : (A v) = (U v) ^ r :=
  Graph.act_of_not_isInput _ _ _ (not_isInput v hv)

theorem pre_eq' (v : Fin 8) :
    (U v) = ∑ a : Fin 8, (if exTwoAdj a v then wt a v else 0) * A a := by
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
  simp only [wm]

theorem pre2 : (U 2) = X0 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt, act0]
theorem pre3 : (U 3) = X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt, act1]
theorem pre4 : (U 4) = (A 2) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem pre5 : (U 5) = (A 4) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem pre6 : (U 6) = (A 3) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exTwoAdj, wt]

theorem back_eq' (v : Fin 8) (hv : v ≠ 7) :
    (B v) = r * (U v) ^ (r - 1)
      * ∑ t : Fin 8, (if exTwoAdj v t then wt v t else 0) * B t := by
  rw [Graph.back_eq _ _ _ hv, (hasDerivAt_pow r _).deriv]
  simp only [wm]

theorem back5 : (B 5) = r * (U 5) ^ (r - 1) := by
  rw [back_eq' r x 5 (by decide)]; simp [exTwoAdj, wt]
theorem back6 : (B 6) = r * (U 6) ^ (r - 1) := by
  rw [back_eq' r x 6 (by decide)]; simp [exTwoAdj, wt]
theorem back4 : (B 4) = r * (U 4) ^ (r - 1) * (B 5) := by
  rw [back_eq' r x 4 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem back2 : (B 2) = r * (U 2) ^ (r - 1) * (B 4) := by
  rw [back_eq' r x 2 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]
theorem back3 : (B 3) = r * (U 3) ^ (r - 1) * (B 6) := by
  rw [back_eq' r x 3 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exTwoAdj, wt]

theorem field_comp (a b : Fin 8) :
    Graph.weight ((exTwo.family (fun z => z ^ r) ∅).field θm x out) a b
      = if exTwoAdj a b then (B b) * (A a) else 0 := by
  rw [Graph.weight_field (σ := fun z : ℝ => z ^ r) (fun z => differentiableAt_id.pow r)]
  by_cases h : exTwoAdj a b
  · rw [ite_eq_left (show exTwo.adj a b from h), ite_eq_left h]; rfl
  · rw [ite_eq_right (show ¬ exTwo.adj a b from h), ite_eq_right h]

/-- The seven edges `x_1 → v_1`, `x_2 → v_1`, `x_1 → v_2`, `x_2 → v_2`, `v_2 → v_3`, `v_1 → v_4`,
`v_3 → v_5`. -/
def edges : Fin 7 → Fin 8 × Fin 8 := ![(0, 2), (1, 2), (0, 3), (1, 3), (3, 4), (2, 5), (4, 6)]

/-- The coefficients, for `r = s + 2`. -/
noncomputable def coef (s : ℕ) : Fin 7 → ℝ :=
  ![((s : ℝ) + 2) ^ 3, ((s : ℝ) + 2) ^ 3, ((s : ℝ) + 2) ^ 2, ((s : ℝ) + 2) ^ 2,
    ((s : ℝ) + 2) ^ 2, (s : ℝ) + 2, (s : ℝ) + 2]

/-- The exponents of `x_1`, for `r = s + 2`. -/
def ex1 (s : ℕ) : Fin 7 → ℕ :=
  ![(s + 2) * (s + 2) * (s + 2), (s + 1) * (s * s + 5 * s + 7), 1, 0, (s + 2) * (s + 1) * (s + 3),
    (s + 2) * (s * s + 3 * s + 3), (s + 2) * (s + 2)]

/-- The exponents of `x_2`, for `r = s + 2`. -/
def ex2 (s : ℕ) : Fin 7 → ℕ :=
  ![0, 1, (s + 1) * (s + 3), (s + 2) * (s + 2), s + 2, 0, (s + 2) * (s + 1)]

/-- The components at the seven edges are the monomials `k_i x_1^{a_i} x_2^{b_i}`. -/
theorem comp_eq (s : ℕ) (i : Fin 7) :
    Graph.weight ((exTwo.family (fun z => z ^ (s + 2)) ∅).field θm x out)
        (edges i).1 (edges i).2
      = coef s i * X0 x ^ ex1 s i * X1 x ^ ex2 s i := by
  rw [field_comp]
  fin_cases i <;>
    simp [edges, exTwoAdj, coef, ex1, ex2, back2, back3, back4, back5, back6, pre2, pre3,
      pre4, pre5, pre6, act0, act1, act_hid (s + 2) _ 2 (by decide),
      act_hid (s + 2) _ 3 (by decide), act_hid (s + 2) _ 4 (by decide)]
  all_goals first | ring1 | (left; ring1)

theorem coef_ne_zero (s : ℕ) (i : Fin 7) : coef s i ≠ 0 := by
  have h : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  fin_cases i <;> simp [coef]; all_goals positivity

theorem ex_inj (s : ℕ) (i j : Fin 7) (ha : ex1 s i = ex1 s j) (hb : ex2 s i = ex2 s j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp [ex1, ex2] at ha hb ⊢
  all_goals nlinarith

/-- **`K(θ₂') ≥ 7`** for every `r ≥ 2`. -/
theorem seven_le_lieRank (hr : 2 ≤ r) :
    7 ≤ (exTwo.family (fun z => z ^ r) ∅).lieRank θm := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hmon := linearIndependent_fun_pow_mul_pow (coef s) (coef_ne_zero s) (ex1 s) (ex2 s)
    (ex_inj s)
  have hli : LinearIndependent ℝ fun i : Fin 7 => fun x : exTwo.Input → ℝ =>
      Graph.weight ((exTwo.family (fun z => z ^ (s + 2)) ∅).field θm x out)
        (edges i).1 (edges i).2 := by
    rw [Fintype.linearIndependent_iff] at hmon ⊢
    intro c hc
    refine hmon c (funext fun pq => ?_)
    have := congrFun hc (pt pq.1 pq.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    simpa [comp_eq, X0_pt, X1_pt] using this
  have := Graph.card_le_lieRank_of_linearIndependent θm out edges hli
  simpa using this

/-- **Example `dag-ex:three` (2) for every integer `r ≥ 2`.** For `σ(z) = z^r`: `D = 12`,
`S = 5`, `K(θ) ≤ 7` at every parameter, `K = 7 = D - S` at the parameter `θ₂'` and at every
parameter outside the zero set of a real-analytic function `g ≢ 0`; and near a generic
parameter every conservation law is a function of the balances. -/
theorem lieRank_eq (hr : 2 ≤ r) :
    Fintype.card exTwo.Edge = 12 ∧ Fintype.card exTwo.Hidden = 5 ∧
    (∀ θ, (exTwo.family (fun z => z ^ r) ∅).lieRank θ ≤ 7) ∧
    (exTwo.family (fun z => z ^ r) ∅).lieRank θm = 7 ∧
    (∃ g : exTwo.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (exTwo.family (fun z => z ^ r) ∅).lieRank θ₀ = 7) ∧
    exTwo.BalanceComplete (fun z => z ^ r) 1 0 r := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hle : ∀ θ, (exTwo.family (fun z => z ^ r) ∅).lieRank θ ≤ 7 := fun θ => by
    have := Graph.lieRank_add_card_hidden_le (G := exTwo) (σ := fun z : ℝ => z ^ r) hσ
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    rw [card_hidden, card_param] at this
    omega
  have h7 := le_antisymm (hle θm) (seven_le_lieRank r hr)
  obtain ⟨g, hg, hg0, hgK⟩ := exTwo.exists_analytic_le_lieRank hσ θm
  refine ⟨card_edge, card_hidden, hle, h7, ⟨g, hg, ⟨θm, hg0⟩, fun θ₀ hθ₀ =>
    le_antisymm (hle θ₀) (h7 ▸ hgK θ₀ hθ₀)⟩, ?_⟩
  refine (Graph.balances_iff (σ := fun z : ℝ => z ^ r) hσ (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp ⟨θm, ?_⟩
  rw [h7, card_hidden, card_param]

end DagExTwoGeneral

end Appendix

end ConservationLaws
