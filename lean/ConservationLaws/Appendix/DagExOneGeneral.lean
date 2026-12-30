/-
Example `dag-ex:three` (1) for every integer `r ≥ 2` (sections/appendix/h-dag.tex).

The graph is `exampleOne` (`DagExamples.lean`): inputs `x_1, x_2` (vertices `0, 1`), hidden
neurons `v_1, …, v_5` (vertices `2, …, 6`), output `7`. `DagExamples.lean` proves `D = 11`,
`S = 5`, a private module `{v_3, v_4}` of value `1` and `K(θ) ≤ 5` at every parameter.

Here `K = 5` is proved for every `r ≥ 2` at the parameter `θ₁'` whose weights are `1` except
`w(x_2 → v_1) = w(x_1 → v_2) = w(v_1 → v_5) = 0`. There `u_{v_1} = x_1`, `u_{v_2} = x_2`, and the
components of `X_x(θ₁')` at the edges `x_1 → v_1`, `x_2 → v_1`, `x_1 → v_2`, `x_2 → v_2`,
`v_1 → v_5` are nonzero multiples of the monomials `x_1^{r²}`, `x_1^{r²-1} x_2`,
`x_1 x_2^{r²-1}`, `x_2^{r²}`, `x_1^r x_2^{r²-r}`, which are linearly independent.
-/
import ConservationLaws.DagExOne
import ConservationLaws.Appendix.DagGenericCount
import ConservationLaws.ForMathlib.PowProdIndep

namespace ConservationLaws

namespace Appendix

namespace DagExOneGeneral

open scoped Classical Topology ContDiff Gradient RealInnerProductSpace
open Module exampleOne

/-- The weights of the parameter `θ₁'`. -/
def wt (a b : Fin 8) : ℝ :=
  if (a, b) ∈ ([(1, 2), (0, 3), (2, 6)] : List (Fin 8 × Fin 8)) then 0 else 1

/-- The parameter `θ₁'`. -/
noncomputable def θm : exampleOne.Param := Graph.paramOf wt (fun _ => 0)

theorem wm (a b : Fin 8) : Graph.weight θm a b = if exampleOneAdj a b then wt a b else 0 := by
  rw [θm, Graph.weight_paramOf]
  by_cases h : exampleOneAdj a b
  · rw [ite_eq_left (show exampleOne.adj a b from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ exampleOne.adj a b from h), ite_eq_right h]

variable (r : ℕ) (x : exampleOne.Input → ℝ)

local notation "A" v => exampleOne.act (fun z : ℝ => z ^ r) θm x v
local notation "U" v => exampleOne.pre (fun z : ℝ => z ^ r) θm x v
local notation "B" v => exampleOne.back (fun z : ℝ => z ^ r) θm x 7 v

theorem act0 : (A 0) = X0 x := Graph.act_of_isInput _ _ _ _
theorem act1 : (A 1) = X1 x := Graph.act_of_isInput _ _ _ _

theorem act_hid (v : Fin 8) (hv : 2 ≤ v) : (A v) = (U v) ^ r :=
  Graph.act_of_not_isInput _ _ _ (not_isInput v hv)

theorem pre_eq' (v : Fin 8) :
    (U v) = ∑ a : Fin 8, (if exampleOneAdj a v then wt a v else 0) * A a := by
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
  simp only [wm]

theorem pre2 : (U 2) = X0 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt, act0]
theorem pre3 : (U 3) = X1 x := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt, act1]
theorem pre4 : (U 4) = (A 2) := by
  rw [pre_eq']; simp [exampleOneAdj, wt]
theorem pre5 : (U 5) = (A 2) := by
  rw [pre_eq']; simp [exampleOneAdj, wt]
theorem pre6 : (U 6) = (A 3) := by
  rw [pre_eq']; simp [Fin.sum_univ_succ, exampleOneAdj, wt]

theorem back_eq' (v : Fin 8) (hv : v ≠ 7) :
    (B v) = r * (U v) ^ (r - 1)
      * ∑ t : Fin 8, (if exampleOneAdj v t then wt v t else 0) * B t := by
  rw [Graph.back_eq _ _ _ hv, (hasDerivAt_pow r _).deriv]
  simp only [wm]

theorem back4 : (B 4) = r * (U 4) ^ (r - 1) := by
  rw [back_eq' r x 4 (by decide)]; simp [exampleOneAdj, wt]
theorem back5 : (B 5) = r * (U 5) ^ (r - 1) := by
  rw [back_eq' r x 5 (by decide)]; simp [exampleOneAdj, wt]
theorem back6 : (B 6) = r * (U 6) ^ (r - 1) := by
  rw [back_eq' r x 6 (by decide)]; simp [exampleOneAdj, wt]
theorem back2 : (B 2) = r * (U 2) ^ (r - 1) * ((B 4) + (B 5)) := by
  rw [back_eq' r x 2 (by decide)]; congr 1; simp [Fin.sum_univ_succ, exampleOneAdj, wt]
theorem back3 : (B 3) = r * (U 3) ^ (r - 1) * (B 6) := by
  rw [back_eq' r x 3 (by decide)]; congr 1; simp [exampleOneAdj, wt]

theorem field_comp (a b : Fin 8) :
    Graph.weight ((exampleOne.family (fun z => z ^ r) ∅).field θm x out) a b
      = if exampleOneAdj a b then (B b) * (A a) else 0 := by
  rw [Graph.weight_field (σ := fun z : ℝ => z ^ r) (fun z => differentiableAt_id.pow r)]
  by_cases h : exampleOneAdj a b
  · rw [ite_eq_left (show exampleOne.adj a b from h), ite_eq_left h]; rfl
  · rw [ite_eq_right (show ¬ exampleOne.adj a b from h), ite_eq_right h]

/-- The five edges `x_1 → v_1`, `x_2 → v_1`, `x_1 → v_2`, `x_2 → v_2`, `v_1 → v_5`. -/
def edges : Fin 5 → Fin 8 × Fin 8 := ![(0, 2), (1, 2), (0, 3), (1, 3), (2, 6)]

/-- The coefficients, for `r = s + 2`. -/
noncomputable def coef (s : ℕ) : Fin 5 → ℝ :=
  ![2 * ((s : ℝ) + 2) ^ 2, 2 * ((s : ℝ) + 2) ^ 2, ((s : ℝ) + 2) ^ 2, ((s : ℝ) + 2) ^ 2,
    (s : ℝ) + 2]

/-- The exponents of `x_1`, for `r = s + 2`. -/
def ex1 (s : ℕ) : Fin 5 → ℕ := ![(s + 2) * (s + 2), (s + 1) * (s + 3), 1, 0, s + 2]

/-- The exponents of `x_2`, for `r = s + 2`. -/
def ex2 (s : ℕ) : Fin 5 → ℕ := ![0, 1, (s + 1) * (s + 3), (s + 2) * (s + 2), (s + 2) * (s + 1)]

/-- The components at the five edges are the monomials `k_i x_1^{a_i} x_2^{b_i}`. -/
theorem comp_eq (s : ℕ) (i : Fin 5) :
    Graph.weight ((exampleOne.family (fun z => z ^ (s + 2)) ∅).field θm x out)
        (edges i).1 (edges i).2
      = coef s i * X0 x ^ ex1 s i * X1 x ^ ex2 s i := by
  rw [field_comp]
  fin_cases i <;>
    simp [edges, exampleOneAdj, coef, ex1, ex2, back2, back3, back4, back5, back6, pre2, pre3,
      pre4, pre5, pre6, act0, act1, act_hid (s + 2) _ 2 (by decide),
      act_hid (s + 2) _ 3 (by decide)]
  all_goals first | ring1 | (left; ring1)

theorem coef_ne_zero (s : ℕ) (i : Fin 5) : coef s i ≠ 0 := by
  have h : (0 : ℝ) < (s : ℝ) + 2 := by positivity
  fin_cases i <;> simp [coef]; all_goals positivity

theorem ex_inj (s : ℕ) (i j : Fin 5) (ha : ex1 s i = ex1 s j) (hb : ex2 s i = ex2 s j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp [ex1, ex2] at ha hb ⊢
  nlinarith

/-- **`K(θ₁') ≥ 5`** for every `r ≥ 2`. -/
theorem five_le_lieRank (hr : 2 ≤ r) :
    5 ≤ (exampleOne.family (fun z => z ^ r) ∅).lieRank θm := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hmon := linearIndependent_fun_pow_mul_pow (coef s) (coef_ne_zero s) (ex1 s) (ex2 s)
    (ex_inj s)
  have hli : LinearIndependent ℝ fun i : Fin 5 => fun x : exampleOne.Input → ℝ =>
      Graph.weight ((exampleOne.family (fun z => z ^ (s + 2)) ∅).field θm x out)
        (edges i).1 (edges i).2 := by
    rw [Fintype.linearIndependent_iff] at hmon ⊢
    intro c hc
    refine hmon c (funext fun pq => ?_)
    have := congrFun hc (pt pq.1 pq.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    simpa [comp_eq, X0_pt, X1_pt] using this
  have := Graph.card_le_lieRank_of_linearIndependent θm out edges hli
  simpa using this

/-- **Example `dag-ex:three` (1) for every integer `r ≥ 2`.** For `σ(z) = z^r`: `D = 11`,
`S = 5`, `K(θ) ≤ 5 < D - S` at every parameter; `K = 5` at the parameter `θ₁'` and at every
parameter outside the zero set of a real-analytic function `g ≢ 0`; and near every such
parameter there are `D - K = 6` independent conservation laws, one more than the `S = 5`
balances: every neighbourhood contains an open neighbourhood `U` carrying `6` smooth laws with
linearly independent gradients at every point of `U`. -/
theorem lieRank_eq (hr : 2 ≤ r) :
    Fintype.card exampleOne.Edge = 11 ∧ Fintype.card exampleOne.Hidden = 5 ∧
    (∀ θ, (exampleOne.family (fun z => z ^ r) ∅).lieRank θ ≤ 5) ∧
    (exampleOne.family (fun z => z ^ r) ∅).lieRank θm = 5 ∧
    ∃ g : exampleOne.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (exampleOne.family (fun z => z ^ r) ∅).lieRank θ₀ = 5 ∧
        ∀ s ∈ 𝓝 θ₀, ∃ O ⊆ s, IsOpen O ∧ θ₀ ∈ O ∧ ∃ H : Fin 6 → exampleOne.Param → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (H j) O) ∧
          (∀ j, (exampleOne.family (fun z => z ^ r) ∅).IsLaw O (H j)) ∧
          ∀ θ ∈ O, LinearIndependent ℝ fun j => ∇ (H j) θ := by
  have hr0 : r ≠ 0 := by omega
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow r
  have hle := lieRank_le r hr0
  have h5 := le_antisymm (hle θm) (five_le_lieRank r hr)
  obtain ⟨g, hg, hg0, hgK⟩ := exampleOne.exists_analytic_le_lieRank hσ θm
  refine ⟨card_edge, card_hidden, hle, h5, g, hg, ⟨θm, hg0⟩, fun θ₀ hθ₀ => ?_⟩
  have hK : (exampleOne.family (fun z => z ^ r) ∅).lieRank θ₀ = 5 :=
    le_antisymm (hle θ₀) (h5 ▸ hgK θ₀ hθ₀)
  refine ⟨hK, fun s hs => ?_⟩
  have hmax : ∀ θ, (exampleOne.family (fun z => z ^ r) ∅).lieRank θ
      ≤ (exampleOne.family (fun z => z ^ r) ∅).lieRank θ₀ := fun θ => hK ▸ hle θ
  have hex := (Family.mgp_count.{_, _, _, 0} (fun x o => exampleOne.contDiff_field hσ x o)
    (Family.lieRank_eventually_eq_of_isMax (fun x o => exampleOne.contDiff_field hσ x o)
      hmax)).1
  obtain ⟨O, hUs, hUo, hθU, H, hH, horth, hli⟩ := hex s hs
  have hD : finrank ℝ exampleOne.Param = 11 := by
    rw [Graph.finrank_param, card_edge]
    have : Fintype.card exampleOne.Bias = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun v => withoutBiases v.1 v.2⟩
    rw [this]
  have hcount : finrank ℝ exampleOne.Param - (exampleOne.family (fun z => z ^ r) ∅).lieRank θ₀
      = 6 := by rw [hD, hK]
  refine ⟨O, hUs, hUo, hθU, fun j => H (Fin.cast hcount.symm j), fun j => hH _, fun j => ?_,
    fun θ hθ => (hli θ hθ).comp _ (Fin.cast_injective _)⟩
  exact ⟨hUo, (hH _).of_le (by simp), fun θ hθ x _ o => horth _ θ hθ x o⟩

end DagExOneGeneral

end Appendix

end ConservationLaws
