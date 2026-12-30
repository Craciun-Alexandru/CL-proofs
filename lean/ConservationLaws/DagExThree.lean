/-
Example `dag-ex:three` (3) of the paper (sections/appendix/h-dag.tex): a scalar input, and no
additional law.

One input `x` (vertex `0`); `v_1` (vertex `1`) with antecedent `x`; `v_2` (vertex `2`) with
antecedents `{x, v_1}`; the output (vertex `3`) with antecedents `{x, v_1, v_2}`, so
`f_θ(x) = c_0 x + c_1 (w_1 x)^r + c_2 (w_2 x + w_3 (w_1 x)^r)^r`. The paper states `D = 6`, `S = 2`
and `K = 4 = D - S` (computed for `r = 2, 3`). Proved here for every integer `r ≥ 2`: at the
parameter with all weights `1` the components of `X_x(θ)` at the edges `x → o`, `v_1 → o`,
`x → v_2`, `v_2 → o` are the polynomials `x`, `x^r`, `r x (x + x^r)^{r-1}`, `(x + x^r)^r` of the
distinct degrees `1 < r < r² - r + 1 < r²`, hence linearly independent, so `K ≥ 4`
(`Graph.card_le_lieRank_of_linearIndependent`); `K ≤ D - S = 4` always.
-/
import ConservationLaws.RankLower
import ConservationLaws.BalanceIff

namespace ConservationLaws

open scoped Classical
open Module Polynomial

/-- The edges of the graph of Example `dag-ex:three` (3). -/
def exThreeAdj (a b : Fin 4) : Prop :=
  (a, b) ∈ ([(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)] : List (Fin 4 × Fin 4))

instance : DecidableRel exThreeAdj := fun a b => by unfold exThreeAdj; infer_instance

/-- The graph of Example `dag-ex:three` (3), without biases. -/
def exThree : Graph (Fin 4) where
  adj := exThreeAdj
  acyclic := Subrelation.wf (r := (· < ·))
    (fun {a b} h => (by decide : ∀ a b : Fin 4, exThreeAdj a b → a < b) a b h) wellFounded_lt
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

namespace exThree

theorem nb (v : Fin 4) : ¬ exThree.biased v := fun h => h

theorem isInput0 : exThree.IsInput 0 := fun a h => (by decide : ∀ a, ¬ exThreeAdj a 0) a h

theorem not_isInput (v : Fin 4) (hv : v ≠ 0) : ¬ exThree.IsInput v := fun h =>
  h 0 ((by decide : ∀ v : Fin 4, v ≠ 0 → exThreeAdj 0 v) v hv)

theorem isOutput3 : exThree.IsOutput 3 :=
  ⟨⟨0, (by decide : exThreeAdj 0 3)⟩, fun t h => (by decide : ∀ t, ¬ exThreeAdj 3 t) t h⟩

/-- The output. -/
def out : exThree.Output := ⟨3, isOutput3⟩

/-- `D = 6`. -/
theorem card_edge : Fintype.card exThree.Edge = 6 := by
  have h : Fintype.card {e : Fin 4 × Fin 4 // exThreeAdj e.1 e.2} = 6 := by decide
  convert h
  exact Iff.rfl

/-- `S = 2`. -/
theorem card_hidden : Fintype.card exThree.Hidden = 2 := by
  have h : Fintype.card
      {v : Fin 4 // (∃ a, exThreeAdj a v) ∧ ∃ t, exThreeAdj v t} = 2 := by decide
  convert h
  exact Iff.rfl

theorem card_param : finrank ℝ exThree.Param = 6 := by
  rw [Graph.finrank_param, card_edge]
  have : IsEmpty exThree.Bias := ⟨fun b => b.2⟩
  rw [Fintype.card_eq_zero]

/-- The parameter with all weights `1`. -/
noncomputable def θ0 : exThree.Param := Graph.paramOf (fun _ _ => 1) (fun _ => 0)

theorem w0 (a b : Fin 4) : Graph.weight θ0 a b = if exThreeAdj a b then 1 else 0 := by
  rw [θ0, Graph.weight_paramOf]
  by_cases h : exThreeAdj a b
  · rw [if_pos (show exThree.adj a b from h), if_pos h]
  · rw [if_neg (show ¬ exThree.adj a b from h), if_neg h]

variable (r : ℕ) (x : exThree.Input → ℝ)

/-- The value of the input. -/
def x0 : ℝ := x ⟨0, isInput0⟩

theorem act0 : exThree.act (fun z => z ^ r) θ0 x 0 = x0 x :=
  Graph.act_of_isInput _ _ _ isInput0

theorem act1 : exThree.act (fun z => z ^ r) θ0 x 1 = x0 x ^ r := by
  rw [Graph.act_of_not_isInput _ _ _ (not_isInput 1 (by decide)), Graph.pre_eq,
    Fin.sum_univ_four, Graph.bias_of_not_biased _ (nb 1)]
  simp only [w0]
  rw [act0]
  simp [exThreeAdj]

theorem pre2 : exThree.pre (fun z => z ^ r) θ0 x 2 = x0 x + x0 x ^ r := by
  rw [Graph.pre_eq, Fin.sum_univ_four, Graph.bias_of_not_biased _ (nb 2)]
  simp only [w0]
  rw [act0, act1]
  simp [exThreeAdj]

theorem act2 : exThree.act (fun z => z ^ r) θ0 x 2 = (x0 x + x0 x ^ r) ^ r := by
  rw [Graph.act_of_not_isInput _ _ _ (not_isInput 2 (by decide)), pre2]

theorem back2 : exThree.back (fun z => z ^ r) θ0 x 3 2 = r * (x0 x + x0 x ^ r) ^ (r - 1) := by
  rw [Graph.back_eq _ _ _ (by decide), Fin.sum_univ_four, pre2, (hasDerivAt_pow r _).deriv]
  simp only [w0, Graph.back_self]
  simp [exThreeAdj]

theorem field_comp (hr : 2 ≤ r) (a b : Fin 4) :
    Graph.weight ((exThree.family (fun z => z ^ r) ∅).field θ0 x out) a b
      = if exThreeAdj a b then exThree.back (fun z => z ^ r) θ0 x 3 b
          * exThree.act (fun z => z ^ r) θ0 x a else 0 := by
  rw [Graph.weight_field (σ := fun z : ℝ => z ^ r) (fun z => differentiableAt_id.pow r)]
  by_cases h : exThreeAdj a b
  · rw [if_pos (show exThree.adj a b from h), if_pos h]; rfl
  · rw [if_neg (show ¬ exThree.adj a b from h), if_neg h]

/-- The four edges `x → o`, `v_1 → o`, `x → v_2`, `v_2 → o`. -/
def edges : Fin 4 → Fin 4 × Fin 4 := ![(0, 3), (1, 3), (0, 2), (2, 3)]

/-- The four components, as polynomials. -/
noncomputable def polys : Fin 4 → ℝ[X] :=
  ![X, X ^ r, C (r : ℝ) * (X + X ^ r) ^ (r - 1) * X, (X + X ^ r) ^ r]

theorem natDegree_base (hr : 2 ≤ r) : (X + X ^ r : ℝ[X]).natDegree = r := by
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp <;> omega

theorem base_ne_zero (hr : 2 ≤ r) : (X + X ^ r : ℝ[X]) ≠ 0 := fun h => by
  have := natDegree_base r hr
  rw [h, natDegree_zero] at this
  omega

theorem natDegree_polys (hr : 2 ≤ r) :
    (fun i => (polys r i).natDegree) = ![1, r, (r - 1) * r + 1, r * r] := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  funext i
  fin_cases i
  · simp [polys]
  · simp [polys]
  · simp only [polys]
    show (C (r : ℝ) * (X + X ^ r) ^ (r - 1) * X).natDegree = (r - 1) * r + 1
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hr0) (pow_ne_zero _ (base_ne_zero r hr)))
      X_ne_zero, natDegree_C_mul hr0, natDegree_pow, natDegree_base r hr, natDegree_X]
  · simp only [polys]
    show ((X + X ^ r) ^ r).natDegree = r * r
    rw [natDegree_pow, natDegree_base r hr]

theorem comp_eq (hr : 2 ≤ r) (i : Fin 4) :
    Graph.weight ((exThree.family (fun z => z ^ r) ∅).field θ0 x out) (edges i).1 (edges i).2
      = (polys r i).eval (x0 x) := by
  rw [field_comp r x hr]
  fin_cases i
  · simp [edges, polys, exThreeAdj, act0]
  · simp [edges, polys, exThreeAdj, act1]
  · simp [edges, polys, exThreeAdj, back2, act0]
  · simp [edges, polys, exThreeAdj, act2]

/-- **`K(θ₀) ≥ 4`** at the parameter with all weights `1`. -/
theorem four_le_lieRank (hr : 2 ≤ r) : 4 ≤ (exThree.family (fun z => z ^ r) ∅).lieRank θ0 := by
  have hli : LinearIndependent ℝ fun i : Fin 4 => fun x : exThree.Input → ℝ =>
      Graph.weight ((exThree.family (fun z => z ^ r) ∅).field θ0 x out) (edges i).1 (edges i).2 := by
    have hp := linearIndependent_eval_of_natDegree (polys r) (fun i => by
        intro h
        have := congrFun (natDegree_polys r hr) i
        rw [h, natDegree_zero] at this
        fin_cases i <;> simp at this <;> nlinarith)
      (by
        rw [natDegree_polys r hr]
        refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
        fin_cases i <;> simp
        · omega
        · nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
        · have : r - 1 + 1 = r := by omega
          nlinarith)
    rw [Fintype.linearIndependent_iff] at hp ⊢
    intro c hc
    refine hp c (funext fun s => ?_)
    have := congrFun hc (fun _ => s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    simpa [comp_eq r _ hr, x0] using this
  have := Graph.card_le_lieRank_of_linearIndependent θ0 out edges hli
  simpa using this

/-- **Example `dag-ex:three` (3): `K = 4 = D - S`.** For `σ(z) = z^r`, `r ≥ 2`: `D = 6`, `S = 2`,
`K(θ) ≤ 4` at every parameter, and `K = 4` at the parameter with all weights `1` (hence outside
the zero set of an analytic function which is not identically zero). -/
theorem lieRank_eq (hr : 2 ≤ r) :
    Fintype.card exThree.Edge = 6 ∧ Fintype.card exThree.Hidden = 2 ∧
      (∀ θ, (exThree.family (fun z => z ^ r) ∅).lieRank θ ≤ 4) ∧
      (exThree.family (fun z => z ^ r) ∅).lieRank θ0 = 4 := by
  have hle : ∀ θ, (exThree.family (fun z => z ^ r) ∅).lieRank θ ≤ 4 := fun θ => by
    have := Graph.lieRank_add_card_hidden_le (G := exThree) (σ := fun z : ℝ => z ^ r) (fun z _ => analyticAt_id.pow r)
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    rw [card_hidden, card_param] at this
    omega
  exact ⟨card_edge, card_hidden, hle, le_antisymm (hle θ0) (four_le_lieRank r hr)⟩

/-- **Example `dag-ex:three` (3), no additional law**: near a generic parameter every
conservation law is a function of the balances. -/
theorem balances (hr : 2 ≤ r) : exThree.BalanceComplete (fun z => z ^ r) 1 0 r := by
  refine (Graph.balances_iff (σ := fun z : ℝ => z ^ r) (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp ⟨θ0, ?_⟩
  rw [(lieRank_eq r hr).2.2.2, card_hidden, card_param]

end exThree

end ConservationLaws
