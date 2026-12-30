/-
Lower bounds for `K(θ)` from first-order components, used for the exact ranks of Example
`dag-ex:three` (sections/appendix/h-dag.tex).

* `Graph.card_le_lieRank_of_linearIndependent`: if for edges `e ∈ E'` the functions
  `x ↦ ∂f_θ(x)/∂w_e` (components of the fields `X_x(θ)`) are linearly independent, then
  `K(θ) ≥ |E'|`. (The fields `X_x(θ)` lie in `ev_θ 𝔏` and their projections span `ℝ^{E'}`.)
* `linearIndependent_eval_of_natDegree`: polynomials with strictly increasing degrees, as
  functions on `ℝ`, are linearly independent.
-/
import ConservationLaws.FirstOrder

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Module Polynomial

/-- **First-order lower bound for `K`.** -/
theorem Graph.card_le_lieRank_of_linearIndependent {V : Type*} [Fintype V] {G : Graph V}
    {σ : ℝ → ℝ} (θ : G.Param) (o : G.Output) {E' : Type*} [Fintype E'] (ι : E' → V × V)
    (hli : LinearIndependent ℝ (fun e : E' => fun x : G.Input → ℝ =>
      Graph.weight ((G.family σ ∅).field θ x o) (ι e).1 (ι e).2)) :
    Fintype.card E' ≤ (G.family σ ∅).lieRank θ := by
  have hspan := Graph.span_eq_top_of_linearIndependent hli
  have hle : Submodule.span ℝ (Set.range fun x : G.Input → ℝ => fun e : E' =>
      Graph.weight ((G.family σ ∅).field θ x o) (ι e).1 (ι e).2)
      ≤ ((G.family σ ∅).lieEval θ).map (Graph.edgeProj (G := G) E' ι) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(G.family σ ∅).field θ x o, ?_, ?_⟩
    · rw [Family.lieEval_eq]
      exact (LieSpan.gen (B := (G.family σ ∅).gens) (x, o)).mem_lieEval θ
    · funext e
      exact Graph.edgeProj_apply E' ι _ e
  rw [hspan] at hle
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le (Graph.edgeProj (G := G) E' ι) ((G.family σ ∅).lieEval θ)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  unfold Family.lieRank
  omega

/-- Nonzero polynomials with strictly increasing degrees are linearly independent as functions
on `ℝ`. -/
theorem linearIndependent_eval_of_natDegree {k : ℕ} (p : Fin k → ℝ[X]) (hp : ∀ i, p i ≠ 0)
    (hdeg : StrictMono fun i => (p i).natDegree) :
    LinearIndependent ℝ fun i => fun z : ℝ => (p i).eval z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push_neg at hne
  set s := Finset.univ.filter fun i => c i ≠ 0 with hs
  have hsne : s.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set m := s.max' hsne with hm
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hsne)).2
  have hzero : ∀ j, m < j → c j = 0 := fun j hj => by
    by_contra h
    have := s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact absurd hj (not_lt.mpr this)
  set Q : ℝ[X] := ∑ i, C (c i) * p i with hQ
  have hQ0 : Q = 0 := by
    refine Polynomial.funext fun z => ?_
    have := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [hQ, eval_finsetSum]
    simpa using this
  have hcoeff := congrArg (fun P : ℝ[X] => P.coeff (p m).natDegree) hQ0
  simp only [hQ, finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single m] at hcoeff
  · rw [coeff_natDegree] at hcoeff
    exact hcm ((mul_eq_zero.mp hcoeff).resolve_right (leadingCoeff_ne_zero.mpr (hp m)))
  · intro j _ hjm
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg hlt), mul_zero]
    · rw [hzero j hgt, zero_mul]
  · simp

end ConservationLaws
