/-
**The descent through the layers** (Section `an-rad`, paragraph "Paths"; blueprint
blueprint `paths`, Part C, item C2).

Bias-free layered network `(1, d₁, …, d_{h-1}, 1)`, activation `σ` in the Möbius normal form
`σ(z)^m = M(z^m)`, parameter `θ`, variation `ξ` in the tangent kernel. A neuron `v` has the
*label* `Q` (`Paths.Lab`) if `u_v^{m-1} u̇_v = Q(u_v^m)` for every input. Going down from the
output (label `0`), every neuron of the layers `1, …, h` gets a label (`Paths.exists_lab`), and
the labels satisfy the edge identities `Q_j = edgeQ (w_{ij}) (ξ_{ij}) Q_i` (`Paths.lab_edge`)
and `Q_v = (ξ_{0v}/w_{0v}) H` on the first layer (`Paths.lab_one`).

A neuron with one predecessor needs no genericity (C2 (i)). For several predecessors the step
is the **named hypothesis** `Paths.MultiStep` at `θ` (C2 (ii): the label of `j` is `α H` and
each incoming term `ξ_{ij} a_i + w_{ij} σ'(u_i) u̇_i` equals `α w_{ij} a_i`). Besides it the
descent uses only that all weights are nonzero (`PolyExp.Nz`) and that the pre-activations of
the layers `1, …, h` are not constant (`Paths.NonConst`).
-/
import ConservationLaws.Paths.NetLabel
import ConservationLaws.PolyExp.Kernel

namespace ConservationLaws

namespace Paths

open PolyExp Mobius Finset Set
open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

/-- The variation of `u_v` in the direction `ξ` has the label `Q`: `u_v^{m-1} u̇_v = Q(u_v^m)`. -/
def Lab (σ : ℝ → ℝ) (m : ℕ) (θ ξ : (layered d False).Param) (v : LayeredVertex d)
    (Q : Fin 3 → ℝ) : Prop :=
  ∀ t, pr σ θ v t ^ (m - 1) * dpr σ θ ξ v t = quadEval Q (pr σ θ v t ^ m)

/-- **C2 (ii), the step at a neuron with several predecessors, at the parameter `θ`** (named
hypothesis; Section `an-rad`, paragraph "Paths", "two-predecessor moving-pole argument" and the
separation of neurons). For every neuron `j` of a layer `n + 2` whose preceding layer has at
least two neurons, every direction `ξ` and every label `Q ∈ 𝒫` of `u̇_j`, there is `α` with
`ξ_{ij} σ(u_i) + w_{ij} σ'(u_i) u̇_i = α w_{ij} σ(u_i)` for every predecessor `i`. -/
def MultiStep (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (θ : (layered d False).Param) : Prop :=
  ∀ (j : LayeredVertex d) (n : ℕ), j.1.val = n + 2 → 2 ≤ (lev d (n + 1)).card →
    ∀ (ξ : (layered d False).Param) (Q : Fin 3 → ℝ), InP b c Q → Lab σ m θ ξ j Q →
      ∃ α : ℝ, ∀ i ∈ lev d (n + 1), ∀ t,
        Graph.weight ξ i j * σ (pr σ θ i t)
            + Graph.weight θ i j * deriv σ (pr σ θ i t) * dpr σ θ ξ i t
          = α * (Graph.weight θ i j * σ (pr σ θ i t))

/-- The pre-activations of the layers `1, …, h` are not constant. -/
def NonConst (σ : ℝ → ℝ) (θ : (layered d False).Param) : Prop :=
  ∀ v : LayeredVertex d, 1 ≤ v.1.val → ∃ t₁ t₂, pr σ θ v t₁ ≠ pr σ θ v t₂

theorem bias_zero (θ : (layered d False).Param) (v : LayeredVertex d) : Graph.bias θ v = 0 :=
  Graph.bias_of_not_biased _ (layered.withoutBiases d v)

theorem adj_of_lev {i j : LayeredVertex d} {n : ℕ} (hi : i ∈ lev d (n + 1))
    (hj : j.1.val = n + 2) : (layered d False).adj i j := by
  show i.1.val + 1 = j.1.val
  rw [mem_lev.mp hi, hj]

section descent

variable (hM : MobiusNormal σ m a b c δ) (hσ : AnalyticOnNhd ℝ σ univ)
  (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d False).Param}
  (hNz : Nz θ) (hNC : NonConst σ θ)
include hM hσ hσc hd hNz hNC

omit hσc hd hNz in
theorem continuous_pr' (v : LayeredVertex d) : Continuous (pr σ θ v) :=
  continuousOn_univ.mp (analytic_pr hσ θ v).continuousOn

omit hσc hd hNz in
/-- **Labels are unique** on the layers `1, …, h`. -/
theorem lab_unique {ξ : (layered d False).Param} {v : LayeredVertex d} (hv : 1 ≤ v.1.val)
    {Q Q' : Fin 3 → ℝ} (hQ : Lab σ m θ ξ v Q) (hQ' : Lab σ m θ ξ v Q') : Q = Q' := by
  obtain ⟨t₁, t₂, ht⟩ := hNC v hv
  exact quad_eq_of_nonconst hM.one_le (continuous_pr' hM hσ hNC v) ht fun t => by
    rw [← hQ t, ← hQ' t]

/-- **The relation along one edge** (C2 (i) and (ii)): if `u̇_j` has the label `Q ∈ 𝒫`, then for
each predecessor `i` the term `ξ_{ij} a_i + w_{ij} σ'(u_i) u̇_i` has the label `Q` with respect to
`w_{ij} a_i`. -/
theorem edge_rel (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    {j : LayeredVertex d} {n : ℕ} (hj : j.1.val = n + 2) {Q : Fin 3 → ℝ} (hQ : InP b c Q)
    (hL : Lab σ m θ ξ j Q) {i : LayeredVertex d} (hi : i ∈ lev d (n + 1)) (t : ℝ) :
    (Graph.weight θ i j * σ (pr σ θ i t)) ^ (m - 1)
        * (Graph.weight ξ i j * σ (pr σ θ i t)
          + Graph.weight θ i j * deriv σ (pr σ θ i t) * dpr σ θ ξ i t)
      = quadEval Q ((Graph.weight θ i j * σ (pr σ θ i t)) ^ m) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hM.one_le; omega⟩
  by_cases hcard : 2 ≤ (lev d (n + 1)).card
  · obtain ⟨α, hα⟩ := hMS j n hj hcard ξ Q hQ hL
    have hpr : ∀ t, pr σ θ j t = ∑ i ∈ lev d (n + 1), Graph.weight θ i j * σ (pr σ θ i t) :=
      fun t => by rw [pr_succ hd hj, bias_zero, add_zero]
    have hdpr : ∀ t, dpr σ θ ξ j t = α * pr σ θ j t := fun t => by
      rw [dpr_succ hσd hd hj, bias_zero, add_zero, hpr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hα i hi t]; ring
    have hLα : Lab σ m θ ξ j (α • H) := fun t => by
      rw [hdpr, quadEval_smul_H, hk, Nat.add_sub_cancel]; ring
    have hQα := lab_unique hM hσ hNC (by omega) hL hLα
    rw [hα i hi t, hQα, quadEval_smul_H, hk, Nat.add_sub_cancel]
    ring
  · have hone : ∀ i' ∈ lev d (n + 1), i' = i := fun i' hi' =>
      Finset.card_le_one.mp (by omega) i' hi' i hi
    have hsum : ∀ F : LayeredVertex d → ℝ, ∑ i' ∈ lev d (n + 1), F i' = F i := fun F =>
      Finset.sum_eq_single_of_mem i hi fun i' hi' hne => absurd (hone i' hi') hne
    have h1 := hL t
    rw [pr_succ hd hj, dpr_succ hσd hd hj, bias_zero, bias_zero, add_zero, add_zero, hsum,
      hsum] at h1
    rw [← mul_assoc] at h1
    exact h1

/-- The labels exist on the layers `1, …, h` (descent from the output). -/
theorem exists_lab (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hker : ∀ o : LayeredVertex d, o.1.val = h → ∀ t, dpr σ θ ξ o t = 0) :
    ∀ k, ∀ v : LayeredVertex d, v.1.val + k = h → 1 ≤ v.1.val →
      ∃ Q, InP b c Q ∧ Lab σ m θ ξ v Q := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  intro k
  induction k with
  | zero =>
    intro v hv _
    exact ⟨0, inP_zero, fun t => by rw [hker v (by omega) t, mul_zero, quadEval_zero]⟩
  | succ k ih =>
    intro v hv hv1
    obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
    let j : LayeredVertex d := ⟨⟨n + 2, by omega⟩, ⟨0, hd _⟩⟩
    have hj : j.1.val = n + 2 := rfl
    obtain ⟨Q, hQ, hLQ⟩ := ih j (by omega) (by omega)
    have hvl : v ∈ lev d (n + 1) := mem_lev.mpr hn
    have hw := hNz v j (adj_of_lev hvl hj)
    obtain ⟨P, hP, hPQ⟩ := exists_edgeQ_eq hM hw (Graph.weight ξ v j) hQ
    refine ⟨P, hP, fun t => ?_⟩
    have h1 := edge_rel hM hσ hσc hd hNz hNC hMS hj hQ hLQ hvl t
    rw [← hPQ] at h1
    exact edge_backward hM (hσd _) hw _ _ h1

/-- The label of a neuron (`0` outside of the layers `1, …, h`). -/
noncomputable def lab (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (θ ξ : (layered d False).Param)
    (v : LayeredVertex d) : Fin 3 → ℝ :=
  if hv : ∃ Q, InP b c Q ∧ Lab σ m θ ξ v Q then hv.choose else 0

theorem lab_spec (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hker : ∀ o : LayeredVertex d, o.1.val = h → ∀ t, dpr σ θ ξ o t = 0)
    {v : LayeredVertex d} (hv : 1 ≤ v.1.val) :
    InP b c (lab σ m b c θ ξ v) ∧ Lab σ m θ ξ v (lab σ m b c θ ξ v) := by
  have hex := exists_lab hM hσ hσc hd hNz hNC hMS hker (h - v.1.val) v
    (by have := v.1.isLt; omega) hv
  unfold lab
  simp only [hex, dite_true]
  exact hex.choose_spec

/-- **The edge identities** `Q_j = edgeQ (w_{ij}) (ξ_{ij}) Q_i` (C2/C3). -/
theorem lab_edge (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hker : ∀ o : LayeredVertex d, o.1.val = h → ∀ t, dpr σ θ ξ o t = 0)
    {i j : LayeredVertex d} {n : ℕ} (hi : i.1.val = n + 1) (hj : j.1.val = n + 2) :
    lab σ m b c θ ξ j
      = edgeQ m a b c δ (Graph.weight θ i j) (Graph.weight ξ i j) (lab σ m b c θ ξ i) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hil : i ∈ lev d (n + 1) := mem_lev.mpr hi
  have hw := hNz i j (adj_of_lev hil hj)
  obtain ⟨hQj, hLj⟩ := lab_spec hM hσ hσc hd hNz hNC hMS hker (v := j) (by omega)
  obtain ⟨-, hLi⟩ := lab_spec hM hσ hσc hd hNz hNC hMS hker (v := i) (by omega)
  obtain ⟨t₁, t₂, ht⟩ := hNC i (by omega)
  obtain ⟨y₁, y₂, hy⟩ := nonconst_comp hσ hσc (continuous_pr' hM hσ hNC i) ht
  have hg : Continuous fun t => Graph.weight θ i j * σ (pr σ θ i t) :=
    continuous_const.mul ((continuousOn_univ.mp hσ.continuousOn).comp
      (continuous_pr' hM hσ hNC i))
  refine quad_eq_of_nonconst hM.one_le hg (x₁ := y₁) (x₂ := y₂)
    (fun h' => hy (mul_left_cancel₀ hw h')) fun t => ?_
  rw [← edge_rel hM hσ hσc hd hNz hNC hMS hj hQj hLj hil t]
  exact edge_forward hM (hσd _) hw _ _ (hLi t)

/-- The labels of the first layer: `(ξ_{0v}/w_{0v}) H`. -/
theorem lab_one (hd0 : d 0 = 1) (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hker : ∀ o : LayeredVertex d, o.1.val = h → ∀ t, dpr σ θ ξ o t = 0)
    {v : LayeredVertex d} (hv : v.1.val = 1) :
    lab σ m b c θ ξ v = (Graph.weight ξ (a0 hd) v / Graph.weight θ (a0 hd) v) • H := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  obtain ⟨-, hL⟩ := lab_spec hM hσ hσc hd hNz hNC hMS hker (v := v) (by omega)
  have hw := hNz (a0 hd) v (show (0 : ℕ) + 1 = v.1.val by omega)
  refine lab_unique hM hσ hNC (by omega) hL fun t => ?_
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hM.one_le; omega⟩
  rw [pr_one hd hd0 hv, dpr_one hσd hd hd0 hv, bias_zero, bias_zero, add_zero, add_zero,
    quadEval_smul_H, hk, Nat.add_sub_cancel]
  field_simp
  ring

/-- The labels of the output layer vanish. -/
theorem lab_out (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hker : ∀ o : LayeredVertex d, o.1.val = h → ∀ t, dpr σ θ ξ o t = 0)
    {o : LayeredVertex d} (ho : o.1.val = h) (hh : 1 ≤ h) : lab σ m b c θ ξ o = 0 := by
  obtain ⟨-, hL⟩ := lab_spec hM hσ hσc hd hNz hNC hMS hker (v := o) (by omega)
  exact lab_unique hM hσ hNC (by omega) hL fun t => by
    rw [hker o ho t, mul_zero, quadEval_zero]

end descent

end Paths

end ConservationLaws
