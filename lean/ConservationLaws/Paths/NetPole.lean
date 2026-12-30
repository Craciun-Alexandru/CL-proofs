/-
**The moving-pole step** (Section `an-rad`, paragraph "Paths", the "two-predecessor
moving-pole argument"; blueprint `paths`, Part C, item C2 (ii)).

Line of rows: for a neuron `j` of the layer `n + 2` and two neurons `i₁ ≠ i₂` of the layer
`n + 1`, change the weight `w_{i₁ j}` by `τ`, so that `u_j` becomes `u_τ = u + τ a`
(`a = σ(u_{i₁})`) and nothing else of the layers `≤ n + 2` changes. A failure of the
moving-pole property at `τ` is either

* **Case 1** (`q₀ ≠ 0`): for infinitely many `τ` this forces `u = κ a`
  (`Paths.prop_of_infinite_line`), a linear relation among the neurons of the layer `n + 1`
  with the coefficient `w_{i₂ j} ≠ 0` of `a₂`, excluded by the separation of the terms (`SepT`);
* **Case 2** (`q₀ = 0`, `q₂ ≠ 0`, possible only if `c ≠ 0`): the set `Paths.case2Set`.

So outside finitely many `τ` the property holds, given that `case2Set` is finite
(`Paths.finite_bad_line`), and the rows of the layer `n + 2` can be moved one at a time
(`Paths.noPole_rows`). For `c = 0` the set `case2Set` is empty and the moving-pole step
(`Paths.NoPoleLocal`) is proved (`Paths.noPoleStep_of_c_eq_zero`).
-/
import ConservationLaws.Paths.NetPoleAlg

namespace ConservationLaws

namespace Paths

open PolyExp Finset Set Alg Filter
open scoped Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {b c : ℝ}

/-- **Case 2 of the moving-pole argument on the line of rows** `w_{i₁ j} + τ`: the values `τ`
with a relation `u_τ^{m-1} v = q₂ (u_τ^m)²`, `q₂ ≠ 0`, `v ∈ V_{n+1}` on `[0, 1]` (only for
`c ≠ 0`). -/
def case2Set (σ : ℝ → ℝ) (m : ℕ) (c : ℝ) (θ : (layered d False).Param)
    (i1 j : LayeredVertex d) (n : ℕ) : Set ℝ :=
  {τ | c ≠ 0 ∧ ∃ q2 : ℝ, q2 ≠ 0 ∧ ∃ v ∈ VS0 σ (pr σ θ) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
    (pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ (m - 1) * v x
      = q2 * ((pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ m) ^ 2}

theorem case2Set_eq_empty (hc : c = 0) (θ : (layered d False).Param) (i1 j : LayeredVertex d)
    (n : ℕ) : case2Set σ m c θ i1 j n = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hτ => hτ.1 hc

/-- The activation of a neuron with nonconstant pre-activation does not vanish on `[0, 1]`. -/
theorem act_ne_zero_Icc (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    {θ : (layered d False).Param} {i : LayeredVertex d}
    (hNC : ∃ t₁ t₂, pr σ θ i t₁ ≠ pr σ θ i t₂) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i x) = 0 := by
  intro h0
  obtain ⟨t₁, t₂, ht⟩ := hNC
  obtain ⟨y₁, y₂, hy⟩ := nonconst_comp hσ hσc
    (continuousOn_univ.mp (analytic_pr hσ θ i).continuousOn) ht
  have hF : AnalyticOnNhd ℝ (fun x => σ (pr σ θ i x)) univ := fun x _ =>
    (hσ _ (mem_univ _)).comp (analytic_pr hσ θ i x (mem_univ _))
  have hc : ∀ z ∈ uIcc (0 : ℝ) 1, σ (pr σ θ i z) = 0 := fun z hz =>
    h0 z (by rwa [Set.uIcc_of_le zero_le_one] at hz)
  exact hy ((eq_of_const_on_uIcc hF zero_ne_one hc y₁).trans
    (eq_of_const_on_uIcc hF zero_ne_one hc y₂).symm)

/-- **The moving-pole property on a line of rows** fails for finitely many `τ` only, given
Case 2. -/
theorem finite_bad_line (hσ : AnalyticOnNhd ℝ σ univ) (hm : 2 ≤ m) (hd : ∀ ℓ, 0 < d ℓ)
    {θ : (layered d False).Param} (hnz : Nz θ) {n : ℕ} {i1 i2 j : LayeredVertex d}
    (hi1 : i1 ∈ lev d (n + 1)) (hi2 : i2 ∈ lev d (n + 1)) (hne : i1 ≠ i2) (hj : j.1.val = n + 2)
    (hS : SepT σ (pr σ θ) n (lev d (n + 1)))
    (ha1 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i1 x) = 0)
    (ha2 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i2 x) = 0)
    (hB2 : (case2Set σ m c θ i1 j n).Finite) :
    {τ : ℝ | ¬ NoPoleAt σ m b c (θ + τ • eWU False i1 j) j n}.Finite := by
  have hi1' := mem_lev.mp hi1
  have hadj : (layered d False).adj i1 j := adj_of_lev hi1 hj
  have hpr : ∀ (τ x : ℝ), pr σ (θ + τ • eWU False i1 j) j x
      = pr σ θ j x + τ * σ (pr σ θ i1 x) := by
    intro τ x
    rw [pr_add_eWU_self θ τ hadj, layered.act_layer_pos hd σ θ _ i1 (by omega)]
    rfl
  have hVS : ∀ τ : ℝ, VS0 σ (pr σ (θ + τ • eWU False i1 j)) (n + 1) = VS0 σ (pr σ θ) (n + 1) :=
    fun τ => VS0_congr (n + 1) fun v hv => pr_add_eWU_lt θ τ i1 j (by omega)
  have := VS0_finite σ (pr σ θ) (n + 1)
  set B1 := {τ : ℝ | ∃ q0 q2 : ℝ, q0 ≠ 0 ∧ ∃ v ∈ VS0 σ (pr σ θ) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      (pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ (m - 1) * v x
        = q0 + q2 * ((pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ m) ^ 2} with hB1
  -- Case 1
  have hB1fin : B1.Finite := by
    by_contra hinf
    have ha0 : ∃ x0, σ (pr σ θ i1 x0) ≠ 0 := by
      by_contra h0
      push Not at h0
      exact ha1 fun x _ => h0 x
    obtain ⟨κ, hκ⟩ := prop_of_infinite_line (analytic_pr hσ θ j)
      (fun x _ => (hσ _ (mem_univ _)).comp (analytic_pr hσ θ i1 x (mem_univ _))) ha0 hm _ hinf
    have key := hS (fun i => Graph.weight θ i j - if i = i1 then κ else 0) (fun _ => 0)
      (fun _ _ => Submodule.zero_mem _) (fun x _ => by
        have e1 := pr_succ (σ := σ) hd hj θ x
        rw [bias_zero, add_zero] at e1
        simp only [Pi.zero_apply, mul_zero, add_zero, sub_mul, Finset.sum_sub_distrib, ite_mul,
          zero_mul, Finset.sum_ite_eq', hi1, if_true]
        rw [← e1, hκ x, Function.comp_apply, sub_self]) i2 hi2
    apply ha2
    intro x hx
    have e1 := key x hx
    simp only [Ne.symm hne, if_false, sub_zero, Pi.zero_apply, mul_zero, add_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_left (hnz i2 j (adj_of_lev hi2 hj))
  -- every bad `τ` is in Case 1 or Case 2
  refine (hB1fin.union hB2).subset fun τ hτ => ?_
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  apply hτ
  intro q0 q2 hc hb v hv hrel
  rw [hVS τ] at hv
  have hrel' : ∀ x ∈ Icc (0 : ℝ) 1, (pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ (m - 1) * v x
      = q0 + q2 * ((pr σ θ j x + τ * σ (pr σ θ i1 x)) ^ m) ^ 2 := fun x hx => by
    rw [← hpr τ x]
    exact hrel x hx
  by_cases hq0 : q0 = 0
  · refine ⟨hq0, ?_⟩
    by_contra hq2
    apply hno.2
    refine ⟨fun hc0 => hq2 (hc hc0), q2, hq2, v, hv, fun x hx => ?_⟩
    rw [hrel' x hx, hq0, zero_add]
  · exact absurd ⟨q0, q2, hq0, v, hv, hrel'⟩ hno.1

/-- **The rows of the layer `n + 2`, one at a time along a line.** At a parameter with nonzero
weights, nonconstant pre-activations and good up to the layer `n + 1`, if Case 2 occurs for
finitely many `τ` only on every line of rows at the parameters with the same layers
`0, …, n + 1`, then arbitrarily close by there is a parameter with the same layers `0, …, n + 1`
at which every neuron of the layer `n + 2` has the moving-pole property. -/
theorem noPole_rows (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) (hd : ∀ ℓ, 0 < d ℓ) {n : ℕ} {θ : (layered d False).Param} (hnz : Nz θ)
    (hNC : NonConst σ θ) (hG : GoodUpTo σ m b c (n + 1) θ) (hcard : 2 ≤ (lev d (n + 1)).card)
    (hB2 : ∀ (θ' : (layered d False).Param) (i1 j : LayeredVertex d), Nz θ' →
      (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) →
      i1 ∈ lev d (n + 1) → j.1.val = n + 2 → (case2Set σ m c θ' i1 j n).Finite)
    {O : Set (layered d False).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) ∧
      ∀ j : LayeredVertex d, j.1.val = n + 2 → NoPoleAt σ m b c θ' j n := by
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hcard
  have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = n + 2) →
      ∃ θ' ∈ O, Nz θ' ∧ (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) ∧
        ∀ j ∈ T, NoPoleAt σ m b c θ' j n := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨θ, hθ, hnz, fun _ _ => rfl, fun j hj => by simp at hj⟩
    | insert j0 T hj0T ihT =>
      intro hT
      obtain ⟨θ3, h3O, h3nz, h3low, h3P⟩ := ihT fun v hv => hT v (mem_insert_of_mem hv)
      have hj0 := hT j0 (mem_insert_self _ _)
      have hlow' : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ v = pr σ θ3 v :=
        fun v hv => (h3low v hv).symm
      have hG3 : GoodUpTo σ m b c (n + 1) θ3 := goodUpTo_congr hlow' hG
      have hNC3 : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ n + 1 →
          ∃ t₁ t₂, pr σ θ3 v t₁ ≠ pr σ θ3 v t₂ := fun v hv1 hv => by
        rw [h3low v hv]
        exact hNC v hv1
      have hfin := finite_bad_line (b := b) hσ hm hd h3nz hi1 hi2 hne hj0 (hG3.1 n (by omega))
        (act_ne_zero_Icc hσ hσc (hNC3 i1 (by rw [mem_lev.mp hi1]; omega)
          (by rw [mem_lev.mp hi1])))
        (act_ne_zero_Icc hσ hσc (hNC3 i2 (by rw [mem_lev.mp hi2]; omega)
          (by rw [mem_lev.mp hi2])))
        (hB2 θ3 i1 j0 h3nz h3low hi1 hj0)
      have hcont1 : Continuous fun τ : ℝ => θ3 + τ • eWU False i1 j0 :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ3 + τ • eWU False i1 j0 ∈ O := by
        have h1 : θ3 + (0 : ℝ) • eWU False i1 j0 ∈ O := by simpa using h3O
        exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
      obtain ⟨τ, ⟨hτO, hτbad⟩, hτw⟩ := ((hO1.and (eventually_notMem_of_finite hfin 0)).and
        (eventually_notMem_of_finite (Set.finite_singleton (-Graph.weight θ3 i1 j0)) 0)).exists
      have hadj : (layered d False).adj i1 j0 := adj_of_lev hi1 hj0
      refine ⟨θ3 + τ • eWU False i1 j0, hτO, ?_, fun v hv => ?_, fun j hj => ?_⟩
      · intro a v hav
        rw [weight_add_eWU]
        by_cases hc : (layered d False).adj a v ∧ a = i1 ∧ v = j0
        · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
          intro h0
          exact hτw (by rw [Set.mem_singleton_iff]; linarith)
        · rw [if_neg hc, mul_zero, add_zero]
          exact h3nz a v hav
      · rw [pr_add_eWU_lt θ3 τ i1 j0 (by omega)]
        exact h3low v hv
      · rcases mem_insert.mp hj with rfl | hjT
        · by_contra hno
          exact hτbad hno
        · have hjne : j ≠ j0 := fun h => hj0T (h ▸ hjT)
          have hjv := hT j (mem_insert_of_mem hjT)
          exact noPoleAt_congr
            (VS0_congr (n + 1) fun v hv => (pr_add_eWU_lt θ3 τ i1 j0 (by omega)).symm)
            (pr_add_eWU_ne θ3 τ i1 j0 (by omega) hjne).symm (h3P j hjT)
  obtain ⟨θ', h'O, -, h'low, h'P⟩ := key (lev d (n + 2)) fun v hv => mem_lev.mp hv
  exact ⟨θ', h'O, h'low, fun j hj => h'P j (mem_lev.mpr hj)⟩

/-- **The moving-pole step for `c = 0`** (`M` affine), unconditionally. -/
theorem noPoleStep_of_c_eq_zero (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) : NoPoleStep σ m b 0 := by
  intro h d _ hd _ _ n θ _ hnz hNC hG hcard O hO hθ
  obtain ⟨θ', h'O, h'low, h'P⟩ := noPole_rows hσ hσc hm hd hnz hNC hG hcard
    (fun θ' i1 j _ _ _ _ => by rw [case2Set_eq_empty rfl]; exact Set.finite_empty) hO hθ
  exact ⟨θ', h'O, goodUpTo_congr (fun v hv => (h'low v hv).symm) hG, h'P⟩

end Paths

end ConservationLaws
