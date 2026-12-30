/-
Layered networks with skip connections: Theorem `dag-thm:firstorder` (sections/appendix/h-dag.tex).

* `skipLayered d S hS`: the layered architecture `(d_0, …, d_h)` without biases together with a
  set `S` of skip connections, edges `a → v` from layer `i` to layer `j ≥ i + 2` (the output is
  layer `h`).
* `skipLayered.firstorder`: **Theorem `dag-thm:firstorder`**: if the layered network `N` has
  `K(N) = D_N - S` and the first-order components `x ↦ ∂f_θ(x)/∂w_e`, `e ∈ E'`, are linearly
  independent at one parameter, then `K(G) = D - S` at some (hence at a generic) parameter, and
  near a generic parameter every conservation law is a function of the balances.
* `skipLayered.firstorder_of_wide`: the same with the hypothesis `K(N) = D_N - S` replaced by
  `d_0, …, d_{h-2} ≥ 2` (Theorem `app-thm:monomial`, parts (A) and (B)).
-/
import ConservationLaws.FirstOrder
import ConservationLaws.BalanceIff
import ConservationLaws.BottleneckCount

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

variable {h : ℕ}

/-- The layered architecture `(d_0, …, d_h)` without biases with the additional edges `S`
(skip connections, from layer `i` to layer `j ≥ i + 2`). -/
def skipLayered (d : Fin (h + 1) → ℕ) (S : LayeredVertex d → LayeredVertex d → Prop)
    (hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val) : Graph (LayeredVertex d) where
  adj := fun a v => a.1.val + 1 = v.1.val ∨ S a v
  acyclic := by
    refine Subrelation.wf (r := InvImage (· < ·) fun v : LayeredVertex d => v.1.val) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro a v hav
    show a.1.val < v.1.val
    rcases hav with h1 | h1
    · omega
    · have := hS a v h1; omega
  biased := fun _ => False
  biased_not_input := fun _ h => h.elim

namespace skipLayered

variable {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val}

theorem adj_lt {a v : LayeredVertex d} (hav : (skipLayered d S hS).adj a v) :
    a.1.val + 1 ≤ v.1.val := by
  rcases hav with h1 | h1
  · omega
  · have := hS a v h1; omega

theorem isInput_iff (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) :
    (skipLayered d S hS).IsInput v ↔ v.1.val = 0 := by
  constructor
  · intro hv
    by_contra hne
    exact hv ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩ (Or.inl (by show v.1.val - 1 + 1 = v.1.val; omega))
  · intro hv a ha
    have := adj_lt ha
    omega

theorem isHidden_iff (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) :
    (skipLayered d S hS).IsHidden v ↔ 0 < v.1.val ∧ v.1.val < h := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨t, ht⟩⟩
    have := adj_lt ha
    have := adj_lt ht
    have := t.1.isLt
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, Or.inl ?_⟩,
      ⟨⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩, Or.inl ?_⟩⟩
    · show v.1.val - 1 + 1 = v.1.val; omega
    · show v.1.val + 1 = v.1.val + 1; rfl

theorem isOutput_iff (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (v : LayeredVertex d) :
    (skipLayered d S hS).IsOutput v ↔ v.1.val = h := by
  constructor
  · rintro ⟨⟨a, ha⟩, hv⟩
    by_contra hne
    have := v.1.isLt
    exact hv ⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩ (Or.inl (by show v.1.val + 1 = v.1.val + 1; rfl))
  · intro hv
    refine ⟨⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, Or.inl ?_⟩, ?_⟩
    · show v.1.val - 1 + 1 = v.1.val; omega
    · intro t ht
      have := adj_lt ht
      have := t.1.isLt
      omega

/-- The output vertex `(h, 0)`. -/
def outV (hlast : d (Fin.last h) = 1) : LayeredVertex d := ⟨Fin.last h, ⟨0, by omega⟩⟩

theorem eq_outV_of_layer (hlast : d (Fin.last h) = 1) {v : LayeredVertex d} (hv : v.1.val = h) :
    v = outV hlast := by
  obtain ⟨ℓ, k⟩ := v
  have hℓ : ℓ = Fin.last h := Fin.ext hv
  subst hℓ
  have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
  rw [hk]
  rfl

/-- The output of the network with skip connections. -/
def out (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hlast : d (Fin.last h) = 1) :
    (skipLayered d S hS).Output :=
  ⟨outV hlast, (isOutput_iff hd hh _).mpr rfl⟩

/-- **Theorem `dag-thm:firstorder`.** Let `r ≥ 2`, let `N = (d_0, …, d_{h-1}, 1)` be a layered
network with `K(N) = D_N - S` at some parameter, and let `G` be obtained from `N` by adding a set
`E'` of skip connections. Assume that for one parameter `θ₀` of `G` the polynomials
`x ↦ ∂f_θ₀(x)/∂w_e`, `e ∈ E'`, are linearly independent. Then `K(G) = D - S`: at some parameter,
hence (`Graph.exists_analytic_le_lieRank`) outside the zero set of an analytic function which is
not identically zero. -/
theorem firstorder {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (hlast : d (Fin.last h) = 1)
    (hN : ∃ θ' : (layered d False).Param,
      ((layered d False).family (fun z => z ^ r) ∅).lieRank θ'
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param)
    (hind : ∃ θ₀ : (skipLayered d S hS).Param, LinearIndependent ℝ
      (fun e : {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2} =>
        fun x : (skipLayered d S hS).Input → ℝ =>
          Graph.weight (((skipLayered d S hS).family (fun z => z ^ r) ∅).field θ₀ x
            (out hd hh hlast)) e.1.1.1 e.1.1.2)) :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param := by
  have hr0 : 0 < r := by omega
  have hinj : Function.Injective (fun n : ℕ => r ^ n) := Nat.pow_right_injective hr
  refine Graph.exists_lieRank_eq_of_firstOrder (G' := layered d False) (r := r)
    (m := fun v => r ^ v.1.val) (M := fun v => r ^ (v.1.val - 1)) (by omega)
    (fun _ h => h) (fun _ h => h.1) ?_ ?_ ?_ ?_ (out hd hh hlast) ?_ ?_ hN hind
  · intro a v hav
    exact Nat.pow_le_pow_right hr0 (by have := adj_lt hav; omega)
  · intro a v
    constructor
    · intro hav
      have hav' : a.1.val + 1 = v.1.val := hav
      refine ⟨Or.inl hav', ?_⟩
      show r ^ a.1.val = r ^ (v.1.val - 1)
      congr 1; omega
    · rintro ⟨hav, hm⟩
      have hm' : a.1.val = v.1.val - 1 := hinj hm
      have := adj_lt hav
      show a.1.val + 1 = v.1.val
      omega
  · rintro v ⟨a, ha⟩
    have := adj_lt ha
    refine ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, Or.inl ?_, rfl⟩
    show v.1.val - 1 + 1 = v.1.val; omega
  · intro v hv
    have hv' : v.1.val ≠ 0 := fun h0 => hv ((isInput_iff hd v).mpr h0)
    show r ^ v.1.val = r * r ^ (v.1.val - 1)
    rw [← pow_succ']
    congr 1; omega
  · intro v hv
    exact eq_outV_of_layer hlast ((layered.isOutput_iff hd hh v).mp hv)
  · intro v
    rw [layered.isHidden_iff hd, isHidden_iff hd]

/-- **Theorem `dag-thm:firstorder`, form about laws**: under the hypotheses of `firstorder`,
near a generic parameter every `C¹` conservation law of the network with skip connections is a
`C¹` function of its balances (`Graph.BalanceComplete`, Lemma `app-lem:balances`). -/
theorem firstorder_balances {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (hlast : d (Fin.last h) = 1)
    (hN : ∃ θ' : (layered d False).Param,
      ((layered d False).family (fun z => z ^ r) ∅).lieRank θ'
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param)
    (hind : ∃ θ₀ : (skipLayered d S hS).Param, LinearIndependent ℝ
      (fun e : {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2} =>
        fun x : (skipLayered d S hS).Input → ℝ =>
          Graph.weight (((skipLayered d S hS).family (fun z => z ^ r) ∅).field θ₀ x
            (out hd hh hlast)) e.1.1.1 e.1.1.2)) :
    (skipLayered d S hS).BalanceComplete (fun z => z ^ r) 1 0 r :=
  (Graph.balances_iff (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp (firstorder hr hd hh hlast hN hind)

/-- `K(N) = D_N - S` for the layered network `(d_0, …, d_{h-1}, 1)` with `d_0, …, d_{h-2} ≥ 2`
(Theorem `app-thm:monomial`: part (A) if `d_{h-1} ≥ 2`, part (B) with `q = h - 1` if
`d_{h-1} = 1`). -/
theorem layered_full {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    ∃ θ' : (layered d False).Param,
      ((layered d False).family (fun z => z ^ r) ∅).lieRank θ'
        + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  by_cases h2 : 2 ≤ d ⟨h - 1, by omega⟩
  · obtain ⟨g, -, ⟨θ, hθ⟩, hg⟩ := layered.monomial_partA hr hh d hlast (fun ℓ hℓ => by
      by_cases hℓ' : ℓ.val + 2 ≤ h
      · exact hwide ℓ hℓ'
      · have : ℓ = ⟨h - 1, by omega⟩ := Fin.ext (by simp only; omega)
        rw [this]; exact h2)
    exact ⟨θ, hg θ hθ⟩
  · have hdq : d ⟨h - 1, by omega⟩ = 1 := by have := hd ⟨h - 1, by omega⟩; omega
    obtain ⟨g, -, ⟨θ, hθ⟩, hg⟩ := layered.monomial_count hr (by omega) d hd hlast
      (q := h - 1) (by omega) hdq (fun ℓ hℓ => hwide ℓ (by omega))
    refine ⟨θ, ?_⟩
    have key := hg θ hθ
    have hz : ∑ ℓ : Fin h, (if h - 1 ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ => by
        split_ifs with hl
        · have : ℓ.castSucc = (⟨h - 1, by omega⟩ : Fin (h + 1)) :=
            Fin.ext (by simp only [Fin.val_castSucc]; have := ℓ.isLt; omega)
          rw [this, hdq]; simp
        · rfl
    rw [hz, add_zero] at key
    exact key

/-- **Theorem `dag-thm:firstorder`** with the hypothesis `K(N) = D_N - S` replaced by
`d_0, …, d_{h-2} ≥ 2` ("by Theorem `app-thm:monomial`, this holds if `d_0, …, d_{h-2} ≥ 2`"). -/
theorem firstorder_of_wide {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)
    (hind : ∃ θ₀ : (skipLayered d S hS).Param, LinearIndependent ℝ
      (fun e : {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2} =>
        fun x : (skipLayered d S hS).Input → ℝ =>
          Graph.weight (((skipLayered d S hS).family (fun z => z ^ r) ∅).field θ₀ x
            (out hd (by omega) hlast)) e.1.1.1 e.1.1.2)) :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param :=
  firstorder hr hd (by omega) hlast (layered_full hr hd hh hlast hwide) hind

end skipLayered

end ConservationLaws
