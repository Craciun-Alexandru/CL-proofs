/-
Homogeneity in the input, for parameters without skip weights. Used in the proof of Theorem
`dag-thm:skip` (sections/appendix/h-dag.tex) to separate the components of a law by the degree
in `x` ("Separation of degrees").

* `Graph.continuous_pre_input`: the pre-activations are continuous in the input;
* `skipLayered.pre_smul_of_noSkip`, `act_smul_of_noSkip`, `back_smul_of_noSkip`: for `σ = z^r`
  and a parameter whose skip weights vanish, `u_v(s x) = s^{r^{ℓ-1}} u_v(x)`,
  `a_v(s x) = s^{r^ℓ} a_v(x)` and `g_v(s x) = s^{r^{h-1} - r^{ℓ-1}} g_v(x)` for a neuron `v` of
  layer `ℓ` (`ℓ ≥ 1` for `u_v` and `g_v`). The same identities at the parameter with all weights
  `1` are in `CorOne.lean`.
-/
import ConservationLaws.Skip.Inject
import ConservationLaws.CorOne

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Set

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- For a continuous activation every pre-activation is continuous in the input. -/
theorem continuous_pre_input {σ : ℝ → ℝ} (hσ : Continuous σ) (θ : G.Param) (v : V) :
    Continuous (fun x : G.Input → ℝ => G.pre σ θ x v) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun x : G.Input → ℝ => G.pre σ θ x v) = fun x =>
        (∑ a, if G.adj a v then weight θ a v * G.act σ θ x a else 0) + bias θ v :=
      funext fun x => pre_eq_sum_ite σ θ x v
    rw [hfun]
    have hterm : ∀ a, Continuous fun x : G.Input → ℝ =>
        if G.adj a v then weight θ a v * G.act σ θ x a else 0 := by
      intro a
      by_cases h : G.adj a v
      · rw [show (fun x : G.Input → ℝ => if G.adj a v then weight θ a v * G.act σ θ x a else 0)
            = fun x => weight θ a v * G.act σ θ x a from funext fun x => if_pos h]
        have hact : Continuous fun x : G.Input → ℝ => G.act σ θ x a := by
          by_cases ha : G.IsInput a
          · rw [show (fun x : G.Input → ℝ => G.act σ θ x a) = fun x => x ⟨a, ha⟩ from
              funext fun x => act_of_isInput σ θ x ha]
            exact continuous_apply _
          · rw [show (fun x : G.Input → ℝ => G.act σ θ x a) = fun x => σ (G.pre σ θ x a) from
              funext fun x => act_of_not_isInput σ θ x ha]
            exact hσ.comp (ih a h)
        exact continuous_const.mul hact
      · rw [show (fun x : G.Input → ℝ => if G.adj a v then weight θ a v * G.act σ θ x a else 0)
            = fun _ => 0 from funext fun x => if_neg h]
        exact continuous_const
    exact (continuous_finsetSum _ fun a _ => hterm a).add continuous_const

theorem continuous_act_input {σ : ℝ → ℝ} (hσ : Continuous σ) (θ : G.Param) (v : V) :
    Continuous (fun x : G.Input → ℝ => G.act σ θ x v) := by
  by_cases ha : G.IsInput v
  · rw [show (fun x : G.Input → ℝ => G.act σ θ x _) = fun x => x ⟨_, ha⟩ from
          funext fun x => act_of_isInput σ θ x ha]
    exact continuous_apply _
  · rw [show (fun x : G.Input → ℝ => G.act σ θ x _) = fun x => σ (G.pre σ θ x _) from
          funext fun x => act_of_not_isInput σ θ x ha]
    exact hσ.comp (continuous_pre_input hσ θ v)

end Graph

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val} {r : ℕ}

theorem pre_smul_of_noSkip (hd : ∀ ℓ, 0 < d ℓ) {θ : (skipLayered d S hS).Param} (hθ : NoSkip θ)
    (x : (skipLayered d S hS).Input → ℝ) (s : ℝ) (v : LayeredVertex d) :
    (skipLayered d S hS).pre (fun z => z ^ r) θ (s • x) v
      = s ^ (r ^ (v.1.val - 1)) * (skipLayered d S hS).pre (fun z => z ^ r) θ x v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : a.1.val + 1 = v.1.val
    · have hadj : (skipLayered d S hS).adj a v := Or.inl hav
      by_cases hin : (skipLayered d S hS).IsInput a
      · have ha0 : a.1.val = 0 := (isInput_iff hd a).mp hin
        rw [Graph.act_of_isInput _ _ _ hin, Graph.act_of_isInput _ _ _ hin]
        have : v.1.val - 1 = 0 := by omega
        rw [this, pow_zero, pow_one]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      · rw [Graph.act_of_not_isInput _ _ _ hin, Graph.act_of_not_isInput _ _ _ hin, ih a hadj]
        have ha1 : 1 ≤ a.1.val := by
          by_contra hlt; exact hin ((isInput_iff hd a).mpr (by omega))
        have e : r ^ (v.1.val - 1) = r ^ (a.1.val - 1) * r := by
          rw [← pow_succ]; congr 1; omega
        rw [e, mul_pow, ← pow_mul]
        ring
    · rw [hθ a v hav, zero_mul, zero_mul, mul_zero]

theorem act_smul_of_noSkip (hd : ∀ ℓ, 0 < d ℓ) {θ : (skipLayered d S hS).Param} (hθ : NoSkip θ)
    (x : (skipLayered d S hS).Input → ℝ) (s : ℝ) (v : LayeredVertex d) :
    (skipLayered d S hS).act (fun z => z ^ r) θ (s • x) v
      = s ^ (r ^ v.1.val) * (skipLayered d S hS).act (fun z => z ^ r) θ x v := by
  by_cases hin : (skipLayered d S hS).IsInput v
  · have hv0 : v.1.val = 0 := (isInput_iff hd v).mp hin
    rw [Graph.act_of_isInput _ _ _ hin, Graph.act_of_isInput _ _ _ hin, hv0]
    simp [Pi.smul_apply, smul_eq_mul]
  · rw [Graph.act_of_not_isInput _ _ _ hin, Graph.act_of_not_isInput _ _ _ hin,
      pre_smul_of_noSkip hd hθ]
    have hv1 : 1 ≤ v.1.val := by
      by_contra hlt; exact hin ((isInput_iff hd v).mpr (by omega))
    have e : r ^ v.1.val = r ^ (v.1.val - 1) * r := by
      rw [← pow_succ]; congr 1; omega
    rw [e, mul_pow, ← pow_mul]

theorem back_smul_of_noSkip (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {θ : (skipLayered d S hS).Param} (hθ : NoSkip θ)
    (x : (skipLayered d S hS).Input → ℝ) (s : ℝ) (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    (skipLayered d S hS).back (fun z => z ^ r) θ (s • x) (outV hlast) v
      = s ^ (r ^ (h - 1) - r ^ (v.1.val - 1))
        * (skipLayered d S hS).back (fun z => z ^ r) θ x (outV hlast) v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = outV hlast
    · subst hvo
      simp [outV]
    · have hvh : v.1.val < h := by
        have := v.1.isLt
        by_contra hge
        exact hvo (eq_outV_of_layer hlast (by omega))
      rw [Graph.back_eq _ _ _ hvo, Graph.back_eq _ _ _ hvo, hasDeriv_pow, hasDeriv_pow,
        pre_smul_of_noSkip hd hθ]
      have hsum : ∑ t, Graph.weight θ v t
            * (skipLayered d S hS).back (fun z => z ^ r) θ (s • x) (outV hlast) t
          = s ^ (r ^ (h - 1) - r ^ v.1.val) * ∑ t, Graph.weight θ v t
            * (skipLayered d S hS).back (fun z => z ^ r) θ x (outV hlast) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hvt : v.1.val + 1 = t.1.val
        · rw [ih t (Or.inl hvt) (by omega)]
          have : t.1.val - 1 = v.1.val := by omega
          rw [this]; ring
        · rw [hθ v t hvt]; ring
      rw [hsum]
      set A := r ^ (v.1.val - 1)
      set R := r ^ (h - 1)
      have hAr : r ^ v.1.val = A * r := by rw [← pow_succ]; congr 1; omega
      have hAR : A * r ≤ R := by
        rw [← hAr]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hA : A ≤ A * r := Nat.le_mul_of_pos_right A (by omega)
      have hexp : A * (r - 1) + (R - A * r) = R - A := by
        rw [Nat.mul_sub_one]; omega
      rw [hAr, mul_pow, ← pow_mul, ← hexp, pow_add]
      ring

end skipLayered

end ConservationLaws
