/-
Corollary `dag-cor:one` (sections/appendix/h-dag.tex): one skip connection between two layers.

Paper: "The balances are complete for a layered network with `d_0, …, d_{h-2} ≥ 2` and with at
most one skip connection between any two layers (the output counting as layer `h`)." Proof: "At
a parameter with positive base weights and vanishing skip weights, `g_t a_u` for an edge from
layer `i` to layer `j ≥ i + 2` is a nonzero form of degree `r^{h-1} - r^{j-1} + r^i`. The number
`r^{j-1} - r^i = r^i (r^{j-1-i} - 1)` determines `i` and then `j`. So the forms belonging to
different pairs of layers have different degrees."

Here (`skipLayered.cor_one`, `skipLayered.cor_one_balances`) at the parameter `θ0` with all base
weights `1` and all skip weights `0`:
* `act_smul`, `back_smul`: `a_v(s x) = s^{r^ℓ} a_v(x)` for `v` in layer `ℓ`, and
  `g_v(s x) = s^{r^{h-1} - r^{ℓ-1}} g_v(x)` for `ℓ ≥ 1`;
* `act_pos`, `back_pos`: at the input `x = (1, …, 1)` all `a_v` and all `g_v` (`ℓ ≥ 1`) are
  positive;
* `pow_add_pow_inj`: `r^{J'} + r^i = r^J + r^{i'}` with `i < J`, `i' < J'` forces `i = i'`,
  `J = J'` (the paper's "determines `i` and then `j`");
* the components `x ↦ g_t(x) a_u(x)` of the skip edges are homogeneous of pairwise different
  degrees and nonzero at `(1, …, 1)`, hence linearly independent, and Theorem
  `dag-thm:firstorder` (`skipLayered.firstorder_of_wide`) applies.
-/
import ConservationLaws.SkipLayered

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Polynomial

/-- `r^{J'} + r^i = r^J + r^{i'}` with `i < J`, `i' < J'` and `r ≥ 2` forces `i = i'` and
`J = J'`. -/
theorem pow_add_pow_inj {r i J i' J' : ℕ} (hr : 2 ≤ r) (h1 : i < J) (h2 : i' < J')
    (h : r ^ J' + r ^ i = r ^ J + r ^ i') : i = i' ∧ J = J' := by
  have hr0 : 0 < r := by omega
  have hnd : ∀ k, ¬ r ^ (k + 1) ∣ r ^ k := fun k hdvd =>
    absurd (Nat.le_of_dvd (pow_pos hr0 k) hdvd)
      (not_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)))
  rcases lt_trichotomy i i' with hl | he | hg
  · exfalso
    have d1 : r ^ (i + 1) ∣ r ^ J + r ^ i' :=
      dvd_add (pow_dvd_pow r (by omega)) (pow_dvd_pow r (by omega))
    rw [← h] at d1
    exact hnd i ((Nat.dvd_add_right (pow_dvd_pow r (by omega))).mp d1)
  · subst he
    exact ⟨rfl, Nat.pow_right_injective hr (show r ^ J = r ^ J' by omega)⟩
  · exfalso
    have d1 : r ^ (i' + 1) ∣ r ^ J' + r ^ i :=
      dvd_add (pow_dvd_pow r (by omega)) (pow_dvd_pow r (by omega))
    rw [h] at d1
    exact hnd i' ((Nat.dvd_add_right (pow_dvd_pow r (by omega))).mp d1)

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val} {r : ℕ}

/-- The parameter with all base weights `1` and all skip weights `0`. -/
noncomputable def θ0 : (skipLayered d S hS).Param :=
  Graph.paramOf (fun a v => if a.1.val + 1 = v.1.val then (1 : ℝ) else 0) (fun _ => 0)

theorem weight_θ0 (a v : LayeredVertex d) :
    Graph.weight (θ0 (S := S) (hS := hS)) a v = if a.1.val + 1 = v.1.val then 1 else 0 := by
  rw [θ0, Graph.weight_paramOf]
  by_cases h1 : a.1.val + 1 = v.1.val
  · have hadj : (skipLayered d S hS).adj a v := Or.inl h1
    rw [if_pos hadj]
  · rw [if_neg h1]; split_ifs <;> rfl

theorem nb (v : LayeredVertex d) : ¬ (skipLayered d S hS).biased v := fun h => h

theorem pre_smul (hd : ∀ ℓ, 0 < d ℓ) (x : (skipLayered d S hS).Input → ℝ) (s : ℝ)
    (v : LayeredVertex d) :
    (skipLayered d S hS).pre (fun z => z ^ r) θ0 (s • x) v
      = s ^ (r ^ (v.1.val - 1)) * (skipLayered d S hS).pre (fun z => z ^ r) θ0 x v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_θ0]
    by_cases hav : a.1.val + 1 = v.1.val
    · rw [if_pos hav]
      have hadj : (skipLayered d S hS).adj a v := Or.inl hav
      by_cases hin : (skipLayered d S hS).IsInput a
      · have ha0 : a.1.val = 0 := (isInput_iff hd a).mp hin
        rw [Graph.act_of_isInput _ _ _ hin, Graph.act_of_isInput _ _ _ hin]
        have : v.1.val - 1 = 0 := by omega
        rw [this, pow_zero, pow_one]
        simp [Pi.smul_apply, smul_eq_mul]
      · rw [Graph.act_of_not_isInput _ _ _ hin, Graph.act_of_not_isInput _ _ _ hin, ih a hadj]
        have ha1 : 1 ≤ a.1.val := by
          by_contra hlt; exact hin ((isInput_iff hd a).mpr (by omega))
        have e : r ^ (v.1.val - 1) = r ^ (a.1.val - 1) * r := by
          rw [← pow_succ]; congr 1; omega
        simp only [one_mul]
        rw [e, mul_pow, ← pow_mul]
    · rw [if_neg hav, zero_mul, zero_mul, mul_zero]

theorem act_smul (hd : ∀ ℓ, 0 < d ℓ) (x : (skipLayered d S hS).Input → ℝ) (s : ℝ)
    (v : LayeredVertex d) :
    (skipLayered d S hS).act (fun z => z ^ r) θ0 (s • x) v
      = s ^ (r ^ v.1.val) * (skipLayered d S hS).act (fun z => z ^ r) θ0 x v := by
  by_cases hin : (skipLayered d S hS).IsInput v
  · have hv0 : v.1.val = 0 := (isInput_iff hd v).mp hin
    rw [Graph.act_of_isInput _ _ _ hin, Graph.act_of_isInput _ _ _ hin, hv0]
    simp [Pi.smul_apply, smul_eq_mul]
  · rw [Graph.act_of_not_isInput _ _ _ hin, Graph.act_of_not_isInput _ _ _ hin, pre_smul hd]
    have hv1 : 1 ≤ v.1.val := by
      by_contra hlt; exact hin ((isInput_iff hd v).mpr (by omega))
    have e : r ^ v.1.val = r ^ (v.1.val - 1) * r := by
      rw [← pow_succ]; congr 1; omega
    rw [e, mul_pow, ← pow_mul]

/-- The input `(1, …, 1)`. -/
def one : (skipLayered d S hS).Input → ℝ := fun _ => 1

theorem pre_act_pos (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) :
    (1 ≤ v.1.val → 0 < (skipLayered d S hS).pre (fun z => z ^ r) θ0 one v) ∧
      0 < (skipLayered d S hS).act (fun z => z ^ r) θ0 one v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    have hpre : 1 ≤ v.1.val → 0 < (skipLayered d S hS).pre (fun z => z ^ r) θ0 one v := by
      intro hv1
      rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
      refine Finset.sum_pos' (fun a _ => ?_) ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩,
        Finset.mem_univ _, ?_⟩
      · rw [weight_θ0]
        split_ifs with hav
        · rw [one_mul]; exact (ih a (Or.inl hav)).2.le
        · rw [zero_mul]
      · rw [weight_θ0, if_pos (by show v.1.val - 1 + 1 = v.1.val; omega), one_mul]
        exact (ih _ (Or.inl (by show v.1.val - 1 + 1 = v.1.val; omega))).2
    refine ⟨hpre, ?_⟩
    by_cases hin : (skipLayered d S hS).IsInput v
    · rw [Graph.act_of_isInput _ _ _ hin]; simp [one]
    · rw [Graph.act_of_not_isInput _ _ _ hin]
      have hv1 : 1 ≤ v.1.val := by
        by_contra hlt; exact hin ((isInput_iff hd v).mpr (by omega))
      exact pow_pos (hpre hv1) r

theorem hasDeriv_pow (u : ℝ) : deriv (fun z : ℝ => z ^ r) u = r * u ^ (r - 1) :=
  (hasDerivAt_pow r u).deriv

theorem back_smul (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (x : (skipLayered d S hS).Input → ℝ) (s : ℝ) (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    (skipLayered d S hS).back (fun z => z ^ r) θ0 (s • x) (outV hlast) v
      = s ^ (r ^ (h - 1) - r ^ (v.1.val - 1))
        * (skipLayered d S hS).back (fun z => z ^ r) θ0 x (outV hlast) v := by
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
        pre_smul hd]
      have hsum : ∑ t, Graph.weight (θ0 (S := S) (hS := hS)) v t
            * (skipLayered d S hS).back (fun z => z ^ r) θ0 (s • x) (outV hlast) t
          = s ^ (r ^ (h - 1) - r ^ v.1.val) * ∑ t, Graph.weight (θ0 (S := S) (hS := hS)) v t
            * (skipLayered d S hS).back (fun z => z ^ r) θ0 x (outV hlast) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [weight_θ0]
        split_ifs with hvt
        · rw [ih t (Or.inl hvt) (by omega)]
          have : t.1.val - 1 = v.1.val := by omega
          rw [this]; ring
        · ring
      rw [hsum]
      -- exponents: `A (r - 1) + (R - A r) = R - A` with `A = r^{ℓ-1}`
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

theorem back_pos (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    0 < (skipLayered d S hS).back (fun z => z ^ r) θ0 one (outV hlast) v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = outV hlast
    · subst hvo; simp
    · have hvh : v.1.val < h := by
        have := v.1.isLt
        by_contra hge
        exact hvo (eq_outV_of_layer hlast (by omega))
      rw [Graph.back_eq _ _ _ hvo, hasDeriv_pow]
      refine mul_pos (mul_pos (by exact_mod_cast (show 0 < r by omega))
        (pow_pos ((pre_act_pos hd v).1 hv) _)) ?_
      refine Finset.sum_pos' (fun t _ => ?_) ⟨⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩,
        Finset.mem_univ _, ?_⟩
      · rw [weight_θ0]
        split_ifs with hvt
        · rw [one_mul]; exact (ih t (Or.inl hvt) (by omega)).le
        · rw [zero_mul]
      · rw [weight_θ0, if_pos rfl, one_mul]
        exact ih _ (Or.inl rfl) (by simp)

/-- **Corollary `dag-cor:one`, rank form.** Let `r ≥ 2`, `d_0, …, d_{h-2} ≥ 2`, `d_h = 1`, and
let the skip connections `S` contain at most one edge between any two layers. Then
`K(θ) + S = D` at some (hence at a generic) parameter. -/
theorem cor_one (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h) (hlast : d (Fin.last h) = 1)
    (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)
    (hone : ∀ a v a' v', S a v → S a' v' → a.1 = a'.1 → v.1 = v'.1 → a = a' ∧ v = v') :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param := by
  have hσd : Differentiable ℝ (fun z : ℝ => z ^ r) := fun z => differentiableAt_id.pow r
  refine firstorder_of_wide hr hd hh hlast hwide ⟨θ0, ?_⟩
  set G := skipLayered d S hS
  set o := out (S := S) (hS := hS) hd (by omega) hlast
  set E' := {e : G.Edge // ¬ (layered d False).adj e.1.1 e.1.2}
  -- the component of a skip edge
  set φ : E' → (G.Input → ℝ) → ℝ := fun e x =>
    Graph.weight ((G.family (fun z => z ^ r) ∅).field θ0 x o) e.1.1.1 e.1.1.2 with hφ
  have hskip : ∀ e : E', S e.1.1.1 e.1.1.2 := fun e => e.1.2.resolve_left e.2
  have hφe : ∀ e : E', ∀ x, φ e x = G.back (fun z => z ^ r) θ0 x (outV hlast) e.1.1.2
      * G.act (fun z => z ^ r) θ0 x e.1.1.1 := fun e x => by
    simp only [hφ, Graph.weight_field hσd, if_pos e.1.2]; rfl
  set D : E' → ℕ := fun e =>
    (r ^ (h - 1) - r ^ (e.1.1.2.1.val - 1)) + r ^ e.1.1.1.1.val with hD
  have hlay : ∀ e : E', e.1.1.1.1.val + 2 ≤ e.1.1.2.1.val := fun e => hS _ _ (hskip e)
  have hφs : ∀ e : E', ∀ s : ℝ, φ e (s • one) = s ^ D e * φ e one := fun e s => by
    rw [hφe, hφe, back_smul hr hd hlast _ _ _ (by have := hlay e; omega), act_smul hd, hD,
      pow_add]
    ring
  have hφpos : ∀ e : E', 0 < φ e one := fun e => by
    rw [hφe]
    exact mul_pos (back_pos hr hd hlast _ (by have := hlay e; omega)) (pre_act_pos hd _).2
  have hDinj : Function.Injective D := by
    intro e e' hee
    have h1 := hlay e
    have h2 := hlay e'
    have hj := e.1.1.2.1.isLt
    have hj' := e'.1.1.2.1.isLt
    have hp1 : r ^ (e.1.1.2.1.val - 1) ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : r ^ (e'.1.1.2.1.val - 1) ≤ r ^ (h - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hD] at hee
    have heq : r ^ (e'.1.1.2.1.val - 1) + r ^ e.1.1.1.1.val
        = r ^ (e.1.1.2.1.val - 1) + r ^ e'.1.1.1.1.val := by omega
    obtain ⟨hi, hJ⟩ := pow_add_pow_inj hr (by omega : e.1.1.1.1.val < e.1.1.2.1.val - 1)
      (by omega : e'.1.1.1.1.val < e'.1.1.2.1.val - 1) heq
    obtain ⟨ha, hv⟩ := hone _ _ _ _ (hskip e) (hskip e') (Fin.ext hi) (Fin.ext (by omega))
    exact Subtype.ext (Subtype.ext (Prod.ext ha hv))
  refine Fintype.linearIndependent_iff.mpr fun c hc e₀ => ?_
  set Q : ℝ[X] := ∑ e, C (c e * φ e one) * X ^ D e
  have hQ : Q = 0 := Polynomial.funext fun s => by
    have := congrFun hc (s • one)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hφs]; ring
  have hcoeff := congrArg (fun P => P.coeff (D e₀)) hQ
  simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single e₀ (fun e _ he => if_neg (fun h' => he (hDinj h').symm))
    (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_right (hφpos e₀).ne'

/-- **Corollary `dag-cor:one`.** The balances are complete for a layered network with
`d_0, …, d_{h-2} ≥ 2` and with at most one skip connection between any two layers (the output
counting as layer `h`): near a generic parameter every `C¹` conservation law is a `C¹` function
of the balances. -/
theorem cor_one_balances (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)
    (hone : ∀ a v a' v', S a v → S a' v' → a.1 = a'.1 → v.1 = v'.1 → a = a' ∧ v = v') :
    (skipLayered d S hS).BalanceComplete (fun z => z ^ r) 1 0 r :=
  (Graph.balances_iff (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp (cor_one hr hd hh hlast hwide hone)

end skipLayered

end ConservationLaws
