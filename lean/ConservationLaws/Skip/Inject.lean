/-
The layers after layer `j` of a layered network with skip connections, as a function of the
pre-activations of layer `j`. Used for the separation step in the proof of Theorem `dag-thm:skip`
(sections/appendix/h-dag.tex): "`g_t(x) = Γ_t(u^j(x))`, where
`Γ_t(z) = r z_t^{r-1} ∂Φ/∂a_t(σ(z))` and `Φ(a)` is the output of the layers `j + 1, …, h` of `N`
as a function of the activations `a ∈ ℝ^{d_j}`."

For the network `skipLayered d S hS`:

* `preInj σ j θ p`: the pre-activations of the layers after `j` computed from the values `p` at
  layer `j` (and `0` before layer `j`); `backInj σ j θ p o`: the backward pass computed from them.
  So `backInj σ j θ p o t` is `Γ_t(p)` for `t` in layer `j`.
* `preInj_eq_pre`, `backInj_eq_back`: at a parameter without skip weights and with `p = u^j(x)`
  these are the pre-activations and the backward pass of the network.
* `preInj_congr_param`, `backInj_congr_param`: they depend only on the weights of the edges into
  the layers after `j`; `preInj_congr_point`, `backInj_congr_point`: only on `p` at layer `j`.
* `analyticAt_preInj`, `analyticAt_backInj`: they are analytic in `(p, θ)`.
* `backInj_single_ne`: `Γ_{t'}(e_t) = 0` for `t' ≠ t` in layer `j < h` (since `σ'(0) = 0`);
  `backInj_θ0_pos`: `Γ_t(e_t) > 0` at the parameter with all base weights `1`.
-/
import ConservationLaws.CorOne
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val}

/-- The pre-activations of the layers after `j`, computed from the values `p` at layer `j`. -/
noncomputable def preInj (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    (p : LayeredVertex d → ℝ) : LayeredVertex d → ℝ :=
  (skipLayered d S hS).acyclic.fix fun v rec =>
    if v.1.val < j then 0 else if v.1.val = j then p v
    else ∑ a, if h : (skipLayered d S hS).adj a v then Graph.weight θ a v * σ (rec a h) else 0

theorem preInj_eq (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    (p : LayeredVertex d → ℝ) (v : LayeredVertex d) :
    preInj σ j θ p v = if v.1.val < j then 0 else if v.1.val = j then p v
      else ∑ a, Graph.weight θ a v * σ (preInj σ j θ p a) := by
  rw [preInj, WellFounded.fix_eq]
  split_ifs
  · rfl
  · rfl
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · rw [Graph.weight_of_not_adj θ h, zero_mul]

/-- The backward pass computed from `preInj`. -/
noncomputable def backInj (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    (p : LayeredVertex d → ℝ) (o : LayeredVertex d) : LayeredVertex d → ℝ :=
  (skipLayered d S hS).wf_flip.fix fun v rec =>
    if v = o then 1
    else deriv σ (preInj σ j θ p v) *
      ∑ t, if h : (skipLayered d S hS).adj v t then Graph.weight θ v t * rec t h else 0

theorem backInj_eq (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    (p : LayeredVertex d → ℝ) (o v : LayeredVertex d) :
    backInj σ j θ p o v = if v = o then 1
      else deriv σ (preInj σ j θ p v) * ∑ t, Graph.weight θ v t * backInj σ j θ p o t := by
  rw [backInj, WellFounded.fix_eq]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rfl
    · rw [Graph.weight_of_not_adj θ h, zero_mul]

@[simp] theorem backInj_self (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    (p : LayeredVertex d → ℝ) (o : LayeredVertex d) : backInj σ j θ p o o = 1 := by
  rw [backInj_eq]; simp

/-! ### Locality -/

theorem preInj_congr_point (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    {p p' : LayeredVertex d → ℝ} (hp : ∀ v : LayeredVertex d, v.1.val = j → p v = p' v)
    (v : LayeredVertex d) : preInj σ j θ p v = preInj σ j θ p' v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [preInj_eq, preInj_eq]
    split_ifs with h1 h2
    · rfl
    · exact hp v h2
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : (skipLayered d S hS).adj a v
      · rw [ih a ha]
      · rw [Graph.weight_of_not_adj θ ha, zero_mul, zero_mul]

theorem backInj_congr_point (σ : ℝ → ℝ) (j : ℕ) (θ : (skipLayered d S hS).Param)
    {p p' : LayeredVertex d → ℝ} (hp : ∀ v : LayeredVertex d, v.1.val = j → p v = p' v)
    (o v : LayeredVertex d) : backInj σ j θ p o v = backInj σ j θ p' o v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    rw [backInj_eq, backInj_eq, preInj_congr_point σ j θ hp v]
    split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : (skipLayered d S hS).adj v t
      · rw [ih t ht]
      · rw [Graph.weight_of_not_adj θ ht, zero_mul, zero_mul]

theorem preInj_congr_param (σ : ℝ → ℝ) (j : ℕ) {θ θ' : (skipLayered d S hS).Param}
    (hθ : ∀ a v : LayeredVertex d, j < v.1.val → Graph.weight θ a v = Graph.weight θ' a v)
    (p : LayeredVertex d → ℝ) (v : LayeredVertex d) : preInj σ j θ p v = preInj σ j θ' p v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [preInj_eq, preInj_eq]
    split_ifs with h1 h2
    · rfl
    · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hθ a v (by omega)]
      by_cases ha : (skipLayered d S hS).adj a v
      · rw [ih a ha]
      · rw [Graph.weight_of_not_adj θ' ha, zero_mul, zero_mul]

theorem backInj_congr_param (σ : ℝ → ℝ) (j : ℕ) {θ θ' : (skipLayered d S hS).Param}
    (hθ : ∀ a v : LayeredVertex d, j < v.1.val → Graph.weight θ a v = Graph.weight θ' a v)
    (p : LayeredVertex d → ℝ) (o : LayeredVertex d) (v : LayeredVertex d) (hv : j ≤ v.1.val) :
    backInj σ j θ p o v = backInj σ j θ' p o v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    rw [backInj_eq, backInj_eq, preInj_congr_param σ j hθ p v]
    split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : (skipLayered d S hS).adj v t
      · have := adj_lt ht
        rw [ih t ht (by omega), hθ v t (by omega)]
      · rw [Graph.weight_of_not_adj θ ht, Graph.weight_of_not_adj θ' ht, zero_mul, zero_mul]

/-! ### Agreement with the network -/

/-- A parameter without skip weights. -/
def NoSkip (θ : (skipLayered d S hS).Param) : Prop :=
  ∀ a v : LayeredVertex d, a.1.val + 1 ≠ v.1.val → Graph.weight θ a v = 0

theorem preInj_eq_pre (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    {θ : (skipLayered d S hS).Param} (hθ : NoSkip θ) (x : (skipLayered d S hS).Input → ℝ)
    {p : LayeredVertex d → ℝ}
    (hp : ∀ v : LayeredVertex d, v.1.val = j → p v = (skipLayered d S hS).pre σ θ x v)
    (v : LayeredVertex d) (hv : j ≤ v.1.val) :
    preInj σ j θ p v = (skipLayered d S hS).pre σ θ x v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [preInj_eq]
    split_ifs with h1 h2
    · omega
    · exact hp v h2
    · rw [Graph.pre_eq, Graph.bias_of_not_biased _ (nb v), add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.1.val + 1 = v.1.val
      · by_cases hadj : (skipLayered d S hS).adj a v
        · have hin : ¬ (skipLayered d S hS).IsInput a := fun hi => by
            have := (isInput_iff hd a).mp hi; omega
          rw [Graph.act_of_not_isInput _ _ _ hin, ih a hadj (by omega)]
        · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]
      · rw [hθ a v ha, zero_mul, zero_mul]

theorem backInj_eq_back (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) {j : ℕ} (hj : 1 ≤ j)
    {θ : (skipLayered d S hS).Param} (hθ : NoSkip θ) (x : (skipLayered d S hS).Input → ℝ)
    {p : LayeredVertex d → ℝ}
    (hp : ∀ v : LayeredVertex d, v.1.val = j → p v = (skipLayered d S hS).pre σ θ x v)
    (o v : LayeredVertex d) (hv : j ≤ v.1.val) :
    backInj σ j θ p o v = (skipLayered d S hS).back σ θ x o v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = o
    · subst hvo; simp
    · rw [backInj_eq, Graph.back_eq _ _ _ hvo, if_neg hvo, preInj_eq_pre hd σ hj hθ x hp v hv]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : (skipLayered d S hS).adj v t
      · have := adj_lt ht
        rw [ih t ht (by omega)]
      · rw [Graph.weight_of_not_adj θ ht, zero_mul, zero_mul]

/-! ### Analyticity -/

theorem analyticAt_preInj {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (j : ℕ)
    (v : LayeredVertex d) (q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param) :
    AnalyticAt ℝ (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
      preInj σ j q.2 q.1 v) q := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    have hfun : (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
        preInj σ j q.2 q.1 v) = fun q => if v.1.val < j then 0 else if v.1.val = j then q.1 v
          else ∑ a, if (skipLayered d S hS).adj a v then
            Graph.weight q.2 a v * σ (preInj σ j q.2 q.1 a) else 0 := by
      funext q
      rw [preInj_eq]
      split_ifs
      · rfl
      · rfl
      · refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rfl
        · rw [Graph.weight_of_not_adj _ h, zero_mul]
    rw [hfun]
    split_ifs
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LayeredVertex d => ℝ) v).comp
        (ContinuousLinearMap.fst ℝ _ _)).analyticAt q
    · refine Finset.analyticAt_fun_sum _ fun a _ => ?_
      split_ifs with ha
      · refine AnalyticAt.fun_mul ?_ ((hσ _ (mem_univ _)).comp (ih a ha))
        have : (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
            Graph.weight q.2 a v) = fun q => Graph.weightL a v q.2 := by
          funext q; rw [Graph.weightL_apply]
        rw [this]
        exact ((Graph.weightL (G := skipLayered d S hS) a v).comp
          (ContinuousLinearMap.snd ℝ _ _)).analyticAt q
      · exact analyticAt_const

theorem analyticAt_backInj {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : AnalyticOnNhd ℝ (deriv σ) univ) (j : ℕ) (o v : LayeredVertex d)
    (q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param) :
    AnalyticAt ℝ (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
      backInj σ j q.2 q.1 o v) q := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    have hfun : (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
        backInj σ j q.2 q.1 o v) = fun q => if v = o then 1
          else deriv σ (preInj σ j q.2 q.1 v) * ∑ t, if (skipLayered d S hS).adj v t then
            Graph.weight q.2 v t * backInj σ j q.2 q.1 o t else 0 := by
      funext q
      rw [backInj_eq]
      split_ifs
      · rfl
      · congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rfl
        · rw [Graph.weight_of_not_adj _ h, zero_mul]
    rw [hfun]
    split_ifs
    · exact analyticAt_const
    · refine AnalyticAt.fun_mul ((hσ' _ (mem_univ _)).comp (analyticAt_preInj hσ j v q))
        (Finset.analyticAt_fun_sum _ fun t _ => ?_)
      split_ifs with ht
      · refine AnalyticAt.fun_mul ?_ (ih t ht)
        have : (fun q : (LayeredVertex d → ℝ) × (skipLayered d S hS).Param =>
            Graph.weight q.2 v t) = fun q => Graph.weightL v t q.2 := by
          funext q; rw [Graph.weightL_apply]
        rw [this]
        exact ((Graph.weightL (G := skipLayered d S hS) v t).comp
          (ContinuousLinearMap.snd ℝ _ _)).analyticAt q
      · exact analyticAt_const

/-! ### Values at unit vectors -/

variable {r : ℕ}

theorem deriv_pow_zero (hr : 2 ≤ r) : deriv (fun z : ℝ => z ^ r) 0 = 0 := by
  rw [hasDeriv_pow]
  simp [zero_pow (show r - 1 ≠ 0 by omega)]

/-- `Γ_{t'}(p) = 0` if `p_{t'} = 0`, for `t'` in layer `j` before the output. -/
theorem backInj_eq_zero (hr : 2 ≤ r) {j : ℕ} (θ : (skipLayered d S hS).Param)
    {p : LayeredVertex d → ℝ} {o t' : LayeredVertex d} (ht' : t'.1.val = j) (hto : t' ≠ o)
    (hp : p t' = 0) : backInj (fun z => z ^ r) j θ p o t' = 0 := by
  rw [backInj_eq, if_neg hto, preInj_eq, if_neg (by omega), if_pos ht', hp, deriv_pow_zero hr,
    zero_mul]

/-- The point `e_t` of layer `j`. -/
noncomputable def unitAt (t : LayeredVertex d) : LayeredVertex d → ℝ :=
  fun v => if v = t then 1 else 0

theorem preInj_θ0_pos (hd : ∀ ℓ, 0 < d ℓ) {t : LayeredVertex d}
    (v : LayeredVertex d) (hv : t.1.val < v.1.val) :
    0 < preInj (fun z => z ^ r) t.1.val (θ0 (S := S) (hS := hS)) (unitAt t) v := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    rw [preInj_eq, if_neg (by omega), if_neg (by omega)]
    -- all terms are nonnegative
    have hnn : ∀ a, 0 ≤ Graph.weight (θ0 (S := S) (hS := hS)) a v *
        (preInj (fun z => z ^ r) t.1.val (θ0 (S := S) (hS := hS)) (unitAt t) a) ^ r := by
      intro a
      rw [weight_θ0]
      split_ifs with ha
      · rw [one_mul]
        by_cases hlt : t.1.val < a.1.val
        · exact (pow_pos (ih a (Or.inl ha) hlt) r).le
        · have hat : a.1.val = t.1.val := by omega
          rw [preInj_eq, if_neg (by omega), if_pos hat]
          unfold unitAt
          split_ifs <;> simp
      · rw [zero_mul]
    by_cases hvt : v.1.val = t.1.val + 1
    · refine Finset.sum_pos' (fun a _ => hnn a) ⟨t, Finset.mem_univ _, ?_⟩
      rw [weight_θ0, if_pos (by omega), one_mul, preInj_eq, if_neg (by omega), if_pos rfl]
      simp [unitAt]
    · refine Finset.sum_pos' (fun a _ => hnn a) ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩,
        Finset.mem_univ _, ?_⟩
      rw [weight_θ0, if_pos (by show v.1.val - 1 + 1 = v.1.val; omega), one_mul]
      exact pow_pos (ih _ (Or.inl (by show v.1.val - 1 + 1 = v.1.val; omega))
        (by show t.1.val < v.1.val - 1; omega)) r

/-- **`Γ_t(e_t) > 0`** at the parameter with all base weights `1`. -/
theorem backInj_θ0_pos (hd : ∀ ℓ, 0 < d ℓ) (hr : 2 ≤ r) (hlast : d (Fin.last h) = 1)
    {t : LayeredVertex d} (ht : t.1.val < h) (v : LayeredVertex d)
    (hv : v = t ∨ t.1.val < v.1.val) :
    0 < backInj (fun z => z ^ r) t.1.val (θ0 (S := S) (hS := hS)) (unitAt t) (outV hlast) v := by
  induction v using (skipLayered d S hS).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = outV hlast
    · rw [hvo, backInj_self]; exact one_pos
    · have hvh : v.1.val < h := by
        have := v.1.isLt
        by_contra hge
        exact hvo (eq_outV_of_layer hlast (by omega))
      have hlay : t.1.val ≤ v.1.val := by rcases hv with rfl | hv <;> omega
      rw [backInj_eq, if_neg hvo, hasDeriv_pow]
      have hpre : 0 < preInj (fun z => z ^ r) t.1.val (θ0 (S := S) (hS := hS)) (unitAt t) v := by
        rcases hv with rfl | hv
        · rw [preInj_eq, if_neg (by omega), if_pos rfl]; simp [unitAt]
        · exact preInj_θ0_pos hd v hv
      refine mul_pos (mul_pos (by exact_mod_cast (show 0 < r by omega)) (pow_pos hpre _)) ?_
      refine Finset.sum_pos' (fun t' _ => ?_) ⟨⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩,
        Finset.mem_univ _, ?_⟩
      · rw [weight_θ0]
        split_ifs with hvt
        · rw [one_mul]; exact (ih t' (Or.inl hvt) (Or.inr (by omega))).le
        · rw [zero_mul]
      · rw [weight_θ0, if_pos rfl, one_mul]
        exact ih _ (Or.inl rfl) (Or.inr (by show t.1.val < v.1.val + 1; omega))

end skipLayered

end ConservationLaws
