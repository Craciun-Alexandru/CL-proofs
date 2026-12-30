/-
Section `an-retained` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"A polynomial plus an exponential with biases", first part: the form of the tangent kernel at
a dense set of parameters.

The activation satisfies `σ' = μ σ - r` with a polynomial `r` (for `σ = p + a e^{μ z}`,
`r = μ p - p'`; in the paper `R = 1/μ` and `q = r/μ`). Fully connected network with scalar
input, with biases; all functions are functions of the input `t ∈ [0, 1]`.

* `pr σ θ v`, `dpr σ θ ξ v`: the pre-activation of `v` and its variation in the direction `ξ`.
* `VS σ P n`: the space `V_{n+1}` of the paper, which contains the variations of the
  pre-activations of the layer `n + 1` and does not depend on the weights of that layer.
* `CS σ P D n`: `V_{n+1}` "enlarged by finitely many powers of the unscaled row function".
* `GoodUpTo σ D N θ`: all weights are nonzero, and in each of the layers `1, …, N` the
  functions `1, σ(u_i)` are independent with coefficients in `CS`. Such parameters are dense
  (`exists_goodUpTo`): scale the incoming rows (with their biases) one after the other by
  generic factors near `1` (`Dilation.sep_dense`).
* `kernel_structure`: at such a parameter, for a tangent vector `ξ` in the kernel, every
  variation `u̇_v` is constant in the input, `Ẇ_{av} = -μ u̇_a W_{av}` for hidden `a`, and
  `Ẇ_1 = 0`. These are the identities displayed in the paper, with `s_a = -μ u̇_a`.
-/
import ConservationLaws.Dilation.GenericScale
import ConservationLaws.Dilation.Descent
import ConservationLaws.FrobeniusHyp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyExp

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop} {σ : ℝ → ℝ}

/-- The pre-activation of `v` as a function of the scalar input. -/
noncomputable def pr (σ : ℝ → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) : ℝ → ℝ :=
  fun t => (layered d wb).pre σ θ (fun _ => t) v

/-- The variation of the pre-activation of `v` in the direction `ξ`. -/
noncomputable def dpr (σ : ℝ → ℝ) (θ ξ : (layered d wb).Param) (v : LayeredVertex d) : ℝ → ℝ :=
  fun t => fderiv ℝ (fun θ' : (layered d wb).Param =>
    (layered d wb).pre σ θ' (fun _ => t) v) θ ξ

/-- The vertices of the layer `n`. -/
def lev (d : Fin (h + 1) → ℕ) (n : ℕ) : Finset (LayeredVertex d) :=
  univ.filter fun v => v.1.val = n

theorem mem_lev {n : ℕ} {v : LayeredVertex d} : v ∈ lev d n ↔ v.1.val = n := by
  simp [lev]

theorem sum_univ_eq_lev {F : LayeredVertex d → ℝ} (n : ℕ) (hF : ∀ a, a.1.val ≠ n → F a = 0) :
    ∑ a, F a = ∑ a ∈ lev d n, F a :=
  (Finset.sum_filter_of_ne fun a _ hne => by_contra fun h => hne (hF a h)).symm

/-- The input vertex. -/
def a0 (hd : ∀ ℓ, 0 < d ℓ) : LayeredVertex d := ⟨0, ⟨0, hd 0⟩⟩

theorem eq_a0 (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (a : LayeredVertex d) (ha : a.1.val = 0) :
    a = a0 hd := by
  obtain ⟨ℓ, j⟩ := a
  have hℓ : ℓ = 0 := Fin.ext (by simpa using ha)
  subst hℓ
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  have h1 := j.2
  simp only [hd0] at h1
  show j.val = 0
  omega

/-! ### The recursions -/

theorem dpr_eq (hσ : Differentiable ℝ σ) (θ ξ : (layered d wb).Param) (v : LayeredVertex d)
    (t : ℝ) :
    dpr σ θ ξ v t = ∑ a, (Graph.weight ξ a v * (layered d wb).act σ θ (fun _ => t) a
        + Graph.weight θ a v * (if (layered d wb).IsInput a then 0
            else deriv σ (pr σ θ a t) * dpr σ θ ξ a t)) + Graph.bias ξ v :=
  Graph.fderiv_pre_eq hσ θ _ v ξ

theorem pr_eq (θ : (layered d wb).Param) (v : LayeredVertex d) (t : ℝ) :
    pr σ θ v t = ∑ a, Graph.weight θ a v * (layered d wb).act σ θ (fun _ => t) a
      + Graph.bias θ v :=
  Graph.pre_eq σ θ _ v

theorem pr_succ (hd : ∀ ℓ, 0 < d ℓ) {w : LayeredVertex d} {n : ℕ} (hw : w.1.val = n + 2)
    (θ : (layered d wb).Param) (t : ℝ) :
    pr σ θ w t = ∑ a ∈ lev d (n + 1), Graph.weight θ a w * σ (pr σ θ a t)
      + Graph.bias θ w := by
  rw [pr_eq]
  congr 1
  rw [sum_univ_eq_lev (n + 1) (fun a ha => by
    have hna : ¬ (layered d wb).adj a w := fun hadj => ha (by
      have h' : a.1.val + 1 = w.1.val := hadj
      omega)
    rw [Graph.weight_of_not_adj θ hna, zero_mul])]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a.1.val = n + 1 := mem_lev.mp ha
  rw [layered.act_layer_pos hd σ θ _ a (by omega)]
  rfl

theorem pr_one (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {w : LayeredVertex d} (hw : w.1.val = 1)
    (θ : (layered d wb).Param) (t : ℝ) :
    pr σ θ w t = Graph.weight θ (a0 hd) w * t + Graph.bias θ w := by
  rw [pr_eq]
  congr 1
  rw [Finset.sum_eq_single (a0 hd)]
  · rw [layered.act_layer_zero hd σ θ _ (a0 hd) rfl]
  · intro a _ hne
    have hna : ¬ (layered d wb).adj a w := fun hadj => hne (eq_a0 hd hd0 a (by
      have h' : a.1.val + 1 = w.1.val := hadj
      omega))
    rw [Graph.weight_of_not_adj θ hna, zero_mul]
  · intro hne
    exact absurd (mem_univ _) hne

theorem dpr_succ (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {w : LayeredVertex d} {n : ℕ}
    (hw : w.1.val = n + 2) (θ ξ : (layered d wb).Param) (t : ℝ) :
    dpr σ θ ξ w t = ∑ a ∈ lev d (n + 1), (Graph.weight ξ a w * σ (pr σ θ a t)
        + Graph.weight θ a w * (deriv σ (pr σ θ a t) * dpr σ θ ξ a t)) + Graph.bias ξ w := by
  rw [dpr_eq hσ]
  congr 1
  rw [sum_univ_eq_lev (n + 1) (fun a ha => by
    have hna : ¬ (layered d wb).adj a w := fun hadj => ha (by
      have h' : a.1.val + 1 = w.1.val := hadj
      omega)
    rw [Graph.weight_of_not_adj ξ hna, Graph.weight_of_not_adj θ hna, zero_mul, zero_mul,
      add_zero])]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a.1.val = n + 1 := mem_lev.mp ha
  rw [layered.act_layer_pos hd σ θ _ a (by omega), if_neg (fun hin => by
    have := (layered.isInput_iff hd a).mp hin
    omega)]
  rfl

theorem dpr_one (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    {w : LayeredVertex d} (hw : w.1.val = 1) (θ ξ : (layered d wb).Param) (t : ℝ) :
    dpr σ θ ξ w t = Graph.weight ξ (a0 hd) w * t + Graph.bias ξ w := by
  rw [dpr_eq hσ]
  congr 1
  rw [Finset.sum_eq_single (a0 hd)]
  · rw [layered.act_layer_zero hd σ θ _ (a0 hd) rfl,
      if_pos ((layered.isInput_iff hd (a0 hd)).mpr rfl), mul_zero, add_zero]
  · intro a _ hne
    have hna : ¬ (layered d wb).adj a w := fun hadj => hne (eq_a0 hd hd0 a (by
      have h' : a.1.val + 1 = w.1.val := hadj
      omega))
    rw [Graph.weight_of_not_adj ξ hna, Graph.weight_of_not_adj θ hna, zero_mul, zero_mul,
      add_zero]
  · intro hne
    exact absurd (mem_univ _) hne

theorem analytic_pr (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : (layered d wb).Param)
    (v : LayeredVertex d) : AnalyticOnNhd ℝ (pr σ θ v) Set.univ := by
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    have hfun : pr σ θ v = fun t => (∑ a, if (layered d wb).adj a v then
        Graph.weight θ a v * (layered d wb).act σ θ (fun _ => t) a else 0) + Graph.bias θ v :=
      funext fun t => Graph.pre_eq_sum_ite σ θ _ v
    rw [hfun]
    intro t _
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun a _ => ?_) analyticAt_const
    by_cases hadj : (layered d wb).adj a v
    · simp only [hadj, ↓reduceIte]
      refine analyticAt_const.fun_mul ?_
      by_cases ha : (layered d wb).IsInput a
      · simp only [Graph.act_of_isInput σ _ _ ha]
        exact analyticAt_id
      · simp only [Graph.act_of_not_isInput σ _ _ ha]
        exact AnalyticAt.comp (g := σ) (f := pr σ θ a) (hσ _ (Set.mem_univ _))
          (ih a hadj t (Set.mem_univ _))
    · simp only [hadj, ↓reduceIte]
      exact analyticAt_const

theorem pr_mem_An (hσ : AnalyticOnNhd ℝ σ Set.univ) (θ : (layered d wb).Param)
    (v : LayeredVertex d) (S : Set ℝ) : pr σ θ v ∈ An S :=
  fun x _ => analytic_pr hσ θ v x (Set.mem_univ _)

/-! ### Locality of the forward pass -/

theorem pre_congr_lt {θ θ' : (layered d wb).Param} (m : ℕ)
    (hw : ∀ a v : LayeredVertex d, v.1.val < m → Graph.weight θ a v = Graph.weight θ' a v)
    (hb : ∀ v : LayeredVertex d, v.1.val < m → Graph.bias θ v = Graph.bias θ' v)
    (x : (layered d wb).Input → ℝ) :
    ∀ v : LayeredVertex d, v.1.val < m →
      (layered d wb).pre σ θ x v = (layered d wb).pre σ θ' x v := by
  intro v
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    intro hv
    rw [Graph.pre_eq, Graph.pre_eq, hb v hv]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [hw a v hv]
    by_cases hadj : (layered d wb).adj a v
    · have h' : a.1.val + 1 = v.1.val := hadj
      have h1 := ih a hadj (by omega)
      simp only [Graph.act]
      split_ifs
      · rfl
      · rw [h1]
    · rw [Graph.weight_of_not_adj θ' hadj, zero_mul, zero_mul]

theorem act_congr {θ θ' : (layered d wb).Param} {x : (layered d wb).Input → ℝ}
    {a : LayeredVertex d}
    (h : (layered d wb).pre σ θ x a = (layered d wb).pre σ θ' x a) :
    (layered d wb).act σ θ x a = (layered d wb).act σ θ' x a := by
  simp only [Graph.act]
  split_ifs
  · rfl
  · rw [h]

/-! ### Scaling a row -/

/-- The incoming weights and the bias of `v0`. -/
noncomputable def rowPart (θ : (layered d wb).Param) (v0 : LayeredVertex d) :
    (layered d wb).Param :=
  Graph.paramOf (fun a v => if v = v0 then Graph.weight θ a v else 0)
    (fun v => if v = v0 then Graph.bias θ v else 0)

/-- The parameter with the incoming weights and the bias of `v0` multiplied by `s`. -/
noncomputable def scaleRow (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ) :
    (layered d wb).Param :=
  θ + (s - 1) • rowPart θ v0

theorem weight_scaleRow (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ)
    (a v : LayeredVertex d) :
    Graph.weight (scaleRow θ v0 s) a v
      = if v = v0 then s * Graph.weight θ a v else Graph.weight θ a v := by
  unfold scaleRow rowPart
  rw [Graph.weight_add, Graph.weight_smul, Graph.weight_paramOf]
  by_cases hadj : (layered d wb).adj a v
  · rw [if_pos hadj]
    split_ifs <;> ring
  · rw [if_neg hadj, Graph.weight_of_not_adj θ hadj]
    split_ifs <;> ring

theorem bias_scaleRow (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ)
    (v : LayeredVertex d) :
    Graph.bias (scaleRow θ v0 s) v = if v = v0 then s * Graph.bias θ v else Graph.bias θ v := by
  unfold scaleRow rowPart
  rw [Graph.bias_add, Graph.bias_smul, Graph.bias_paramOf]
  by_cases hb : (layered d wb).biased v
  · rw [if_pos hb]
    split_ifs <;> ring
  · rw [if_neg hb, Graph.bias_of_not_biased θ hb]
    split_ifs <;> ring

theorem pr_scaleRow_lt (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ)
    {v : LayeredVertex d} (hv : v.1.val < v0.1.val) :
    pr σ (scaleRow θ v0 s) v = pr σ θ v := by
  funext t
  refine pre_congr_lt v0.1.val (fun a v' hv' => ?_) (fun v' hv' => ?_) _ v hv
  · rw [weight_scaleRow, if_neg (fun h => by rw [h] at hv'; exact lt_irrefl _ hv')]
  · rw [bias_scaleRow, if_neg (fun h => by rw [h] at hv'; exact lt_irrefl _ hv')]

theorem pr_scaleRow_ne (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ)
    {v : LayeredVertex d} (hv : v.1.val = v0.1.val) (hne : v ≠ v0) :
    pr σ (scaleRow θ v0 s) v = pr σ θ v := by
  funext t
  rw [pr_eq, pr_eq, bias_scaleRow, if_neg hne]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [weight_scaleRow, if_neg hne]
  by_cases hadj : (layered d wb).adj a v
  · have h' : a.1.val + 1 = v.1.val := hadj
    rw [act_congr (congrFun (pr_scaleRow_lt (σ := σ) θ v0 s (v := a) (by omega)) t)]
  · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

theorem pr_scaleRow_self (θ : (layered d wb).Param) (v0 : LayeredVertex d) (s : ℝ) :
    pr σ (scaleRow θ v0 s) v0 = fun t => s * pr σ θ v0 t := by
  funext t
  rw [pr_eq, pr_eq, bias_scaleRow, if_pos rfl, mul_add, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [weight_scaleRow, if_pos rfl]
  by_cases hadj : (layered d wb).adj a v0
  · have h' : a.1.val + 1 = v0.1.val := hadj
    rw [act_congr (congrFun (pr_scaleRow_lt (σ := σ) θ v0 s (v := a) (by omega)) t)]
    ring
  · rw [Graph.weight_of_not_adj θ hadj]
    ring

/-! ### The spaces -/

/-- The space `V_{n+1}` of the paper for the functions `P v`: it contains the variations of the
pre-activations of the layer `n + 1`. -/
noncomputable def VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) : ℕ → Submodule ℝ (ℝ → ℝ)
  | 0 => Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}
  | n + 1 => Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔
      ⨆ v : {v : LayeredVertex d // v.1.val = n + 1},
        (Submodule.span ℝ {fun x => σ (P v.1 x)}
          ⊔ (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => deriv σ (P v.1 x))))

theorem one_mem_VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) :
    (fun _ : ℝ => (1 : ℝ)) ∈ VS σ P n := by
  cases n with
  | zero => exact Submodule.subset_span (Set.mem_insert _ _)
  | succ n =>
    rw [VS]
    exact Submodule.mem_sup_left (Submodule.subset_span rfl)

theorem const_mem_VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (c : ℝ) :
    (fun _ : ℝ => c) ∈ VS σ P n := by
  have e : (fun _ : ℝ => c) = c • (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    simp
  rw [e]
  exact Submodule.smul_mem _ _ (one_mem_VS σ P n)

theorem sigma_mem_VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) {n : ℕ} {v : LayeredVertex d}
    (hv : v.1.val = n + 1) : (fun x => σ (P v x)) ∈ VS σ P (n + 1) := by
  rw [VS]
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
    (p := fun v : {v : LayeredVertex d // v.1.val = n + 1} =>
      (Submodule.span ℝ {fun x => σ (P v.1 x)}
        ⊔ (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => deriv σ (P v.1 x))))) ⟨v, hv⟩
    (Submodule.mem_sup_left (Submodule.subset_span rfl)))

theorem mul_mem_VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) {n : ℕ} {v : LayeredVertex d}
    (hv : v.1.val = n + 1) {w : ℝ → ℝ} (hw : w ∈ VS σ P n) :
    (fun x => deriv σ (P v x) * w x) ∈ VS σ P (n + 1) := by
  rw [VS]
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
    (p := fun v : {v : LayeredVertex d // v.1.val = n + 1} =>
      (Submodule.span ℝ {fun x => σ (P v.1 x)}
        ⊔ (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => deriv σ (P v.1 x))))) ⟨v, hv⟩
    (Submodule.mem_sup_right ⟨w, hw, rfl⟩))

theorem VS_finite (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) :
    ∀ n, Module.Finite ℝ (VS σ P n) := by
  intro n
  induction n with
  | zero => exact Module.Finite.span_of_finite ℝ (Set.toFinite _)
  | succ n ih =>
    rw [VS]
    haveI := ih
    infer_instance

theorem VS_le_An (hσ : AnalyticOnNhd ℝ σ Set.univ) {P : LayeredVertex d → ℝ → ℝ} {S : Set ℝ}
    (hP : ∀ v, P v ∈ An S) : ∀ n, VS σ P n ≤ An S := by
  intro n
  induction n with
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · exact fun x _ => analyticAt_const
    · exact fun x _ => analyticAt_id
  | succ n ih =>
    rw [VS]
    refine sup_le (Submodule.span_le.mpr ?_) (iSup_le fun v => sup_le
      (Submodule.span_le.mpr ?_) ?_)
    · rintro v rfl
      exact fun x _ => analyticAt_const
    · rintro u rfl
      exact fun x hx => AnalyticAt.comp (g := σ) (f := P v.1) (hσ _ (Set.mem_univ _))
        (hP v.1 x hx)
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : (fun x => deriv σ (P v.1 x)) ∈ An S := fun x hx =>
        AnalyticAt.comp (g := deriv σ) (f := P v.1) (hσ _ (Set.mem_univ _)).deriv (hP v.1 x hx)
      exact (mem_An.mp h1).mul (ih hw)

theorem VS_congr {P P' : LayeredVertex d → ℝ → ℝ} :
    ∀ n, (∀ v, v.1.val ≤ n → P v = P' v) → VS σ P n = VS σ P' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hPP
    rw [VS, VS, ih (fun v hv => hPP v (by omega))]
    congr 1
    refine iSup_congr fun v => ?_
    rw [hPP v.1 (by have := v.2; omega)]

/-- `V_{n+1}` with the powers of the pre-activations of the layer `n + 1` up to `D`. -/
noncomputable def CS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (D n : ℕ) :
    Submodule ℝ (ℝ → ℝ) :=
  VS σ P n ⊔ ⨆ v : {v : LayeredVertex d // v.1.val = n + 1}, ⨆ e : Fin (D + 1),
    (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => P v.1 x ^ (e : ℕ)))

theorem VS_le_CS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (D n : ℕ) :
    VS σ P n ≤ CS σ P D n := le_sup_left

theorem const_mem_CS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (D n : ℕ) (c : ℝ) :
    (fun _ : ℝ => c) ∈ CS σ P D n := VS_le_CS σ P D n (const_mem_VS σ P n c)

theorem pow_mul_mem_CS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) {D n : ℕ}
    {v : LayeredVertex d} (hv : v.1.val = n + 1) {e : ℕ} (he : e ≤ D) {w : ℝ → ℝ}
    (hw : w ∈ VS σ P n) : (fun x => P v x ^ e * w x) ∈ CS σ P D n := by
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
    (p := fun v : {v : LayeredVertex d // v.1.val = n + 1} => ⨆ e : Fin (D + 1),
      (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => P v.1 x ^ (e : ℕ)))) ⟨v, hv⟩ ?_)
  exact Submodule.mem_iSup_of_mem
    (p := fun e : Fin (D + 1) =>
      (VS σ P n).map (LinearMap.mulLeft ℝ (fun x => P v x ^ (e : ℕ)))) ⟨e, by omega⟩
    ⟨w, hw, rfl⟩

theorem CS_finite (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (D n : ℕ) :
    Module.Finite ℝ (CS σ P D n) := by
  haveI := VS_finite σ P n
  unfold CS
  infer_instance

theorem CS_le_An (hσ : AnalyticOnNhd ℝ σ Set.univ) {P : LayeredVertex d → ℝ → ℝ} {S : Set ℝ}
    (hP : ∀ v, P v ∈ An S) (D n : ℕ) : CS σ P D n ≤ An S := by
  refine sup_le (VS_le_An hσ hP n) (iSup_le fun v => iSup_le fun e => ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h1 : (fun x => P v.1 x ^ (e : ℕ)) ∈ An S := fun x hx => (hP v.1 x hx).pow _
  exact (mem_An.mp h1).mul (VS_le_An hσ hP n hw)

theorem CS_congr {P P' : LayeredVertex d → ℝ → ℝ} (D n : ℕ)
    (hPP : ∀ v, v.1.val ≤ n + 1 → P v = P' v) : CS σ P D n = CS σ P' D n := by
  unfold CS
  rw [VS_congr n (fun v hv => hPP v (by omega))]
  congr 1
  refine iSup_congr fun v => iSup_congr fun e => ?_
  rw [hPP v.1 (by have := v.2; omega)]

theorem map_mulLeft_smul (V : Submodule ℝ (ℝ → ℝ)) (g : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    V.map (LinearMap.mulLeft ℝ (c • g)) = V.map (LinearMap.mulLeft ℝ g) := by
  ext f
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨c • w, V.smul_mem c hw, ?_⟩
    funext x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨w, hw, rfl⟩
    refine ⟨c⁻¹ • w, V.smul_mem _ hw, ?_⟩
    funext x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- `CS` does not change when the functions of its layer are multiplied by nonzero scalars. -/
theorem CS_scale {P P' : LayeredVertex d → ℝ → ℝ} (D n : ℕ)
    (hlow : ∀ v, v.1.val ≤ n → P' v = P v)
    (hs : ∀ v : LayeredVertex d, v.1.val = n + 1 → ∃ s : ℝ, s ≠ 0 ∧ P' v = fun x => s * P v x) :
    CS σ P' D n = CS σ P D n := by
  unfold CS
  rw [VS_congr n hlow]
  congr 1
  refine iSup_congr fun v => iSup_congr fun e => ?_
  obtain ⟨s, hs0, hsv⟩ := hs v.1 v.2
  have e1 : (fun x => P' v.1 x ^ (e : ℕ)) = (s ^ (e : ℕ)) • fun x => P v.1 x ^ (e : ℕ) := by
    funext x
    simp only [hsv, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [e1, map_mulLeft_smul _ _ (pow_ne_zero _ hs0)]

/-! ### Independence -/

/-- `1` and the functions `σ(P v)`, `v ∈ T`, are independent on `[0, 1]` with coefficients in
`C`. -/
def IndC (C : Submodule ℝ (ℝ → ℝ)) (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ)
    (T : Finset (LayeredVertex d)) : Prop :=
  ∀ γ : LayeredVertex d → ℝ → ℝ, (∀ v ∈ T, γ v ∈ C) → ∀ w ∈ C,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ v ∈ T, γ v x * σ (P v x) + w x = 0) →
    ∀ v ∈ T, ∀ x ∈ Set.Icc (0 : ℝ) 1, γ v x = 0

theorem IndC_congr {C : Submodule ℝ (ℝ → ℝ)} {P P' : LayeredVertex d → ℝ → ℝ}
    {T : Finset (LayeredVertex d)} (hPP : ∀ v ∈ T, P v = P' v) (H : IndC C σ P T) :
    IndC C σ P' T := by
  intro γ hγ w hw hrel
  refine H γ hγ w hw (fun x hx => ?_)
  rw [← hrel x hx]
  congr 1
  exact sum_congr rfl fun v hv => by rw [hPP v hv]

/-- All weights are nonzero. -/
def Nz (θ : (layered d wb).Param) : Prop :=
  ∀ a v, (layered d wb).adj a v → Graph.weight θ a v ≠ 0

/-- All weights are nonzero and the layers `1, …, N` are separated. -/
def GoodUpTo (σ : ℝ → ℝ) (D N : ℕ) (θ : (layered d wb).Param) : Prop :=
  Nz θ ∧ ∀ n < N, IndC (CS σ (pr σ θ) D n) σ (pr σ θ) (lev d (n + 1))

/-- At a good parameter the pre-activations of the layers `1, …, N + 1` are not constant. -/
theorem pr_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {θ : (layered d wb).Param} {D N : ℕ}
    (hG : GoodUpTo σ D N θ) {v : LayeredVertex d} (hv1 : 0 < v.1.val) (hv : v.1.val ≤ N + 1) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
  cases n with
  | zero =>
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    rw [pr_one hd hd0 hn] at h0 h1
    have hw : Graph.weight θ (a0 hd) v ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v.1.val
      rw [hn]
      rfl)
    apply hw
    linarith
  | succ n =>
    have hI := hG.2 n (by omega)
    have key := hI (fun a _ => Graph.weight θ a v) (fun a _ => const_mem_CS σ _ D n _)
      (fun _ => Graph.bias θ v - c) (const_mem_CS σ _ D n _) (fun x hx => by
        have h1 := hc x hx
        rw [pr_succ hd hn] at h1
        linarith)
    have hlt := v.1.isLt
    let a : LayeredVertex d := ⟨⟨n + 1, by omega⟩, ⟨0, hd _⟩⟩
    have hw : Graph.weight θ a v ≠ 0 := hG.1 _ _ (by
      show n + 1 + 1 = v.1.val
      omega)
    exact hw (key a (mem_lev.mpr rfl) 0 ⟨le_rfl, zero_le_one⟩)

/-- **One row.** Scaling the row of `v0` by a generic factor near `1` separates `v0` from the
neurons of `T`. -/
theorem exists_scale_step (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (D N : ℕ) {θ : (layered d wb).Param}
    (hG : GoodUpTo σ D N θ) {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hI : IndC (CS σ (pr σ θ) D N) σ (pr σ θ) T) {O : Set (layered d wb).Param}
    (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, GoodUpTo σ D N θ' ∧
      IndC (CS σ (pr σ θ') D N) σ (pr σ θ') (insert v0 T) := by
  have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hgc := pr_nonconst hd hd0 hG (v := v0) (by omega) (by omega)
  haveI := CS_finite σ (pr σ θ) D N
  let E : Submodule ℝ (ℝ → ℝ) := CS σ (pr σ θ) D N ⊔ ⨆ v : {v : LayeredVertex d // v ∈ T},
    (CS σ (pr σ θ) D N).map (LinearMap.mulLeft ℝ (fun x => σ (pr σ θ v.1 x)))
  haveI : Module.Finite ℝ E := by
    show Module.Finite ℝ (CS σ (pr σ θ) D N ⊔ ⨆ v : {v : LayeredVertex d // v ∈ T},
      (CS σ (pr σ θ) D N).map (LinearMap.mulLeft ℝ (fun x => σ (pr σ θ v.1 x))) :
        Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hCAn := CS_le_An hσ hPan D N
  have hE : E ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hCAn (iSup_le fun v => ?_)
    rintro _ ⟨w, hw, rfl⟩
    have h1 : (fun x => σ (pr σ θ v.1 x)) ∈ An (Set.Icc (0 : ℝ) 1) := fun x hx =>
      AnalyticAt.comp (g := σ) (f := pr σ θ v.1) (hσ _ (Set.mem_univ _)) (hPan v.1 x hx)
    exact (mem_An.mp h1).mul (hCAn hw)
  have hsep := sep_dense hσ hind (hPan v0) hgc E hE 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  have hcont : Continuous fun s : ℝ => scaleRow θ v0 s := by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ v0 s ∈ O := by
    have h1 : scaleRow θ v0 1 ∈ O := by
      unfold scaleRow
      simpa using hθ
    exact ((hcont.tendsto 1).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs, hs0⟩, hsO⟩ := ((hsep.and hne0).and hO').exists
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hCS : CS σ (pr σ (scaleRow θ v0 s)) D N = CS σ (pr σ θ) D N := by
    refine CS_scale D N h1 (fun v hv => ?_)
    by_cases hvv : v = v0
    · exact ⟨s, hs0, by rw [hvv, h3]⟩
    · exact ⟨1, one_ne_zero, by rw [h2 v hv hvv]; funext x; ring⟩
  refine ⟨scaleRow θ v0 s, hsO, ⟨?_, ?_⟩, ?_⟩
  · intro a v hadj
    rw [weight_scaleRow]
    split_ifs
    · exact mul_ne_zero hs0 (hG.1 a v hadj)
    · exact hG.1 a v hadj
  · intro n hn
    rw [CS_congr D n (fun v hv => h1 v (by omega))]
    exact IndC_congr (fun v hv => (h1 v (by have := mem_lev.mp hv; omega)).symm) (hG.2 n hn)
  · rw [hCS]
    intro γ hγ w hw hrel
    have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (∑ v ∈ T, γ v x * σ (pr σ θ v x) + w x) + γ v0 x * σ (s * pr σ θ v0 x) = 0 := by
      intro x hx
      have h4 := hrel x hx
      rw [Finset.sum_insert hv0T, h3] at h4
      have h5 : ∑ v ∈ T, γ v x * σ (pr σ (scaleRow θ v0 s) v x)
          = ∑ v ∈ T, γ v x * σ (pr σ θ v x) :=
        sum_congr rfl fun v hv => by
          rw [h2 v (hT v hv) (fun hvv => hv0T (hvv ▸ hv))]
      rw [h5] at h4
      linarith
    have hwE : (fun x => ∑ v ∈ T, γ v x * σ (pr σ θ v x) + w x) ∈ E := by
      have e : (fun x => ∑ v ∈ T, γ v x * σ (pr σ θ v x) + w x)
          = ∑ v ∈ T.attach, (fun x => σ (pr σ θ v.1 x) * γ v.1 x) + w := by
        funext x
        simp only [Pi.add_apply, Finset.sum_apply]
        rw [← Finset.sum_attach T (fun v => γ v x * σ (pr σ θ v x))]
        congr 1
        exact sum_congr rfl fun v _ => by ring
      rw [e]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun v _ => ?_)
        (Submodule.mem_sup_left hw)
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
        (p := fun v : {v : LayeredVertex d // v ∈ T} =>
          (CS σ (pr σ θ) D N).map (LinearMap.mulLeft ℝ (fun x => σ (pr σ θ v.1 x)))) v
        ⟨γ v.1, hγ v.1 (mem_insert_of_mem v.2), rfl⟩)
    have hγ0 := hs _ hwE (γ v0) (Submodule.mem_sup_left (hγ v0 (mem_insert_self _ _))) hrel'
    have hrest := hI γ (fun v hv => hγ v (mem_insert_of_mem hv)) w hw (fun x hx => by
      have h4 := hrel' x hx
      rw [hγ0 x hx, zero_mul, add_zero] at h4
      exact h4)
    intro v hv x hx
    rcases mem_insert.mp hv with rfl | hvT
    · exact hγ0 x hx
    · exact hrest v hvT x hx

/-- Parameters with nonzero weights are dense. -/
theorem exists_nz {O : Set (layered d wb).Param} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ θ ∈ O, Nz θ := by
  obtain ⟨θ1, hθ1⟩ := hne
  let ones : (layered d wb).Param := Graph.paramOf (fun _ _ => 1) (fun _ => 0)
  have hcont : Continuous fun τ : ℝ => θ1 + τ • ones :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hO' : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ1 + τ • ones ∈ O := by
    have h1 : θ1 + (0 : ℝ) • ones ∈ O := by simpa using hθ1
    exact ((hcont.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hne' : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ a v : LayeredVertex d, τ ≠ -Graph.weight θ1 a v := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro v
    by_cases h0 : -Graph.weight θ1 a v = 0
    · rw [h0]
      exact eventually_mem_nhdsWithin
    · exact (eventually_ne_nhds (Ne.symm h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, hτO, hτ⟩ := (hO'.and hne').exists
  refine ⟨_, hτO, fun a v hadj => ?_⟩
  rw [Graph.weight_add, Graph.weight_smul, Graph.weight_paramOf, if_pos hadj, mul_one]
  intro h0
  exact hτ a v (by linarith)

/-- **Good parameters are dense.** -/
theorem exists_goodUpTo (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (D : ℕ) :
    ∀ (N : ℕ) (O : Set (layered d wb).Param), IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodUpTo σ D N θ := by
  intro N
  induction N with
  | zero =>
    intro O hO hne
    obtain ⟨θ, hθ, hnz⟩ := exists_nz hO hne
    exact ⟨θ, hθ, hnz, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    intro O hO hne
    obtain ⟨θ, hθO, hG⟩ := ih O hO hne
    have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = N + 1) →
        ∃ θ ∈ O, GoodUpTo σ D N θ ∧ IndC (CS σ (pr σ θ) D N) σ (pr σ θ) T := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ, hθO, hG, fun γ _ w _ _ v hv => by simp at hv⟩
      | insert v0 T hv0T ihT =>
        intro hT
        obtain ⟨θ1, h1O, h1G, h1I⟩ := ihT (fun v hv => hT v (mem_insert_of_mem hv))
        exact exists_scale_step hσ hind hd hd0 D N h1G (hT v0 (mem_insert_self _ _)) hv0T
          (fun v hv => hT v (mem_insert_of_mem hv)) h1I hO h1O
    obtain ⟨θ2, h2O, h2G, h2I⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    refine ⟨θ2, h2O, h2G.1, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact h2G.2 n hlt
    · obtain rfl : n = N := by omega
      exact h2I

/-! ### The variations and the kernel -/

/-- The variations of the layer `n + 1` lie in `V_{n+1}`. -/
theorem dpr_mem_VS (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (θ ξ : (layered d wb).Param) :
    ∀ (n : ℕ) (v : LayeredVertex d), v.1.val = n + 1 → dpr σ θ ξ v ∈ VS σ (pr σ θ) n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have e : dpr σ θ ξ v = Graph.weight ξ (a0 hd) v • (fun x : ℝ => x)
        + Graph.bias ξ v • (fun _ : ℝ => (1 : ℝ)) := by
      funext t
      rw [dpr_one hσ hd hd0 hv]
      simp
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  | succ n ih =>
    intro v hv
    have e : dpr σ θ ξ v = ∑ a ∈ lev d (n + 1), (Graph.weight ξ a v • (fun x => σ (pr σ θ a x))
        + Graph.weight θ a v • (fun x => deriv σ (pr σ θ a x) * dpr σ θ ξ a x))
        + Graph.bias ξ v • (fun _ : ℝ => (1 : ℝ)) := by
      funext t
      rw [dpr_succ hσ hd hv]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [e]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a ha => ?_)
      (Submodule.smul_mem _ _ (one_mem_VS σ _ _))
    have ha' := mem_lev.mp ha
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (sigma_mem_VS σ _ ha'))
      (Submodule.smul_mem _ _ (mul_mem_VS σ _ ha' (ih a ha')))

/-- **One step of the descent.** If the variation of a neuron `w` of the layer `n + 2` is
constant in the input, then `Ẇ_{aw} + μ W_{aw} u̇_a = 0` for the neurons `a` of the layer
`n + 1`. -/
theorem descent_step (hσ : Differentiable ℝ σ) {μ : ℝ} {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) {D : ℕ} (hD : r.natDegree ≤ D)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {θ ξ : (layered d wb).Param} {n : ℕ}
    (hI : IndC (CS σ (pr σ θ) D n) σ (pr σ θ) (lev d (n + 1))) {w : LayeredVertex d}
    (hw : w.1.val = n + 2)
    (hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ w t = dpr σ θ ξ w 0) :
    ∀ a ∈ lev d (n + 1), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Graph.weight ξ a w + μ * Graph.weight θ a w * dpr σ θ ξ a t = 0 := by
  have hmem := dpr_mem_VS hσ hd hd0 θ ξ n
  refine hI (fun a t => Graph.weight ξ a w + μ * Graph.weight θ a w * dpr σ θ ξ a t)
    (fun a ha => ?_)
    (fun t => Graph.bias ξ w - dpr σ θ ξ w 0
      - ∑ a ∈ lev d (n + 1), Graph.weight θ a w * (r.eval (pr σ θ a t) * dpr σ θ ξ a t))
    ?_ (fun t ht => ?_)
  · have e : (fun t => Graph.weight ξ a w + μ * Graph.weight θ a w * dpr σ θ ξ a t)
        = (fun _ : ℝ => Graph.weight ξ a w) + (μ * Graph.weight θ a w) • dpr σ θ ξ a := by
      funext t
      simp
    rw [e]
    exact Submodule.add_mem _ (const_mem_CS σ _ D n _)
      (Submodule.smul_mem _ _ (VS_le_CS σ _ D n (hmem a (mem_lev.mp ha))))
  · have e : (fun t => Graph.bias ξ w - dpr σ θ ξ w 0
          - ∑ a ∈ lev d (n + 1), Graph.weight θ a w * (r.eval (pr σ θ a t) * dpr σ θ ξ a t))
        = (fun _ : ℝ => Graph.bias ξ w - dpr σ θ ξ w 0)
          - ∑ a ∈ lev d (n + 1), Graph.weight θ a w • ∑ e ∈ range (D + 1),
              r.coeff e • (fun t => pr σ θ a t ^ e * dpr σ θ ξ a t) := by
      funext t
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.sum_mul]
      congr 1
      exact sum_congr rfl fun e _ => by ring
    rw [e]
    refine Submodule.sub_mem _ (const_mem_CS σ _ D n _) (Submodule.sum_mem _ fun a ha => ?_)
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_)
    exact pow_mul_mem_CS σ _ (mem_lev.mp ha) (by have := mem_range.mp he; omega)
      (hmem a (mem_lev.mp ha))
  · have h1 := hconst t ht
    rw [dpr_succ hσ hd hw] at h1
    have h2 : ∑ a ∈ lev d (n + 1), (Graph.weight ξ a w * σ (pr σ θ a t)
          + Graph.weight θ a w * (deriv σ (pr σ θ a t) * dpr σ θ ξ a t))
        = ∑ a ∈ lev d (n + 1),
            (Graph.weight ξ a w + μ * Graph.weight θ a w * dpr σ θ ξ a t) * σ (pr σ θ a t)
          - ∑ a ∈ lev d (n + 1),
            Graph.weight θ a w * (r.eval (pr σ θ a t) * dpr σ θ ξ a t) := by
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [hrel]
      ring
    rw [h2] at h1
    linarith

/-- The parameters at which the kernel has the form of the paper. -/
def Good (σ : ℝ → ℝ) (D : ℕ) (θ : (layered d wb).Param) : Prop := GoodUpTo σ D h θ

/-- **The form of the kernel** (`an-retained`, the displayed identities): at a good parameter,
if the variation of the outputs vanishes, then every variation `u̇_v` is constant in the input,
`Ẇ_{av} = -μ u̇_a W_{av}` for every neuron `a` which is not an input, and `Ẇ_{av} = 0` for
the input `a`. -/
theorem kernel_structure (hσ : Differentiable ℝ σ) {μ : ℝ} (hμ : μ ≠ 0) {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) {D : ℕ} (hD : r.natDegree ≤ D)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {θ : (layered d wb).Param} (hG : Good σ D θ)
    (ξ : (layered d wb).Param)
    (hker : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = 0) :
    (∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dpr σ θ ξ v t = dpr σ θ ξ v 0) ∧
      (∀ a v : LayeredVertex d, 0 < a.1.val → (layered d wb).adj a v →
        Graph.weight ξ a v = -μ * dpr σ θ ξ a 0 * Graph.weight θ a v) ∧
      (∀ a v : LayeredVertex d, a.1.val = 0 → Graph.weight ξ a v = 0) := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hconst : ∀ (k : ℕ) (v : LayeredVertex d), v.1.val + k = h → 0 < v.1.val →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = dpr σ θ ξ v 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv _ t ht
      rw [hker v (by omega) t ht, hker v (by omega) 0 h0I]
    | succ k ih =>
      intro v hv hv0 t ht
      obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      let w : LayeredVertex d := ⟨⟨n + 2, by omega⟩, ⟨0, hd _⟩⟩
      have hw : w.1.val = n + 2 := rfl
      have hstep := descent_step hσ hrel hD hd hd0 (hG.2 n (by omega)) hw
        (ih w (by omega) (by omega)) v (mem_lev.mpr hn)
      have h1 := hstep t ht
      have h2 := hstep 0 h0I
      have hW : Graph.weight θ v w ≠ 0 := hG.1 v w (by
        show v.1.val + 1 = n + 2
        omega)
      have h3 : μ * Graph.weight θ v w * (dpr σ θ ξ v t - dpr σ θ ξ v 0) = 0 := by
        linarith
      have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hμ hW)
      linarith
  have hall : ∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = dpr σ θ ξ v 0 := fun v hv =>
    hconst (h - v.1.val) v (by have := v.1.isLt; omega) hv
  refine ⟨hall, ?_, ?_⟩
  · intro a v ha hadj
    have hadj' : a.1.val + 1 = v.1.val := hadj
    obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
    have hlt := v.1.isLt
    have hstep := descent_step hσ hrel hD hd hd0 (hG.2 n (by omega)) (w := v) (by omega)
      (hall v (by omega)) a (mem_lev.mpr hn) 0 h0I
    linarith
  · intro a v ha
    by_cases hadj : (layered d wb).adj a v
    · have hadj' : a.1.val + 1 = v.1.val := hadj
      have h1 := hall v (by omega) 1 ⟨zero_le_one, le_rfl⟩
      rw [dpr_one hσ hd hd0 (by omega), dpr_one hσ hd hd0 (by omega)] at h1
      rw [eq_a0 hd hd0 a ha]
      linarith
    · exact Graph.weight_of_not_adj ξ hadj

end PolyExp

end ConservationLaws
