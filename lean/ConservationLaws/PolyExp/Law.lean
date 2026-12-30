/-
Section `an-retained` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"A polynomial plus an exponential with biases", second part: every law is constant.

`σ' = μ σ - r` with a polynomial `r ≠ 0` (`σ = p + a e^{μ z}`, `r = μ p - p'`, `q = r/μ`).
By `PolyExp.kernel_structure` and continuity, the gradient `ξ = ∇H(θ)` of a law has the form of
the paper at every `θ ∈ U`: the variations `u̇_v` are constant in the input,
`Ẇ_{av} = -μ u̇_a W_{av}`, `Ẇ_1 = 0`. By induction on the layer `m` all `u̇_v` vanish:

* if `r` is not constant, vary one weight into a neuron `v0` of the layer `m + 1` ("vary one
  row of `W_ℓ` with all else fixed"); `H` does not depend on it, and the terms `r(u_{v0})`
  in the bias identity of the next layer vary;
* if `r` is a nonzero constant, move along the curves `W_{v0 w} ↦ W_{v0 w} + τ`,
  `b_{v0} ↦ b_{v0} + μ (W_{v0 w} τ + τ²/2)`, along which `H` is constant (the coordinate
  `Λ = b - μ W²/2` of the paper).

Both cases use `transport`: if `H` is constant along such curves, then the derivatives of `H`
in the other coordinate directions are the same at both ends of a curve. Only `H ∈ C¹` is used.
-/
import ConservationLaws.PolyExp.Kernel
import ConservationLaws.Dilation.RationalClass
import ConservationLaws.NeuronLawDAG
import ConservationLaws.NetworkRegularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyExp

open scoped Topology Classical RealInnerProductSpace Gradient
open Finset Polynomial Filter Module ConservationLaws.Dilation

/-! ### Transport along curves -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `τ ↦ θ + τ e₁ + κ (L(θ) τ + τ²/2) e₂`. -/
noncomputable def flow (e1 e2 : E) (L : E →L[ℝ] ℝ) (κ : ℝ) (τ : ℝ) (θ : E) : E :=
  θ + τ • e1 + (κ * (L θ * τ + τ ^ 2 / 2)) • e2

theorem hasDerivAt_line {H : E → ℝ} {p : E} (e : E) (hH : DifferentiableAt ℝ H p) :
    HasDerivAt (fun ρ : ℝ => H (p + ρ • e)) (fderiv ℝ H p e) 0 := by
  have h1 : HasDerivAt (fun ρ : ℝ => p + ρ • e) e 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    simp only [id, one_smul] at h
    exact h
  have h2 : HasFDerivAt H (fderiv ℝ H p) ((fun ρ : ℝ => p + ρ • e) 0) := by
    have e0 : (fun ρ : ℝ => p + ρ • e) 0 = p := by simp
    rw [e0]
    exact hH.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun ρ : ℝ => p + ρ • e) (l := H) 0 h2 h1

/-- If `dH(e₁) + κ L dH(e₂) = 0` on `U`, then `H` is constant along the curves `flow`, and the
derivatives of `H` in the directions `e` with `L e = 0` are the same at both ends. -/
theorem transport {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : DifferentiableOn ℝ H U)
    (e1 e2 : E) (L : E →L[ℝ] ℝ) (κ : ℝ) (hL1 : L e1 = 1) (hL2 : L e2 = 0)
    (hzero : ∀ θ ∈ U, fderiv ℝ H θ e1 + κ * L θ * fderiv ℝ H θ e2 = 0) {θ0 : E}
    (hθ0 : θ0 ∈ U) :
    ∃ δ > 0, ∀ τ : ℝ, |τ| < δ → flow e1 e2 L κ τ θ0 ∈ U ∧
      ∀ e : E, L e = 0 → fderiv ℝ H (flow e1 e2 L κ τ θ0) e = fderiv ℝ H θ0 e := by
  have hcont : Continuous fun p : ℝ × E => flow e1 e2 L κ p.1 p.2 := by
    unfold flow
    fun_prop
  have h0 : flow e1 e2 L κ 0 θ0 ∈ U := by simpa [flow] using hθ0
  have hev := (hcont.tendsto (0, θ0)).eventually (hU.mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hin : ∀ τ : ℝ, |τ| < δ → ∀ θ : E, dist θ θ0 < δ → flow e1 e2 L κ τ θ ∈ U := by
    intro τ hτ θ hθ
    apply hball (y := (τ, θ))
    rw [Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hτ) hθ
  have hconstH : ∀ τ : ℝ, |τ| < δ → ∀ θ : E, dist θ θ0 < δ →
      H (flow e1 e2 L κ τ θ) = H θ := by
    intro τ hτ θ hθ
    have hg : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt (fun t => H (flow e1 e2 L κ t θ)) 0 t := by
      intro t ht
      have hmem := hin t (abs_lt.mpr ht) θ hθ
      have hc : HasDerivAt (fun t => flow e1 e2 L κ t θ) (e1 + (κ * (L θ + t)) • e2) t := by
        unfold flow
        have h1 : HasDerivAt (fun t : ℝ => θ + t • e1) e1 t := by
          simpa using ((hasDerivAt_id t).smul_const e1).const_add θ
        have h2 : HasDerivAt (fun t : ℝ => κ * (L θ * t + t ^ 2 / 2)) (κ * (L θ + t)) t := by
          have h3 := (((hasDerivAt_id t).const_mul (L θ)).add
            ((hasDerivAt_pow 2 t).div_const 2)).const_mul κ
          refine h3.congr_deriv ?_
          norm_num
        exact h1.add (h2.smul_const e2)
      have h3 := ((hH _ hmem).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt
        t hc
      have hL : L (flow e1 e2 L κ t θ) = L θ + t := by
        simp [flow, hL1, hL2]
      have h4 : fderiv ℝ H (flow e1 e2 L κ t θ) (e1 + (κ * (L θ + t)) • e2) = 0 := by
        rw [map_add, map_smul, smul_eq_mul]
        have h5 := hzero _ hmem
        rw [hL] at h5
        linarith
      rw [h4] at h3
      exact h3
    have h6 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t ht).deriv) (x := τ) (y := 0) (abs_lt.mp hτ) ⟨by linarith, hδ⟩
    simpa [flow] using h6
  have hself : dist θ0 θ0 < δ := by rw [dist_self]; exact hδ
  refine ⟨δ, hδ, fun τ hτ => ⟨hin τ hτ θ0 hself, fun e he => ?_⟩⟩
  have hmem := hin τ hτ θ0 hself
  have hd1 := hasDerivAt_line e ((hH _ hmem).differentiableAt (hU.mem_nhds hmem))
  have hd2 := hasDerivAt_line e ((hH _ hθ0).differentiableAt (hU.mem_nhds hθ0))
  have hevρ : ∀ᶠ ρ : ℝ in 𝓝 0, dist (θ0 + ρ • e) θ0 < δ := by
    have hc : Continuous fun ρ : ℝ => θ0 + ρ • e := by fun_prop
    have h7 := (hc.tendsto 0).eventually (Metric.ball_mem_nhds (θ0 + (0 : ℝ) • e) hδ)
    simpa using h7
  have heq : (fun ρ : ℝ => H (flow e1 e2 L κ τ θ0 + ρ • e))
      =ᶠ[𝓝 0] fun ρ => H (θ0 + ρ • e) := by
    filter_upwards [hevρ] with ρ hρ
    have h7 := hconstH τ hτ (θ0 + ρ • e) hρ
    rw [← h7]
    congr 1
    simp only [flow, map_add, map_smul, he, smul_zero, add_zero]
    abel
  exact hd1.unique (hd2.congr_of_eventuallyEq heq)

/-- A continuous function which vanishes on a dense subset of an open set vanishes on it. -/
theorem eq_zero_of_dense {U S : Set E} (hU : IsOpen U)
    (hS : ∀ O : Set E, IsOpen O → O.Nonempty → ∃ θ ∈ O, θ ∈ S) {Φ : E → ℝ}
    (hΦ : ContinuousOn Φ U) (h0 : ∀ θ ∈ U, θ ∈ S → Φ θ = 0) : ∀ θ ∈ U, Φ θ = 0 := by
  intro θ hθ
  by_contra hne
  have hO : IsOpen (U ∩ Φ ⁻¹' {0}ᶜ) := hΦ.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨θ', ⟨h1, h2⟩, h3⟩ := hS _ hO ⟨θ, hθ, hne⟩
  exact h2 (h0 θ' h1 h3)

end Transport

/-! ### Two elementary lemmas -/

theorem coeff_comp_lin (r : ℝ[X]) (hr : 0 < r.natDegree) (u A : ℝ) :
    (r.comp (C A * X + C u)).coeff r.natDegree = r.leadingCoeff * A ^ r.natDegree := by
  by_cases hA : A = 0
  · subst hA
    rw [C_0, zero_mul, zero_add, comp_C, coeff_C, if_neg hr.ne', zero_pow hr.ne', mul_zero]
  · have hq : (C A * X + C u).natDegree = 1 := natDegree_linear hA
    have h1 := coeff_comp_degree_mul_degree (p := r) (q := C A * X + C u)
      (by rw [hq]; exact one_ne_zero)
    rw [hq, mul_one, leadingCoeff_linear hA] at h1
    exact h1

/-- If `r(u + τ A) - r(u' + τ A')` is constant for small `τ`, then `A^D = A'^D`, `D = deg r`. -/
theorem top_coeff (r : ℝ[X]) (hr : 0 < r.natDegree) {u u' A A' c δ : ℝ} (hδ : 0 < δ)
    (hrel : ∀ τ : ℝ, |τ| < δ → r.eval (u + τ * A) - r.eval (u' + τ * A') - c = 0) :
    A ^ r.natDegree = A' ^ r.natDegree := by
  have hQ : r.comp (C A * X + C u) - r.comp (C A' * X + C u') - C c = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.Ioo_infinite (neg_lt_self hδ)).mono fun τ hτ => ?_
    have h1 := hrel τ (abs_lt.mpr hτ)
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_comp, eval_add, eval_mul, eval_C,
      eval_X]
    rw [show A * τ + u = u + τ * A by ring, show A' * τ + u' = u' + τ * A' by ring]
    exact h1
  have h2 := congrArg (fun q : ℝ[X] => q.coeff r.natDegree) hQ
  simp only [coeff_sub, coeff_comp_lin r hr, coeff_C, if_neg hr.ne', sub_zero,
    coeff_zero] at h2
  have hlc : r.leadingCoeff ≠ 0 := by
    intro h0
    rw [leadingCoeff_eq_zero] at h0
    rw [h0, natDegree_zero] at hr
    exact lt_irrefl _ hr
  have h3 : r.leadingCoeff * (A ^ r.natDegree - A' ^ r.natDegree) = 0 := by linarith
  have h4 := (mul_eq_zero.mp h3).resolve_left hlc
  linarith

/-- A continuous function on `[0, 1]` a power of which is constant is constant. -/
theorem const_of_pow_const {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {D : ℕ}
    (hD : 0 < D) {c : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ D = c) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have hfin : {y : ℝ | y ^ D = c}.Finite := by
    have hne : (X ^ D - C c : ℝ[X]) ≠ 0 := (monic_X_pow_sub_C c hD.ne').ne_zero
    refine ((X ^ D - C c : ℝ[X]).roots.toFinset.finite_toSet).subset fun y hy => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub,
      eval_pow, eval_X, eval_C]
    exact sub_eq_zero.mpr hy
  intro t ht
  exact isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hf (fun x hx => h x hx) ht
    ⟨le_rfl, zero_le_one⟩

/-! ### Coordinate directions -/

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- The coordinate direction of the weight of the edge `a → v`. -/
noncomputable def eW (a v : LayeredVertex d) : (layered d True).Param :=
  Graph.paramOf (fun a' v' => if a' = a ∧ v' = v then 1 else 0) (fun _ => 0)

/-- The coordinate direction of the bias of `v`. -/
noncomputable def eB (v : LayeredVertex d) : (layered d True).Param :=
  Graph.paramOf (fun _ _ => 0) (fun v' => if v' = v then 1 else 0)

theorem weight_eW (a v a' v' : LayeredVertex d) :
    Graph.weight (eW a v) a' v'
      = if (layered d True).adj a' v' ∧ a' = a ∧ v' = v then 1 else 0 := by
  unfold eW
  rw [Graph.weight_paramOf]
  by_cases h1 : (layered d True).adj a' v' <;> by_cases h2 : (a' = a ∧ v' = v) <;>
    simp [h1, h2]

theorem bias_eW (a v v' : LayeredVertex d) : Graph.bias (eW a v) v' = 0 := by
  unfold eW
  rw [Graph.bias_paramOf]
  simp

theorem weight_eB (v a' v' : LayeredVertex d) : Graph.weight (eB v) a' v' = 0 := by
  unfold eB
  rw [Graph.weight_paramOf]
  simp

theorem bias_eB (v v' : LayeredVertex d) :
    Graph.bias (eB v) v' = if (layered d True).biased v' ∧ v' = v then 1 else 0 := by
  unfold eB
  rw [Graph.bias_paramOf]
  by_cases h1 : (layered d True).biased v' <;> by_cases h2 : v' = v <;> simp [h1, h2]

theorem inner_eW (ζ : (layered d True).Param) {a v : LayeredVertex d}
    (hadj : (layered d True).adj a v) : ⟪ζ, eW a v⟫ = Graph.weight ζ a v := by
  rw [Graph.inner_eq]
  have hb : ∑ v', Graph.bias ζ v' * Graph.bias (eW a v) v' = 0 :=
    Finset.sum_eq_zero fun v' _ => by rw [bias_eW, mul_zero]
  rw [hb, add_zero, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single v]
    · rw [weight_eW, if_pos ⟨hadj, rfl, rfl⟩, mul_one]
    · intro v' _ hne
      rw [weight_eW, if_neg (fun h => hne h.2.2), mul_zero]
    · intro hn
      exact absurd (mem_univ _) hn
  · intro a' _ hne
    exact Finset.sum_eq_zero fun v' _ => by
      rw [weight_eW, if_neg (fun h => hne h.2.1), mul_zero]
  · intro hn
    exact absurd (mem_univ _) hn

theorem inner_eB (ζ : (layered d True).Param) {v : LayeredVertex d}
    (hb : (layered d True).biased v) : ⟪ζ, eB v⟫ = Graph.bias ζ v := by
  rw [Graph.inner_eq]
  have hw : ∑ a', ∑ v', Graph.weight ζ a' v' * Graph.weight (eB v) a' v' = 0 :=
    Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun v' _ => by
      rw [weight_eB, mul_zero]
  rw [hw, zero_add, Finset.sum_eq_single v]
  · rw [bias_eB, if_pos ⟨hb, rfl⟩, mul_one]
  · intro v' _ hne
    rw [bias_eB, if_neg (fun h => hne h.2), mul_zero]
  · intro hn
    exact absurd (mem_univ _) hn

theorem fderiv_apply_eq_inner (H : (layered d True).Param → ℝ) (θ e : (layered d True).Param) :
    fderiv ℝ H θ e = ⟪∇ H θ, e⟫ :=
  InnerProductSpace.toDual_symm_apply.symm

theorem biased_of_pos (hd : ∀ ℓ, 0 < d ℓ) {v : LayeredVertex d} (hv : 0 < v.1.val) :
    (layered d True).biased v :=
  ⟨trivial, ⟨⟨⟨v.1.val - 1, by have := v.1.isLt; omega⟩, ⟨0, hd _⟩⟩, by
    show v.1.val - 1 + 1 = v.1.val
    omega⟩⟩

theorem weight_add_eW (θ : (layered d True).Param) (τ : ℝ) (a v0 a' v' : LayeredVertex d) :
    Graph.weight (θ + τ • eW a v0) a' v' = Graph.weight θ a' v'
      + τ * (if (layered d True).adj a' v' ∧ a' = a ∧ v' = v0 then 1 else 0) := by
  rw [Graph.weight_add, Graph.weight_smul, weight_eW]

theorem bias_add_eW (θ : (layered d True).Param) (τ : ℝ) (a v0 v' : LayeredVertex d) :
    Graph.bias (θ + τ • eW a v0) v' = Graph.bias θ v' := by
  rw [Graph.bias_add, Graph.bias_smul, bias_eW, mul_zero, add_zero]

theorem pr_add_eW_lt (θ : (layered d True).Param) (τ : ℝ) (a v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val < v0.1.val) :
    pr σ (θ + τ • eW a v0) v = pr σ θ v := by
  funext t
  refine pre_congr_lt v0.1.val (fun a' v' hv' => ?_) (fun v' hv' => bias_add_eW θ τ a v0 v') _
    v hv
  rw [weight_add_eW, if_neg (fun h => by rw [h.2.2] at hv'; exact lt_irrefl _ hv'), mul_zero,
    add_zero]

theorem pr_add_eW_ne (θ : (layered d True).Param) (τ : ℝ) (a v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val = v0.1.val) (hne : v ≠ v0) :
    pr σ (θ + τ • eW a v0) v = pr σ θ v := by
  funext t
  rw [pr_eq, pr_eq, bias_add_eW]
  congr 1
  refine sum_congr rfl fun a' _ => ?_
  rw [weight_add_eW, if_neg (fun h => hne h.2.2), mul_zero, add_zero]
  by_cases hadj : (layered d True).adj a' v
  · have h' : a'.1.val + 1 = v.1.val := hadj
    rw [act_congr (congrFun (pr_add_eW_lt (σ := σ) θ τ a v0 (v := a') (by omega)) t)]
  · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

theorem pr_add_eW_self (θ : (layered d True).Param) (τ : ℝ) {a v0 : LayeredVertex d}
    (hadj : (layered d True).adj a v0) (t : ℝ) :
    pr σ (θ + τ • eW a v0) v0 t
      = pr σ θ v0 t + τ * (layered d True).act σ θ (fun _ => t) a := by
  rw [pr_eq, pr_eq, bias_add_eW]
  have hterm : ∀ a' : LayeredVertex d,
      Graph.weight (θ + τ • eW a v0) a' v0
          * (layered d True).act σ (θ + τ • eW a v0) (fun _ => t) a'
        = Graph.weight θ a' v0 * (layered d True).act σ θ (fun _ => t) a'
          + τ * (if a' = a then (layered d True).act σ θ (fun _ => t) a else 0) := by
    intro a'
    rw [weight_add_eW]
    by_cases hadj' : (layered d True).adj a' v0
    · have h' : a'.1.val + 1 = v0.1.val := hadj'
      rw [act_congr (congrFun (pr_add_eW_lt (σ := σ) θ τ a v0 (v := a') (by omega)) t)]
      by_cases haa : a' = a
      · rw [if_pos ⟨hadj', haa, rfl⟩, if_pos haa, haa]
        ring
      · rw [if_neg (fun h => haa h.2.1), if_neg haa]
        ring
    · rw [Graph.weight_of_not_adj θ hadj', if_neg (fun h => hadj' h.1),
        if_neg (fun haa => hadj' (by rw [haa]; exact hadj))]
      ring
  rw [Finset.sum_congr rfl fun a' _ => hterm a', Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' univ a, if_pos (mem_univ _)]
  ring

/-! ### The form of the kernel, and its consequences at one parameter -/

/-- The conclusion of `kernel_structure` together with its hypothesis. -/
structure IsKS (σ : ℝ → ℝ) (μ : ℝ) (θ ξ : (layered d True).Param) : Prop where
  const : ∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dpr σ θ ξ v t = dpr σ θ ξ v 0
  wt : ∀ a v : LayeredVertex d, 0 < a.1.val → (layered d True).adj a v →
    Graph.weight ξ a v = -μ * dpr σ θ ξ a 0 * Graph.weight θ a v
  w0 : ∀ a v : LayeredVertex d, a.1.val = 0 → Graph.weight ξ a v = 0
  out : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = 0

section Pointwise

variable {μ : ℝ} {θ ξ : (layered d True).Param} {m : ℕ}

theorem ks_weight_zero (hks : IsKS σ μ θ ξ)
    (hL : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m → dpr σ θ ξ v 0 = 0)
    (a v : LayeredVertex d) (ha : a.1.val ≤ m) : Graph.weight ξ a v = 0 := by
  by_cases h0 : a.1.val = 0
  · exact hks.w0 a v h0
  · by_cases hadj : (layered d True).adj a v
    · rw [hks.wt a v (by omega) hadj, hL a (by omega) ha]
      ring
    · exact Graph.weight_of_not_adj ξ hadj

theorem ks_bias (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hks : IsKS σ μ θ ξ)
    (hL : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m → dpr σ θ ξ v 0 = 0)
    (v : LayeredVertex d) (hv : v.1.val = m + 1) : Graph.bias ξ v = dpr σ θ ξ v 0 := by
  cases m with
  | zero =>
    rw [dpr_one hσ hd hd0 hv]
    ring
  | succ m =>
    rw [dpr_succ hσ hd hv, Finset.sum_eq_zero, zero_add]
    intro a ha
    have ha' := mem_lev.mp ha
    rw [ks_weight_zero hks hL a v (by omega), hL a (by omega) (by omega)]
    ring

theorem ks_E1 (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) (hks : IsKS σ μ θ ξ)
    (hL : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m → dpr σ θ ξ v 0 = 0)
    (w : LayeredVertex d) (hw : w.1.val = m + 2) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dpr σ θ ξ w t = Graph.bias ξ w
      - ∑ v ∈ lev d (m + 1), Graph.bias ξ v * Graph.weight θ v w * r.eval (pr σ θ v t) := by
  rw [dpr_succ hσ hd hw]
  have hterm : ∀ a ∈ lev d (m + 1), Graph.weight ξ a w * σ (pr σ θ a t)
        + Graph.weight θ a w * (deriv σ (pr σ θ a t) * dpr σ θ ξ a t)
      = -(Graph.bias ξ a * Graph.weight θ a w * r.eval (pr σ θ a t)) := by
    intro a ha
    have ha' := mem_lev.mp ha
    have hadj : (layered d True).adj a w := by
      show a.1.val + 1 = w.1.val
      omega
    rw [hks.const a (by omega) t ht, hks.wt a w (by omega) hadj,
      ks_bias hσ hd hd0 hks hL a ha', hrel]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
  ring

end Pointwise

/-- At a good parameter the activations of the hidden neurons are not constant. -/
theorem sigma_pr_nonconst {D : ℕ} {θ : (layered d True).Param} (hG : Good σ D θ)
    (a : LayeredVertex d) (ha : 0 < a.1.val) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, σ (pr σ θ a x) = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
  have hlt := a.1.isLt
  have hI := hG.2 n (by omega)
  have key := hI (fun v _ => if v = a then 1 else 0) (fun v _ => const_mem_CS σ _ D n _)
    (fun _ => -c) (const_mem_CS σ _ D n _) (fun x hx => by
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl, one_mul, hc x hx]
        ring
      · intro v _ hne
        rw [if_neg hne, zero_mul]
      · intro hn'
        exact absurd (mem_lev.mpr hn) hn')
  have h1 := key a (mem_lev.mpr hn) 0 ⟨le_rfl, zero_le_one⟩
  rw [if_pos rfl] at h1
  exact one_ne_zero h1

/-! ### Continuity in the parameter -/

section Cont

variable {U : Set (layered d True).Param} {H : (layered d True).Param → ℝ}

theorem cont_dpr (hσ : AnalyticOnNhd ℝ σ Set.univ) (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U)
    (v : LayeredVertex d) (t : ℝ) : ContinuousOn (fun θ => dpr σ θ (∇ H θ) v t) U := by
  have hf : ContDiff ℝ 1 (fun θ' : (layered d True).Param =>
      (layered d True).pre σ θ' (fun _ => t) v) :=
    contDiff_iff_contDiffAt.mpr fun θ => (Graph.analyticAt_pre hσ _ v θ).contDiffAt
  exact (hf.continuous_fderiv one_ne_zero).continuousOn.clm_apply (Family.continuousOn_gradient hU hH)

theorem cont_weight_grad (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (a v : LayeredVertex d) :
    ContinuousOn (fun θ => Graph.weight (∇ H θ) a v) U :=
  ((Graph.weightL (G := layered d True) a v).continuous.comp_continuousOn
    (Family.continuousOn_gradient hU hH)).congr fun θ _ => by simp

theorem cont_bias_grad (hU : IsOpen U) (hH : ContDiffOn ℝ 1 H U) (v : LayeredVertex d) :
    ContinuousOn (fun θ => Graph.bias (∇ H θ) v) U :=
  ((Graph.biasL (G := layered d True) v).continuous.comp_continuousOn
    (Family.continuousOn_gradient hU hH)).congr fun θ _ => by simp

theorem cont_weight (a v : LayeredVertex d) :
    Continuous fun θ : (layered d True).Param => Graph.weight θ a v :=
  (Graph.weightL (G := layered d True) a v).continuous.congr fun θ => by simp

end Cont

/-! ### The two steps -/

section Steps

variable {μ : ℝ} {r : ℝ[X]} {U : Set (layered d True).Param} {H : (layered d True).Param → ℝ}
  {m : ℕ}

/-- **The step for nonconstant `r`.** -/
theorem stepA (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z)
    (hr : 0 < r.natDegree) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) (hks : ∀ θ ∈ U, IsKS σ μ θ (∇ H θ)) (hm : m + 2 ≤ h)
    (hL : ∀ θ ∈ U, ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m →
      dpr σ θ (∇ H θ) v 0 = 0)
    {D : ℕ} {θ0 : (layered d True).Param} (hθ0 : θ0 ∈ U) (hG : Good σ D θ0)
    {v0 : LayeredVertex d} (hv0 : v0.1.val = m + 1) : Graph.bias (∇ H θ0) v0 = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_contra hβ
  let a : LayeredVertex d := ⟨⟨m, by omega⟩, ⟨0, hd _⟩⟩
  let w : LayeredVertex d := ⟨⟨m + 2, by omega⟩, ⟨0, hd _⟩⟩
  have ha : a.1.val = m := rfl
  have hw : w.1.val = m + 2 := rfl
  have hadj : (layered d True).adj a v0 := by
    show a.1.val + 1 = v0.1.val
    omega
  have hadjw : (layered d True).adj v0 w := by
    show v0.1.val + 1 = w.1.val
    omega
  have hwv0 : w ≠ v0 := fun hwv => by
    have h1 : w.1.val = v0.1.val := by rw [hwv]
    omega
  have hzero : ∀ θ ∈ U, fderiv ℝ H θ (eW a v0)
      + 0 * Graph.weightL a v0 θ * fderiv ℝ H θ 0 = 0 := by
    intro θ hθ
    rw [fderiv_apply_eq_inner, inner_eW _ hadj,
      ks_weight_zero (hks θ hθ) (hL θ hθ) a v0 (le_of_eq ha)]
    simp
  obtain ⟨δ, hδ, htr⟩ := transport hU (hH.differentiableOn one_ne_zero) (eW a v0) 0
    (Graph.weightL a v0) 0
    (by rw [Graph.weightL_apply, weight_eW, if_pos ⟨hadj, rfl, rfl⟩]) (map_zero _) hzero hθ0
  have hfl : ∀ τ : ℝ, flow (eW a v0) 0 (Graph.weightL a v0) 0 τ θ0 = θ0 + τ • eW a v0 := by
    intro τ
    simp [flow]
  have hmemU : ∀ τ : ℝ, |τ| < δ → θ0 + τ • eW a v0 ∈ U := fun τ hτ => by
    rw [← hfl]
    exact (htr τ hτ).1
  have hbias : ∀ τ : ℝ, |τ| < δ → ∀ v : LayeredVertex d, 0 < v.1.val →
      Graph.bias (∇ H (θ0 + τ • eW a v0)) v = Graph.bias (∇ H θ0) v := by
    intro τ hτ v hv
    have h1 := (htr τ hτ).2 (eB v) (by rw [Graph.weightL_apply, weight_eB])
    rw [hfl, fderiv_apply_eq_inner, fderiv_apply_eq_inner, inner_eB _ (biased_of_pos hd hv),
      inner_eB _ (biased_of_pos hd hv)] at h1
    exact h1
  have hE2 : ∀ θ ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ) v * Graph.weight θ v w
        * (r.eval (pr σ θ v t) - r.eval (pr σ θ v 0)) = 0 := by
    intro θ hθ t ht
    have h1 := ks_E1 hσd hd hd0 hrel (hks θ hθ) (hL θ hθ) w hw t ht
    have h2 := ks_E1 hσd hd hd0 hrel (hks θ hθ) (hL θ hθ) w hw 0 h0I
    have h3 := (hks θ hθ).const w (by omega) t ht
    have h4 : ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ) v * Graph.weight θ v w
          * (r.eval (pr σ θ v t) - r.eval (pr σ θ v 0))
        = ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ) v * Graph.weight θ v w
            * r.eval (pr σ θ v t)
          - ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ) v * Graph.weight θ v w
            * r.eval (pr σ θ v 0) := by
      rw [← Finset.sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [h4]
    linarith
  have hbr : ∀ τ : ℝ, |τ| < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      r.eval (pr σ θ0 v0 t + τ * (layered d True).act σ θ0 (fun _ => t) a)
        - r.eval (pr σ θ0 v0 0 + τ * (layered d True).act σ θ0 (fun _ => (0 : ℝ)) a)
        - (r.eval (pr σ θ0 v0 t) - r.eval (pr σ θ0 v0 0)) = 0 := by
    intro τ hτ t ht
    have h1 := hE2 _ (hmemU τ hτ) t ht
    have h2 := hE2 θ0 hθ0 t ht
    have h1' : ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ0) v * Graph.weight θ0 v w
        * (r.eval (pr σ (θ0 + τ • eW a v0) v t) - r.eval (pr σ (θ0 + τ • eW a v0) v 0))
        = 0 := by
      refine (sum_congr rfl fun v hv => ?_).trans h1
      have hv' := mem_lev.mp hv
      rw [hbias τ hτ v (by omega), weight_add_eW, if_neg (fun hh => hwv0 hh.2.2), mul_zero,
        add_zero]
    have h3 : ∑ v ∈ lev d (m + 1), (Graph.bias (∇ H θ0) v * Graph.weight θ0 v w
          * (r.eval (pr σ (θ0 + τ • eW a v0) v t) - r.eval (pr σ (θ0 + τ • eW a v0) v 0))
        - Graph.bias (∇ H θ0) v * Graph.weight θ0 v w
          * (r.eval (pr σ θ0 v t) - r.eval (pr σ θ0 v 0))) = 0 := by
      rw [Finset.sum_sub_distrib, h1', h2, sub_zero]
    rw [Finset.sum_eq_single v0 (fun v hv hne => by
        rw [pr_add_eW_ne θ0 τ a v0 (by have := mem_lev.mp hv; omega) hne]
        ring)
      (fun hn => absurd (mem_lev.mpr hv0) hn)] at h3
    rw [pr_add_eW_self θ0 τ hadj, pr_add_eW_self θ0 τ hadj] at h3
    have hW : Graph.weight θ0 v0 w ≠ 0 := hG.1 v0 w hadjw
    have h5 : Graph.bias (∇ H θ0) v0 * Graph.weight θ0 v0 w
        * (r.eval (pr σ θ0 v0 t + τ * (layered d True).act σ θ0 (fun _ => t) a)
          - r.eval (pr σ θ0 v0 0 + τ * (layered d True).act σ θ0 (fun _ => (0 : ℝ)) a)
          - (r.eval (pr σ θ0 v0 t) - r.eval (pr σ θ0 v0 0))) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hβ hW)
  have hpow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (layered d True).act σ θ0 (fun _ => t) a ^ r.natDegree
        = (layered d True).act σ θ0 (fun _ => (0 : ℝ)) a ^ r.natDegree :=
    fun t ht => top_coeff r hr hδ (fun τ hτ => hbr τ hτ t ht)
  by_cases hm0 : m = 0
  · have hA : ∀ t : ℝ, (layered d True).act σ θ0 (fun _ => t) a = t := fun t =>
      layered.act_layer_zero hd σ θ0 _ a (by rw [ha, hm0])
    have h1 := hpow 1 ⟨zero_le_one, le_rfl⟩
    rw [hA, hA, one_pow, zero_pow hr.ne'] at h1
    exact one_ne_zero h1
  · have hA : ∀ t : ℝ, (layered d True).act σ θ0 (fun _ => t) a = σ (pr σ θ0 a t) := fun t =>
      layered.act_layer_pos hd σ θ0 _ a (by rw [ha]; omega)
    have hcont : ContinuousOn (fun t => σ (pr σ θ0 a t)) (Set.Icc (0 : ℝ) 1) := by
      have h1 : AnalyticOnNhd ℝ (fun t => σ (pr σ θ0 a t)) Set.univ := fun t _ =>
        AnalyticAt.comp (g := σ) (f := pr σ θ0 a) (hσ _ (Set.mem_univ _))
          (analytic_pr hσ θ0 a t (Set.mem_univ _))
      exact h1.continuousOn.mono (Set.subset_univ _)
    have hconst := const_of_pow_const hcont hr (c := σ (pr σ θ0 a 0) ^ r.natDegree)
      (fun t ht => by
        have h1 := hpow t ht
        rw [hA, hA] at h1
        exact h1)
    exact sigma_pr_nonconst hG a (by rw [ha]; omega) ⟨_, hconst⟩

/-- **The step for constant `r ≠ 0`.** -/
theorem stepB (hσ : AnalyticOnNhd ℝ σ Set.univ) (hμ : μ ≠ 0)
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z)
    (hr0 : r.natDegree = 0) (hrne : r ≠ 0) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 H U) (hks : ∀ θ ∈ U, IsKS σ μ θ (∇ H θ)) (hm : m + 2 ≤ h)
    (hL : ∀ θ ∈ U, ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ m →
      dpr σ θ (∇ H θ) v 0 = 0)
    {θ0 : (layered d True).Param} (hθ0 : θ0 ∈ U) (hnz : Nz θ0)
    {v0 : LayeredVertex d} (hv0 : v0.1.val = m + 1) : Graph.bias (∇ H θ0) v0 = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let w : LayeredVertex d := ⟨⟨m + 2, by omega⟩, ⟨0, hd _⟩⟩
  have hw : w.1.val = m + 2 := rfl
  have hadjw : (layered d True).adj v0 w := by
    show v0.1.val + 1 = w.1.val
    omega
  have hwv0 : v0 ≠ w := fun hwv => by
    have h1 : v0.1.val = w.1.val := by rw [hwv]
    omega
  have hrC : r = C (r.coeff 0) := eq_C_of_natDegree_eq_zero hr0
  have hr0' : r.coeff 0 ≠ 0 := fun h0 => hrne (by rw [hrC, h0, C_0])
  have heval : ∀ x : ℝ, r.eval x = r.coeff 0 := fun x => by
    conv_lhs => rw [hrC]
    exact eval_C
  have hzero : ∀ θ ∈ U, fderiv ℝ H θ (eW v0 w)
      + μ * Graph.weightL v0 w θ * fderiv ℝ H θ (eB v0) = 0 := by
    intro θ hθ
    rw [fderiv_apply_eq_inner, fderiv_apply_eq_inner, inner_eW _ hadjw,
      inner_eB _ (biased_of_pos hd (by omega)), Graph.weightL_apply,
      (hks θ hθ).wt v0 w (by omega) hadjw, ks_bias hσd hd hd0 (hks θ hθ) (hL θ hθ) v0 hv0]
    ring
  obtain ⟨δ, hδ, htr⟩ := transport hU (hH.differentiableOn one_ne_zero) (eW v0 w) (eB v0)
    (Graph.weightL v0 w) μ
    (by rw [Graph.weightL_apply, weight_eW, if_pos ⟨hadjw, rfl, rfl⟩])
    (by rw [Graph.weightL_apply, weight_eB]) hzero hθ0
  have hτ : |δ / 2| < δ := by
    rw [abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨hmem, htrans⟩ := htr (δ / 2) hτ
  generalize hθτ : flow (eW v0 w) (eB v0) (Graph.weightL v0 w) μ (δ / 2) θ0 = θτ at hmem htrans
  have hWτ : ∀ a' v' : LayeredVertex d, Graph.weight θτ a' v' = Graph.weight θ0 a' v'
      + δ / 2 * (if (layered d True).adj a' v' ∧ a' = v0 ∧ v' = w then 1 else 0) := by
    intro a' v'
    rw [← hθτ]
    unfold flow
    rw [Graph.weight_add, Graph.weight_add, Graph.weight_smul, Graph.weight_smul, weight_eW,
      weight_eB, mul_zero, add_zero]
  have hbias : ∀ v : LayeredVertex d, 0 < v.1.val →
      Graph.bias (∇ H θτ) v = Graph.bias (∇ H θ0) v := by
    intro v hv
    have h1 := htrans (eB v) (by rw [Graph.weightL_apply, weight_eB])
    rw [fderiv_apply_eq_inner, fderiv_apply_eq_inner, inner_eB _ (biased_of_pos hd hv),
      inner_eB _ (biased_of_pos hd hv)] at h1
    exact h1
  have h1 := ks_E1 hσd hd hd0 hrel (hks θτ hmem) (hL θτ hmem) w hw 0 h0I
  have h2 := ks_E1 hσd hd hd0 hrel (hks θ0 hθ0) (hL θ0 hθ0) w hw 0 h0I
  have hl : dpr σ θτ (∇ H θτ) w 0 = dpr σ θ0 (∇ H θ0) w 0 := by
    by_cases hout : m + 2 = h
    · rw [(hks θτ hmem).out w (by omega) 0 h0I, (hks θ0 hθ0).out w (by omega) 0 h0I]
    · let y : LayeredVertex d := ⟨⟨m + 3, by omega⟩, ⟨0, hd _⟩⟩
      have hadjy : (layered d True).adj w y := by
        show w.1.val + 1 = y.1.val
        rfl
      have e3 := (hks θτ hmem).wt w y (by omega) hadjy
      have e4 := (hks θ0 hθ0).wt w y (by omega) hadjy
      have e5 := htrans (eW w y) (by
        rw [Graph.weightL_apply, weight_eW, if_neg (fun hh => hwv0 hh.2.1)])
      rw [fderiv_apply_eq_inner, fderiv_apply_eq_inner, inner_eW _ hadjy, inner_eW _ hadjy]
        at e5
      rw [e5, hWτ, if_neg (fun hh => hwv0 hh.2.1.symm), mul_zero, add_zero] at e3
      have hWy : Graph.weight θ0 w y ≠ 0 := hnz w y hadjy
      have e6 : μ * Graph.weight θ0 w y
          * (dpr σ θτ (∇ H θτ) w 0 - dpr σ θ0 (∇ H θ0) w 0) = 0 := by
        linear_combination e3 - e4
      have e7 := (mul_eq_zero.mp e6).resolve_left (mul_ne_zero hμ hWy)
      linarith
  have hs : ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θτ) v * Graph.weight θτ v w
        * r.eval (pr σ θτ v 0)
      = ∑ v ∈ lev d (m + 1), Graph.bias (∇ H θ0) v * Graph.weight θ0 v w
          * r.eval (pr σ θ0 v 0)
        + Graph.bias (∇ H θ0) v0 * (δ / 2) * r.coeff 0 := by
    have hterm : ∀ v ∈ lev d (m + 1), Graph.bias (∇ H θτ) v * Graph.weight θτ v w
          * r.eval (pr σ θτ v 0)
        = Graph.bias (∇ H θ0) v * Graph.weight θ0 v w * r.eval (pr σ θ0 v 0)
          + (if v = v0 then Graph.bias (∇ H θ0) v0 * (δ / 2) * r.coeff 0 else 0) := by
      intro v hv
      have hv' := mem_lev.mp hv
      rw [hbias v (by omega), hWτ, heval, heval]
      by_cases hvv : v = v0
      · rw [if_pos ⟨by rw [hvv]; exact hadjw, hvv, rfl⟩, if_pos hvv, hvv]
        ring
      · rw [if_neg (fun hh => hvv hh.2.1), if_neg hvv]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' (lev d (m + 1)) v0,
      if_pos (mem_lev.mpr hv0)]
  rw [hs, hl, hbias w (by omega)] at h1
  have h3 : Graph.bias (∇ H θ0) v0 * (δ / 2) * r.coeff 0 = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h5
    · exact absurd h5 (half_pos hδ).ne'
  · exact absurd h4 hr0'

end Steps

/-! ### The theorem -/

/-- **A polynomial plus an exponential with biases: the gradient of a law vanishes**
(`an-retained`). The activation is described by `σ' = μ σ - r`, `r ≠ 0`, `σ` not rational. -/
theorem gradient_eq_zero_of_law (hh : 0 < h) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) {μ : ℝ} (hμ : μ ≠ 0) {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) (hrne : r ≠ 0)
    {U : Set (layered d True).Param} (hU : IsOpen U) {H : (layered d True).Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0) :
    ∀ θ ∈ U, ∇ H θ = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hdense : ∀ O : Set (layered d True).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, θ ∈ {θ | Good σ r.natDegree θ} :=
    exists_goodUpTo hσ hind hd hd0 r.natDegree h
  have hout : ∀ θ ∈ U, ∀ v : LayeredVertex d, v.1.val = h → ∀ t : ℝ,
      dpr σ θ (∇ H θ) v t = 0 := by
    intro θ hθ v hv t
    have h1 := hlaw θ hθ (fun _ => t) ⟨v, (layered.isOutput_iff hd hh v).mpr hv⟩
    have key : ⟪∇ H θ, ((layered d True).family σ ∅).field θ (fun _ => t)
        ⟨v, (layered.isOutput_iff hd hh v).mpr hv⟩⟫ = dpr σ θ (∇ H θ) v t := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [← key]
    exact h1
  have hgood : ∀ θ ∈ U, Good σ r.natDegree θ →
      (∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dpr σ θ (∇ H θ) v t = dpr σ θ (∇ H θ) v 0) ∧
      (∀ a v : LayeredVertex d, 0 < a.1.val → (layered d True).adj a v →
        Graph.weight (∇ H θ) a v = -μ * dpr σ θ (∇ H θ) a 0 * Graph.weight θ a v) ∧
      (∀ a v : LayeredVertex d, a.1.val = 0 → Graph.weight (∇ H θ) a v = 0) :=
    fun θ hθ hG => kernel_structure hσd hμ hrel le_rfl hd hd0 hG (∇ H θ)
      (fun v hv t _ => hout θ hθ v hv t)
  have hks : ∀ θ ∈ U, IsKS σ μ θ (∇ H θ) := by
    intro θ hθ
    refine ⟨fun v hv t ht => ?_, fun a v ha hadj => ?_, fun a v ha => ?_,
      fun v hv t _ => hout θ hθ v hv t⟩
    · have h1 := eq_zero_of_dense hU hdense
        (Φ := fun θ => dpr σ θ (∇ H θ) v t - dpr σ θ (∇ H θ) v 0)
        ((cont_dpr hσ hU hH v t).sub (cont_dpr hσ hU hH v 0))
        (fun θ' hθ' hG => sub_eq_zero.mpr ((hgood θ' hθ' hG).1 v hv t ht)) θ hθ
      exact sub_eq_zero.mp h1
    · have h1 := eq_zero_of_dense hU hdense
        (Φ := fun θ => Graph.weight (∇ H θ) a v
          - -μ * dpr σ θ (∇ H θ) a 0 * Graph.weight θ a v)
        ((cont_weight_grad hU hH a v).sub
          ((continuousOn_const.mul (cont_dpr hσ hU hH a 0)).mul
            (cont_weight a v).continuousOn))
        (fun θ' hθ' hG => sub_eq_zero.mpr ((hgood θ' hθ' hG).2.1 a v ha hadj)) θ hθ
      exact sub_eq_zero.mp h1
    · exact eq_zero_of_dense hU hdense (Φ := fun θ => Graph.weight (∇ H θ) a v)
        (cont_weight_grad hU hH a v) (fun θ' hθ' hG => (hgood θ' hθ' hG).2.2 a v ha) θ hθ
  have hLall : ∀ m : ℕ, m + 1 ≤ h → ∀ θ ∈ U, ∀ v : LayeredVertex d, 0 < v.1.val →
      v.1.val ≤ m → dpr σ θ (∇ H θ) v 0 = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ θ _ v hv hv'
      omega
    | succ m ih =>
      intro hm θ hθ v hv hv'
      have hL := ih (by omega)
      rcases Nat.lt_or_ge v.1.val (m + 1) with hlt | hge
      · exact hL θ hθ v hv (by omega)
      · have hvm : v.1.val = m + 1 := by omega
        rw [← ks_bias hσd hd hd0 (hks θ hθ) (hL θ hθ) v hvm]
        refine eq_zero_of_dense hU hdense (Φ := fun θ => Graph.bias (∇ H θ) v)
          (cont_bias_grad hU hH v) (fun θ' hθ' hG => ?_) θ hθ
        rcases Nat.eq_zero_or_pos r.natDegree with hr0 | hr
        · exact stepB hσ hμ hrel hr0 hrne hd hd0 hU hH hks (by omega) hL hθ' hG.1 hvm
        · exact stepA hσ hrel hr hd hd0 hU hH hks (by omega) hL hθ' hG hvm
  intro θ hθ
  have hLfin := hLall (h - 1) (by omega) θ hθ
  apply Graph.ext_weight_bias
  · intro a v
    rw [Graph.weight_zero]
    by_cases h0 : a.1.val = 0
    · exact (hks θ hθ).w0 a v h0
    · by_cases hadj : (layered d True).adj a v
      · have hadj' : a.1.val + 1 = v.1.val := hadj
        have hlt := v.1.isLt
        rw [(hks θ hθ).wt a v (by omega) hadj, hLfin a (by omega) (by omega)]
        ring
      · exact Graph.weight_of_not_adj _ hadj
  · intro v
    rw [Graph.bias_zero]
    rcases Nat.eq_zero_or_pos v.1.val with hv0 | hvpos
    · refine Graph.bias_of_not_biased _ (fun hb => ?_)
      obtain ⟨_, a, ha⟩ := hb
      omega
    · obtain ⟨k, hk⟩ : ∃ k, v.1.val = k + 1 := ⟨v.1.val - 1, by omega⟩
      have hlt := v.1.isLt
      rw [ks_bias hσd hd hd0 (hks θ hθ) (m := k)
        (fun v' hv' hv'' => hLfin v' hv' (by omega)) v hk]
      by_cases hout' : v.1.val = h
      · exact hout θ hθ v hout' 0
      · exact hLfin v hvpos (by omega)

open AnalyticStatement in
/-- **Section `an-retained`, a polynomial plus an exponential with biases**: every law on a
connected open set is constant. -/
theorem polyExpNoLaw_holds : polyExpNoLaw := by
  rintro σ ⟨P, a, μ, hP, ha, hμ, rfl⟩ h d hh hd hd0 hdl U hU hconn H hH hlaw θ hθ θ' hθ'
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => P.eval z + a * Real.exp (μ * z)) Set.univ :=
    IsPolyExp.analyticOnNhd ⟨P, a, μ, hP, ha, hμ, rfl⟩
  have hH1 : ContDiffOn ℝ 1 H U := hH.of_le (by norm_num)
  have hrel : ∀ z : ℝ, deriv (fun z : ℝ => P.eval z + a * Real.exp (μ * z)) z
      = μ * (P.eval z + a * Real.exp (μ * z)) - (C μ * P - derivative P).eval z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => P.eval z + a * Real.exp (μ * z))
        ((derivative P).eval z + a * (Real.exp (μ * z) * (μ * 1))) z :=
      (Polynomial.hasDerivAt P z).add ((((hasDerivAt_id z).const_mul μ).exp).const_mul a)
    rw [h1.deriv]
    simp only [eval_sub, eval_mul, eval_C]
    ring
  have hrne : C μ * P - derivative P ≠ 0 := by
    intro h0
    have h1 : derivative P = C μ * P := (sub_eq_zero.mp h0).symm
    have h2 := degree_derivative_lt hP
    rw [h1, degree_C_mul hμ] at h2
    exact lt_irrefl _ h2
  exact Family.eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH1
    (gradient_eq_zero_of_law (by omega) hd hd0 hσ (indep2_polyExp P ha hμ) hμ hrel hrne hU hH1
      hlaw) hθ hθ'

end PolyExp

namespace AnalyticStatement

/-- **Section `an-retained`, a polynomial plus an exponential with biases**, in the form about
the Lie rank, given the theorem of Frobenius as a hypothesis (`Family.FrobeniusHyp`). -/
theorem polyExpBiased_of_frobenius
    (hfrob : ∀ σ : ℝ → ℝ, IsPolyExp σ → FrobeniusLayered True σ) : polyExpBiased :=
  polyExpBiased_of_noLaw hfrob PolyExp.polyExpNoLaw_holds

/-- **Theorem `an-main` with biases**, given the class statement for polynomial activations,
the case of an algebraic `σ` with `1, σ, σ'` dependent, and the theorem of Frobenius for the
activations `p + a e^{μ z}`. -/
theorem withBiases_of_two (hfrob : ∀ σ : ℝ → ℝ, IsPolyExp σ → FrobeniusLayered True σ)
    (h1 : polyBiased) (h4 : algRemBiased) : withBiases :=
  withBiases_of_three h1 (polyExpBiased_of_frobenius hfrob) h4

end AnalyticStatement

end ConservationLaws
