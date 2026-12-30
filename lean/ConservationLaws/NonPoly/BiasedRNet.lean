/-
The first two steps of the case "`R ∉ 𝒯` with biases" in the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem), at the network level.

Let `R = -P₂/P₁` be exact at a neuron `v` by means of `φ`, with the denominator cleared
(`ExactCl`).

* `pa_add_of_row`, `pa_add_bias`, `pa_add_edge`: `u_v` is affine in the row of `v`; shifting the
  bias by `β` shifts `u_v` by `β`, shifting the weight of `a → v` by `δ` adds `δ a_a`.
* `gradient_pa_add_bias`: `∇_θ u_v(x)` does not depend on the bias of `v`.
* `fderiv_comm_of_invariant`, `exact_deriv_bias`, `exact_iterate_deriv_bias`: "`∂_b` commutes
  with `F^x`", so if `F^x φ = T(u)` with a polynomial `T`, then `F^x ∂_b^j φ = T^{(j)}(u)`.
* `exactCl_poly`: "`R(u) ∈ V_k` on an open set of parameters. By differentiation in `b` also
  `R^{(j)}(u) ∈ V_k` for all `j`. So `R` [...] is a polynomial": `P₁ ∣ P₂`, and `F^x φ = T(u)`
  with `P₂ = P₁ T` on a nonempty open set of parameters at which `u` is not constant in `x`. The
  proof uses the shifted biases directly (`dvd_of_shift_mem`).
-/
import ConservationLaws.NonPoly.RowScale
import ConservationLaws.NonPoly.BiasedRPoly

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial Metric

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### `u_v` is affine in the row of `v` -/

theorem weight_add (θ ξ : (layered d wb).Param) (a v : LayeredVertex d) :
    Graph.weight (θ + ξ) a v = Graph.weight θ a v + Graph.weight ξ a v := by
  unfold Graph.weight
  split_ifs <;> simp

theorem bias_add (θ ξ : (layered d wb).Param) (v : LayeredVertex d) :
    Graph.bias (θ + ξ) v = Graph.bias θ v + Graph.bias ξ v := by
  unfold Graph.bias
  split_ifs <;> simp

/-- **`u_v` is affine in the row of `v`.** -/
theorem pa_add_of_row (σ : ℝ → ℝ) (θ ξ : (layered d wb).Param) (x : ℝ) (v : LayeredVertex d)
    (hξ : ∀ i, tgt i ≠ v → ξ i = 0) :
    pa σ (θ + ξ) x v = pa σ θ x v
      + (∑ a, Graph.weight ξ a v * (layered d wb).act σ θ (fun _ => x) a + Graph.bias ξ v) := by
  have hact : ∀ a, (layered d wb).adj a v →
      (layered d wb).act σ (θ + ξ) (fun _ => x) a = (layered d wb).act σ θ (fun _ => x) a := by
    intro a hav
    have hlt : a.1.val < v.1.val := by
      have : a.1.val + 1 = v.1.val := hav
      omega
    unfold Graph.act
    split_ifs with hin
    · rfl
    · refine congrArg σ (pa_congr σ x a fun i hi => ?_)
      have hne := tgt_ne_of_inNet hlt.le (fun e => by rw [e] at hlt; omega) hi
      simp [hξ i hne]
  unfold pa
  rw [Graph.pre_eq, Graph.pre_eq, bias_add]
  have e : ∀ a, Graph.weight (θ + ξ) a v * (layered d wb).act σ (θ + ξ) (fun _ => x) a
      = Graph.weight θ a v * (layered d wb).act σ θ (fun _ => x) a
        + Graph.weight ξ a v * (layered d wb).act σ θ (fun _ => x) a := by
    intro a
    by_cases hav : (layered d wb).adj a v
    · rw [weight_add, hact a hav]
      ring
    · simp [Graph.weight_of_not_adj _ hav]
  simp only [e, Finset.sum_add_distrib]
  ring

/-- The index of the bias of `v`. -/
def biasI {v : LayeredVertex d} (hb : (layered d wb).biased v) : (layered d wb).Index :=
  Sum.inr ⟨v, hb⟩

theorem tgt_biasI {v : LayeredVertex d} (hb : (layered d wb).biased v) : tgt (biasI hb) = v :=
  rfl

/-- **Shifting the bias of `v` by `β` shifts `u_v` by `β`.** -/
theorem pa_add_bias (σ : ℝ → ℝ) (θ : (layered d wb).Param) (x : ℝ) {v : LayeredVertex d}
    (hb : (layered d wb).biased v) (β : ℝ) :
    pa σ (θ + EuclideanSpace.single (biasI hb) β) x v = pa σ θ x v + β := by
  rw [pa_add_of_row σ θ _ x v fun i hi => by
    have : i ≠ biasI hb := fun e => hi (e ▸ tgt_biasI hb)
    simp [this]]
  have hw : ∀ a, Graph.weight (EuclideanSpace.single (biasI hb) β : (layered d wb).Param) a v
      = 0 := by
    intro a
    unfold Graph.weight
    split_ifs <;> simp [biasI]
  have hbias : Graph.bias (EuclideanSpace.single (biasI hb) β : (layered d wb).Param) v = β := by
    unfold Graph.bias
    simp [hb, biasI]
  simp [hw, hbias]

/-- The index of the edge `a → v`. -/
def edgeI {a v : LayeredVertex d} (hav : (layered d wb).adj a v) : (layered d wb).Index :=
  Sum.inl ⟨(a, v), hav⟩

theorem tgt_edgeI {a v : LayeredVertex d} (hav : (layered d wb).adj a v) : tgt (edgeI hav) = v :=
  rfl

/-- **Shifting the weight of `a → v` by `δ` adds `δ a_a` to `u_v`.** -/
theorem pa_add_edge (σ : ℝ → ℝ) (θ : (layered d wb).Param) (x : ℝ) {a v : LayeredVertex d}
    (hav : (layered d wb).adj a v) (δ : ℝ) :
    pa σ (θ + EuclideanSpace.single (edgeI hav) δ) x v
      = pa σ θ x v + δ * (layered d wb).act σ θ (fun _ => x) a := by
  rw [pa_add_of_row σ θ _ x v fun i hi => by
    have : i ≠ edgeI hav := fun e => hi (e ▸ tgt_edgeI hav)
    simp [this]]
  have hw : ∀ a', Graph.weight (EuclideanSpace.single (edgeI hav) δ : (layered d wb).Param) a' v
      = if a' = a then δ else 0 := by
    intro a'
    unfold Graph.weight
    split_ifs with h1 h2 h2
    · subst h2; simp [edgeI]
    · have : (Sum.inl ⟨(a', v), h1⟩ : (layered d wb).Index) ≠ edgeI hav := by
        intro e
        simp only [edgeI, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true] at e
        exact h2 e
      simp [this]
    · subst h2; exact absurd hav h1
    · rfl
  have hbias : Graph.bias (EuclideanSpace.single (edgeI hav) δ : (layered d wb).Param) v = 0 := by
    unfold Graph.bias
    split_ifs <;> simp [edgeI]
  simp only [hw, hbias, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-! ### `∂_b` commutes with `F^x` -/

/-- **`∇_θ u_v(x)` does not depend on the bias of `v`.** -/
theorem gradient_pa_add_bias (σ : ℝ → ℝ) (θ : (layered d wb).Param) (x : ℝ)
    {v : LayeredVertex d} (hb : (layered d wb).biased v) (β : ℝ) :
    ∇ (fun ζ => pa σ ζ x v) (θ + EuclideanSpace.single (biasI hb) β)
      = ∇ (fun ζ => pa σ ζ x v) θ := by
  have e : (fun ζ => pa σ (ζ + EuclideanSpace.single (biasI hb) β) x v)
      = fun ζ => pa σ ζ x v + β := funext fun ζ => pa_add_bias σ ζ x hb β
  have hf : fderiv ℝ (fun ζ => pa σ ζ x v) (θ + EuclideanSpace.single (biasI hb) β)
      = fderiv ℝ (fun ζ => pa σ ζ x v) θ := by
    rw [← fderiv_comp_add_right (f := fun ζ => pa σ ζ x v), e, fderiv_add_const]
  unfold gradient
  rw [hf]

/-- **Derivatives in a direction along which a field is constant commute with the field.** -/
theorem fderiv_comm_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {O : Set E} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O) {θ : E} (hθ : θ ∈ O)
    {V : E → E} (hVd : DifferentiableAt ℝ V θ) (e : E) (hconst : ∀ s : ℝ, V (θ + s • e) = V θ) :
    fderiv ℝ (fun ζ => fderiv ℝ φ ζ e) θ (V θ) = fderiv ℝ (fun ζ => fderiv ℝ φ ζ (V ζ)) θ e := by
  have hφθ : ContDiffAt ℝ ∞ φ θ := hφ.contDiffAt (hO.mem_nhds hθ)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) θ :=
    ((hφ.fderiv_of_isOpen hO (m := ∞) le_rfl).contDiffAt (hO.mem_nhds hθ)).differentiableAt
      (by simp)
  have hVe : fderiv ℝ V θ e = 0 := by
    have hl : HasDerivAt (fun s : ℝ => θ + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    have hVd' : HasFDerivAt V (fderiv ℝ V θ) (θ + (0 : ℝ) • e) := by
      simpa using hVd.hasFDerivAt
    have h1 := hVd'.comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (V ∘ fun s : ℝ => θ + s • e) 0 0 := by
      have : (V ∘ fun s : ℝ => θ + s • e) = fun _ => V θ := funext fun s => hconst s
      rw [this]
      exact hasDerivAt_const _ _
    exact h1.unique h2
  have hL : HasFDerivAt (fun ζ => fderiv ℝ φ ζ e)
      ((fderiv ℝ φ θ).comp (0 : E →L[ℝ] E) + (fderiv ℝ (fderiv ℝ φ) θ).flip e) θ :=
    hdφ.hasFDerivAt.clm_apply (hasFDerivAt_const e θ)
  have hR : HasFDerivAt (fun ζ => fderiv ℝ φ ζ (V ζ))
      ((fderiv ℝ φ θ).comp (fderiv ℝ V θ) + (fderiv ℝ (fderiv ℝ φ) θ).flip (V θ)) θ :=
    hdφ.hasFDerivAt.clm_apply hVd.hasFDerivAt
  rw [hL.fderiv, hR.fderiv]
  simp
  rw [hVe, map_zero, zero_add]
  exact (hφθ.isSymmSndFDerivAt (by simp)) _ _

/-- **`∂_b` commutes with `F^x`**: if `F^x φ = T(u)` on an open set, then
`F^x ∂_b φ = T'(u)` there. -/
theorem exact_deriv_bias {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {v : LayeredVertex d}
    (hb : (layered d wb).biased v) {O : Set (layered d wb).Param} (hO : IsOpen O)
    {φ : (layered d wb).Param → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) {T : ℝ[X]}
    (hid : ∀ θ ∈ O, ∀ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) = T.eval (pa σ θ x v)) :
    ContDiffOn ℝ ∞ (fun θ => fderiv ℝ φ θ (EuclideanSpace.single (biasI hb) 1)) O ∧
      ∀ θ ∈ O, ∀ x, fderiv ℝ (fun θ => fderiv ℝ φ θ (EuclideanSpace.single (biasI hb) 1)) θ
        (∇ (fun θ' => pa σ θ' x v) θ) = (derivative T).eval (pa σ θ x v) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  refine ⟨(hφ.fderiv_of_isOpen hO (m := ∞) le_rfl).clm_apply contDiffOn_const,
    fun θ hθ x => ?_⟩
  set eb : (layered d wb).Param := EuclideanSpace.single (biasI hb) 1
  set V := fun ζ => ∇ (fun ζ' => pa σ ζ' x v) ζ
  have hV : ContDiff ℝ ∞ V :=
    contDiff_gradient_of_contDiff (Graph.contDiff_pre hσ.contDiff (fun _ => x) _)
  have hconst : ∀ s : ℝ, V (θ + s • eb) = V θ := by
    intro s
    have : s • eb = EuclideanSpace.single (biasI hb) s := by
      ext j
      by_cases hj : j = biasI hb
      · subst hj; simp [eb]
      · simp [eb, hj]
    simp only [V, this]
    exact gradient_pa_add_bias σ θ x hb s
  rw [fderiv_comm_of_invariant hO hφ hθ (hV.differentiable (by simp) θ) eb hconst]
  have hev : (fun ζ => fderiv ℝ φ ζ (V ζ)) =ᶠ[𝓝 θ] fun ζ => T.eval (pa σ ζ x v) :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hθ) fun ζ hζ => hid ζ hζ x
  rw [hev.fderiv_eq]
  have hpa : HasFDerivAt (fun ζ => pa σ ζ x v) (fderiv ℝ (fun ζ => pa σ ζ x v) θ) θ :=
    ((Graph.contDiff_pre hσ.contDiff (fun _ => x) v).differentiable (by simp) θ).hasFDerivAt
  have hc := (T.hasDerivAt (pa σ θ x v)).comp_hasFDerivAt θ hpa
  rw [show (fun ζ => T.eval (pa σ ζ x v)) = ((fun z => T.eval z) ∘ fun ζ => pa σ ζ x v) from rfl,
    hc.fderiv]
  have h1 : fderiv ℝ (fun ζ => pa σ ζ x v) θ eb = 1 :=
    fderiv_pa_single_bias hσd θ x ⟨v, hb⟩
  simp [h1]

/-- **`F^x ∂_b^j φ = T^{(j)}(u)`.** -/
theorem exact_iterate_deriv_bias {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {v : LayeredVertex d}
    (hb : (layered d wb).biased v) {O : Set (layered d wb).Param} (hO : IsOpen O)
    {φ : (layered d wb).Param → ℝ} (hφ : ContDiffOn ℝ ∞ φ O) {T : ℝ[X]}
    (hid : ∀ θ ∈ O, ∀ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) = T.eval (pa σ θ x v))
    (n : ℕ) : ∃ ψ : (layered d wb).Param → ℝ, ContDiffOn ℝ ∞ ψ O ∧ ∀ θ ∈ O, ∀ x,
      fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ) = (derivative^[n] T).eval (pa σ θ x v) := by
  induction n with
  | zero => exact ⟨φ, hφ, hid⟩
  | succ n ih =>
    obtain ⟨ψ, hψ, hψid⟩ := ih
    obtain ⟨h1, h2⟩ := exact_deriv_bias hσ hb hO hψ hψid
    refine ⟨_, h1, fun θ hθ x => ?_⟩
    rw [h2 θ hθ x, Function.iterate_succ_apply']

/-! ### `R` is a polynomial -/

/-- A continuous nonconstant function on `ℝ` takes infinitely many values. -/
theorem range_infinite_of_nonconst {g : ℝ → ℝ} (hg : Continuous g) (hnc : ∃ x x', g x ≠ g x') :
    (range g).Infinite := by
  obtain ⟨x, x', hxx⟩ := hnc
  have hsub : Icc (min (g x) (g x')) (max (g x) (g x')) ⊆ range g := by
    intro z hz
    rcases le_total (g x) (g x') with hl | hl
    · exact intermediate_value_univ x x' hg (by simpa [hl] using hz)
    · exact intermediate_value_univ x' x hg (by simpa [hl] using hz)
  have hlt : min (g x) (g x') < max (g x) (g x') := by
    rcases lt_or_gt_of_ne hxx with hl | hl
    · simp [hl, hl.le]
    · simp [hl, hl.le]
  exact (Icc_infinite hlt).mono hsub

/-- **Clearing the denominator of a polynomial quotient.** If `P₁(u) F^x φ = (P₁ T)(u)` and
`u` is not constant in `x`, then `F^x φ = T(u)`. -/
theorem fderiv_gradient_eq_of_mul {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {P₁ : ℝ[X]}
    (hP₁ : P₁ ≠ 0) (T : ℝ[X]) (φ : (layered d wb).Param → ℝ) (θ : (layered d wb).Param)
    (v : LayeredVertex d) (hnc : ∃ x x', pa σ θ x v ≠ pa σ θ x' v)
    (hid : ∀ x, P₁.eval (pa σ θ x v) * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = (P₁ * T).eval (pa σ θ x v)) (x : ℝ) :
    fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) = T.eval (pa σ θ x v) := by
  set f : ℝ → ℝ := fun x => fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) - T.eval (pa σ θ x v)
  have hfa : AnalyticOnNhd ℝ f univ := fun x _ =>
    (analyticAt_fderiv_gradient_pa hσ φ θ v x).sub
      ((AnalyticOnNhd.eval_polynomial T _ (mem_univ _)).comp (analyticAt_pa_input hσ θ v x))
  have hpa : AnalyticOnNhd ℝ (fun x => P₁.eval (pa σ θ x v)) univ := fun x _ =>
    (AnalyticOnNhd.eval_polynomial P₁ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ v x)
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hP₁
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ v x).continuousAt) hnc
  have hdense := dense_ne_zero hpa hx₀
  have hsub : {x | P₁.eval (pa σ θ x v) ≠ 0} ⊆ {x | f x = 0} := by
    intro y hy
    have h1 := hid y
    rw [eval_mul] at h1
    have h2 : P₁.eval (pa σ θ y v) * f y = 0 := by
      simp only [f, mul_sub, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left hy
  have hcl : IsClosed {x | f x = 0} :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun x => (hfa x (mem_univ x)).continuousAt)
      continuous_const
  have := hcl.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact sub_eq_zero.mp (this (mem_univ x))

/-- **`R` is a polynomial**: if `P₂/P₁` is exact at a biased neuron `v` of the layer `m + 1`
(with the denominator cleared), then `P₂ = P₁ T` for a polynomial `T`, and `F^x φ = T(u)` on a
nonempty open set of parameters at which `u_v` is not constant in `x`. -/
theorem exactCl_poly {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm1 : m + 1 < h + 1) (l : Fin (d ⟨m + 1, hm1⟩))
    (hb : (layered d wb).biased ⟨⟨m + 1, hm1⟩, l⟩) {P₁ P₂ : ℝ[X]} (hP₁ : P₁ ≠ 0)
    (hex : ExactCl wb σ ⟨⟨m + 1, hm1⟩, l⟩ P₁ P₂) :
    ∃ T : ℝ[X], P₂ = P₁ * T ∧ ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧
      (∀ θ ∈ O, ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, l⟩) ∧
      ∃ φ : (layered d wb).Param → ℝ, ContDiffOn ℝ ∞ φ O ∧ ∀ θ ∈ O, ∀ x,
        fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ)
          = T.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  obtain ⟨O, hO, hOne, φ, hφ, hid⟩ := hex
  set v : LayeredVertex d := ⟨⟨m + 1, hm1⟩, l⟩ with hv
  set O' := O ∩ {θ | ∃ x x', pa σ θ x v ≠ pa σ θ x' v} with hO'
  have hO'o : IsOpen O' := hO.inter (isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id v)
  obtain ⟨θ₀, hθ₀O, hθ₀nc⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1
    l (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  -- the shifted biases
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO θ₀ hθ₀O
  have hshift : ∀ β ∈ Ioo (-ε) ε, θ₀ + EuclideanSpace.single (biasI hb) β ∈ O := by
    intro β hβ
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_lt]
    exact hβ
  have hT : P₁ ∣ P₂ := by
    refine dvd_of_shift_mem (W := lowSpace σ θ₀ m (by omega)) hP₁ (g := fun x => pa σ θ₀ x v)
      (range_infinite_of_nonconst (continuous_iff_continuousAt.mpr fun x =>
        (analyticAt_pa_input hσ θ₀ v x).continuousAt) hθ₀nc)
      (Ioo_infinite (show -ε < ε by linarith))
      fun β hβ => ⟨_, fderiv_mem_lowSpace hσd hd hm1 l (θ := θ₀)
        (θ' := θ₀ + EuclideanSpace.single (biasI hb) β) (fun i hi => ?_)
        (∇ φ (θ₀ + EuclideanSpace.single (biasI hb) β)), fun x => ?_⟩
    · have : i ≠ biasI hb := by
        intro e
        rw [e, tgt_biasI] at hi
        simp [hv] at hi
      simp [this]
    · have := hid _ (hshift β hβ) x
      rw [pa_add_bias, fderiv_gradient_comm] at this
      exact this
  obtain ⟨T, hT⟩ := hT
  refine ⟨T, hT, O', hO'o, ⟨θ₀, hθ₀O, hθ₀nc⟩, fun θ hθ => hθ.2, φ, hφ.mono inter_subset_left,
    fun θ hθ x => fderiv_gradient_eq_of_mul hσ hP₁ T φ θ v hθ.2 (fun y => ?_) x⟩
  rw [← hT]
  exact hid θ hθ.1 y

end NonPoly

end ConservationLaws
