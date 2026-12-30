/-
Lemma `na-lem:lift` (Lifting) of the subsection on the laws of nonpolynomial activations
(`appendix/c-no-laws.tex`), second case `R ∈ 𝒯`, for the neurons `u_1, …, u_d` of a layer `k ≥ 1`
of a layered network with scalar input.

Here `R(z) = α + γ z`, with `α = 0` in a network without biases. The function of the row of `u_i`
given by equation `na-eq:trivial` is `φ_i = α b_i + γ (t_i + ½ b_i²)`, `t_i = ½ ‖ω_i‖²`; without
biases it is `γ t_i`.

* `fderiv_phiT_gradient`: `F_i^x φ_i = R(u_i(x))`.
* `fderiv_phiT_eq_zero`: `φ_i` depends only on the row of `u_i`; in particular `F_j^x φ_i = 0`
  for `j ≠ i`.
* `lift_fun_of_trivial`: the second case of the lemma: near every point, `Φ` is a function of
  `n_1 - φ_1, …, n_d - φ_d`.
-/
import ConservationLaws.NonPoly.LiftNet
import ConservationLaws.NonPoly.Exact

namespace ConservationLaws

namespace Appendix

namespace DilLiftT

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial LiftTL NonPoly ContinuousLinearMap

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The function `α b + γ (t + ½ b²)` of the row of the neuron `v` (equation `na-eq:trivial`). -/
noncomputable def phiT (α γ : ℝ) (v : LayeredVertex d) (θ : (layered d wb).Param) : ℝ :=
  α * Graph.bias θ v + γ * (tw θ v + (1 / 2) * Graph.bias θ v ^ 2)

theorem contDiff_phiT (α γ : ℝ) (v : LayeredVertex d) :
    ContDiff ℝ ∞ (phiT (wb := wb) α γ v) := by
  unfold phiT
  exact (contDiff_const.mul (Graph.contDiff_bias v)).add (contDiff_const.mul
    ((contDiff_tw v).add (contDiff_const.mul ((Graph.contDiff_bias v).pow 2))))

theorem fderiv_phiT_apply (α γ : ℝ) (v : LayeredVertex d) (θ ξ : (layered d wb).Param) :
    fderiv ℝ (phiT α γ v) θ ξ = α * Graph.bias ξ v
      + γ * (∑ a, Graph.weight θ a v * Graph.weight ξ a v + Graph.bias θ v * Graph.bias ξ v) := by
  have hb := Graph.hasFDerivAt_bias (G := layered d wb) v θ
  have h1 : HasFDerivAt (phiT (wb := wb) α γ v)
      (α • (Graph.biasL v : (layered d wb).Param →L[ℝ] ℝ)
        + γ • ((∑ a, Graph.weight θ a v • (Graph.weightL a v :
          (layered d wb).Param →L[ℝ] ℝ)) + (1 / 2 : ℝ) • ((2 * Graph.bias θ v) •
            (Graph.biasL v : (layered d wb).Param →L[ℝ] ℝ)))) θ := by
    refine (hb.const_mul α).add (((hasFDerivAt_tw θ v).add ?_).const_mul γ)
    have := (hb.pow 2).const_mul (1 / 2 : ℝ)
    simpa [pow_one] using this
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, sum_apply, Graph.biasL_apply,
    Graph.weightL_apply]
  ring

/-- **`F^x φ = R(u(x))`** for `R(z) = α + γ z` at a neuron of a layer `≥ 1`, with `α = 0` if
the network has no biases. -/
theorem fderiv_phiT_gradient {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    {α : ℝ} (γ : ℝ) (hα : ¬ wb → α = 0) {v : LayeredVertex d} (hv : 0 < v.1.val)
    (θ : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ (phiT α γ v) θ (∇ (fun θ' => pa σ θ' x v) θ) = α + γ * pa σ θ x v := by
  rw [fderiv_phiT_apply, bias_gradient_pa hσ]
  have e1 := fderiv_tw_gradient hσ θ x v
  rw [(hasFDerivAt_tw θ v).fderiv] at e1
  simp only [sum_apply, smul_apply, smul_eq_mul, Graph.weightL_apply] at e1
  rw [e1]
  by_cases hb : (layered d wb).biased v
  · rw [ite_eq_left hb]
    ring
  · have hw : ¬ wb := fun hw => hb ((biased_iff hd hv).mpr hw)
    rw [ite_eq_right hb, Graph.bias_of_not_biased θ hb, hα hw]
    ring

/-- **`φ` depends only on the row of `v`**: its derivative vanishes in every direction which
vanishes on the coordinates of this row. -/
theorem fderiv_phiT_eq_zero (α γ : ℝ) (v : LayeredVertex d) (θ ξ : (layered d wb).Param)
    (hξ : ∀ i, tgt i = v → ξ i = 0) : fderiv ℝ (phiT α γ v) θ ξ = 0 := by
  have hw : ∀ a, Graph.weight ξ a v = 0 := by
    intro a
    by_cases hav : (layered d wb).adj a v
    · rw [weight_eq_apply ξ ⟨(a, v), hav⟩]
      exact hξ _ rfl
    · exact Graph.weight_of_not_adj ξ hav
  have hb : Graph.bias ξ v = 0 := by
    by_cases hbv : (layered d wb).biased v
    · rw [bias_eq_apply ξ ⟨v, hbv⟩]
      exact hξ _ rfl
    · exact Graph.bias_of_not_biased ξ hbv
  simp [fderiv_phiT_apply, hw, hb]

/-- The gradient of `u_w(x)` vanishes on the row of another neuron `v` of the same layer. -/
theorem gradient_pa_row_eq_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : ℝ) {v w : LayeredVertex d} (hvw : v ≠ w) (hl : v.1 = w.1) (i : (layered d wb).Index)
    (hi : tgt i = v) : (∇ (fun θ' => pa σ θ' x w) θ) i = 0 := by
  rw [← fderiv_single_eq]
  refine fderiv_pa_eq_zero_of_notMem hσ θ _ x w fun j hj => ?_
  have hji : j ≠ i := by
    rintro rfl
    rcases hj with hj | hj
    · rw [hi, hl] at hj
      exact lt_irrefl _ hj
    · exact hvw (hi.symm.trans hj)
  simp [hji]

/-- The vector `(φ_1, …, φ_d)` of the functions of the rows of the layer `k`. -/
noncomputable def phiVec (α γ : ℝ) {m : ℕ} (hm : m + 1 < h + 1) (θ : (layered d wb).Param) :
    EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) :=
  ∑ i, phiT α γ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d) θ • EuclideanSpace.single i 1

theorem phiVec_apply (α γ : ℝ) {m : ℕ} (hm : m + 1 < h + 1) (θ : (layered d wb).Param)
    (i : Fin (d ⟨m + 1, hm⟩)) :
    phiVec α γ hm θ i = phiT α γ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d) θ := by
  simp [phiVec, Pi.single_apply]

theorem hasFDerivAt_phiVec (α γ : ℝ) {m : ℕ} (hm : m + 1 < h + 1) (θ : (layered d wb).Param) :
    HasFDerivAt (phiVec (d := d) (wb := wb) α γ hm)
      (∑ i, (fderiv ℝ (phiT α γ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d)) θ).smulRight
        (EuclideanSpace.single i (1 : ℝ))) θ := by
  unfold phiVec
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (((contDiff_phiT α γ _).differentiable (by simp)) θ).hasFDerivAt.smul_const _

/-- **Lemma `na-lem:lift`, second case.** Suppose that the scalar networks ending at the
neurons `u_1, …, u_d` of layer `k = m + 1` have only constant laws, and let `R(z) = α + γ z` lie in
`𝒯` (`α = 0` without biases). Let `φ_i = α b_i + γ (t_i + ½ b_i²)` be the function of the row `i`
with `F_i^x φ_i = R(u_i(x))` given by `na-eq:trivial`. Let `Φ(θ', n)` be a `C¹` function on an open
set, independent of the parameters above layer `k`, with `F_i^x Φ = -R(u_i(x)) ∂_{n_i} Φ` for all
`i` and `x` (equation `na-eq:lift`). Then near every point `Φ` is a function of
`n - φ = (n_1 - φ_1, …, n_d - φ_d)`. -/
theorem lift_fun_of_trivial {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1)
    (hlaw : ∀ i, NoLawAt wb σ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d))
    {α : ℝ} (γ : ℝ) (hα : ¬ wb → α = 0)
    {W : Set ((layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)))} (hW : IsOpen W)
    {Φ : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ W)
    (hhigh : ∀ p ∈ W, ∀ j, ¬ Low (m + 1) j → fderiv ℝ Φ p (EuclideanSpace.single j 1, 0) = 0)
    (hann : ∀ p ∈ W, ∀ i x,
      fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = -((α + γ * pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) * fderiv ℝ Φ p (0, EuclideanSpace.single i 1))) :
    ∀ p ∈ W, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      q.2 - phiVec α γ hm q.1 = q'.2 - phiVec α γ hm q'.1 → Φ q = Φ q' := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set P₂ : ℝ[X] := C α + C γ * X with hP₂
  have hP₂e : ∀ z, P₂.eval z = α + γ * z := fun z => by simp [hP₂]
  have hlawX := onlyConstLaws_liftField hσ hc hd hd0 hm (P₁ := 1) one_ne_zero hlaw
  have hannT : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p
      (transLift (liftField σ 1 ⟨m + 1, hm⟩) (liftVert σ P₂ ⟨m + 1, hm⟩) k p) = 0 := by
    rintro p hp (⟨i, x⟩ | ⟨j, hj⟩)
    · simp only [transLift, liftField, liftVert]
      rw [fderiv_prod_smul, hann p hp i x, hP₂e, eval_one]
      ring
    · exact hhigh p hp j hj
  have hψd : ∀ θ ξ, fderiv ℝ (phiVec (d := d) (wb := wb) α γ hm) θ ξ
      = ∑ i, fderiv ℝ (phiT α γ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d)) θ ξ
        • EuclideanSpace.single i (1 : ℝ) := by
    intro θ ξ
    rw [(hasFDerivAt_phiVec α γ hm θ).fderiv]
    simp [sum_apply, smulRight_apply]
  have hψX : ∀ b ∈ (univ : Set (layered d wb).Param), ∀ k,
      fderiv ℝ (phiVec α γ hm) b (liftField σ 1 ⟨m + 1, hm⟩ k b)
        = liftVert σ P₂ ⟨m + 1, hm⟩ k b := by
    rintro θ - (⟨i, x⟩ | ⟨j, hj⟩)
    · simp only [liftField, liftVert, eval_one, one_smul]
      rw [hψd, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji => by
        rw [fderiv_phiT_eq_zero α γ _ θ _ fun l hl => gradient_pa_row_eq_zero hσd θ x
          (fun he => hji (eq_of_heq (Sigma.mk.inj_iff.mp he).2)) rfl l hl, zero_smul]]
      rw [fderiv_phiT_gradient hσd hd γ hα (by simp) θ x, hP₂e]
    · simp only [liftField, liftVert]
      rw [hψd]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [fderiv_phiT_eq_zero α γ _ θ _ fun l hl => ?_, zero_smul]
      have hlj : l ≠ j := by
        rintro rfl
        exact hj (by rw [Low, hl])
      simp [hlj]
  have hψs : ContDiff ℝ ∞ (phiVec (d := d) (wb := wb) α γ hm) := by
    unfold phiVec
    exact ContDiff.sum fun i _ => (contDiff_phiT α γ _).smul contDiff_const
  have hψc : Continuous (phiVec (d := d) (wb := wb) α γ hm) := hψs.continuous
  have hψ1 : ContDiffOn ℝ 1 (phiVec (d := d) (wb := wb) α γ hm) univ :=
    (hψs.of_le (by simp)).contDiffOn
  intro p hp
  set Λ₀ := p.2 - phiVec α γ hm p.1
  let G : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) →
      (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) :=
    fun q => (q.1, q.2 + phiVec α γ hm q.1)
  have hG : Continuous G := continuous_fst.prodMk (continuous_snd.add (hψc.comp continuous_fst))
  have hGp : G (p.1, Λ₀) = p := by
    simp only [G, Λ₀, sub_add_cancel]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hG) (p.1, Λ₀) (by
    show G (p.1, Λ₀) ∈ W
    rw [hGp]
    exact hp)
  rw [← ball_prod_same] at hball
  let U := {q : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) |
    q.1 ∈ Metric.ball p.1 r ∧ q.2 - phiVec α γ hm q.1 ∈ Metric.ball Λ₀ r}
  have hUo : IsOpen U :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      (Metric.isOpen_ball.preimage (continuous_snd.sub (hψc.comp continuous_fst)))
  have hpU : p ∈ U := ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  refine ⟨U, hUo.mem_nhds hpU, fun q hq q' hq' hqq' => ?_⟩
  set Λ := q.2 - phiVec α γ hm q.1
  have hBW : ∀ b ∈ Metric.ball p.1 r, (b, Λ + phiVec α γ hm b) ∈ W := fun b hb =>
    hball (Set.mk_mem_prod hb hq.2)
  have key := lift_eq_of_primitive hlawX hψ1 isOpen_univ hψX hW hΦ hannT (subset_univ _)
    Metric.isOpen_ball (convex_ball p.1 r).isPreconnected Λ hBW hq.1 hq'.1
  have e1 : (q.1, Λ + phiVec α γ hm q.1) = q := by
    simp only [Λ, sub_add_cancel]
  have e2 : (q'.1, Λ + phiVec α γ hm q'.1) = q' := by
    simp only [Λ, hqq', sub_add_cancel]
  rw [e1, e2] at key
  exact key

end DilLiftT

end Appendix

end ConservationLaws
