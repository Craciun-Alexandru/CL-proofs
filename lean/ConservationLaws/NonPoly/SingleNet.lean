/-
Lemma `na-lem:single` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`) in a layered
network with scalar input, for the scalar network ending at a neuron `v` of the layer `m + 2`
whose layer `m + 1` consists of one neuron `v'`.

* `not_exactAt_sq` (**part (a)**): with biases, if the network ending at `v` has only constant
  laws (`NoLawAt True σ v`), then `z²` is not exact at `v`.
  `not_exactAt_quadratic`: the same for `c₂ z² + c₁ z + c₀` with `c₂ ≠ 0`, the form in which the
  case "`R ∉ 𝒯` with biases" of the main proof arrives at `R^{(r-2)}`.
* `exactAt_laurent_odd` (**part (b), first assertion**): without biases, if `(A, B)` is exact at
  `v`, where `A` and `B` are Laurent polynomials `∑_{e ∈ S} a_e z^e`, `∑_{e ∈ S} b_e z^e` (on
  `z ≠ 0`) with `b_{-1} = 0`, then every exponent with `a_e ≠ 0` or `b_e ≠ 0` is positive and odd.
  This part uses no hypothesis on laws. The Laurent form of `A` and `B` is a hypothesis here; in
  the paper it comes from `na-eq:cn`.

The proofs are those of the paper: the change of coordinates `x(y, θ')` and the claim are
`single_core` (`SingleCore.lean`), the exponent step is `of_iteratedDeriv_mem_span`
(`TPow.lean`).

In part (a), `∂_b φ` is computed as in the paper: `∂_b` commutes with `F^x`
(`fderiv_bias_comm`), so `F^x (∂_b φ - ω² - b²) = 0`, and the hypothesis `NoLawAt` gives
`∂_b φ = ω² + b² + κ` on the slice of parameters which agree with a generic point outside the
network ending at `v'` and the edge `v' → v` (`eq_of_fderiv_single_eq_zero`). Part (a) uses only
the hypothesis "only constant laws" at `v`.
-/
import ConservationLaws.NonPoly.SingleCore
import ConservationLaws.NonPoly.TPow
import ConservationLaws.Dilation.Points

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

section bias

variable (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1) (j : Fin (d ⟨m + 2, hk⟩))

/-- The coordinate of the bias of `v`, in a network with biases. -/
def biasIdx : (layered d True).Index :=
  Sum.inr ⟨topV hk j, (biased_iff hd (v := topV hk j) (by simp [topV])).mpr trivial⟩

theorem bias_eq_biasIdx (θ : (layered d True).Param) :
    Graph.bias θ (topV hk j) = θ (biasIdx hd hk j) :=
  bias_eq_apply θ ⟨topV hk j, _⟩

theorem biasIdx_not_inNet : ¬ InNet (lowV hd hk) (biasIdx hd hk j) :=
  not_inNet_lowV_of_tgt hd hk j rfl

theorem biasIdx_ne_edgeIdx : biasIdx hd hk j ≠ edgeIdx hd hk j := by
  simp [biasIdx, edgeIdx]

include hd in
/-- `F^x (t + b² / 2) = u(x)` (equation `na-eq:trivial`, with biases). -/
theorem fderiv_trivial_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d True).Param)
    (x : ℝ) :
    fderiv ℝ (fun θ : (layered d True).Param => tw θ (topV hk j)
        + (1 / 2) * Graph.bias θ (topV hk j) ^ 2) θ (∇ (fun θ' => pa σ θ' x (topV hk j)) θ)
      = pa σ θ x (topV hk j) := by
  have hv : (layered d True).biased (topV hk j) :=
    (biased_iff hd (v := topV hk j) (by simp [topV])).mpr trivial
  have hb := Graph.hasFDerivAt_bias (G := layered d True) (topV hk j) θ
  have hsum := (hasFDerivAt_tw θ (topV hk j)).add ((hb.pow 2).const_mul (1 / 2 : ℝ))
  rw [show (fun θ : (layered d True).Param => tw θ (topV hk j)
      + (1 / 2) * Graph.bias θ (topV hk j) ^ 2) = (fun θ' => tw θ' (topV hk j))
      + fun y => 1 / 2 * Graph.bias y (topV hk j) ^ 2 from rfl, hsum.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← (hasFDerivAt_tw θ _).fderiv, fderiv_tw_gradient hσ]
  simp [bias_gradient_pa hσ, hv]

end bias

section aux

/-- **Constancy on a slice.** If the derivatives of `ψ` along the coordinates `i` with `P i`
vanish on a ball, then `ψ` is constant on the points of the ball whose other coordinates are
those of the center. -/
theorem eq_of_fderiv_single_eq_zero {ψ : (layered d wb).Param → ℝ} {θ₀ : (layered d wb).Param}
    {R : ℝ} (hψ : DifferentiableOn ℝ ψ (ball θ₀ R)) (P : (layered d wb).Index → Prop)
    (h0 : ∀ θ ∈ ball θ₀ R, ∀ i, P i → fderiv ℝ ψ θ (EuclideanSpace.single i 1) = 0)
    {θ : (layered d wb).Param} (hθ : θ ∈ ball θ₀ R) (hsl : ∀ i, ¬ P i → θ i = θ₀ i) :
    ψ θ = ψ θ₀ := by
  set η := θ - θ₀ with hη
  have hdir : ∀ ζ ∈ ball θ₀ R, fderiv ℝ ψ ζ η = 0 := by
    intro ζ hζ
    have e : η = ∑ i, η i • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr η]
      simp
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hi : P i
    · rw [h0 ζ hζ i hi, mul_zero]
    · have : η i = 0 := by simp [hη, hsl i hi]
      rw [this, zero_mul]
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, θ₀ + s • η ∈ ball θ₀ R := by
    intro s hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have : ‖η‖ < R := by rw [hη, ← dist_eq_norm]; exact mem_ball.mp hθ
    calc s * ‖η‖ ≤ 1 * ‖η‖ := by gcongr; exact hs.2
      _ < R := by rw [one_mul]; exact this
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ψ (θ₀ + s • η)) 0 s := by
    intro s hs
    have hd : HasFDerivAt ψ (fderiv ℝ ψ (θ₀ + s • η)) (θ₀ + s • η) :=
      (hψ.differentiableAt (isOpen_ball.mem_nhds (hseg s hs))).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => θ₀ + s • η) η s := by
      simpa using ((hasDerivAt_id s).smul_const η).const_add θ₀
    have := hd.comp_hasDerivAt s hl
    rwa [hdir _ (hseg s hs)] at this
  have hc := constant_of_has_deriv_right_zero (f := fun s : ℝ => ψ (θ₀ + s • η))
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simpa [hη] using hc

/-- `(ε √(2 t))^n = (ε √2)^n t^{n/2}` for `t > 0`. -/
theorem zpow_eps_sqrt {ε t : ℝ} (ht : 0 < t) (n : ℤ) :
    (ε * √(2 * t)) ^ n = (ε * √2) ^ n * t ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, mul_zpow, Real.sqrt_eq_rpow t,
    ← Real.rpow_intCast (t ^ (1 / 2 : ℝ)) n, ← Real.rpow_mul ht.le]
  congr 2
  ring

/-- Two points of a connected set of reals which does not contain `0` have the same sign. -/
theorem mul_pos_of_isPreconnected {Y : Set ℝ} (hY : IsPreconnected Y) (h0 : (0 : ℝ) ∉ Y)
    {y₁ y₂ : ℝ} (h₁ : y₁ ∈ Y) (h₂ : y₂ ∈ Y) : 0 < y₁ * y₂ := by
  have hy₁ : y₁ ≠ 0 := fun h' => h0 (h' ▸ h₁)
  have hy₂ : y₂ ≠ 0 := fun h' => h0 (h' ▸ h₂)
  rcases lt_or_gt_of_ne hy₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hy₂ with h2 | h2
  · nlinarith
  · exact absurd (hY.Icc_subset h₁ h₂ ⟨h1.le, h2.le⟩) h0
  · exact absurd (hY.Icc_subset h₂ h₁ ⟨h2.le, h1.le⟩) h0
  · nlinarith

/-- Powers `y ^ g α` with distinct integer exponents are linearly independent on a nonempty open
set of reals of one sign. -/
theorem eq_zero_of_sum_mul_zpow_eq_zero {κ : Type*} [Fintype κ] {g : κ → ℤ}
    (hg : Function.Injective g) (c : κ → ℝ) {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty)
    (hs : U ⊆ Ioi 0 ∨ U ⊆ Iio 0) (h : ∀ y ∈ U, ∑ α, c α * y ^ g α = 0) : c = 0 := by
  have hinj : Set.InjOn (fun α => (g α : ℝ)) (Finset.univ : Finset κ) :=
    fun α _ β _ hab => hg (Int.cast_injective (α := ℝ) hab)
  rcases hs with hs | hs
  · have := Real.eq_zero_of_sum_mul_rpow_eq_zero Finset.univ (fun α => (g α : ℝ)) c hinj hU hs
      hne (fun t ht => by simpa [Real.rpow_intCast] using h t ht)
    funext α
    exact this α (Finset.mem_univ _)
  · have hU' : IsOpen (Neg.neg ⁻¹' U) := hU.preimage continuous_neg
    have hs' : Neg.neg ⁻¹' U ⊆ Ioi 0 := fun t ht => show (0 : ℝ) < t from neg_lt_zero.mp (hs ht)
    have hne' : (Neg.neg ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨-y, by simpa using hy⟩
    have := Real.eq_zero_of_sum_mul_rpow_eq_zero Finset.univ (fun α => (g α : ℝ))
      (fun α => c α * (-1) ^ g α) hinj hU' hs' hne' (fun t ht => by
        rw [← h (-t) ht]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Real.rpow_intCast, neg_eq_neg_one_mul t, mul_zpow]
        ring)
    funext α
    exact (mul_eq_zero.mp (this α (Finset.mem_univ _))).resolve_right
      (zpow_ne_zero _ (by norm_num))

/-- The rows of the inverse of an invertible matrix: a vector `λ` with `λ M = e_{β₀}`. -/
theorem exists_sum_mul_eq_ite {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ)
    (hM : M.det ≠ 0) (β₀ : κ) :
    ∃ lam : κ → ℝ, ∀ β, ∑ α, lam α * M α β = if β = β₀ then 1 else 0 := by
  obtain ⟨lam, hlam⟩ : ∃ lam : κ → ℝ, lam = Matrix.vecMul (Pi.single β₀ 1) M⁻¹ := ⟨_, rfl⟩
  refine ⟨lam, fun β => ?_⟩
  have h : Matrix.vecMul lam M = Pi.single β₀ 1 := by
    rw [hlam, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
      Matrix.vecMul_one]
  have h' := congrFun h β
  simp only [Matrix.vecMul, dotProduct] at h'
  rw [h', Pi.single_apply]

end aux

section single

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)
  (hd1 : d ⟨m + 1, by omega⟩ = 1) (j : Fin (d ⟨m + 2, hk⟩))
include hd1

/-- **`∇_θ u_v(x)` depends only on the parameters of the network ending at `v'` and on `ω`.** -/
theorem gradient_pa_single_congr (hσ : Differentiable ℝ σ) {θ θ' : (layered d wb).Param}
    (hθ : ∀ i, InNet (lowV hd hk) i → θ i = θ' i)
    (hw : Graph.weight θ (lowV hd hk) (topV hk j) = Graph.weight θ' (lowV hd hk) (topV hk j))
    (x : ℝ) :
    ∇ (fun ζ => pa σ ζ x (topV hk j)) θ = ∇ (fun ζ => pa σ ζ x (topV hk j)) θ' := by
  ext i
  rw [← fderiv_single_eq, ← fderiv_single_eq, fderiv_pa_single hd hk hd1 hσ,
    fderiv_pa_single hd hk hd1 hσ, pa_congr σ x _ hθ, fderiv_pa_congr σ x _ hθ, hw]

/-- **`∂_b` commutes with `F^x`**: `F^x (∂_b φ) = ∂_b (F^x φ)`, because `∇_θ u_v(x)` does not
depend on `b`. -/
theorem fderiv_bias_comm (hσ : AnalyticOnNhd ℝ σ univ) {φ : (layered d True).Param → ℝ}
    {O : Set (layered d True).Param} (hO : IsOpen O) (hφ : ContDiffOn ℝ ∞ φ O)
    {θ : (layered d True).Param} (hθ : θ ∈ O) (x : ℝ) :
    fderiv ℝ (fun ζ => fderiv ℝ φ ζ (EuclideanSpace.single (biasIdx hd hk j) 1)) θ
        (∇ (fun ζ => pa σ ζ x (topV hk j)) θ)
      = fderiv ℝ (fun ζ => fderiv ℝ φ ζ (∇ (fun ζ' => pa σ ζ' x (topV hk j)) ζ)) θ
        (EuclideanSpace.single (biasIdx hd hk j) 1) := by
  set eb := EuclideanSpace.single (biasIdx (d := d) hd hk j) (1 : ℝ)
  set V := fun ζ => ∇ (fun ζ' => pa σ ζ' x (topV hk j)) ζ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hφθ : ContDiffAt ℝ ∞ φ θ := hφ.contDiffAt (hO.mem_nhds hθ)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) θ :=
    ((hφ.fderiv_of_isOpen hO (m := ∞) le_rfl).contDiffAt (hO.mem_nhds hθ)).differentiableAt
      (by simp)
  have hV : ContDiff ℝ ∞ V :=
    contDiff_gradient_of_contDiff (Graph.contDiff_pre hσ.contDiff (fun _ => x) _)
  have hVd : DifferentiableAt ℝ V θ := hV.differentiable (by simp) θ
  -- `V` does not move along `eb`
  have hVeb : fderiv ℝ V θ eb = 0 := by
    have hconst : ∀ s : ℝ, V (θ + s • eb) = V θ := by
      intro s
      refine gradient_pa_single_congr hd hk hd1 j hσd (fun i hi => ?_) ?_ x
      · have hne : i ≠ biasIdx hd hk j := fun he => biasIdx_not_inNet hd hk j (he ▸ hi)
        simp [eb, hne]
      · rw [weight_eq_edgeIdx, weight_eq_edgeIdx]
        simp [eb, (biasIdx_ne_edgeIdx hd hk j).symm]
    have hl : HasDerivAt (fun s : ℝ => θ + s • eb) eb 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eb).const_add θ
    have hVd' : HasFDerivAt V (fderiv ℝ V θ) (θ + (0 : ℝ) • eb) := by
      simpa using hVd.hasFDerivAt
    have h1 := hVd'.comp_hasDerivAt (0 : ℝ) hl
    have h2 : HasDerivAt (V ∘ fun s : ℝ => θ + s • eb) 0 0 := by
      have : (V ∘ fun s : ℝ => θ + s • eb) = fun _ => V θ := funext fun s => hconst s
      rw [this]
      exact hasDerivAt_const _ _
    exact h1.unique h2
  have hL : HasFDerivAt (fun ζ => fderiv ℝ φ ζ eb)
      ((fderiv ℝ φ θ).comp (0 : (layered d True).Param →L[ℝ] (layered d True).Param)
        + (fderiv ℝ (fderiv ℝ φ) θ).flip eb) θ :=
    hdφ.hasFDerivAt.clm_apply (hasFDerivAt_const eb θ)
  have hR : HasFDerivAt (fun ζ => fderiv ℝ φ ζ (V ζ))
      ((fderiv ℝ φ θ).comp (fderiv ℝ V θ) + (fderiv ℝ (fderiv ℝ φ) θ).flip (V θ)) θ :=
    hdφ.hasFDerivAt.clm_apply hVd.hasFDerivAt
  rw [hL.fderiv, hR.fderiv]
  simp
  rw [hVeb, map_zero, zero_add]
  exact (hφθ.isSymmSndFDerivAt (by simp)) _ _

include hd in
/-- **Lemma `na-lem:single` (a).** In a network with biases, let the layer `m + 1` consist of one
neuron and let the scalar network ending at the neuron `v` of the layer `m + 2` have only
constant laws. Then `z²` is not exact at `v`. -/
theorem not_exactAt_sq (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (hd0 : d 0 = 1)
    (hlaw : NoLawAt True σ (topV hk j)) :
    ¬ ExactAt True σ (topV hk j) (fun z => z ^ 2) (fun _ => 0) := by
  rintro ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set v := topV (d := d) hk j
  set v' := lowV (d := d) hd hk
  set eb := EuclideanSpace.single (biasIdx (d := d) hd hk j) (1 : ℝ)
  set ψ₂ : (layered d True).Param → ℝ := fun θ => tw θ v + (1 / 2) * Graph.bias θ v ^ 2
  set ψ : (layered d True).Param → ℝ := fun θ => fderiv ℝ φ θ eb - 2 * ψ₂ θ with hψ
  have hψ₂c : ContDiff ℝ ∞ ψ₂ :=
    (contDiff_tw v).add (contDiff_const.mul ((Graph.contDiff_bias v).pow 2))
  have hdφ : ContDiffOn ℝ ∞ (fun θ => fderiv ℝ φ θ eb) O :=
    (hφ.fderiv_of_isOpen hO (m := ∞) le_rfl).clm_apply contDiffOn_const
  have hψc : ContDiffOn ℝ ∞ ψ O := hdφ.sub (contDiffOn_const.mul hψ₂c.contDiffOn)
  -- `F^x ψ = 0`
  have hann : ∀ θ ∈ O, ∀ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
    intro θ hθ
    have hd1θ : DifferentiableAt ℝ (fun θ => fderiv ℝ φ θ eb) θ :=
      (hdφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hθ)
    have hψd : HasFDerivAt ψ (fderiv ℝ (fun θ => fderiv ℝ φ θ eb) θ
        - (2 : ℝ) • fderiv ℝ ψ₂ θ) θ :=
      hd1θ.hasFDerivAt.sub ((hψ₂c.differentiable (by simp) θ).hasFDerivAt.const_mul 2)
    have hJx : ∀ x ∈ J, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
      intro x hx
      rw [hψd.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [fderiv_bias_comm hd hk hd1 j hσ hO hφ hθ x, fderiv_trivial_biased hd hk j hσd θ x]
      have hev : (fun ζ => fderiv ℝ φ ζ (∇ (fun ζ' => pa σ ζ' x v) ζ))
          =ᶠ[𝓝 θ] fun ζ => pa σ ζ x v ^ 2 := by
        filter_upwards [hO.mem_nhds hθ] with ζ hζ
        rw [hid ζ hζ x hx]; ring
      rw [hev.fderiv_eq]
      have hpa : HasFDerivAt (fun ζ => pa σ ζ x v) (fderiv ℝ (fun ζ => pa σ ζ x v) θ) θ :=
        ((Graph.contDiff_pre hσ.contDiff (fun _ => x) v).differentiable (by simp) θ).hasFDerivAt
      rw [(hpa.pow 2).fderiv]
      have h1 : fderiv ℝ (fun ζ => pa σ ζ x v) θ eb = 1 :=
        fderiv_pa_single_bias hσd θ x ⟨v, _⟩
      simp only [smul_apply, smul_eq_mul]
      rw [show (fderiv ℝ (fun ζ => pa σ ζ x v) θ) (EuclideanSpace.single (biasIdx hd hk j) 1) = 1
        from h1]
      simp only [v]
      ring
    intro x
    have han : AnalyticOnNhd ℝ (fun x => fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)) univ :=
      fun x _ => analyticAt_fderiv_gradient_pa hσ ψ θ v x
    obtain ⟨x₁, hx₁⟩ := hJne
    have hev : (fun x => fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)) =ᶠ[𝓝 x₁] 0 := by
      filter_upwards [hJ.mem_nhds hx₁] with x hx
      exact hJx x hx
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      hev (mem_univ x)
  have hloc := hlaw O hO ψ (hψc.of_le (by simp)) hann
  -- a generic point and the slice
  obtain ⟨θ₀, hθ₀O, x₀, hx₀J, hw₀, hy₀, hder⟩ :=
    exists_generic_single hd hk hd1 hσ hc hd0 j hO hOne hJ hJne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hO θ₀ hθ₀O
  set κ := ψ θ₀
  set b₀ := Graph.bias θ₀ v
  have hψconst : ∀ θ ∈ ball θ₀ R, (∀ i, ¬ InNet v' i → i ≠ edgeIdx hd hk j → θ i = θ₀ i) →
      ψ θ = κ := by
    intro θ hθ hsl
    refine eq_of_fderiv_single_eq_zero ((hψc.differentiableOn (by simp)).mono hball)
      (InNet v) (fun ζ hζ i hi => hloc ζ (hball hζ) i hi) hθ (fun i hi => hsl i ?_ ?_)
    · exact fun h' => hi (inNet_of_adj (adj_lowV_topV hd hk j) h')
    · rintro rfl; exact hi (Or.inr rfl)
  set K : ℝ → ℝ → ℝ := fun s y => (s * y + b₀) ^ 2 - (s ^ 2 + b₀ ^ 2 + κ) with hK
  have hKid : ∀ θ ∈ ball θ₀ R, (∀ i, ¬ InNet v' i → i ≠ edgeIdx hd hk j → θ i = θ₀ i) →
      ∀ x ∈ J, σ (pa σ θ x v') * fderiv ℝ φ θ (EuclideanSpace.single (edgeIdx hd hk j) 1)
        + Graph.weight θ v' v * (deriv σ (pa σ θ x v')
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v') θ))
        = K (Graph.weight θ v' v) (σ (pa σ θ x v')) := by
    intro θ hθ hsl x hx
    have hdec := fderiv_gradient_pa_single hd hk hd1 hσd j φ θ x
    have hF := hid θ (hball hθ) x hx
    rw [hdec, pa_single hd hk hd1] at hF
    have hb : Graph.bias θ v = b₀ := by
      simp only [b₀, v]
      rw [bias_eq_biasIdx hd, bias_eq_biasIdx hd]
      exact hsl _ (biasIdx_not_inNet hd hk j) (biasIdx_ne_edgeIdx hd hk j)
    have hbg : Graph.bias (∇ φ θ) v = fderiv ℝ φ θ eb := by
      rw [bias_eq_biasIdx, ← fderiv_single_eq]
    have hψθ := hψconst θ hθ hsl
    simp only [hψ, ψ₂] at hψθ
    rw [tw_single hd hk hd1, hb] at hψθ
    rw [hbg, hb] at hF
    simp only [hK]
    linear_combination hF - hψθ
  obtain ⟨ε, hε2, U, hUo, hU0, hUne, Y, hYo, hYc, hy₀Y, h0Y, N, wf, hmain⟩ :=
    single_core hd hk j hσ isOpen_ball (mem_ball_self hR) hw₀ hJ hx₀J hy₀ hder
      (hφ.mono hball) K hKid
  -- two values `y₁ ≠ y₂` of the same sign
  set y₁ := σ (pa σ θ₀ x₀ v')
  obtain ⟨δ, hδ, hδY⟩ := Metric.isOpen_iff.mp hYo y₁ hy₀Y
  set y₂ := y₁ + δ / 2
  have hy₂Y : y₂ ∈ Y := hδY (by
    rw [mem_ball, Real.dist_eq, show y₂ - y₁ = δ / 2 by simp [y₂], abs_of_pos (by positivity)]
    linarith)
  have hy₁₂ : y₁ ≠ y₂ := by simp [y₂]; positivity
  have hpos : 0 < y₁ * y₂ := mul_pos_of_isPreconnected hYc h0Y hy₀Y hy₂Y
  have hy₁0 : y₁ ≠ 0 := fun h' => h0Y (h' ▸ hy₀Y)
  have hy₂0 : y₂ ≠ 0 := fun h' => h0Y (h' ▸ hy₂Y)
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε2; norm_num at hε2
  -- the function `(A + B t) t^{-1/2}`
  set Δ := (y₁ - 1 / y₁) - (y₂ - 1 / y₂)
  set κ' := κ * (1 / y₁ - 1 / y₂)
  set A := -κ' * (ε * √2) ^ (-1 : ℤ)
  set Bc := Δ * (ε * √2) ^ (1 : ℤ)
  have hfun : ∀ t > 0, (∑ k : Fin 2, ![(1 : ℝ), -1] k
      * (K (ε * √(2 * t)) (![y₁, y₂] k) / (ε * √(2 * t) * ![y₁, y₂] k)))
      = (A + Bc * t) * t ^ (((-1 : ℤ) : ℝ) / 2) := by
    intro t ht
    have hω : ε * √(2 * t) ≠ 0 := mul_ne_zero hε0 (Real.sqrt_pos.mpr (by positivity)).ne'
    have e1 : ∑ k : Fin 2, ![(1 : ℝ), -1] k
        * (K (ε * √(2 * t)) (![y₁, y₂] k) / (ε * √(2 * t) * ![y₁, y₂] k))
        = Δ * (ε * √(2 * t)) ^ (1 : ℤ) - κ' * (ε * √(2 * t)) ^ (-1 : ℤ) := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hK, Δ, κ',
        zpow_one, zpow_neg_one]
      field_simp
      ring
    rw [e1, zpow_eps_sqrt ht, zpow_eps_sqrt ht]
    have e2 : t ^ (((1 : ℤ) : ℝ) / 2) = t * t ^ (((-1 : ℤ) : ℝ) / 2) := by
      rw [← Real.rpow_one_add' ht.le (by norm_num)]
      norm_num
    rw [e2]
    simp only [A, Bc]
    ring
  have hspan : ∀ i : ℕ, ∃ c : Fin N → ℝ, ∀ t ∈ U,
      iteratedDeriv i (fun t => (A + Bc * t) * t ^ (((-1 : ℤ) : ℝ) / 2)) t = ∑ l, c l * wf l t := by
    intro i
    obtain ⟨c, hc⟩ := hmain 2 ![y₁, y₂] ![1, -1]
      (fun k => by fin_cases k <;> simp [hy₀Y, hy₂Y]) (by simp) i
    refine ⟨c, fun t ht => ?_⟩
    rw [← hc t ht]
    refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t from hU0 ht)] with t' ht'
    exact (hfun t' ht').symm
  have hB := (of_iteratedDeriv_mem_span hUo hU0 hUne wf hspan).2
  rcases hB with hB | ⟨n, hn⟩
  · -- `Δ = 0`, so `y₁ y₂ = -1`
    have hc1 : (ε * √2) ^ (1 : ℤ) ≠ 0 := by
      rw [zpow_one]; exact mul_ne_zero hε0 (by positivity)
    have hΔ : Δ = 0 := (mul_eq_zero.mp hB).resolve_right hc1
    have : (y₁ - y₂) * (y₁ * y₂ + 1) = 0 := by
      simp only [Δ] at hΔ
      field_simp at hΔ
      linear_combination hΔ
    rcases mul_eq_zero.mp this with h' | h'
    · exact hy₁₂ (sub_eq_zero.mp h')
    · linarith
  · have h2 : (2 * n : ℝ) = 1 := by push_cast at hn; linarith
    have : 2 * n = 1 := by exact_mod_cast h2
    omega

include hd in
/-- **Lemma `na-lem:single` (a)** for a quadratic `c₂ z² + c₁ z + c₀` with `c₂ ≠ 0` (the form in
which it is used in the case "`R ∉ 𝒯` with biases"): it reduces to `z²` by subtracting a
function of `𝒯` and dividing by `c₂`. -/
theorem not_exactAt_quadratic (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd0 : d 0 = 1) (hlaw : NoLawAt True σ (topV hk j)) {c₂ c₁ c₀ : ℝ} (hc₂ : c₂ ≠ 0) :
    ¬ ExactAt True σ (topV hk j) (fun z => c₂ * z ^ 2 + c₁ * z + c₀) (fun _ => 0) := by
  intro hex
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hv : (layered d True).biased (topV hk j) :=
    (biased_iff hd (v := topV hk j) (by simp [topV])).mpr trivial
  obtain ⟨ψ, hψ, hψid⟩ := exactAt_trivial_biased (σ := σ) hσd hv c₀ c₁
  have h1 := hex.sub_global (A' := fun z => c₀ + c₁ * z) (B' := fun _ => 0) hψ hψid
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := h1
  apply not_exactAt_sq hd hk hd1 j hσ hc hd0 hlaw
  refine ⟨O, hO, hOne, J, hJ, hJne, fun θ => c₂⁻¹ * φ θ, contDiffOn_const.mul hφ,
    fun θ hθ x hx => ?_⟩
  have hφd : DifferentiableAt ℝ φ θ :=
    (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hθ)
  rw [fderiv_const_mul hφd, smul_apply, smul_eq_mul, hid θ hθ x hx]
  field_simp
  ring

include hd in
/-- **Lemma `na-lem:single` (b), first assertion.** In a network without biases, let the layer
`m + 1` consist of one neuron, and let `(A, B)` be exact at the neuron `v` of the layer `m + 2`,
where `A z = ∑_{e ∈ S} a_e z^e` and `B z = ∑_{e ∈ S} b_e z^e` for `z ≠ 0` are Laurent polynomials
and `b_{-1} = 0`. Then every exponent which occurs in `A` or in `B` is positive and odd. No
hypothesis on laws is needed. -/
theorem exactAt_laurent_odd (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd0 : d 0 = 1) {A B : ℝ → ℝ} (hex : ExactAt False σ (topV hk j) A B) (S : Finset ℤ)
    (a b : ℤ → ℝ) (hA : ∀ z ≠ 0, A z = ∑ e ∈ S, a e * z ^ e)
    (hB : ∀ z ≠ 0, B z = ∑ e ∈ S, b e * z ^ e) (hb : b (-1) = 0) :
    ∀ e ∈ S, (a e ≠ 0 → 0 < e ∧ Odd e) ∧ (b e ≠ 0 → 0 < e ∧ Odd e) := by
  -- the exponent `1` is added to `S`
  set E := insert 1 S with hE
  set a' : ℤ → ℝ := fun e => if e ∈ S then a e else 0 with ha'
  set b' : ℤ → ℝ := fun e => if e ∈ S then b e else 0 with hb'
  have hA' : ∀ z ≠ 0, A z = ∑ e ∈ E, a' e * z ^ e := by
    intro z hz
    have h1 := Finset.sum_subset (Finset.subset_insert 1 S) (f := fun e => a' e * z ^ e)
      (fun e _ he => by simp [a', he])
    rw [← h1, hA z hz]
    exact Finset.sum_congr rfl fun e he => by simp [a', he]
  have hB' : ∀ z ≠ 0, B z = ∑ e ∈ E, b' e * z ^ e := by
    intro z hz
    have h1 := Finset.sum_subset (Finset.subset_insert 1 S) (f := fun e => b' e * z ^ e)
      (fun e _ he => by simp [b', he])
    rw [← h1, hB z hz]
    exact Finset.sum_congr rfl fun e he => by simp [b', he]
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := hex
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  obtain ⟨θ₀, hθ₀O, x₀, hx₀J, hw₀, hy₀, hder⟩ :=
    exists_generic_single hd hk hd1 hσ hc hd0 j hO hOne hJ hJne
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hO θ₀ hθ₀O
  have hnb : ¬ (layered d False).biased (topV hk j) :=
    fun h' => (biased_iff hd (v := topV hk j) (by simp [topV])).mp h'
  set K : ℝ → ℝ → ℝ := fun s y => A (s * y) + s ^ 2 / 2 * B (s * y) with hK
  have hKid : ∀ θ ∈ ball θ₀ R,
      (∀ i, ¬ InNet (lowV hd hk) i → i ≠ edgeIdx hd hk j → θ i = θ₀ i) →
      ∀ x ∈ J, σ (pa σ θ x (lowV hd hk)) * fderiv ℝ φ θ (EuclideanSpace.single (edgeIdx hd hk j) 1)
        + Graph.weight θ (lowV hd hk) (topV hk j) * (deriv σ (pa σ θ x (lowV hd hk))
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ))
        = K (Graph.weight θ (lowV hd hk) (topV hk j)) (σ (pa σ θ x (lowV hd hk))) := by
    intro θ hθ _ x hx
    have hF := hid θ (hball hθ) x hx
    rw [fderiv_gradient_pa_single hd hk hd1 hσd j φ θ x, pa_single hd hk hd1,
      tw_single hd hk hd1] at hF
    simp only [Graph.bias_of_not_biased _ hnb, add_zero] at hF
    rw [hK]
    exact hF
  obtain ⟨ε, hε2, U, hUo, hU0, hUne, Y, hYo, hYc, hy₀Y, h0Y, N, wf, hmain⟩ :=
    single_core hd hk j hσ isOpen_ball (mem_ball_self hR) hw₀ hJ hx₀J hy₀ hder
      (hφ.mono hball) K hKid
  have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε2; norm_num at hε2
  -- `Y` has one sign
  have hYs : Y ⊆ Ioi 0 ∨ Y ⊆ Iio 0 := by
    rcases lt_or_gt_of_ne hy₀ with h' | h'
    · right
      intro y hy
      have := mul_pos_of_isPreconnected hYc h0Y hy₀Y hy
      exact neg_of_mul_pos_right this h'.le
    · left
      intro y hy
      have := mul_pos_of_isPreconnected hYc h0Y hy₀Y hy
      exact pos_of_mul_pos_right this h'.le
  -- points of `Y` at which the powers `y^{e-1}`, `e ∈ E`, are independent
  have hindep : ∀ c : E → ℝ, (∀ y ∈ Y, ∑ β : E, y ^ ((β : ℤ) - 1) * c β = 0) → c = 0 := by
    intro c hc
    refine eq_zero_of_sum_mul_zpow_eq_zero (g := fun β : E => (β : ℤ) - 1)
      (fun β γ h' => Subtype.ext (by simpa using h')) c hYo ⟨_, hy₀Y⟩ hYs (fun y hy => ?_)
    rw [← hc y hy]
    exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  obtain ⟨pts, hptsY, hdet⟩ :=
    Dilation.exists_det_ne_zero Y (fun y (β : E) => y ^ ((β : ℤ) - 1)) hindep
  have hpts0 : ∀ α, pts α ≠ 0 := fun α h' => h0Y (h' ▸ hptsY α)
  -- the function `K(s, y) / (s y)`
  have hterm : ∀ s y : ℝ, s ≠ 0 → y ≠ 0 → K s y / (s * y)
      = ∑ e ∈ E, (a' e + s ^ 2 / 2 * b' e) * s ^ (e - 1) * y ^ (e - 1) := by
    intro s y hs hy
    have hsy : s * y ≠ 0 := mul_ne_zero hs hy
    simp only [hK]
    rw [hA' _ hsy, hB' _ hsy, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_assoc _ (s ^ (e - 1)), ← mul_zpow, zpow_sub_one₀ hsy]
    field_simp
  -- each exponent `e ≠ 1` separately
  have key : ∀ e₀ ∈ E, e₀ ≠ 1 → (a' e₀ = 0 ∨ ∃ n : ℕ, (((e₀ - 1 : ℤ) : ℝ) / 2) = n)
      ∧ (b' e₀ = 0 ∨ ∃ n : ℕ, (((e₀ - 1 : ℤ) : ℝ) / 2) + 1 = n) := by
    intro e₀ he₀ he₁
    obtain ⟨lam, hlam⟩ := exists_sum_mul_eq_ite _ hdet ⟨e₀, he₀⟩
    simp only [Matrix.of_apply] at hlam
    have hsum0 : ∑ α, lam α = 0 := by
      have := hlam ⟨1, Finset.mem_insert_self 1 S⟩
      rw [ite_eq_right (fun h' => he₁ (congrArg Subtype.val h').symm)] at this
      simpa using this
    set c₀ := (ε * √2) ^ (e₀ - 1)
    have hc₀ : c₀ ≠ 0 := zpow_ne_zero _ (mul_ne_zero hε0 (by positivity))
    have hfun : ∀ t > 0, (∑ k, lam (E.equivFin.symm k)
        * (K (ε * √(2 * t)) (pts (E.equivFin.symm k))
          / (ε * √(2 * t) * pts (E.equivFin.symm k))))
        = (a' e₀ * c₀ + b' e₀ * c₀ * t) * t ^ (((e₀ - 1 : ℤ) : ℝ) / 2) := by
      intro t ht
      have hs0 : ε * √(2 * t) ≠ 0 := mul_ne_zero hε0 (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2 : (ε * √(2 * t)) ^ 2 / 2 = t := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hε2]; ring
      rw [Equiv.sum_comp E.equivFin.symm
        (fun α => lam α * (K (ε * √(2 * t)) (pts α) / (ε * √(2 * t) * pts α)))]
      simp only [hterm _ _ hs0 (hpts0 _), hs2, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← Finset.sum_coe_sort E]
      have hcol : ∀ β : E, ∑ α, lam α * ((a' β + t * b' β) * (ε * √(2 * t)) ^ ((β : ℤ) - 1)
          * pts α ^ ((β : ℤ) - 1))
          = (a' β + t * b' β) * (ε * √(2 * t)) ^ ((β : ℤ) - 1)
            * (if β = ⟨e₀, he₀⟩ then 1 else 0) := by
        intro β
        rw [← hlam β, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [zpow_eps_sqrt ht]
      ring
    have hspan : ∀ i : ℕ, ∃ c : Fin N → ℝ, ∀ t ∈ U,
        iteratedDeriv i (fun t => (a' e₀ * c₀ + b' e₀ * c₀ * t)
          * t ^ (((e₀ - 1 : ℤ) : ℝ) / 2)) t = ∑ l, c l * wf l t := by
      intro i
      obtain ⟨c, hc⟩ := hmain E.card (fun k => pts (E.equivFin.symm k))
        (fun k => lam (E.equivFin.symm k)) (fun k => hptsY _)
        (by rw [Equiv.sum_comp E.equivFin.symm lam]; exact hsum0) i
      refine ⟨c, fun t ht => ?_⟩
      rw [← hc t ht]
      refine Filter.EventuallyEq.iteratedDeriv_eq i ?_
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t from hU0 ht)] with t' ht'
      exact (hfun t' ht').symm
    obtain ⟨h1, h2⟩ := of_iteratedDeriv_mem_span hUo hU0 hUne wf hspan
    refine ⟨h1.imp_left fun h' => ?_, h2.imp_left fun h' => ?_⟩
    · exact (mul_eq_zero.mp h').resolve_right hc₀
    · exact (mul_eq_zero.mp h').resolve_right hc₀
  -- the exponents
  intro e he
  have heE : e ∈ E := Finset.mem_insert_of_mem he
  have ha'e : a' e = a e := by simp [a', he]
  have hb'e : b' e = b e := by simp [b', he]
  by_cases he1 : e = 1
  · subst he1
    exact ⟨fun _ => ⟨one_pos, odd_one⟩, fun _ => ⟨one_pos, odd_one⟩⟩
  obtain ⟨hA1, hB1⟩ := key e heE he1
  refine ⟨fun hae => ?_, fun hbe => ?_⟩
  · rcases hA1 with h' | ⟨n, hn⟩
    · rw [ha'e] at h'; exact absurd h' hae
    · have h2 : (e : ℝ) = 2 * n + 1 := by push_cast at hn; linarith
      have h3 : e = 2 * n + 1 := by exact_mod_cast h2
      exact ⟨by omega, ⟨(n : ℤ), by omega⟩⟩
  · rcases hB1 with h' | ⟨n, hn⟩
    · rw [hb'e] at h'; exact absurd h' hbe
    · have h2 : (e : ℝ) = 2 * n - 1 := by push_cast at hn; linarith
      have h3 : e = 2 * n - 1 := by exact_mod_cast h2
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · subst hn0
        simp only [CharP.cast_eq_zero, mul_zero, zero_sub] at h3
        rw [h3] at hbe
        exact absurd hb hbe
      · exact ⟨by omega, ⟨(n : ℤ) - 1, by omega⟩⟩

end single

end NonPoly

end ConservationLaws
