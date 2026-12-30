/-
The descent in the proof of Lemma `na-lem:single` (b), second assertion
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), and the assertion itself.

* `cleared_sliceMap`: an identity `σ'(u') F'^x f = Ψ₁(u') + t' Ψ₂(u')` which holds on the slice
  of parameters agreeing with `θ₀` outside the network ending at `v'` is an identity on an open
  set for `f ∘ sliceMap`, which depends only on the parameters of that network.
* `exists_mul_deriv_of_cleared`: if all Laurent pairs at `v'` are trivial, then
  `σ'(u') F'^x g = Ψ(u')` forces `Ψ(z) = κ z σ'(z)`.
* `eq_tw_add_of_cleared`: then `F'^x (g - κ t') = 0`, and the hypothesis "only constant laws" at
  `v'` gives `g = κ t' + κ₀` on a slice.
* `eq_zero_of_cleared_rel`: under `RelData` with `σ'/σ` not a polynomial of degree one,
  `σ'(u') F'^x g = Ψ(u') + t' κ σ(u')` forces `κ = 0`.
* `descent_step`: the comparison of the coefficients of `t^{M+1}` and `t^M` in `na-eq:descent`.
* `exactAt_laurent_trivial` (**part (b), second assertion**).
-/
import ConservationLaws.NonPoly.DescentTower
import ConservationLaws.NonPoly.LawSplit

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric Polynomial

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Slices -/

/-- `t` depends only on the parameters of the network ending at `v`. -/
theorem tw_congr {θ θ' : (layered d wb).Param} (v : LayeredVertex d)
    (hθ : ∀ i, InNet v i → θ i = θ' i) : tw θ v = tw θ' v := by
  unfold tw
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hav : (layered d wb).adj a v
  · have hw : Graph.weight θ a v = Graph.weight θ' a v := by
      simp only [Graph.weight, hav, ↓reduceDIte]
      exact hθ _ (Or.inr rfl)
    rw [hw]
  · rw [Graph.weight_of_not_adj θ hav, Graph.weight_of_not_adj θ' hav]

/-- The parameter with the coordinates of the network ending at `v'` from `θ` and all other
coordinates from `θ₀`. -/
noncomputable def sliceMap (v' : LayeredVertex d) (θ₀ θ : (layered d wb).Param) :
    (layered d wb).Param :=
  projNet v' θ + (θ₀ - projNet v' θ₀)

theorem sliceMap_apply (v' : LayeredVertex d) (θ₀ θ : (layered d wb).Param)
    (i : (layered d wb).Index) : sliceMap v' θ₀ θ i = if InNet v' i then θ i else θ₀ i := by
  rw [sliceMap, PiLp.add_apply, PiLp.sub_apply, projNet_apply, projNet_apply]
  split_ifs <;> ring

theorem sliceMap_of_slice {v' : LayeredVertex d} {θ₀ θ : (layered d wb).Param}
    (hsl : ∀ i, ¬ InNet v' i → θ i = θ₀ i) : sliceMap v' θ₀ θ = θ := by
  ext i
  rw [sliceMap_apply]
  split_ifs with hi
  · rfl
  · exact (hsl i hi).symm

theorem hasFDerivAt_sliceMap (v' : LayeredVertex d) (θ₀ θ : (layered d wb).Param) :
    HasFDerivAt (sliceMap v' θ₀) (projNet v') θ :=
  (projNet v').hasFDerivAt.add_const _

theorem contDiff_sliceMap (v' : LayeredVertex d) (θ₀ : (layered d wb).Param) :
    ContDiff ℝ ∞ (sliceMap v' θ₀) :=
  (projNet v').contDiff.add contDiff_const

/-- **An identity on a slice gives an identity on an open set.** If
`σ'(u') F'^x f = Ψ₁(u') + t' Ψ₂(u')` holds on the points of `B` which agree with `θ₀` outside the
network ending at `v'`, then it holds for `f ∘ sliceMap v' θ₀` on the preimage of `B`. -/
theorem cleared_sliceMap {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v' : LayeredVertex d}
    {θ₀ : (layered d wb).Param} {B : Set (layered d wb).Param} (hB : IsOpen B)
    {f : (layered d wb).Param → ℝ} (hf : ContDiffOn ℝ ∞ f B) {J : Set ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (hid : ∀ θ ∈ B, (∀ i, ¬ InNet v' i → θ i = θ₀ i) → ∀ x ∈ J,
      deriv σ (pa σ θ x v') * fderiv ℝ f θ (∇ (fun θ' => pa σ θ' x v') θ)
        = Ψ₁ (pa σ θ x v') + tw θ v' * Ψ₂ (pa σ θ x v')) :
    IsOpen (sliceMap v' θ₀ ⁻¹' B) ∧ ContDiffOn ℝ ∞ (f ∘ sliceMap v' θ₀) (sliceMap v' θ₀ ⁻¹' B)
      ∧ ∀ θ ∈ sliceMap v' θ₀ ⁻¹' B, ∀ x ∈ J,
        deriv σ (pa σ θ x v') * fderiv ℝ (f ∘ sliceMap v' θ₀) θ (∇ (fun θ' => pa σ θ' x v') θ)
          = Ψ₁ (pa σ θ x v') + tw θ v' * Ψ₂ (pa σ θ x v') := by
  refine ⟨(contDiff_sliceMap v' θ₀).continuous.isOpen_preimage _ hB,
    hf.comp (contDiff_sliceMap v' θ₀).contDiffOn fun _ h' => h', fun θ hθ x hx => ?_⟩
  set θ' := sliceMap v' θ₀ θ with hθ'
  have hc : ∀ i, InNet v' i → θ i = θ' i := fun i hi => by
    rw [hθ', sliceMap_apply, ite_eq_left hi]
  have hsl : ∀ i, ¬ InNet v' i → θ' i = θ₀ i := fun i hi => by
    rw [hθ', sliceMap_apply, ite_eq_right hi]
  have hfd : DifferentiableAt ℝ f θ' :=
    (hf.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hθ)
  have hcomp : HasFDerivAt (f ∘ sliceMap v' θ₀) ((fderiv ℝ f θ').comp (projNet v')) θ :=
    hfd.hasFDerivAt.comp θ (hasFDerivAt_sliceMap v' θ₀ θ)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, projNet_gradient_pa hσ,
    gradient_pa_congr σ x v' hc, pa_congr σ x v' hc, tw_congr v' hc]
  exact hid θ' hθ hsl x hx

/-! ### Laurent quotients at `v'` -/

/-- A nonzero polynomial does not vanish where `σ'` does not vanish. -/
theorem eq_zero_of_deriv_mul_eval {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : ∃ z, deriv σ z ≠ 0) {T : ℝ[X]} (hT : ∀ z, deriv σ z * T.eval z = 0) : T = 0 := by
  obtain ⟨z₀, hz₀⟩ := hσ'
  have hdc : Continuous (deriv σ) := (hσ.deriv.contDiff (n := 0)).continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hdc continuous_const) z₀ hz₀
  refine eq_zero_of_infinite_isRoot T ((Set.Ioo_infinite (a := z₀ - ε) (b := z₀ + ε)
    (by linarith)).mono fun z hz => ?_)
  have hz : z ∈ ball z₀ ε := by rw [Real.ball_eq_Ioo]; exact hz
  exact (mul_eq_zero.mp (hT z)).resolve_left (hball hz)

/-- **First Laurent step.** If all Laurent pairs at `v` are trivial and `σ'(u) F^x g = Ψ(u)` on
`O × J`, then `Ψ(z) = κ z σ'(z)`. -/
theorem exists_mul_deriv_of_cleared {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : ∃ z, deriv σ z ≠ 0) {v : LayeredVertex d} (hv : ¬ (layered d False).biased v)
    (hIH : LaurentTrivialAt σ v) {O : Set (layered d False).Param} (hO : IsOpen O) {J : Set ℝ}
    (hJ : IsOpen J) {g : (layered d False).Param → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {Ψ : ℝ → ℝ} (hΨ : AnalyticOnNhd ℝ Ψ univ)
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = Ψ (pa σ θ x v))
    {θ₁ : (layered d False).Param} (hθ₁ : θ₁ ∈ O) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    (hu : pa σ θ₁ x₁ v ≠ 0) (hd : deriv σ (pa σ θ₁ x₁ v) ≠ 0)
    (hder : deriv (fun x => pa σ θ₁ x v) x₁ ≠ 0) :
    ∃ κ : ℝ, ∀ z, Ψ z = κ * z * deriv σ z := by
  obtain ⟨N, T₁, T₂, hT, himp⟩ := laurent_trivial_of_cleared hσ hσ' hv hIH hO hJ hg hΨ
    (Ψ₂ := fun _ => 0) (fun _ _ => analyticAt_const)
    (fun θ hθ x hx => by rw [hid θ hθ x hx, mul_zero, add_zero]) hθ₁ hx₁ hu hd hder
  have hT₂ : T₂ = 0 := eq_zero_of_deriv_mul_eval hσ hσ' fun z => by
    have := (hT z).2
    simp only [mul_zero] at this
    exact this.symm
  have h1 := himp (by simp [lcoeff, hT₂])
  refine ⟨lcoeff T₁ N 1, fun z => ?_⟩
  have hcont : Continuous fun z => Ψ z - lcoeff T₁ N 1 * z * deriv σ z :=
    ((hΨ.contDiff (n := 0)).continuous).sub
      ((continuous_const.mul continuous_id).mul (hσ.deriv.contDiff (n := 0)).continuous)
  have hall : ∀ s : ℝ, s ≠ 0 → Ψ s - lcoeff T₁ N 1 * s * deriv σ s = 0 := by
    intro s hs
    have e1 := eval_div_pow_eq_of_lcoeff (fun e he => (h1 e he).1) hs
    have e2 := (hT s).1
    have hsn : s ^ N ≠ 0 := pow_ne_zero N hs
    have : Ψ s = deriv σ s * (T₁.eval s / s ^ N) := by
      field_simp
      linear_combination e2
    rw [this, e1]
    ring
  by_cases hz : z = 0
  · subst hz
    exact sub_eq_zero.mp (eventually_eq_zero_of_punctured hcont.continuousAt
      (eventually_nhdsWithin_of_forall hall)).self_of_nhds
  · exact sub_eq_zero.mp (hall z hz)

/-- **No laws at `v'` turn the first Laurent step into a formula.** If `σ'(u) F^x g = σ'(u) κ u`
on `O × J`, the network ending at `v` has only constant laws and `v` has no bias, then
`g = κ t + κ₀` on the points of a ball around `θ₀` which agree with `θ₀` outside the network. -/
theorem eq_tw_add_of_cleared {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) (hlaw : NoLawAt wb σ v) {O : Set (layered d wb).Param}
    (hO : IsOpen O) {J : Set ℝ} (hJ : IsOpen J) {g : (layered d wb).Param → ℝ}
    (hg : ContDiffOn ℝ ∞ g O) {κ : ℝ}
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = deriv σ (pa σ θ x v) * (κ * pa σ θ x v))
    {θ₀ : (layered d wb).Param} (hθ₀ : θ₀ ∈ O) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    (hd : deriv σ (pa σ θ₀ x₁ v) ≠ 0) :
    ∃ r > 0, ball θ₀ r ⊆ O ∧ ∀ θ ∈ ball θ₀ r, (∀ i, ¬ InNet v i → θ i = θ₀ i) →
      g θ = κ * tw θ v + (g θ₀ - κ * tw θ₀ v) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hcont : Continuous (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) :=
    (contDiff_pa_prod hσ v (n := 0)).continuous
  have hdc : Continuous (deriv σ) := (hσ.deriv.contDiff (n := 0)).continuous
  set U := {q : (layered d wb).Param × ℝ | q.1 ∈ O ∧ q.2 ∈ J ∧ deriv σ (pa σ q.1 q.2 v) ≠ 0}
  have hU : IsOpen U :=
    (hO.preimage continuous_fst).inter ((hJ.preimage continuous_snd).inter
      (isOpen_ne_fun (hdc.comp hcont) continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (θ₀, x₁) ⟨hθ₀, hx₁, hd⟩
  have hmem : ∀ θ ∈ ball θ₀ r, ∀ x ∈ ball x₁ r, (θ, x) ∈ U := fun θ hθ x hx =>
    hball (by rw [← ball_prod_same]; exact ⟨hθ, hx⟩)
  have hBO : ball θ₀ r ⊆ O := fun θ hθ => (hmem θ hθ x₁ (mem_ball_self hr)).1
  set ψ : (layered d wb).Param → ℝ := fun θ => g θ - κ * tw θ v with hψ
  have hψc : ContDiffOn ℝ ∞ ψ O := hg.sub (contDiffOn_const.mul (contDiff_tw v).contDiffOn)
  have hann : ∀ θ ∈ ball θ₀ r, ∀ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
    intro θ hθ
    have hgd : DifferentiableAt ℝ g θ :=
      (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hBO hθ))
    have hψd : HasFDerivAt ψ (fderiv ℝ g θ - κ • fderiv ℝ (fun θ' => tw θ' v) θ) θ :=
      hgd.hasFDerivAt.sub (((contDiff_tw v).differentiable (by simp) θ).hasFDerivAt.const_mul κ)
    have hloc : ∀ x ∈ ball x₁ r, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
      intro x hx
      obtain ⟨hθO, hxJ, hd'⟩ := hmem θ hθ x hx
      rw [hψd.fderiv]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      rw [fderiv_tw_gradient hσd, Graph.bias_of_not_biased _ hv, sub_zero]
      have h1 := hid θ hθO x hxJ
      apply mul_left_cancel₀ hd'
      linear_combination h1
    intro x
    have han : AnalyticOnNhd ℝ (fun x => fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)) univ :=
      fun x _ => analyticAt_fderiv_gradient_pa hσ ψ θ v x
    have hev : (fun x => fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)) =ᶠ[𝓝 x₁] 0 := by
      filter_upwards [ball_mem_nhds x₁ hr] with x hx
      exact hloc x hx
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      hev (mem_univ x)
  have hloc := hlaw (ball θ₀ r) isOpen_ball ψ ((hψc.mono hBO).of_le (by simp)) hann
  refine ⟨r, hr, hBO, fun θ hθ hsl => ?_⟩
  have := eq_of_fderiv_single_eq_zero ((hψc.differentiableOn (by simp)).mono hBO)
    (InNet v) (fun ζ hζ i hi => hloc ζ hζ i hi) hθ hsl
  simp only [hψ] at this
  linarith

/-- **Second Laurent step.** Under `RelData` with `P₂ = -R P₁` and `R` not of degree one, if all
Laurent pairs at `v` are trivial and `σ'(u) F^x g = Ψ(u) + t κ σ(u)` on `O × J`, then
`κ = 0`. -/
theorem eq_zero_of_cleared_rel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : ∃ z, deriv σ z ≠ 0) (Rel : RelData σ) {R : ℝ[X]}
    (hRP : Rel.P2 = -(R * Rel.P1)) (hR : R.natDegree ≠ 1) {v : LayeredVertex d}
    (hv : ¬ (layered d False).biased v) (hIH : LaurentTrivialAt σ v)
    {O : Set (layered d False).Param} (hO : IsOpen O) {J : Set ℝ} (hJ : IsOpen J)
    {g : (layered d False).Param → ℝ} (hg : ContDiffOn ℝ ∞ g O) {Ψ : ℝ → ℝ}
    (hΨ : AnalyticOnNhd ℝ Ψ univ) {κ : ℝ}
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = Ψ (pa σ θ x v) + tw θ v * (κ * σ (pa σ θ x v)))
    {θ₁ : (layered d False).Param} (hθ₁ : θ₁ ∈ O) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    (hu : pa σ θ₁ x₁ v ≠ 0) (hd : deriv σ (pa σ θ₁ x₁ v) ≠ 0)
    (hder : deriv (fun x => pa σ θ₁ x v) x₁ ≠ 0) : κ = 0 := by
  obtain ⟨N, T₁, T₂, hT, himp⟩ := laurent_trivial_of_cleared hσ hσ' hv hIH hO hJ hg hΨ
    (Ψ₂ := fun z => κ * σ z) (fun z _ => analyticAt_const.mul (hσ z (mem_univ _))) hid hθ₁ hx₁
    hu hd hder
  by_contra hκ
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact Rel.hP2 (by rw [hRP]; simp)
  -- `P₀ T₂ + (P₁ T₂ + κ z^N P₂) σ = 0`
  set p : Fin (1 + 1) → ℝ[X] := ![Rel.P0 * T₂, Rel.P1 * T₂ + C κ * X ^ N * Rel.P2] with hp
  have hsum : ∀ z : ℝ, ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0 := by
    intro z
    have h1 := Rel.hrel z
    have h2 := (hT z).2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [hp, Matrix.cons_val_zero, Fin.val_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Fin.val_one, pow_zero, pow_one, eval_mul, eval_add, eval_C, eval_pow,
      eval_X]
    linear_combination T₂.eval z * h1 + Rel.P2.eval z * h2
  have hp0 : p = 0 := Rel.hind p (Eventually.of_forall fun z => by
    simpa [Fin.sum_univ_two, Dilation.f2] using hsum z)
  have h1 : Rel.P1 * T₂ + C κ * X ^ N * Rel.P2 = 0 := by
    have := congrFun hp0 1
    simpa [hp] using this
  have hT₂ : T₂ = C κ * (X ^ N * R) := by
    have h2 : Rel.P1 * (T₂ - C κ * (X ^ N * R)) = 0 := by
      rw [hRP] at h1
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left Rel.hP1)
  have hm1 : lcoeff T₂ N (-1) = 0 := by
    unfold lcoeff
    split_ifs with h'
    · rw [hT₂, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
    · rfl
  have h3 := (himp hm1 R.natDegree (by exact_mod_cast hR)).2
  unfold lcoeff at h3
  rw [ite_eq_left (by omega), hT₂, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (by omega), show ((R.natDegree : ℤ) + N).toNat - N = R.natDegree by omega]
    at h3
  exact (mul_ne_zero hκ (leadingCoeff_ne_zero.mpr hR0)) h3

/-! ### Comparison of coefficients -/

/-- **The coefficients of `y^{2(M+1)}` and `y^{2M}`.** If `σ(z) (∂_t^{M+1} h_{σ(z)} - c) = 0`
for all `z`, where `h_y` has degree at most `M + 1` in `t` and `σ` is continuous and not
constant, then `α_{M+1} = 0` and, for `M ≥ 1`, `β_M = 0`. -/
theorem coeff_eq_zero_of_htk {σ : ℝ → ℝ} (hσc : Continuous σ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    {K : ℕ} {α β : ℕ → ℝ} {M : ℕ}
    (hdeg : ∀ i < K, (α i ≠ 0 → i ≤ M + 1) ∧ (β i ≠ 0 → i + 1 ≤ M + 1)) {c : ℝ}
    (h0 : ∀ z, σ z * (htk K α β (M + 1) (σ z) 0 - c) = 0) :
    (M + 1 < K → α (M + 1) = 0) ∧ (1 ≤ M → M < K → β M = 0) := by
  set Q : ℝ[X] := (∑ i ∈ Finset.range K,
    C ((M + 1).factorial * (qPoly α β i).coeff (M + 1)) * X ^ (2 * i)) - C c with hQ
  have hev : ∀ y, Q.eval y = htk K α β (M + 1) y 0 - c := by
    intro y
    rw [htk_top hdeg, hQ, eval_sub, eval_finsetSum, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  -- the nonzero values of `σ`
  have hinf : (range σ \ {0}).Infinite := by
    push Not at hc
    obtain ⟨z, hz⟩ := hc (σ 0)
    have hpc : IsPreconnected (range σ) := isPreconnected_range hσc
    have hsub : ∀ {a b : ℝ}, a ∈ range σ → b ∈ range σ → a < b → (range σ).Infinite :=
      fun ha hb hab => (Set.Icc_infinite hab).mono (hpc.Icc_subset ha hb)
    refine Set.Infinite.sdiff ?_ (finite_singleton 0)
    rcases lt_or_gt_of_ne hz with hlt | hlt
    · exact hsub ⟨z, rfl⟩ ⟨0, rfl⟩ hlt
    · exact hsub ⟨0, rfl⟩ ⟨z, rfl⟩ hlt
  have hQ0 : Q = 0 := by
    refine eq_zero_of_infinite_isRoot Q (hinf.mono ?_)
    rintro y ⟨⟨z, rfl⟩, hy⟩
    show IsRoot Q (σ z)
    rw [IsRoot, hev]
    exact (mul_eq_zero.mp (h0 z)).resolve_left hy
  have hcoeff : ∀ n, n ≠ 0 → n < K → (M + 1).factorial * (qPoly α β n).coeff (M + 1) = 0 := by
    intro n hn hnK
    have := congrArg (fun P => P.coeff (2 * n)) hQ0
    simp only [hQ, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, coeff_zero] at this
    rw [Finset.sum_eq_single n (fun i _ hi => ite_eq_right (by omega))
      (fun h' => absurd (Finset.mem_range.mpr hnK) h'), ite_eq_left rfl, ite_eq_right (by omega),
      sub_zero] at this
    exact this
  have hf : ((M + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  refine ⟨fun hK => ?_, fun hM hK => ?_⟩
  · have := hcoeff (M + 1) (by omega) hK
    rw [coeff_qPoly, ite_eq_left rfl, ite_eq_right (by omega), add_zero] at this
    simpa [hf] using this
  · have := hcoeff M (by omega) hK
    rw [coeff_qPoly, ite_eq_right (by omega), ite_eq_left rfl, zero_add] at this
    simpa [hf] using this

/-- A Laurent polynomial whose exponents are positive and odd is an odd polynomial. -/
theorem sum_odd_eq {S : Finset ℤ} {a : ℤ → ℝ} (hodd : ∀ e ∈ S, a e ≠ 0 → 0 < e ∧ Odd e)
    {K : ℕ} (hK : ∀ e ∈ S, e.toNat < K) (z : ℝ) :
    ∑ e ∈ S, a e * z ^ e = ∑ i ∈ Finset.range K,
      (if ((2 * i + 1 : ℕ) : ℤ) ∈ S then a ((2 * i + 1 : ℕ) : ℤ) else 0) * z ^ (2 * i + 1) := by
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => ((2 * i + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro i _ hne
    by_contra hnot
    rw [ite_eq_right hnot, zero_mul] at hne
    exact hne rfl
  · intro i _ _ i' _ _ hii
    have : 2 * i + 1 = 2 * i' + 1 := by exact_mod_cast hii
    omega
  · intro e he hne
    have hae : a e ≠ 0 := left_ne_zero_of_mul hne
    have hze : z ^ e ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨hpos, k, hk⟩ := hodd e he hae
    have he' : ((2 * k.toNat + 1 : ℕ) : ℤ) = e := by push_cast; omega
    have hlt := hK e he
    refine ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_, he'⟩
    rw [he', ite_eq_left he, ← zpow_natCast, he']
    exact mul_ne_zero hae hze
  · intro i _ hne
    have hmem : ((2 * i + 1 : ℕ) : ℤ) ∈ S := by
      by_contra hnot
      rw [ite_eq_right hnot, zero_mul] at hne
      exact hne rfl
    rw [ite_eq_left hmem, ← zpow_natCast]

/-- A point of `J` where `u ≠ 0`, `σ'(u) ≠ 0` and `∂_x u ≠ 0`, near a point where
`∂_x σ(u) ≠ 0`. -/
theorem exists_good_input {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d wb).Param)
    (v : LayeredVertex d) {J : Set ℝ} (hJ : IsOpen J) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (hder : deriv (fun x => σ (pa σ θ x v)) x₀ ≠ 0) :
    ∃ x₁ ∈ J, pa σ θ x₁ v ≠ 0 ∧ deriv σ (pa σ θ x₁ v) ≠ 0
      ∧ deriv (fun x => pa σ θ x v) x₁ ≠ 0 := by
  set u : ℝ → ℝ := fun x => pa σ θ x v with hu
  have hua : ∀ x, AnalyticAt ℝ u x := fun x => analyticAt_pa_input hσ θ v x
  have hchain : deriv (fun x => σ (u x)) x₀ = deriv σ (u x₀) * deriv u x₀ :=
    ((hσ (u x₀) (mem_univ _)).differentiableAt.hasDerivAt.comp x₀
      (hua x₀).differentiableAt.hasDerivAt).deriv
  rw [hchain] at hder
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hder
  have hc1 : ContinuousAt (fun x => deriv σ (u x)) x₀ :=
    ((hσ.deriv (u x₀) (mem_univ _)).comp (hua x₀)).continuousAt
  have hc2 : ContinuousAt (deriv u) x₀ := (hua x₀).deriv.continuousAt
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ J ∧ deriv σ (u x) ≠ 0 ∧ deriv u x ≠ 0 :=
    (show ∀ᶠ x in 𝓝 x₀, x ∈ J from hJ.mem_nhds hx₀).and
      ((hc1.eventually_ne h1).and (hc2.eventually_ne h2))
  have hne : ∀ᶠ x in 𝓝[≠] x₀, u x ≠ 0 :=
    (hua x₀).differentiableAt.hasDerivAt.eventually_ne h2
  obtain ⟨x₁, hx₁, hne₁⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hne).exists
  exact ⟨x₁, hx₁.1, hne₁, hx₁.2.1, hx₁.2.2⟩

/-! ### The descent -/

section step

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)
  (hd1 : d ⟨m + 1, by omega⟩ = 1) (j : Fin (d ⟨m + 2, hk⟩))
include hd1

/-- **One step of the descent** in the proof of Lemma `na-lem:single` (b), second assertion. Let
`(A, B) = (∑_{i<K} α_i z^{2i+1}, ∑_{i<K} β_i z^{2i+1})` be exact at `v`, where
`h_y(t) = ∑_i (α_i + β_i t)(2t)^i y^{2i}` has degree at most `M + 1` in `t`. If the networks
ending at `v` and at `v'` have only constant laws, all Laurent pairs at `v'` are trivial, and
`σ` satisfies `RelData` with `P₂ = -R P₁`, `deg R ≠ 1`, then `α_{M+1} = 0` and, for `M ≥ 1`,
`β_M = 0`: the degree of `h_y` in `t` is at most `M`. -/
theorem descent_step (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (hd0 : d 0 = 1)
    (hlaw : NoLawAt False σ (topV hk j)) (hlaw' : NoLawAt False σ (lowV hd hk))
    (hIH : LaurentTrivialAt σ (lowV hd hk)) (Rel : RelData σ) {R : ℝ[X]}
    (hRP : Rel.P2 = -(R * Rel.P1)) (hR : R.natDegree ≠ 1) {K : ℕ} {α β : ℕ → ℝ}
    (hex : ExactAt False σ (topV hk j) (fun z => ∑ i ∈ Finset.range K, α i * z ^ (2 * i + 1))
      (fun z => ∑ i ∈ Finset.range K, β i * z ^ (2 * i + 1))) {M : ℕ}
    (hdeg : ∀ i < K, (α i ≠ 0 → i ≤ M + 1) ∧ (β i ≠ 0 → i + 1 ≤ M + 1)) :
    (M + 1 < K → α (M + 1) = 0) ∧ (1 ≤ M → M < K → β M = 0) := by
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := hex
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hσc : Continuous σ := hσd.continuous
  have hσ' : ∃ z, deriv σ z ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hc ⟨σ 0, fun z => is_const_of_deriv_eq_zero hσd h0 z 0⟩
  set v := topV (d := d) hk j
  set v' := lowV (d := d) hd hk
  have hv' : ¬ (layered d False).biased v' :=
    fun h' => (biased_iff hd (v := v') (by simp [v', lowV])).mp h'
  have hsub : ∀ i : (layered d False).Index, ¬ InNet v i → ¬ InNet v' i :=
    fun i hi h' => hi (inNet_of_adj (adj_lowV_topV hd hk j) h')
  have hedge : ¬ InNet v' (edgeIdx (wb := False) hd hk j) := edgeIdx_not_inNet hd hk j
  -- a generic point and a ball on which `ω ≠ 0`
  obtain ⟨θ₀, hθ₀O, x₀, hx₀J, hw₀, -, hder₀⟩ :=
    exists_generic_single hd hk hd1 hσ hc hd0 j hO hOne hJ hJne
  have hWo : IsOpen (O ∩ {θ | Graph.weight θ v' v ≠ 0}) :=
    hO.inter (isOpen_ne_fun (Graph.contDiff_weight (G := layered d False) _ _ (n := 0)).continuous
      continuous_const)
  obtain ⟨R₀, hR₀, hB⟩ := Metric.isOpen_iff.mp hWo θ₀ ⟨hθ₀O, hw₀⟩
  have hwB : ∀ θ ∈ ball θ₀ R₀, Graph.weight θ v' v ≠ 0 := fun θ hθ => (hB hθ).2
  have hφB : ContDiffOn ℝ ∞ φ (ball θ₀ R₀) := hφ.mono fun θ hθ => (hB hθ).1
  have htow := tower_identity hd hk j hd1 hσ isOpen_ball hwB hφB
    (fun θ hθ x hx => hid θ (hB hθ).1 x hx)
  have htc := contDiffOn_tower hd hk j isOpen_ball hwB hφB
  -- `f_{M+2}` is a law at `v`, hence constant on the slice through `θ₀`
  have hann : ∀ θ ∈ ball θ₀ R₀, ∀ x,
      fderiv ℝ (tower hd hk j φ (M + 1 + 1)) θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
    intro θ hθ
    have hJx : ∀ x ∈ J,
        fderiv ℝ (tower hd hk j φ (M + 1 + 1)) θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
      intro x hx
      rw [fderiv_gradient_tower hd hk j hd1 hσd φ (M + 1 + 1) (hwB θ hθ) x,
        htow (M + 1 + 1) x hx θ hθ, htk_eq_zero hdeg, mul_zero, mul_zero]
    intro x
    obtain ⟨x₂, hx₂⟩ := hJne
    have han : AnalyticOnNhd ℝ
        (fun x => fderiv ℝ (tower hd hk j φ (M + 1 + 1)) θ (∇ (fun θ' => pa σ θ' x v) θ)) univ :=
      fun x _ => analyticAt_fderiv_gradient_pa hσ _ θ v x
    have hev : (fun x => fderiv ℝ (tower hd hk j φ (M + 1 + 1)) θ
        (∇ (fun θ' => pa σ θ' x v) θ)) =ᶠ[𝓝 x₂] 0 := by
      filter_upwards [hJ.mem_nhds hx₂] with x hx
      exact hJx x hx
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
      hev (mem_univ x)
  have hloc := hlaw (ball θ₀ R₀) isOpen_ball _ ((htc (M + 1 + 1)).of_le (by simp)) hann
  set c := tower hd hk j φ (M + 1 + 1) θ₀ with hc_def
  have hconst : ∀ θ ∈ ball θ₀ R₀, (∀ i, ¬ InNet v' i → θ i = θ₀ i) →
      tower hd hk j φ (M + 1 + 1) θ = c := fun θ hθ hsl =>
    eq_of_fderiv_single_eq_zero ((htc (M + 1 + 1)).differentiableOn (by simp)) (InNet v)
      (fun ζ hζ i hi => hloc ζ hζ i hi) hθ (fun i hi => hsl i (hsub i hi))
  -- the level `M + 1`: `σ'(u') F'^x f_{M+1} = σ(u') (p(σ(u')) - c)`
  have htop : ∀ y t, htk K α β (M + 1) y t = htk K α β (M + 1) y 0 := fun y t => by
    rw [htk_top hdeg, htk_top hdeg]
  set Ψ₁ : ℝ → ℝ := fun z => σ z * (htk K α β (M + 1) (σ z) 0 - c) with hΨ₁
  have hΨ₁a : AnalyticOnNhd ℝ Ψ₁ univ := fun z _ =>
    (hσ z (mem_univ _)).mul ((((analyticOnNhd_htk K α β (M + 1) 0) (σ z) (mem_univ _)).comp
      (hσ z (mem_univ _))).sub analyticAt_const)
  have hid₁ : ∀ θ ∈ ball θ₀ R₀, (∀ i, ¬ InNet v' i → θ i = θ₀ i) → ∀ x ∈ J,
      deriv σ (pa σ θ x v') * fderiv ℝ (tower hd hk j φ (M + 1)) θ (∇ (fun θ' => pa σ θ' x v') θ)
        = Ψ₁ (pa σ θ x v') + tw θ v' * 0 := by
    intro θ hθ hsl x hx
    have h1 := htow (M + 1) x hx θ hθ
    rw [hconst θ hθ hsl, htop] at h1
    simp only [hΨ₁]
    linear_combination h1
  obtain ⟨hO₁, hg₁, hid₁'⟩ := cleared_sliceMap hσd isOpen_ball (htc (M + 1)) (Ψ₂ := fun _ => 0)
    hid₁
  have hθ₀O₁ : θ₀ ∈ sliceMap v' θ₀ ⁻¹' ball θ₀ R₀ := by
    rw [mem_preimage, sliceMap_of_slice (θ := θ₀) fun _ _ => rfl]
    exact mem_ball_self hR₀
  obtain ⟨x₁, hx₁J, hu₁, hd₁, hder₁⟩ := exists_good_input hσ θ₀ v' hJ hx₀J hder₀
  obtain ⟨κ, hκ⟩ := exists_mul_deriv_of_cleared hσ hσ' hv' hIH hO₁ hJ hg₁ hΨ₁a
    (fun θ hθ x hx => by simp only [hid₁' θ hθ x hx, mul_zero, add_zero]) hθ₀O₁ hx₁J hu₁ hd₁
    hder₁
  -- `f_{M+1} = κ t' + κ₀` on a slice
  obtain ⟨r, hr, -, hlin⟩ := eq_tw_add_of_cleared hσ hv' hlaw' hO₁ hJ hg₁ (κ := κ)
    (fun θ hθ x hx => by simp only [hid₁' θ hθ x hx, hκ, mul_zero, add_zero]; ring) hθ₀O₁ hx₁J
    hd₁
  set κ₀ := (tower hd hk j φ (M + 1) ∘ sliceMap v' θ₀) θ₀ - κ * tw θ₀ v'
  have hf₁ : ∀ θ ∈ ball θ₀ r, (∀ i, ¬ InNet v' i → θ i = θ₀ i) →
      tower hd hk j φ (M + 1) θ = κ * tw θ v' + κ₀ := by
    intro θ hθ hsl
    have := hlin θ hθ hsl
    rwa [Function.comp_apply, sliceMap_of_slice hsl] at this
  -- the level `M`: `σ'(u') F'^x f_M = σ(u') (∂_t^M h_{σ(u')}(t₀) - κ₀) - κ t' σ(u')`
  set Ψ₀ : ℝ → ℝ := fun z => σ z * (htk K α β M (σ z) (Graph.weight θ₀ v' v ^ 2 / 2) - κ₀)
    with hΨ₀
  have hΨ₀a : AnalyticOnNhd ℝ Ψ₀ univ := fun z _ =>
    (hσ z (mem_univ _)).mul ((((analyticOnNhd_htk K α β M _) (σ z) (mem_univ _)).comp
      (hσ z (mem_univ _))).sub analyticAt_const)
  have hid₀ : ∀ θ ∈ ball θ₀ (min R₀ r), (∀ i, ¬ InNet v' i → θ i = θ₀ i) → ∀ x ∈ J,
      deriv σ (pa σ θ x v') * fderiv ℝ (tower hd hk j φ M) θ (∇ (fun θ' => pa σ θ' x v') θ)
        = Ψ₀ (pa σ θ x v') + tw θ v' * (-κ * σ (pa σ θ x v')) := by
    intro θ hθ hsl x hx
    have hθB : θ ∈ ball θ₀ R₀ := ball_subset_ball (min_le_left _ _) hθ
    have hθr : θ ∈ ball θ₀ r := ball_subset_ball (min_le_right _ _) hθ
    have h1 := htow M x hx θ hθB
    have hw : Graph.weight θ v' v = Graph.weight θ₀ v' v := by
      rw [weight_eq_edgeIdx, weight_eq_edgeIdx]
      exact hsl _ hedge
    rw [hf₁ θ hθr hsl, hw] at h1
    simp only [hΨ₀]
    linear_combination h1
  obtain ⟨hO₀, hg₀, hid₀'⟩ := cleared_sliceMap hσd isOpen_ball
    ((htc M).mono (ball_subset_ball (min_le_left _ _))) (Ψ₂ := fun z => -κ * σ z) hid₀
  have hθ₀O₀ : θ₀ ∈ sliceMap v' θ₀ ⁻¹' ball θ₀ (min R₀ r) := by
    rw [mem_preimage, sliceMap_of_slice (θ := θ₀) fun _ _ => rfl]
    exact mem_ball_self (lt_min hR₀ hr)
  have hκ0 : -κ = 0 := eq_zero_of_cleared_rel hσ hσ' Rel hRP hR hv' hIH hO₀ hJ hg₀ hΨ₀a
    hid₀' hθ₀O₀ hx₁J hu₁ hd₁ hder₁
  -- `κ = 0`: the comparison of coefficients
  refine coeff_eq_zero_of_htk hσc hc hdeg (c := c) fun z => ?_
  have := hκ z
  rw [neg_eq_zero.mp hκ0, zero_mul, zero_mul] at this
  exact this

include hd in
/-- **Lemma `na-lem:single` (b), second assertion.** In a network without biases, let the layer
`m + 1` consist of one neuron `v'` and let `v` be a neuron of the layer `m + 2`. Assume that the
networks ending at `v` and at `v'` have only constant laws, that all exact Laurent pairs at `v'`
with `b_{-1} = 0` are trivial, and that `σ` satisfies `RelData` with `P₂ = -R P₁`, where `R` is
not of degree one (in the paper, `deg R ≥ 2`). Then all exact Laurent pairs at `v` with
`b_{-1} = 0` are trivial: `a_e = b_e = 0` for every exponent `e ≠ 1`. -/
theorem exactAt_laurent_trivial (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd0 : d 0 = 1) (hlaw : NoLawAt False σ (topV hk j)) (hlaw' : NoLawAt False σ (lowV hd hk))
    (hIH : LaurentTrivialAt σ (lowV hd hk)) (Rel : RelData σ) {R : ℝ[X]}
    (hRP : Rel.P2 = -(R * Rel.P1)) (hR : R.natDegree ≠ 1) :
    LaurentTrivialAt σ (topV hk j) := by
  intro A B S a b hex hA hB hb
  have hodd := exactAt_laurent_odd hd hk hd1 j hσ hc hd0 hex S a b hA hB hb
  have hv : ¬ (layered d False).biased (topV hk j) :=
    fun h' => (biased_iff hd (v := topV hk j) (by simp [topV])).mp h'
  -- the odd polynomials `∑ α_i z^{2i+1}`, `∑ β_i z^{2i+1}`
  set K := (S.sup fun e : ℤ => e.toNat) + 1 with hK_def
  have hK : ∀ e ∈ S, e.toNat < K := fun e he =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun e : ℤ => e.toNat) he)
  set α : ℕ → ℝ := fun i => if ((2 * i + 1 : ℕ) : ℤ) ∈ S then a ((2 * i + 1 : ℕ) : ℤ) else 0
    with hα
  set β : ℕ → ℝ := fun i => if ((2 * i + 1 : ℕ) : ℤ) ∈ S then b ((2 * i + 1 : ℕ) : ℤ) else 0
    with hβ
  have hA' : ∀ z ≠ 0, A z = ∑ i ∈ Finset.range K, α i * z ^ (2 * i + 1) := fun z hz => by
    rw [hA z hz, sum_odd_eq (fun e he => (hodd e he).1) hK z]
  have hB' : ∀ z ≠ 0, B z = ∑ i ∈ Finset.range K, β i * z ^ (2 * i + 1) := fun z hz => by
    rw [hB z hz, sum_odd_eq (fun e he => (hodd e he).2) hK z]
  -- the pair `(∑ α_i z^{2i+1}, ∑ β_i z^{2i+1})` is exact: restrict to `u ≠ 0`
  have hex' : ExactAt False σ (topV hk j)
      (fun z => ∑ i ∈ Finset.range K, α i * z ^ (2 * i + 1))
      (fun z => ∑ i ∈ Finset.range K, β i * z ^ (2 * i + 1)) := by
    obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := hex
    obtain ⟨θ₀, hθ₀O, x₀, hx₀J, hw₀, hy₀, -⟩ :=
      exists_generic_single hd hk hd1 hσ hc hd0 j hO hOne hJ hJne
    have hu₀ : pa σ θ₀ x₀ (topV hk j) ≠ 0 := by
      rw [pa_single hd hk hd1, Graph.bias_of_not_biased _ hv, add_zero]
      exact mul_ne_zero hw₀ hy₀
    have hcont : Continuous (fun q : (layered d False).Param × ℝ => pa σ q.1 q.2 (topV hk j)) :=
      (contDiff_pa_prod hσ _ (n := 0)).continuous
    set U := {q : (layered d False).Param × ℝ | q.1 ∈ O ∧ q.2 ∈ J ∧ pa σ q.1 q.2 (topV hk j) ≠ 0}
    have hU : IsOpen U :=
      (hO.preimage continuous_fst).inter ((hJ.preimage continuous_snd).inter
        (isOpen_ne_fun hcont continuous_const))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (θ₀, x₀) ⟨hθ₀O, hx₀J, hu₀⟩
    have hmem : ∀ θ ∈ ball θ₀ r, ∀ x ∈ ball x₀ r, (θ, x) ∈ U := fun θ hθ x hx =>
      hball (by rw [← ball_prod_same]; exact ⟨hθ, hx⟩)
    refine ⟨ball θ₀ r, isOpen_ball, ⟨θ₀, mem_ball_self hr⟩, ball x₀ r, isOpen_ball,
      ⟨x₀, mem_ball_self hr⟩, φ, hφ.mono fun θ hθ => (hmem θ hθ x₀ (mem_ball_self hr)).1,
      fun θ hθ x hx => ?_⟩
    obtain ⟨hθO, hxJ, hu⟩ := hmem θ hθ x hx
    rw [hid θ hθO x hxJ, hA' _ hu, hB' _ hu]
  -- the descent: `h_y` has degree at most `1` in `t`, and `α_1 = 0`
  set P : ℕ → Prop := fun M => ∀ i < K, (α i ≠ 0 → i ≤ M) ∧ (β i ≠ 0 → i + 1 ≤ M) with hP
  have hstep : ∀ M, P (M + 1) → (M + 1 < K → α (M + 1) = 0) ∧ (1 ≤ M → M < K → β M = 0) :=
    fun M hPM => descent_step hd hk hd1 j hσ hc hd0 hlaw hlaw' hIH Rel hRP hR hex' hPM
  have hdown : ∀ n, P (K - n + 1) := by
    intro n
    induction n with
    | zero => exact fun i hi => ⟨fun _ => by omega, fun _ => by omega⟩
    | succ n ih =>
      by_cases hn : K - n = 0
      · rwa [show K - (n + 1) + 1 = K - n + 1 by omega]
      · obtain ⟨h1, h2⟩ := hstep (K - n) ih
        rw [show K - (n + 1) + 1 = K - n by omega]
        intro i hi
        refine ⟨fun hai => ?_, fun hbi => ?_⟩
        · have := (ih i hi).1 hai
          by_contra hgt
          have hi' : i = K - n + 1 := by omega
          exact hai (hi' ▸ h1 (hi' ▸ hi))
        · have := (ih i hi).2 hbi
          by_contra hgt
          have hi' : i = K - n := by omega
          exact hbi (hi' ▸ h2 (by omega) (hi' ▸ hi))
  have hP1 : P 1 := by simpa using hdown K
  have hα1 : 1 < K → α 1 = 0 := (hstep 0 hP1).1
  -- the coefficients
  intro e he he1
  have hconv : a e ≠ 0 ∨ b e ≠ 0 → ∃ i, 1 ≤ i ∧ i < K ∧ α i = a e ∧ β i = b e := by
    intro hab
    have hpo : 0 < e ∧ Odd e := by
      rcases hab with hab | hab
      · exact (hodd e he).1 hab
      · exact (hodd e he).2 hab
    obtain ⟨hpos, k, hk'⟩ := hpo
    have he' : ((2 * k.toNat + 1 : ℕ) : ℤ) = e := by push_cast; omega
    have hlt := hK e he
    refine ⟨k.toNat, by omega, by omega, ?_, ?_⟩
    · simp only [hα]
      rw [he', ite_eq_left he]
    · simp only [hβ]
      rw [he', ite_eq_left he]
  constructor
  · by_contra hae
    obtain ⟨i, hi1, hiK, hai, -⟩ := hconv (Or.inl hae)
    have hle := (hP1 i hiK).1 (hai ▸ hae)
    have hi : i = 1 := by omega
    subst hi
    exact hae (hai ▸ hα1 hiK)
  · by_contra hbe
    obtain ⟨i, hi1, hiK, -, hbi⟩ := hconv (Or.inr hbe)
    have hle := (hP1 i hiK).2 (hbi ▸ hbe)
    omega

end step

end NonPoly

end ConservationLaws
