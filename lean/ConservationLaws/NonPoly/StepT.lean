/-
The induction step of the proof of Theorem `app-thm:nonpoly` in the case `R ∈ 𝒯`
(sections/appendix/c-no-laws.tex, proof of the theorem, paragraph "The case `R ∈ 𝒯`").

Let `(na-eq:R)` hold with `R = -(a z + b) ∈ 𝒯`, that is `P₂ = (a z + b) P₁`, and put
`q = σ + (a z + b) σ'`, so that `P₁ q = -P₀`. Let `o` be a neuron of the layer `m + 2`, `u_l` the
pre-activations of the layer `m + 1` and `v_l = w_{l o}`. For a law `Φ` the two identities of
`na-eq:three` read

* `v_l F_l^x Φ = (a u_l(x) + b) ∂_{v_l} Φ` (`split_trivialR`),
* `∂_β Φ + Σ_l q(u_l(x)) ∂_{v_l} Φ = 0` (`law_trivialR`).

With `φ_l = b·b_l + a·(½‖ω_l‖² + ½ b_l²)` (equation `na-eq:trivial`) we have
`F_l^x φ_l = a u_l(x) + b`, and near a parameter with `v_i ≠ 0` the function
`Ψ(θ, Λ) = Φ(θ with v_i = ε √(2 (Λ - φ_i(θ))))` satisfies `F_i^x Ψ = 0`: this is the coordinate
`Λ_i = n_i + φ_i` of Lemma `na-lem:lift`. By the induction hypothesis `Ψ` does not depend on the
row of `u_i`. We scale this row by `1 + t`: the other terms of the second identity do not change,
so `v_i q(u_i(x)) ∂_Λ Ψ` does not change. For two values of `Λ` this gives `φ_i` constant along
the scaling, which forces `a = b = 0` at a generic parameter, unless `q(u_i(x)) = 0` or
`∂_{v_i} Φ = 0`. The paper varies the row with `u_i(x)` fixed instead; the scaling of the row is
used here because it acts on `u_i` and `φ_i` by explicit formulas.

* `noLawAt_succ_trivialR`: the step for `R ∈ 𝒯` and `q ≠ 0`.
* `stepAt_trivialR_biased`, `stepAt_trivialR_unbiased`: the case `R ∈ 𝒯` of the proof, where
  `q = 0` is excluded by (H) with biases and by `σ` not a polynomial without biases
  (Proposition `app-prop:classH`).
* `noLaw_withBiases_nonPoly_of_notExact`, `noLaw_withoutBiases_nonPoly_of_notExact`: Theorem
  `app-thm:nonpoly`, given that `R` is not exact below the top layer when `R ∉ 𝒯`. With biases
  the hypothesis is that `σ` does not have (H); for `σ` analytic and not a polynomial this is the
  hypothesis `σ ≠ c e^{γ z}` of the paper (Proposition `app-prop:classH`).
-/
import ConservationLaws.NonPoly.Unified

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Preliminaries -/

/-- **Clearing `P(u_v(x))`** for a continuous function of the input. -/
theorem eq_zero_of_mul_eval {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {P : ℝ[X]} (hP : P ≠ 0)
    (θ : (layered d wb).Param) (v : LayeredVertex d) (hnc : ∃ x x', pa σ θ x v ≠ pa σ θ x' v)
    {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, P.eval (pa σ θ x v) * g x = 0) (x : ℝ) :
    g x = 0 := by
  have hfa : AnalyticOnNhd ℝ (fun x => P.eval (pa σ θ x v)) univ := fun x _ =>
    (AnalyticOnNhd.eval_polynomial P _ (mem_univ _)).comp (analyticAt_pa_input hσ θ v x)
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hP
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ v x).continuousAt) hnc
  have hdense := dense_ne_zero hfa hx₀
  have hsub : {x | P.eval (pa σ θ x v) ≠ 0} ⊆ {x | g x = 0} := fun x hx =>
    (mul_eq_zero.mp (h0 x)).resolve_left hx
  have hcl : IsClosed {x | g x = 0} := isClosed_eq hg continuous_const
  have := hcl.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact this (mem_univ x)

/-- A real-analytic function which is not identically zero does not vanish identically along a
continuous nonconstant function. -/
theorem exists_comp_ne_zero {q : ℝ → ℝ} (hq : AnalyticOnNhd ℝ q univ) {z₀ : ℝ} (hz₀ : q z₀ ≠ 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hnc : ∃ x x', g x ≠ g x') : ∃ x, q (g x) ≠ 0 := by
  obtain ⟨x, x', hxx⟩ := hnc
  have hlt : min (g x) (g x') < max (g x) (g x') := by
    rcases lt_or_gt_of_ne hxx with hl | hl
    · simp [hl, hl.le]
    · simp [hl, hl.le]
  obtain ⟨z, hzI, hz⟩ := (dense_ne_zero hq hz₀).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr hlt)
  obtain ⟨y, hy⟩ : z ∈ range g := by
    have hz' : z ∈ Icc (min (g x) (g x')) (max (g x) (g x')) := Ioo_subset_Icc_self hzI
    rcases le_total (g x) (g x') with hl | hl
    · exact intermediate_value_univ x x' hg (by simpa [hl] using hz')
    · exact intermediate_value_univ x' x hg (by simpa [hl] using hz')
  exact ⟨y, by rw [hy]; exact hz⟩

/-- A neuron whose pre-activation is not constant has a nonzero incoming weight. -/
theorem tw_ne_zero_of_nonconst {σ : ℝ → ℝ} (θ : (layered d wb).Param) (v : LayeredVertex d)
    (hnc : ∃ x x', pa σ θ x v ≠ pa σ θ x' v) : tw θ v ≠ 0 := by
  intro h0
  have hsum : ∑ a, Graph.weight θ a v ^ 2 = 0 := by
    unfold tw at h0
    linarith
  have hw : ∀ a, Graph.weight θ a v = 0 := fun a =>
    (pow_eq_zero_iff two_ne_zero).mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => sq_nonneg (Graph.weight θ a v))).mp hsum a (Finset.mem_univ _))
  obtain ⟨x, x', hxx⟩ := hnc
  apply hxx
  unfold pa
  rw [Graph.pre_eq, Graph.pre_eq]
  simp [hw]

/-- A continuous linear functional on `ℝ^ι` in coordinates. -/
theorem clm_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (g : EuclideanSpace ℝ ι) :
    L g = ∑ k, g k * L (EuclideanSpace.single k 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr g]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]

/-! ### The function `φ = b·b_v + a·(½‖ω_v‖² + ½ b_v²)` -/

/-- The function of the row of `v` with `F^x φ = a u_v(x) + b` (equation `na-eq:trivial`). -/
noncomputable def phiT (a b : ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) : ℝ :=
  b * Graph.bias θ v + a * (tw θ v + 1 / 2 * Graph.bias θ v ^ 2)

/-- The derivative of `phiT`. -/
noncomputable def phiTL (a b : ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) :
    (layered d wb).Param →L[ℝ] ℝ :=
  b • Graph.biasL v + a • ((∑ c, Graph.weight θ c v • (Graph.weightL c v :
    (layered d wb).Param →L[ℝ] ℝ)) + Graph.bias θ v • Graph.biasL v)

theorem hasFDerivAt_phiT (a b : ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) :
    HasFDerivAt (fun θ' => phiT a b θ' v) (phiTL a b θ v) θ := by
  have hb := Graph.hasFDerivAt_bias (G := layered d wb) v θ
  have h := (hb.const_mul b).fun_add (((hasFDerivAt_tw θ v).fun_add
    ((hb.pow 2).const_mul (1 / 2 : ℝ))).const_mul a)
  unfold phiT
  refine h.congr_fderiv ?_
  ext g
  simp only [phiTL, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  push_cast
  ring

theorem contDiff_phiT (a b : ℝ) (v : LayeredVertex d) :
    ContDiff ℝ ∞ (fun θ : (layered d wb).Param => phiT a b θ v) :=
  (contDiff_const.mul (Graph.contDiff_bias v)).add (contDiff_const.mul ((contDiff_tw v).add
    (contDiff_const.mul ((Graph.contDiff_bias v).pow 2))))

/-- **`F^x φ = a u(x) + b`**, with `b = 0` at a neuron without bias. -/
theorem phiTL_gradient {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {a b : ℝ}
    (θ : (layered d wb).Param) (x : ℝ) {v : LayeredVertex d}
    (hb0 : ¬ (layered d wb).biased v → b = 0) :
    phiTL a b θ v (∇ (fun θ' => pa σ θ' x v) θ) = a * pa σ θ x v + b := by
  have e1 := fderiv_tw_gradient hσ θ x v
  rw [(hasFDerivAt_tw θ v).fderiv] at e1
  unfold phiTL
  simp only [add_apply, smul_apply, smul_eq_mul, e1,
    Graph.biasL_apply, bias_gradient_pa hσ]
  by_cases hbv : (layered d wb).biased v
  · rw [ite_eq_left hbv]
    ring
  · rw [ite_eq_right hbv, hb0 hbv, Graph.bias_of_not_biased θ hbv]
    ring

/-- `φ` depends only on the row of `v`. -/
theorem phiTL_eq_zero (a b : ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d)
    {g : (layered d wb).Param} (hg : ∀ k, tgt k = v → g k = 0) : phiTL a b θ v g = 0 := by
  have hb : Graph.bias g v = 0 := by
    unfold Graph.bias
    split_ifs with hbv
    · exact hg (Sum.inr ⟨v, hbv⟩) rfl
    · rfl
  have hw : ∀ c, Graph.weight g c v = 0 := by
    intro c
    unfold Graph.weight
    split_ifs with hcv
    · exact hg (Sum.inl ⟨(c, v), hcv⟩) rfl
    · rfl
  unfold phiTL
  simp [hb, hw]

/-- `φ` along the scaling of the row of `v`. -/
theorem phiT_rowScale (a b : ℝ) (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param) :
    phiT a b (rowScale v s θ) v
      = s * (b * Graph.bias θ v) + s ^ 2 * (a * (tw θ v + 1 / 2 * Graph.bias θ v ^ 2)) := by
  unfold phiT tw
  simp only [bias_rowScale, weight_rowScale, ↓reduceIte, mul_pow, ← Finset.mul_sum]
  ring

/-- `q = σ + (a z + b) σ'`: `(na-eq:R)` reads `σ - R σ' = q` with `R = -(a z + b)`. -/
noncomputable def qT (σ : ℝ → ℝ) (a b : ℝ) (z : ℝ) : ℝ := σ z + (a * z + b) * deriv σ z

/-- Squaring `ε √A x = ε √B y` with `ε² = 1`. -/
theorem mul_sq_eq_of_sqrt {ε A B x y : ℝ} (hε : ε * ε = 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ε * √A * x = ε * √B * y) : A * x ^ 2 = B * y ^ 2 := by
  have h2 := congrArg (fun z => z ^ 2) h
  simp only [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at h2
  have hε' : ε ^ 2 = 1 := by rw [sq]; exact hε
  rw [hε'] at h2
  linarith

section trivialR

variable {σ : ℝ → ℝ} {m : ℕ} (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1)
  (j : Fin (d ⟨m + 1 + 1, hm⟩))

/-- **The first identity of `na-eq:three` for `R ∈ 𝒯`**: `v_i F_i^x Φ = (a u_i(x) + b) ∂_{v_i} Φ`
on `U`. -/
theorem split_trivialR (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ)
    {a b : ℝ} (hab : A.P2 = (C a * X + C b) * A.P1) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0)
    (i : Fin (d ⟨m + 1, hm1⟩)) :
    ∀ θ ∈ U, ∀ x, Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ)
      = (a * pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ + b)
        * Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
  intro θ hθ x
  have hsplit := law_split_rel hm1 hm j i hσ hc A hd hd0 hU hΦ hann
  have hW : ∀ θ', Graph.weight (∇ Φ θ') ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
      = fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1) := fun θ' =>
    weight_eq_fderiv Φ θ' _ _ (show (layered d wb).adj (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d)
      ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)
  have hσc : Continuous σ := hσ.continuous
  have hcont : ∀ θ' ∈ U, ContinuousAt (fun θ' =>
      Graph.weight θ' ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, i⟩) θ')
        - (a * pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩ + b)
          * fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1)) θ' := by
    intro θ' hθ'
    have hpa : Continuous fun θ'' : (layered d wb).Param => pa σ θ'' x ⟨⟨m + 1, hm1⟩, i⟩ :=
      Graph.continuous_pre hσc (fun _ => x) _
    have hdΦ : ContinuousAt (fderiv ℝ Φ) θ' :=
      (hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hθ')
    have hgrad : Continuous fun θ'' : (layered d wb).Param =>
        ∇ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) θ'' :=
      (contDiff_gradient_of_contDiff (Graph.contDiff_pre hσ.contDiff (fun _ => x) _)).continuous
    exact ((continuous_weight _ _).continuousAt.mul (hdΦ.clm_apply hgrad.continuousAt)).sub
      (((continuousAt_const.mul hpa.continuousAt).add continuousAt_const).mul
        (hdΦ.clm_apply continuousAt_const))
  have h0 : ∀ θ' ∈ U ∩ {θ' | ∃ x x', pa σ (id θ') x ⟨⟨m + 1, hm1⟩, i⟩
      ≠ pa σ (id θ') x' ⟨⟨m + 1, hm1⟩, i⟩},
      Graph.weight θ' ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, i⟩) θ')
        - (a * pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩ + b)
          * fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1) = 0 := by
    rintro θ' ⟨hθ'U, hnc⟩
    have hg : Continuous fun y => Graph.weight θ' ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' y ⟨⟨m + 1, hm1⟩, i⟩) θ')
        - (a * pa σ θ' y ⟨⟨m + 1, hm1⟩, i⟩ + b)
          * fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1) :=
      continuous_iff_continuousAt.mpr fun y =>
        (continuousAt_const.mul (analyticAt_fderiv_gradient_pa hσ Φ θ' _ y).continuousAt).sub
          (((continuousAt_const.mul (analyticAt_pa_input hσ θ' _ y).continuousAt).add
            continuousAt_const).mul continuousAt_const)
    refine eq_zero_of_mul_eval hσ A.hP1 θ' _ hnc hg (fun y => ?_) x
    have h1 := hsplit θ' hθ'U y
    unfold splitDefect at h1
    have h2 : Graph.weight θ' ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * A.P1.eval (pa σ θ' y ⟨⟨m + 1, hm1⟩, i⟩)
        * fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' y ⟨⟨m + 1, hm1⟩, i⟩) θ')
        - fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1)
          * A.P2.eval (pa σ θ' y ⟨⟨m + 1, hm1⟩, i⟩) = 0 := h1
    simp only [hab, eval_mul, eval_add, eval_C, eval_X] at h2
    linear_combination h2
  have := eq_zero_of_dense hU (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i
    (e₀ := onesParam) (fun _ _ => rfl)) hcont h0 θ hθ
  rw [hW]
  linear_combination this

/-- **The second identity of `na-eq:three` for `R ∈ 𝒯`**:
`∂_β Φ + Σ_l q(u_l(x)) ∂_{v_l} Φ = 0` on `U`. -/
theorem law_trivialR (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {a b : ℝ}
    {U : Set (layered d wb).Param} {Φ : (layered d wb).Param → ℝ}
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0)
    (hI1 : ∀ i, ∀ θ ∈ U, ∀ x, Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ)
      = (a * pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ + b)
        * Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩) :
    ∀ θ ∈ U, ∀ x, (∑ l, Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * qT σ a b (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩))
      + Graph.bias (∇ Φ θ) ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0 := by
  intro θ hθ x
  have h1 := hann θ hθ x
  rw [fderiv_gradient_comm, fderiv_pa_out hσ hd hm1 hm j θ (∇ Φ θ) x] at h1
  rw [← h1]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 := hI1 l θ hθ x
  rw [← fderiv_gradient_comm]
  unfold qT
  linear_combination (-(deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩))) * h2


/-- **The case `R ∈ 𝒯` at a generic parameter.** Let `θ₀ ∈ U` with `∂_{v_i} Φ ≠ 0`,
`v_i ≠ 0`, `u_i` not constant, `q(u_i(x₀)) ≠ 0`, and `b_i ≠ 0` if `u_i` has a bias. Then the two
identities of `na-eq:three` and the induction hypothesis at `u_i` force `a = b = 0`, which is
impossible. -/
theorem false_of_trivialR (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ) {a b : ℝ}
    (hab : A.P2 = (C a * X + C b) * A.P1) (i : Fin (d ⟨m + 1, hm1⟩))
    (hb0 : ¬ (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩ → b = 0)
    (hlaw : NoLawAt wb σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hI1 : ∀ θ ∈ U, ∀ x, Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ)
      = (a * pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ + b)
        * Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
    (hI2 : ∀ θ ∈ U, ∀ x, (∑ l, Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * qT σ a b (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩))
      + Graph.bias (∇ Φ θ) ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0)
    {θ₀ : (layered d wb).Param} (hθ₀ : θ₀ ∈ U)
    (hD0 : Graph.weight (∇ Φ θ₀) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0)
    (hv0 : θ₀ (eIdx hm1 hm j i) ≠ 0)
    (hnc : ∃ x x', pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ₀ x' ⟨⟨m + 1, hm1⟩, i⟩)
    {x₀ : ℝ} (hq0 : qT σ a b (pa σ θ₀ x₀ ⟨⟨m + 1, hm1⟩, i⟩) ≠ 0)
    (hB0 : (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩ → Graph.bias θ₀ ⟨⟨m + 1, hm1⟩, i⟩ ≠ 0) :
    False := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set e : (layered d wb).Param := EuclideanSpace.single (eIdx hm1 hm j i) 1 with he
  set φ : (layered d wb).Param → ℝ := fun ζ => phiT a b ζ ⟨⟨m + 1, hm1⟩, i⟩ with hφ
  set w₀ : ℝ := θ₀ (eIdx hm1 hm j i) with hw₀
  set ε : ℝ := w₀ / |w₀| with hε
  have hε2 : ε * ε = 1 := by
    rw [hε, div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 hv0)]
  set Θ : (layered d wb).Param × ℝ → (layered d wb).Param :=
    fun p => p.1 + (ε * √(2 * (p.2 - φ p.1)) - p.1 (eIdx hm1 hm j i)) • e with hΘ
  set kk : (layered d wb).Param × ℝ → ℝ := fun p => ε / √(2 * (p.2 - φ p.1)) with hkk
  set Θ' : (layered d wb).Param × ℝ → ((layered d wb).Param × ℝ →L[ℝ] (layered d wb).Param) :=
    fun p => ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ
      + ((kk p) • (ContinuousLinearMap.snd ℝ (layered d wb).Param ℝ
          - (phiTL a b p.1 ⟨⟨m + 1, hm1⟩, i⟩).comp
            (ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ))
        - (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) : (layered d wb).Param →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ)).smulRight e with hΘ'
  -- the weights as derivatives
  have hWeq : ∀ θ' (l : Fin (d ⟨m + 1, hm1⟩)),
      Graph.weight (∇ Φ θ') ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        = fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j l) 1) := fun θ' l =>
    weight_eq_fderiv Φ θ' _ _ (show (layered d wb).adj (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d)
      ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)
  -- coordinates of `Θ`
  have he_ne : ∀ k, k ≠ eIdx hm1 hm j i → e k = 0 := fun k hk => by
    rw [he, PiLp.single_apply, ite_eq_right hk]
  have he_e : e (eIdx hm1 hm j i) = 1 := by
    rw [he, PiLp.single_apply, ite_eq_left rfl]
  have hΘ_ne : ∀ p k, k ≠ eIdx hm1 hm j i → Θ p k = p.1 k := by
    intro p k hk
    simp only [hΘ, PiLp.add_apply, PiLp.smul_apply, he_ne k hk, smul_zero, add_zero]
  have hΘ_e : ∀ p, Θ p (eIdx hm1 hm j i) = ε * √(2 * (p.2 - φ p.1)) := by
    intro p
    simp only [hΘ, PiLp.add_apply, PiLp.smul_apply, he_e, smul_eq_mul, mul_one]
    ring
  have hΘ_low : ∀ p (l : Fin (d ⟨m + 1, hm1⟩)) k,
      InNet (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) k → p.1 k = Θ p k :=
    fun p l k hk => (hΘ_ne p k fun hke => not_low_eIdx hm1 hm j i
      (by rw [← hke]; exact low_of_inNet rfl hk)).symm
  -- the derivative of `Θ`
  have hφc : ContDiff ℝ ∞ φ := contDiff_phiT a b _
  have hΘd : ∀ p : (layered d wb).Param × ℝ, 0 < p.2 - φ p.1 → HasFDerivAt Θ (Θ' p) p := by
    intro p hp
    have hin : HasFDerivAt (fun p : (layered d wb).Param × ℝ => p.2 - φ p.1)
        (ContinuousLinearMap.snd ℝ (layered d wb).Param ℝ
          - (phiTL a b p.1 ⟨⟨m + 1, hm1⟩, i⟩).comp
            (ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ)) p :=
      hasFDerivAt_snd.sub ((hasFDerivAt_phiT a b p.1 _).comp p hasFDerivAt_fst)
    have hsq : √(2 * (p.2 - φ p.1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos two_pos hp)
    have hs : HasDerivAt (fun y : ℝ => ε * √(2 * y)) (kk p) (p.2 - φ p.1) := by
      have := (((hasDerivAt_id' (p.2 - φ p.1)).const_mul 2).sqrt
        (mul_ne_zero two_ne_zero hp.ne')).const_mul ε
      refine this.congr_deriv ?_
      simp only [hkk]
      field_simp
    have h2 : HasFDerivAt (fun p : (layered d wb).Param × ℝ => p.1 (eIdx hm1 hm j i))
        ((EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) : (layered d wb).Param →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ)) p :=
      ((EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) : (layered d wb).Param →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (layered d wb).Param ℝ)).hasFDerivAt
    have h1 := HasDerivAt.comp_hasFDerivAt (f := fun p : (layered d wb).Param × ℝ => p.2 - φ p.1)
      p hs hin
    exact hasFDerivAt_fst.add ((h1.sub h2).smul_const e)
  have hΘ'v : ∀ p (g : (layered d wb).Param) (μ : ℝ), Θ' p (g, μ)
      = g + (kk p * (μ - phiTL a b p.1 ⟨⟨m + 1, hm1⟩, i⟩ g) - g (eIdx hm1 hm j i)) • e := by
    intro p g μ
    simp [hΘ']
  have hΘc : Continuous Θ :=
    continuous_fst.add (((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_snd.sub (hφc.continuous.comp continuous_fst))))).sub
      ((EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) :
        (layered d wb).Param →L[ℝ] ℝ).continuous.comp continuous_fst)).smul continuous_const)
  -- the domain and `Ψ = Φ ∘ Θ`
  set W : Set ((layered d wb).Param × ℝ) := {p | 0 < p.2 - φ p.1} ∩ Θ ⁻¹' U with hW
  have hWo : IsOpen W := (isOpen_lt continuous_const
    (continuous_snd.sub (hφc.continuous.comp continuous_fst))).inter (hU.preimage hΘc)
  have hΦd : ∀ p ∈ W, DifferentiableAt ℝ Φ (Θ p) := fun p hp =>
    (hΦ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp.2)
  set Ψ : (layered d wb).Param × ℝ → ℝ := fun p => Φ (Θ p) with hΨ
  have hfd : ∀ p ∈ W, fderiv ℝ Ψ p = (fderiv ℝ Φ (Θ p)).comp (Θ' p) := fun p hp =>
    ((hΦd p hp).hasFDerivAt.comp p (hΘd p hp.1)).fderiv
  have hΨc : ContDiffOn ℝ 1 Ψ W := by
    refine hΦ.comp (fun p hp => ContDiffAt.contDiffWithinAt ?_) fun p hp => hp.2
    have hne : 2 * (p.2 - φ p.1) ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hp.1)
    have hφ1 : ContDiffAt ℝ 1 (fun q : (layered d wb).Param × ℝ => φ q.1) p :=
      (hφc.of_le (by exact_mod_cast le_top)).contDiffAt.comp p contDiffAt_fst
    have hin : ContDiffAt ℝ 1 (fun q : (layered d wb).Param × ℝ => 2 * (q.2 - φ q.1)) p :=
      contDiffAt_const.mul (contDiffAt_snd.sub hφ1)
    have hsq : ContDiffAt ℝ 1 (fun q : (layered d wb).Param × ℝ => √(2 * (q.2 - φ q.1))) p :=
      ContDiffAt.comp (g := fun y : ℝ => √y) (f := fun q : (layered d wb).Param × ℝ =>
        2 * (q.2 - φ q.1)) p (Real.contDiffAt_sqrt hne) hin
    exact contDiffAt_fst.add (((contDiffAt_const.mul hsq).sub
      ((EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) :
        (layered d wb).Param →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffAt).smul
      (contDiffAt_const (c := e)))
  have hkV : ∀ p ∈ W, kk p * (ε * √(2 * (p.2 - φ p.1))) = 1 := by
    intro p hp
    have hsq : √(2 * (p.2 - φ p.1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos two_pos hp.1)
    calc kk p * (ε * √(2 * (p.2 - φ p.1)))
        = (ε * ε) * (√(2 * (p.2 - φ p.1)) / √(2 * (p.2 - φ p.1))) := by
          simp only [hkk]; ring
      _ = 1 := by rw [hε2, div_self hsq, one_mul]
  -- the derivatives of `Ψ`
  have hE1 : ∀ p ∈ W, fderiv ℝ Ψ p (0, 1)
      = kk p * Graph.weight (∇ Φ (Θ p)) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
    intro p hp
    rw [hfd p hp, ContinuousLinearMap.comp_apply, hΘ'v, hWeq]
    simp [he]
  have hE2 : ∀ p ∈ W, ∀ k, tgt k ≠ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) →
      k ≠ eIdx hm1 hm j i →
      fderiv ℝ Ψ p (EuclideanSpace.single k 1, 0)
        = fderiv ℝ Φ (Θ p) (EuclideanSpace.single k 1) := by
    intro p hp k hk hke
    have h0 : phiTL a b p.1 ⟨⟨m + 1, hm1⟩, i⟩ (EuclideanSpace.single k 1) = 0 :=
      phiTL_eq_zero a b p.1 _ fun k' hk' => by
        rw [PiLp.single_apply, ite_eq_right]
        rintro rfl
        exact hk hk'
    have h1 : (EuclideanSpace.single k (1 : ℝ) : (layered d wb).Param) (eIdx hm1 hm j i) = 0 := by
      rw [PiLp.single_apply, ite_eq_right (Ne.symm hke)]
    rw [hfd p hp, ContinuousLinearMap.comp_apply, hΘ'v, h0, h1]
    simp
  have hE3 : ∀ p ∈ W, ∀ x,
      fderiv ℝ Ψ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) p.1, 0) = 0 := by
    intro p hp x
    have hz : (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) p.1) (eIdx hm1 hm j i) = 0 :=
      gradient_pa_apply_eq_zero hσd p.1 x _ fun hin => not_low_eIdx hm1 hm j i
        (low_of_inNet rfl hin)
    rw [hfd p hp, ContinuousLinearMap.comp_apply, hΘ'v, phiTL_gradient hσd p.1 x hb0, hz,
      map_add, map_smul, smul_eq_mul, gradient_pa_congr σ x _ (hΘ_low p i),
      pa_congr σ x _ (hΘ_low p i)]
    have h1 := hI1 (Θ p) hp.2 x
    rw [weight_eq_eIdx, hΘ_e, hWeq] at h1
    have h2 := hkV p hp
    linear_combination (kk p) * h1
      - fderiv ℝ Φ (Θ p) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) (Θ p)) * h2
  -- `Ψ` does not depend on the row of `u_i`
  set g : (layered d wb).Param := rowPart ⟨⟨m + 1, hm1⟩, i⟩ θ₀ with hg
  have hrow : ∀ p ∈ W, fderiv ℝ Ψ p (g, 0) = 0 := by
    rintro ⟨ζ, Λ⟩ hp
    set S : Set (layered d wb).Param := {ζ' | (ζ', Λ) ∈ W} with hS
    have hSo : IsOpen S := hWo.preimage (continuous_id.prodMk continuous_const)
    set ΨΛ : (layered d wb).Param → ℝ := fun ζ' => Ψ (ζ', Λ) with hΨΛ
    have hfdΛ : ∀ ζ' ∈ S, ∀ g', fderiv ℝ ΨΛ ζ' g' = fderiv ℝ Ψ (ζ', Λ) (g', 0) := by
      intro ζ' hζ' g'
      have hΨd : DifferentiableAt ℝ Ψ (ζ', Λ) :=
        (hΨc.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds hζ')
      have hinc : HasFDerivAt (fun ζ'' : (layered d wb).Param => (ζ'', Λ))
          ((ContinuousLinearMap.id ℝ (layered d wb).Param).prod 0) ζ' :=
        (hasFDerivAt_id ζ').prodMk (hasFDerivAt_const Λ ζ')
      rw [show ΨΛ = Ψ ∘ (fun ζ'' : (layered d wb).Param => (ζ'', Λ)) from rfl,
        (hΨd.hasFDerivAt.comp ζ' hinc).fderiv]
      rfl
    have hΨΛc : ContDiffOn ℝ 1 ΨΛ S :=
      hΨc.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun ζ' h => h
    have hannΛ : ∀ ζ' ∈ S, ∀ x : ℝ,
        fderiv ℝ ΨΛ ζ' (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) ζ') = 0 := by
      intro ζ' hζ' x
      rw [hfdΛ ζ' hζ']
      exact hE3 (ζ', Λ) hζ' x
    have hNL := hlaw S hSo ΨΛ hΨΛc hannΛ
    rw [← hfdΛ ζ hp, clm_apply_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : tgt k = (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d)
    · rw [hNL ζ hp k (Or.inr hk), mul_zero]
    · rw [show g k = 0 from ite_eq_right hk, zero_mul]
  -- the two base points
  set Λ₀ : ℝ := w₀ ^ 2 / 2 + φ θ₀ with hΛ₀
  have hsq0 : √(2 * (Λ₀ - φ θ₀)) = |w₀| := by
    rw [show Λ₀ - φ θ₀ = w₀ ^ 2 / 2 by rw [hΛ₀]; ring, mul_div_cancel₀ _ two_ne_zero,
      Real.sqrt_sq_eq_abs]
  have hΘ0 : Θ (θ₀, Λ₀) = θ₀ := by
    show θ₀ + (ε * √(2 * (Λ₀ - φ θ₀)) - θ₀ (eIdx hm1 hm j i)) • e = θ₀
    rw [hsq0, hε, div_mul_cancel₀ _ (abs_ne_zero.mpr hv0), ← hw₀, sub_self, zero_smul, add_zero]
  have hp₀ : (θ₀, Λ₀) ∈ W := by
    refine ⟨?_, ?_⟩
    · show 0 < Λ₀ - φ θ₀
      rw [hΛ₀]
      have : 0 < w₀ ^ 2 := by positivity
      linarith
    · show Θ (θ₀, Λ₀) ∈ U
      rw [hΘ0]
      exact hθ₀
  have hcontδ : Continuous fun δ : ℝ => ((θ₀, Λ₀ + δ) : (layered d wb).Param × ℝ) :=
    continuous_const.prodMk (continuous_const.add continuous_id)
  have hev1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ((θ₀, Λ₀ + δ) : (layered d wb).Param × ℝ) ∈ W :=
    hcontδ.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact hWo.mem_nhds hp₀)
  have hev2 : ∀ᶠ δ in 𝓝 (0 : ℝ), fderiv ℝ Φ (Θ (θ₀, Λ₀ + δ)) e ≠ 0 := by
    have hdΦ : ContinuousAt (fderiv ℝ Φ) (Θ (θ₀, Λ₀ + 0)) := by
      rw [add_zero, hΘ0]
      exact (hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hθ₀)
    have hc1 : ContinuousAt (fun δ : ℝ => fderiv ℝ Φ (Θ (θ₀, Λ₀ + δ)) e) 0 :=
      (ContinuousAt.comp (g := fderiv ℝ Φ) (f := fun δ : ℝ => Θ (θ₀, Λ₀ + δ)) (x := 0) hdΦ
        (hΘc.comp hcontδ).continuousAt).clm_apply continuousAt_const
    have h0 : fderiv ℝ Φ (Θ (θ₀, Λ₀ + 0)) e ≠ 0 := by
      rw [add_zero, hΘ0, he, ← hWeq]
      exact hD0
    exact hc1.eventually_ne h0
  obtain ⟨δ, ⟨hδW, hδD⟩, hδ0⟩ :=
    (((hev1.and hev2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[≠] (0 : ℝ))
  have hδ0' : δ ≠ 0 := hδ0
  set p₀ : (layered d wb).Param × ℝ := (θ₀, Λ₀) with hp₀d
  set p₁ : (layered d wb).Param × ℝ := (θ₀, Λ₀ + δ) with hp₁d
  have hDne : ∀ p ∈ W, fderiv ℝ Φ (Θ p) e ≠ 0 → fderiv ℝ Ψ p (0, 1) ≠ 0 := by
    intro p hp hne
    rw [hE1 p hp, hWeq]
    refine mul_ne_zero ?_ hne
    have := hkV p hp
    intro h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hD₀ : fderiv ℝ Ψ p₀ (0, 1) ≠ 0 := hDne p₀ hp₀ (by rw [hΘ0, he, ← hWeq]; exact hD0)
  have hD₁ : fderiv ℝ Ψ p₁ (0, 1) ≠ 0 := hDne p₁ hδW hδD
  -- the comparison along the scaling of the row of `u_i`
  set u₀ : ℝ := pa σ θ₀ x₀ ⟨⟨m + 1, hm1⟩, i⟩ with hu₀
  have hcmp : ∀ p ∈ W, p.1 = θ₀ → fderiv ℝ Ψ p (0, 1) ≠ 0 → ∀ t : ℝ,
      p + t • ((g, 0) : (layered d wb).Param × ℝ) ∈ W →
      fderiv ℝ Ψ (p + t • ((g, 0) : (layered d wb).Param × ℝ)) = fderiv ℝ Ψ p →
      (p.2 - φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)) * qT σ a b ((1 + t) * u₀) ^ 2
        = (p.2 - φ θ₀) * qT σ a b u₀ ^ 2 := by
    intro p hp hp1 hD t hpt hft
    set p' := p + t • ((g, 0) : (layered d wb).Param × ℝ) with hp'
    have hp'1 : p'.1 = rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀ := by
      simp only [hp', Prod.fst_add, Prod.smul_fst, hp1, hg, rowScale, add_sub_cancel_left]
    have hp'2 : p'.2 = p.2 := by simp [hp']
    have h2' := hI2 (Θ p') hpt.2 x₀
    have h2 := hI2 (Θ p) hp.2 x₀
    have hu : ∀ q : (layered d wb).Param × ℝ, ∀ l : Fin (d ⟨m + 1, hm1⟩),
        pa σ (Θ q) x₀ ⟨⟨m + 1, hm1⟩, l⟩ = pa σ q.1 x₀ ⟨⟨m + 1, hm1⟩, l⟩ :=
      fun q l => (pa_congr σ x₀ _ (hΘ_low q l)).symm
    simp only [hu] at h2' h2
    rw [hp'1] at h2'
    rw [hp1] at h2
    have ho_ne : (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) ≠ ⟨⟨m + 1, hm1⟩, i⟩ := by
      intro h0
      have := congrArg (fun v : LayeredVertex d => v.1.val) h0
      simp at this
    have hWl : ∀ l, l ≠ i →
        Graph.weight (∇ Φ (Θ p')) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          = Graph.weight (∇ Φ (Θ p)) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
      intro l hl
      have hne : eIdx (wb := wb) hm1 hm j l ≠ eIdx hm1 hm j i := fun h0 =>
        hl ((eIdx_inj hm1 hm j).mp h0)
      rw [hWeq, hWeq, ← hE2 p' hpt (eIdx hm1 hm j l) ho_ne hne,
        ← hE2 p hp (eIdx hm1 hm j l) ho_ne hne, hft]
    have hB : Graph.bias (∇ Φ (Θ p')) ⟨⟨m + 1 + 1, hm⟩, j⟩
        = Graph.bias (∇ Φ (Θ p)) ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
      unfold Graph.bias
      split_ifs with hbo
      · have hne : (Sum.inr ⟨⟨⟨m + 1 + 1, hm⟩, j⟩, hbo⟩ : (layered d wb).Index)
            ≠ eIdx hm1 hm j i := by simp [eIdx, edgeIdxOf]
        rw [← fderiv_single_eq, ← fderiv_single_eq,
          ← hE2 p' hpt (Sum.inr ⟨⟨⟨m + 1 + 1, hm⟩, j⟩, hbo⟩) ho_ne hne,
          ← hE2 p hp (Sum.inr ⟨⟨⟨m + 1 + 1, hm⟩, j⟩, hbo⟩) ho_ne hne, hft]
      · rfl
    have hWi : ∀ q ∈ W, Graph.weight (∇ Φ (Θ q)) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        = ε * √(2 * (q.2 - φ q.1)) * fderiv ℝ Ψ q (0, 1) := by
      intro q hq
      rw [hE1 q hq]
      have := hkV q hq
      linear_combination (-(Graph.weight (∇ Φ (Θ q)) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)) * this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2' h2
    have hrest : ∑ l ∈ Finset.univ.erase i,
        Graph.weight (∇ Φ (Θ p')) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * qT σ a b (pa σ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀) x₀ ⟨⟨m + 1, hm1⟩, l⟩)
        = ∑ l ∈ Finset.univ.erase i,
          Graph.weight (∇ Φ (Θ p)) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
            * qT σ a b (pa σ θ₀ x₀ ⟨⟨m + 1, hm1⟩, l⟩) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hne : (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ≠ ⟨⟨m + 1, hm1⟩, i⟩ := by
        intro h0
        exact hli (eq_of_heq (Sigma.mk.inj_iff.mp h0).2)
      rw [hWl l hli, pa_rowScale_of_ne σ (v := ⟨⟨m + 1, hm1⟩, i⟩) (w := ⟨⟨m + 1, hm1⟩, l⟩)
        le_rfl hne]
    rw [hrest, hB, pa_rowScale_self] at h2'
    rw [hWi p' hpt, hft, hp'1, hp'2] at h2'
    rw [hWi p hp, hp1] at h2
    have key : ε * √(2 * (p.2 - φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)))
          * qT σ a b ((1 + t) * u₀)
        = ε * √(2 * (p.2 - φ θ₀)) * qT σ a b u₀ := by
      have h3 : (ε * √(2 * (p.2 - φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)))
            * qT σ a b ((1 + t) * u₀)
          - ε * √(2 * (p.2 - φ θ₀)) * qT σ a b u₀) * fderiv ℝ Ψ p (0, 1) = 0 := by
        linear_combination h2' - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hD)
    have hA : 0 ≤ 2 * (p.2 - φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)) := by
      have h' : 0 < p'.2 - φ p'.1 := hpt.1
      rw [hp'1, hp'2] at h'
      linarith
    have hB' : 0 ≤ 2 * (p.2 - φ θ₀) := by
      have h' : 0 < p.2 - φ p.1 := hp.1
      rw [hp1] at h'
      linarith
    have := mul_sq_eq_of_sqrt hε2 hA hB' key
    linarith
  -- `φ` is constant along the scaling of the row
  have hev := (fderiv_eq_of_fderiv_dir_eq_zero hWo hΨc ((g, 0) : (layered d wb).Param × ℝ) hrow
    hp₀).and (fderiv_eq_of_fderiv_dir_eq_zero hWo hΨc ((g, 0) : (layered d wb).Param × ℝ) hrow hδW)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hconst : ∀ t : ℝ, |t| < r → φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀) = φ θ₀ := by
    intro t ht
    obtain ⟨⟨h0W, h0f⟩, ⟨h1W, h1f⟩⟩ := hball (show dist t 0 < r by simpa using ht)
    have c0 := hcmp p₀ hp₀ rfl hD₀ t h0W h0f
    have c1 := hcmp p₁ hδW rfl hD₁ t h1W h1f
    simp only [hp₀d, hp₁d] at c0 c1
    have hsq : qT σ a b ((1 + t) * u₀) ^ 2 = qT σ a b u₀ ^ 2 := by
      have h3 : δ * (qT σ a b ((1 + t) * u₀) ^ 2 - qT σ a b u₀ ^ 2) = 0 := by
        linear_combination c1 - c0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hδ0')
    rw [hsq] at c0
    have hq2 : qT σ a b u₀ ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have h4 : (φ θ₀ - φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)) * qT σ a b u₀ ^ 2 = 0 := by
      linear_combination c0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hq2)).symm
  -- hence `a = b = 0`
  set B : ℝ := Graph.bias θ₀ ⟨⟨m + 1, hm1⟩, i⟩ with hBd
  set T : ℝ := tw θ₀ ⟨⟨m + 1, hm1⟩, i⟩ + 1 / 2 * B ^ 2 with hT
  have hφs : ∀ t, φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ (1 + t) θ₀)
      = (1 + t) * (b * B) + (1 + t) ^ 2 * (a * T) :=
    fun t => phiT_rowScale a b _ (1 + t) θ₀
  have hφ0 : φ θ₀ = b * B + a * T := rfl
  have hlin : ∀ t : ℝ, |t| < r → t ≠ 0 → b * B + (2 + t) * (a * T) = 0 := by
    intro t ht ht0
    have := hconst t ht
    rw [hφs, hφ0] at this
    have h5 : t * (b * B + (2 + t) * (a * T)) = 0 := by linear_combination this
    exact (mul_eq_zero.mp h5).resolve_left ht0
  have hr2 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hr4 : |r / 4| < r := by rw [abs_of_pos (by positivity : (0 : ℝ) < r / 4)]; linarith
  have l1 := hlin (r / 2) hr2 (by positivity)
  have l2 := hlin (r / 4) hr4 (by positivity)
  have haT : a * T = 0 := by
    have h6 : (r / 4) * (a * T) = 0 := by linear_combination l1 - l2
    exact (mul_eq_zero.mp h6).resolve_left (by positivity)
  have hTpos : 0 < T := by
    have htw : tw θ₀ ⟨⟨m + 1, hm1⟩, i⟩ ≠ 0 := tw_ne_zero_of_nonconst θ₀ _ hnc
    have htw0 : 0 ≤ tw θ₀ ⟨⟨m + 1, hm1⟩, i⟩ := by
      unfold tw
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => sq_nonneg _)
    have : 0 < tw θ₀ ⟨⟨m + 1, hm1⟩, i⟩ := lt_of_le_of_ne htw0 (Ne.symm htw)
    rw [hT]
    positivity
  have ha : a = 0 := (mul_eq_zero.mp haT).resolve_right hTpos.ne'
  have hbB : b * B = 0 := by rw [haT] at l1; linarith
  have hb : b = 0 := by
    by_cases hbv : (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩
    · exact (mul_eq_zero.mp hbB).resolve_right (hB0 hbv)
    · exact hb0 hbv
  apply A.hP2
  rw [hab, ha, hb]
  simp


/-- **`∂_{v_i} Φ = 0` for `R ∈ 𝒯`**, if `q` is not identically zero: otherwise
`false_of_trivialR` applies at a generic parameter. -/
theorem fderiv_eIdx_eq_zero_trivialR (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (A : RelData σ) {a b : ℝ} (hab : A.P2 = (C a * X + C b) * A.P1)
    (hq : ∃ z, qT σ a b z ≠ 0) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hb0 : ¬ wb → b = 0)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0) :
    ∀ θ ∈ U, ∀ i, fderiv ℝ Φ θ (EuclideanSpace.single (eIdx hm1 hm j i) 1) = 0 := by
  intro θ hθ i
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hI1 := fun l => split_trivialR hm1 hm j hσ hc A hab hd hd0 hU hΦ hann l
  have hI2 := law_trivialR hm1 hm j hσd hd hann hI1
  have hb0' : ¬ (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩ → b = 0 := fun hn =>
    hb0 fun hw => hn ((biased_iff hd (Nat.succ_pos m)).mpr hw)
  have hqa : AnalyticOnNhd ℝ (qT σ a b) univ := fun z _ =>
    (hσ z (mem_univ _)).add (((analyticAt_const.mul analyticAt_id).add analyticAt_const).mul
      (hσ.deriv z (mem_univ _)))
  obtain ⟨z₀, hz₀⟩ := hq
  obtain ⟨Db, hDbo, hDbd, hDb⟩ : ∃ Db : Set (layered d wb).Param, IsOpen Db ∧ Dense Db ∧
      ∀ θ' ∈ Db, (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩ →
        Graph.bias θ' ⟨⟨m + 1, hm1⟩, i⟩ ≠ 0 := by
    by_cases hbv : (layered d wb).biased ⟨⟨m + 1, hm1⟩, i⟩
    · set k : (layered d wb).Index := Sum.inr ⟨_, hbv⟩ with hk
      have hpr : ∀ θ' : (layered d wb).Param, Graph.bias θ' ⟨⟨m + 1, hm1⟩, i⟩ = θ' k :=
        fun θ' => by
          unfold Graph.bias
          split_ifs
          rfl
      refine ⟨{θ' | θ' k ≠ 0}, isOpen_ne_fun
        (EuclideanSpace.proj k : (layered d wb).Param →L[ℝ] ℝ).continuous continuous_const,
        ?_, fun θ' h _ => by rw [hpr]; exact h⟩
      refine dense_ne_zero (f := fun θ' : (layered d wb).Param => θ' k)
        (ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ)
          (EuclideanSpace.proj k : (layered d wb).Param →L[ℝ] ℝ) _)
        (e₀ := EuclideanSpace.single k 1) ?_
      simp
    · exact ⟨univ, isOpen_univ, dense_univ, fun _ _ h => absurd h hbv⟩
  have hD : Dense ({θ' : (layered d wb).Param | θ' (eIdx hm1 hm j i) ≠ 0}
      ∩ (Db ∩ {θ' | ∃ x x', pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ' x' ⟨⟨m + 1, hm1⟩, i⟩})) := by
    refine Dense.inter_of_isOpen_left ?_ (hDbd.inter_of_isOpen_left
      (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i (e₀ := onesParam)
        (fun _ _ => rfl)) hDbo)
      (isOpen_ne_fun (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) :
        (layered d wb).Param →L[ℝ] ℝ).continuous continuous_const)
    refine dense_ne_zero (f := fun θ' : (layered d wb).Param => θ' (eIdx hm1 hm j i))
      (ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ)
        (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j i) : (layered d wb).Param →L[ℝ] ℝ) _)
      (e₀ := onesParam) ?_
    show (1 : ℝ) ≠ 0
    exact one_ne_zero
  refine eq_zero_of_dense hU hD
    (F := fun θ' => fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1))
    (fun θ' hθ' => ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hθ')).clm_apply continuousAt_const) (fun θ' hθ' => ?_) θ hθ
  obtain ⟨hθ'U, hv0, hB0, hnc⟩ := hθ'
  by_contra hD0
  obtain ⟨x₀, hx₀⟩ := exists_comp_ne_zero hqa hz₀
    (g := fun x => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩)
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ' _ x).continuousAt) hnc
  refine false_of_trivialR hm1 hm j hσ A hab i hb0' (hlaw i) hU hΦ (hI1 i) hI2 hθ'U ?_ hv0 hnc
    hx₀ (hDb θ' hB0)
  rw [weight_eq_fderiv Φ θ' _ _ (show (layered d wb).adj (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d)
    ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)]
  exact hD0

/-- **The induction step for `R ∈ 𝒯`**, if `q = σ + (a z + b) σ'` is not identically zero: the
scalar network ending at a neuron of the layer `m + 2` has only constant laws. -/
theorem noLawAt_succ_trivialR (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (A : RelData σ) {a b : ℝ} (hab : A.P2 = (C a * X + C b) * A.P1)
    (hq : ∃ z, qT σ a b z ≠ 0) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hb0 : ¬ wb → b = 0)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d)) :
    NoLawAt wb σ (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) := by
  intro U hU Φ hΦ hann
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hv := fderiv_eIdx_eq_zero_trivialR hm1 hm j hσ hc A hab hq hd hd0 hb0 hlaw hU hΦ hann
  have hF : ∀ θ ∈ U, ∀ l x,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0 := by
    intro θ hθ l
    refine fderiv_gradient_eq_zero_on hm1 hm j hσ hc hd hd0 (P := 1) one_ne_zero l hU hΦ
      (fun θ' hθ' x => ?_) θ hθ
    have h1 := split_trivialR hm1 hm j hσ hc A hab hd hd0 hU hΦ hann l θ' hθ' x
    have hW : Graph.weight (∇ Φ θ') ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        = fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j l) 1) :=
      weight_eq_fderiv Φ θ' _ _ (show (layered d wb).adj (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d)
        ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)
    rw [hW, hv θ' hθ' l, mul_zero] at h1
    rw [eval_one, mul_one]
    exact h1
  exact noLawAt_of_parts hm1 hm j hσd hd hlaw hU hΦ hann hv hF

end trivialR

/-- **The case `R ∈ 𝒯` of the proof**, if `q` is not identically zero. -/
theorem stepAt_trivialR {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ) (hT : RInT wb A)
    (hq : ∀ a b : ℝ, (¬ wb → b = 0) → A.P2 = (C a * X + C b) * A.P1 → ∃ z, qT σ a b z ≠ 0) :
    StepAt wb σ := by
  obtain ⟨a, b, hb0, hab⟩ := hT
  intro h d hd hd0 m hm hlaw j
  have hm1 : m + 1 < h + 1 := by omega
  exact noLawAt_succ_trivialR hm1 hm j hσ hc A hab (hq a b hb0 hab) hd hd0 hb0
    (fun l => hlaw _ (by simp) le_rfl)

/-- If `q = σ + (a z + b) σ'` vanishes identically and `(a, b) ≠ 0`, then `σ` has (H). -/
theorem propertyH_of_qT_eq_zero {σ : ℝ → ℝ} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hq : ∀ z, qT σ a b z = 0) : PropertyH σ a b (-1) where
  pq_ne := hab
  r_ne := by norm_num
  eqn := fun z _ => by
    have := hq z
    unfold qT at this
    linarith

theorem ab_ne_of_relData {σ : ℝ → ℝ} (A : RelData σ) {a b : ℝ}
    (hab : A.P2 = (C a * X + C b) * A.P1) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra h0
  push Not at h0
  apply A.hP2
  rw [hab, h0.1, h0.2]
  simp

/-- **The case `R ∈ 𝒯` with biases**: `q = 0` would give (H). -/
theorem stepAt_trivialR_biased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ IsPoly σ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (A : RelData σ) (hT : RInT True A) :
    StepAt True σ := by
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact hP ⟨C c, funext fun z => by simp [hc z]⟩
  refine stepAt_trivialR hσ hc A hT fun a b _ hab => ?_
  by_contra hq
  push Not at hq
  exact hH ⟨a, b, -1, propertyH_of_qT_eq_zero (ab_ne_of_relData A hab) hq⟩

/-- **The case `R ∈ 𝒯` without biases**: here `R = -a z`, and `q = 0` would make `σ` a
polynomial or `c e^{γ z}`, while `q(0) = σ(0)`. -/
theorem stepAt_trivialR_unbiased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ IsPoly σ)
    (A : RelData σ) (hT : RInT False A) : StepAt False σ := by
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact hP ⟨C c, funext fun z => by simp [hc z]⟩
  refine stepAt_trivialR hσ hc A hT fun a b hb0 hab => ?_
  have hb : b = 0 := hb0 not_false
  by_contra hq
  push Not at hq
  have hH := propertyH_of_qT_eq_zero (ab_ne_of_relData A hab) hq
  have h0 : σ ≠ 0 := fun h0 => hc ⟨0, fun z => by rw [h0]; rfl⟩
  rcases (analytic_propertyH_iff hσ h0).mp ⟨a, b, -1, hH⟩ with
    ⟨c, z₀, n, -, -, hσe⟩ | ⟨c, γ, hc0, -, hσe⟩
  · exact hP ⟨C c * (X - C z₀) ^ n, by rw [hσe]; funext z; simp⟩
  · have := hq 0
    unfold qT at this
    rw [hb, mul_zero, zero_add, zero_mul, add_zero, hσe] at this
    simp at this
    exact hc0 this

variable {h : ℕ}

/-- **Theorem `app-thm:nonpoly` with biases, in the form about `C¹` laws**, given that `R` is
not exact below the top layer when `R ∉ 𝒯`. -/
theorem noLaw_withBiases_nonPoly_of_notExact {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (hN : ∀ A : RelData σ, ¬ RInT True A → NotExactBelow True A)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_withBiases_nonPoly_of_steps hσ hP (stepAt_trivialR_biased hσ hP hH) hN d hh hd hU hconn
    hH1 horth hθ hθ'

/-- **Theorem `app-thm:nonpoly` without biases, in the form about `C¹` laws**, given that `R`
is not exact below the top layer when `R ∉ 𝒯`. -/
theorem noLaw_withoutBiases_nonPoly_of_notExact {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hN : ∀ A : RelData σ, ¬ RInT False A → NotExactBelow False A)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_withoutBiases_nonPoly_of_steps hσ hP (stepAt_trivialR_unbiased hσ hP) hN d hh hd hU
    hconn hH1 horth hθ hθ'

end NonPoly

end ConservationLaws
