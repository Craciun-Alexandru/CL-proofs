/-
The induction step of the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem), when `σ'` is rational and when `R` is
not exact at the layer below.

Let `o` be a neuron of the layer `m + 2`, `u_l` the pre-activations of the layer `m + 1` and
`v_l = w_{l o}`, and assume that the scalar networks ending at the neurons of the layer `m + 1`
have only constant laws (`NoLawAt`). Let `Φ` be `C¹` on an open set `U` and annihilated by all
`∇u_o(x)`.

* `noLawAt_of_parts`: if `∂_{v_l} Φ = 0` and `F_l^x Φ = 0` for all `l` and `x`, then the
  derivatives of `Φ` along all parameters of the network ending at `o` vanish; the bias of `o`
  is handled by equation `na-eq:law`.
* `fderiv_gradient_eq_zero_on`: `v_l P(u_l) F_l^x Φ = 0` with `P ≠ 0` gives `F_l^x Φ = 0`.
* `fderiv_eq_of_fderiv_dir_eq_zero`: a `C¹` function with vanishing derivative along a fixed
  direction has a derivative which is invariant under translation in this direction.
* `noLawAt_succ_ratDeriv`: the case that `σ'` is rational ("If `σ'` is rational, we obtain
  `∂_{v_i} Φ = 0` for all `i` ... `∂_β Φ = 0` and `F_i^x Φ = 0`").
* `noLawAt_succ_of_not_exact`: the case `(na-eq:R)` with `R` not exact at the layer `m + 1`
  ("If `R` is not exact at depth `h - 1`, then by Lemma `na-lem:lift` ..."). The coordinates
  `n_i = v_i² / 2` of the paper are introduced by `v_i = ε_i √(2 n_i)` near a parameter with
  all `v_i ≠ 0`.
-/
import ConservationLaws.NonPoly.SeveralNet

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Coordinates -/

/-- The parameter with the coordinates outside `S` set to zero. -/
noncomputable def maskL (S : (layered d wb).Index → Prop) :
    (layered d wb).Param →L[ℝ] (layered d wb).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun i => if S i then θ i else 0
      map_add' := fun θ θ' => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c θ => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem maskL_apply (S : (layered d wb).Index → Prop) (θ : (layered d wb).Param)
    (i : (layered d wb).Index) : maskL S θ i = if S i then θ i else 0 := rfl

/-- A coordinate of the network ending at a neuron of the layer `k` is a parameter of the first
`k` weight layers. -/
theorem low_of_inNet {k : ℕ} {v : LayeredVertex d} (hv : v.1.val = k) {i : (layered d wb).Index}
    (hi : InNet v i) : Low k i := by
  rcases hi with hlt | heq
  · exact (le_of_lt (hv ▸ hlt))
  · unfold Low
    rw [heq, hv]

section step

variable {σ : ℝ → ℝ} {m : ℕ} (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1)
  (j : Fin (d ⟨m + 1 + 1, hm⟩))

/-- The coordinate `v_l` of the edge from the neuron `l` of the layer `m + 1` to the neuron `j`
of the layer `m + 2`. -/
def eIdx (l : Fin (d ⟨m + 1, hm1⟩)) : (layered d wb).Index :=
  edgeIdxOf (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ⟨⟨m + 1 + 1, hm⟩, j⟩ rfl

theorem eIdx_inj {l l' : Fin (d ⟨m + 1, hm1⟩)} :
    eIdx (wb := wb) hm1 hm j l = eIdx hm1 hm j l' ↔ l = l' := by
  constructor
  · intro e
    simp only [eIdx, edgeIdxOf, Sum.inl.injEq] at e
    have e1 := congrArg (fun e : (layered d wb).Edge => (e.1.1 : LayeredVertex d)) e
    simp only at e1
    exact eq_of_heq (Sigma.mk.inj_iff.mp e1).2
  · rintro rfl
    rfl

theorem not_low_eIdx (l : Fin (d ⟨m + 1, hm1⟩)) : ¬ Low (m + 1) (eIdx (wb := wb) hm1 hm j l) := by
  simp [Low, eIdx, edgeIdxOf, tgt]

theorem weight_eq_eIdx (θ : (layered d wb).Param) (l : Fin (d ⟨m + 1, hm1⟩)) :
    Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ = θ (eIdx hm1 hm j l) :=
  weight_eq_apply θ ⟨((⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d), ⟨⟨m + 1 + 1, hm⟩, j⟩), rfl⟩

theorem single_eIdx_apply_of_low (l : Fin (d ⟨m + 1, hm1⟩)) {i : (layered d wb).Index}
    (hi : Low (m + 1) i) : (EuclideanSpace.single (eIdx hm1 hm j l) (1 : ℝ)) i = 0 := by
  rw [PiLp.single_apply, ite_eq_right]
  rintro rfl
  exact not_low_eIdx hm1 hm j l hi

theorem single_eIdx_apply_eIdx (l l' : Fin (d ⟨m + 1, hm1⟩)) :
    (EuclideanSpace.single (eIdx (wb := wb) hm1 hm j l) (1 : ℝ)) (eIdx hm1 hm j l')
      = if l' = l then 1 else 0 := by
  rw [PiLp.single_apply]
  simp only [eIdx_inj]

/-- The coordinates of a parameter of the network ending at `o`: the parameters of the first
`m + 1` weight layers, the edges `v_l`, and the bias of `o`. -/
theorem inNet_succ_cases {i : (layered d wb).Index}
    (hi : InNet (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) i) :
    Low (m + 1) i ∨ (∃ l, i = eIdx hm1 hm j l) ∨
      ∃ hb, i = Sum.inr ⟨⟨⟨m + 1 + 1, hm⟩, j⟩, hb⟩ := by
  rcases hi with hlt | heq
  · left
    unfold Low
    simp only at hlt
    omega
  · right
    rcases i with ⟨⟨a, v⟩, hav⟩ | ⟨v, hb⟩
    · left
      have hv : v = ⟨⟨m + 1 + 1, hm⟩, j⟩ := heq
      subst hv
      obtain ⟨⟨a1, ha1⟩, l⟩ := a
      have h1 : a1 + 1 = m + 1 + 1 := hav
      have h2 : a1 = m + 1 := by omega
      subst h2
      exact ⟨l, rfl⟩
    · right
      have hv : v = ⟨⟨m + 1 + 1, hm⟩, j⟩ := heq
      subst hv
      exact ⟨hb, rfl⟩

/-- A coordinate of the first `m + 1` weight layers belongs to the network ending at some
neuron of the layer `m + 1`. -/
theorem exists_inNet_of_low (hd : ∀ ℓ, 0 < d ℓ) {i : (layered d wb).Index} (hi : Low (m + 1) i) :
    ∃ l, InNet (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) i := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · exact ⟨⟨0, hd _⟩, Or.inl hlt⟩
  · revert heq
    generalize ht : tgt i = t
    obtain ⟨⟨ℓ, hℓ⟩, a⟩ := t
    intro heq
    simp only at heq
    subst heq
    exact ⟨a, Or.inr ht⟩

/-- **The end of the induction step.** If `∂_{v_l} Φ = 0` and `F_l^x Φ = 0` for all `l` and
`x`, then the derivatives of `Φ` along all parameters of the network ending at `o` vanish. -/
theorem noLawAt_of_parts (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0)
    (hv : ∀ θ ∈ U, ∀ l, fderiv ℝ Φ θ (EuclideanSpace.single (eIdx hm1 hm j l) 1) = 0)
    (hF : ∀ θ ∈ U, ∀ l x,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0) :
    ∀ θ ∈ U, ∀ i, InNet (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) i →
      fderiv ℝ Φ θ (EuclideanSpace.single i 1) = 0 := by
  intro θ hθ i hi
  rcases inNet_succ_cases hm1 hm j hi with hlow | ⟨l, rfl⟩ | ⟨hb, rfl⟩
  · obtain ⟨l, hl⟩ := exists_inNet_of_low hm1 hd hlow
    exact hlaw l U hU Φ hΦ (fun θ hθ x => hF θ hθ l x) θ hθ i hl
  · exact hv θ hθ l
  · have h1 := hann θ hθ 0
    rw [fderiv_gradient_comm, fderiv_pa_out hσ hd hm1 hm j θ (∇ Φ θ) 0] at h1
    have hs : ∀ l, Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0 :=
      fun l => (weight_eq_fderiv Φ θ _ _ (show (layered d wb).adj
        (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)).trans (hv θ hθ l)
    have hs2 : ∀ l, fderiv ℝ (fun ζ => pa σ ζ 0 ⟨⟨m + 1, hm1⟩, l⟩) θ (∇ Φ θ) = 0 :=
      fun l => (fderiv_gradient_comm Φ _ θ).symm.trans (hF θ hθ l 0)
    simp only [hs, hs2, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, zero_add] at h1
    rw [fderiv_single_eq, ← bias_eq_apply]
    exact h1

/-- **Clearing `v_l P(u_l)`.** If `v_l P(u_l(x)) F_l^x Φ = 0` on `U` for all `x`, with
`P ≠ 0`, then `F_l^x Φ = 0` on `U`. -/
theorem fderiv_gradient_eq_zero_on (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {P : ℝ[X]} (hP : P ≠ 0) (l : Fin (d ⟨m + 1, hm1⟩))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (h0 : ∀ θ ∈ U, ∀ x, Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
      * P.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
      * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0) :
    ∀ θ ∈ U, ∀ x, fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0 := by
  intro θ hθ x
  have hw : AnalyticOnNhd ℝ
      (fun θ' : (layered d wb).Param => Graph.weight θ' ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
      univ := by
    have e : (fun θ' : (layered d wb).Param =>
        Graph.weight θ' ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
        = fun θ' => EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j l) θ' :=
      funext fun θ' => weight_eq_eIdx hm1 hm j θ' l
    rw [e]
    exact ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ)
      (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j l) : (layered d wb).Param →L[ℝ] ℝ) _
  have hw1 : Graph.weight (onesParam (d := d) (wb := wb)) ⟨⟨m + 1, hm1⟩, l⟩
      ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0 := by
    rw [weight_onesParam, ite_eq_left (show (layered d wb).adj
      (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)]
    exact one_ne_zero
  have hD : Dense ({θ' : (layered d wb).Param |
      Graph.weight θ' ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0}
      ∩ {θ' | ∃ x x', pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩ ≠ pa σ θ' x' ⟨⟨m + 1, hm1⟩, l⟩}) :=
    (dense_ne_zero hw hw1).inter_of_isOpen_left
      (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 l (e₀ := onesParam)
        (fun _ _ => rfl))
      (isOpen_ne_fun (continuous_weight _ _) continuous_const)
  have hgrad : Continuous fun θ' : (layered d wb).Param =>
      ∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, l⟩) θ' :=
    (contDiff_gradient_of_contDiff (Graph.contDiff_pre hσ.contDiff (fun _ => x) _)).continuous
  refine eq_zero_of_dense hU hD
    (F := fun θ' => fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, l⟩) θ'))
    (fun θ' hθ' => ?_) (fun θ' hθ' => ?_) θ hθ
  · exact ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hθ')).clm_apply hgrad.continuousAt
  · obtain ⟨hθ'U, hθ'w, hθ'n⟩ := hθ'
    refine fderiv_gradient_eq_zero_of_mul hσ hP Φ θ' _ hθ'n (fun x => ?_) x
    have := h0 θ' hθ'U x
    rw [mul_assoc] at this
    exact (mul_eq_zero.mp this).resolve_left hθ'w

end step

/-! ### Translation along a direction of vanishing derivative -/

/-- **A `C¹` function with vanishing derivative along `e`** on an open set: near every point
`θ`, `Φ(θ' + t e) = Φ(θ')`, hence `dΦ(θ + t e) = dΦ(θ)` for small `t`. -/
theorem fderiv_eq_of_fderiv_dir_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U) (e : E)
    (h0 : ∀ θ ∈ U, fderiv ℝ Φ θ e = 0) {θ : E} (hθ : θ ∈ U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • e ∈ U ∧ fderiv ℝ Φ (θ + t • e) = fderiv ℝ Φ θ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU θ hθ
  have hδ : 0 < r / 2 / (‖e‖ + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have hte : ‖t • e‖ < r / 2 := by
    have ht' : |t| < r / 2 / (‖e‖ + 1) := by simpa using ht
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |t| * ‖e‖ ≤ |t| * (‖e‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    have h2 : |t| * (‖e‖ + 1) < r / 2 := by
      rwa [lt_div_iff₀ (by positivity)] at ht'
    linarith
  have hdiff : ∀ y ∈ Metric.ball θ r, DifferentiableAt ℝ Φ y := fun y hy =>
    (hΦ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hball hy))
  have hseg : ∀ θ' ∈ Metric.ball θ (r / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      θ' + (s * t) • e ∈ Metric.ball θ r := by
    intro θ' hθ' s hs
    rw [Metric.mem_ball] at hθ' ⊢
    have h1 : ‖(s * t) • e‖ ≤ ‖t • e‖ := by
      rw [mul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc dist (θ' + (s * t) • e) θ = ‖(θ' - θ) + (s * t) • e‖ := by
          rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖θ' - θ‖ + ‖(s * t) • e‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by rw [← dist_eq_norm]; linarith
      _ = r := by ring
  have heq : (fun θ' => Φ (θ' + t • e)) =ᶠ[𝓝 θ] Φ := by
    filter_upwards [Metric.ball_mem_nhds θ (half_pos hr)] with θ' hθ'
    set f : ℝ → ℝ := fun s => Φ (θ' + (s * t) • e) with hf
    have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (fderiv ℝ Φ (θ' + (s * t) • e) (t • e)) s := by
      intro s hs
      have hl : HasDerivAt (fun s : ℝ => θ' + (s * t) • e) (t • e) s := by
        have := ((hasDerivAt_id s).mul_const t).smul_const e
        simpa using this.const_add θ'
      exact (hdiff _ (hseg θ' hθ' s hs)).hasFDerivAt.comp_hasDerivAt s hl
    have hc := constant_of_derivWithin_zero (f := f) (a := 0) (b := 1)
      (fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
        rw [(hfd s hs').hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs'),
          map_smul, h0 _ (hball (hseg θ' hθ' s hs')), smul_zero]) 1 ⟨zero_le_one, le_rfl⟩
    simpa [hf] using hc
  refine ⟨hball ?_, ?_⟩
  · simpa using hseg θ (Metric.mem_ball_self (half_pos hr)) 1 ⟨zero_le_one, le_rfl⟩
  · rw [← fderiv_comp_add_right (f := Φ) (t • e)]
    exact heq.fderiv_eq

theorem sum_apply_param {ι ι' : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ ι') (k : ι') :
    (∑ l ∈ s, f l) k = ∑ l ∈ s, f l k := by
  show (∑ l ∈ s, f l).ofLp k = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-! ### The case that `σ'` is rational -/

section ratDeriv

variable {σ : ℝ → ℝ} {m : ℕ} (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1)
  (j : Fin (d ⟨m + 1 + 1, hm⟩))

theorem weight_add_single_eIdx (θ : (layered d wb).Param) (t : ℝ) (i l : Fin (d ⟨m + 1, hm1⟩)) :
    Graph.weight (θ + t • EuclideanSpace.single (eIdx hm1 hm j i) 1) ⟨⟨m + 1, hm1⟩, l⟩
        ⟨⟨m + 1 + 1, hm⟩, j⟩
      = Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ + (if l = i then t else 0) := by
  rw [weight_eq_eIdx, weight_eq_eIdx, PiLp.add_apply, PiLp.smul_apply, single_eIdx_apply_eIdx,
    smul_eq_mul]
  split_ifs <;> simp

theorem add_single_eIdx_apply_of_low (θ : (layered d wb).Param) (t : ℝ)
    (i : Fin (d ⟨m + 1, hm1⟩)) {k : (layered d wb).Index} (hk : Low (m + 1) k) :
    ((θ + t • EuclideanSpace.single (eIdx hm1 hm j i) 1 : (layered d wb).Param)) k = θ k := by
  rw [PiLp.add_apply, PiLp.smul_apply, single_eIdx_apply_of_low hm1 hm j i hk, smul_zero,
    add_zero]

/-- **Equation `na-eq:law` along a translation of `v_i`.** If `∂_{v_l} Φ = 0` on `U` for all
`l`, then `σ'(u_i(x)) F_i^x Φ = 0`: the law holds for all `v` near `θ`, with the same `∇Φ`. -/
theorem deriv_mul_fderiv_eq_zero (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0)
    (hv : ∀ θ ∈ U, ∀ l, fderiv ℝ Φ θ (EuclideanSpace.single (eIdx hm1 hm j l) 1) = 0)
    {θ : (layered d wb).Param} (hθ : θ ∈ U) (i : Fin (d ⟨m + 1, hm1⟩)) (x : ℝ) :
    deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
      * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ) = 0 := by
  have hev := fderiv_eq_of_fderiv_dir_eq_zero hU hΦ (EuclideanSpace.single (eIdx hm1 hm j i) 1)
    (fun θ' hθ' => hv θ' hθ' i) hθ
  obtain ⟨t, ⟨htU, htd⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
  have ht0' : t ≠ 0 := ht0
  set θt := θ + t • EuclideanSpace.single (eIdx hm1 hm j i) (1 : ℝ) with hθt
  have hagree : ∀ l : Fin (d ⟨m + 1, hm1⟩), ∀ k,
      InNet (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) k → θt k = θ k :=
    fun l k hk => add_single_eIdx_apply_of_low hm1 hm j θ t i (low_of_inNet rfl hk)
  have hG : ∇ Φ θt = ∇ Φ θ := by
    unfold gradient
    rw [htd]
  have law : ∀ θ' ∈ U, (∑ l : Fin (d ⟨m + 1, hm1⟩),
      (Graph.weight (∇ Φ θ') ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * σ (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩)
        + Graph.weight θ' ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * (deriv σ (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩)
            * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θ' (∇ Φ θ'))))
      + Graph.bias (∇ Φ θ') ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0 := by
    intro θ' hθ'
    have := hann θ' hθ' x
    rwa [fderiv_gradient_comm, fderiv_pa_out hσ hd hm1 hm j θ' (∇ Φ θ') x] at this
  have h1 := law θt htU
  have h0 := law θ hθ
  rw [hG] at h1
  have hterm : ∀ l : Fin (d ⟨m + 1, hm1⟩),
      Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * σ (pa σ θt x ⟨⟨m + 1, hm1⟩, l⟩)
        + Graph.weight θt ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * (deriv σ (pa σ θt x ⟨⟨m + 1, hm1⟩, l⟩)
            * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θt (∇ Φ θ))
      = (Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
        + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
            * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θ (∇ Φ θ)))
        + (if l = i then t * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
            * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) θ (∇ Φ θ)) else 0) := by
    intro l
    rw [pa_congr σ x _ (hagree l), fderiv_pa_congr σ x _ (hagree l), hθt,
      weight_add_single_eIdx]
    split_ifs with hli
    · subst hli
      ring
    · ring
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)] at h1
  have hX : t * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
      * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) θ (∇ Φ θ)) = 0 := by
    linear_combination h1 - h0
  rw [fderiv_gradient_comm]
  exact (mul_eq_zero.mp hX).resolve_left ht0'

/-- **The induction step when `σ'` is rational** (and `σ` is not rational): the scalar network
ending at a neuron of the layer `m + 2` has only constant laws. -/
theorem noLawAt_succ_ratDeriv (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hind : Indep2 σ) {P Q : ℝ[X]} (hQ : ∀ z : ℝ, Q.eval z ≠ 0)
    (hdσ : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d)) :
    NoLawAt wb σ (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) := by
  intro U hU Φ hΦ hann
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hv : ∀ θ ∈ U, ∀ l, fderiv ℝ Φ θ (EuclideanSpace.single (eIdx hm1 hm j l) 1) = 0 :=
    fun θ hθ l => (weight_eq_fderiv Φ θ _ _ (show (layered d wb).adj
      (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)).symm.trans
      (law_split_ratDeriv hm1 hm j l hσ hc hind hQ hdσ hd hd0 hU hΦ hann θ hθ)
  have hP : P ≠ 0 := by
    rintro rfl
    exact hc ⟨σ 0, fun z => is_const_of_deriv_eq_zero hσd (fun z => by rw [hdσ]; simp) z 0⟩
  have hF : ∀ θ ∈ U, ∀ l x,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0 := by
    intro θ hθ l
    refine fderiv_gradient_eq_zero_on hm1 hm j hσ hc hd hd0 hP l hU hΦ (fun θ' hθ' x => ?_) θ hθ
    have h1 := deriv_mul_fderiv_eq_zero hm1 hm j hσd hd hU hΦ hann hv hθ' l x
    rw [hdσ, div_mul_eq_mul_div, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · rw [mul_assoc, h1, mul_zero]
    · exact absurd h1 (hQ _)
  exact noLawAt_of_parts hm1 hm j hσd hd hlaw hU hΦ hann hv hF

end ratDeriv

/-! ### The case `(na-eq:R)` with `R` not exact at the layer below -/

section notExact

variable {σ : ℝ → ℝ} {m : ℕ} (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1)
  (j : Fin (d ⟨m + 1 + 1, hm⟩))

theorem maskL_gradient_pa (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param) (x : ℝ)
    (i : Fin (d ⟨m + 1, hm1⟩)) :
    maskL (Low (m + 1)) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ)
      = ∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ := by
  ext k
  rw [maskL_apply]
  split_ifs with hk
  · rfl
  · exact (gradient_pa_apply_eq_zero hσ θ x _ fun hin => hk (low_of_inNet rfl hin)).symm

theorem maskL_single_of_not_low {k : (layered d wb).Index} (hk : ¬ Low (m + 1) k) :
    maskL (Low (m + 1)) (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  ext k'
  rw [maskL_apply]
  split_ifs with hk'
  · rw [PiLp.single_apply, ite_eq_right]
    · rfl
    · rintro rfl
      exact hk hk'
  · rfl

/-- **Lemma `na-lem:lift` applied to a law**: if `R = -P₂/P₁` is not exact at the layer
`m + 1`, then `∂_{v_i} Φ = 0` at every parameter of `U` with all `v_l ≠ 0`. Near such a
parameter `θ₀` we put `v_l = ε_l √(2 n_l)` with `ε_l` the sign of `v_l(θ₀)`, and freeze the
parameters above the layer `m + 1`; then `n_l = v_l² / 2` and the first identity of
`na-eq:three` is equation `na-eq:lift`. -/
theorem fderiv_eIdx_eq_zero_of_not_exact (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d))
    (hnex : ∀ l, ¬ ExactCl wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) A.P1 (-A.P2))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0)
    {θ₀ : (layered d wb).Param} (hθ₀ : θ₀ ∈ U) (hv0 : ∀ l, θ₀ (eIdx hm1 hm j l) ≠ 0)
    (i : Fin (d ⟨m + 1, hm1⟩)) :
    fderiv ℝ Φ θ₀ (EuclideanSpace.single (eIdx hm1 hm j i) 1) = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set E2 := EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩))
  set e : Fin (d ⟨m + 1, hm1⟩) → (layered d wb).Param :=
    fun l => EuclideanSpace.single (eIdx hm1 hm j l) 1 with he
  set S : (layered d wb).Index → Prop := Low (m + 1) with hS
  set ε : Fin (d ⟨m + 1, hm1⟩) → ℝ :=
    fun l => θ₀ (eIdx hm1 hm j l) / |θ₀ (eIdx hm1 hm j l)| with hε
  set C₀ : (layered d wb).Param :=
    θ₀ - maskL S θ₀ - ∑ l, θ₀ (eIdx hm1 hm j l) • e l with hC₀
  set Pm : (layered d wb).Param × E2 → (layered d wb).Param :=
    fun p => maskL S p.1 + C₀ + ∑ l, (ε l * √(2 * p.2 l)) • e l with hPm
  set Pm' : (layered d wb).Param × E2 → ((layered d wb).Param × E2 →L[ℝ] (layered d wb).Param) :=
    fun p => (maskL S).comp (ContinuousLinearMap.fst ℝ (layered d wb).Param E2)
      + ∑ l, ((ε l / √(2 * p.2 l)) • ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (layered d wb).Param E2))).smulRight (e l) with hPm'
  -- coordinates of `Pm p`
  have hPm_low : ∀ p k, S k → Pm p k = p.1 k := by
    intro p k hk
    have hk' : Low (m + 1) k := hk
    simp only [hPm, hC₀, he, PiLp.add_apply, PiLp.sub_apply, maskL_apply, hS, hk', ↓reduceIte,
      sum_apply_param, PiLp.smul_apply, single_eIdx_apply_of_low hm1 hm j _ hk', smul_eq_mul,
      mul_zero, Finset.sum_const_zero]
    ring
  have hPm_e : ∀ p l, Pm p (eIdx hm1 hm j l) = ε l * √(2 * p.2 l) := by
    intro p l
    simp only [hPm, hC₀, he, PiLp.add_apply, PiLp.sub_apply, maskL_apply, hS,
      ite_eq_right (not_low_eIdx hm1 hm j l), sum_apply_param, PiLp.smul_apply,
      single_eIdx_apply_eIdx, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  -- the derivative of `Pm`
  have hPm_d : ∀ p : (layered d wb).Param × E2, (∀ l, 0 < p.2 l) → HasFDerivAt Pm (Pm' p) p := by
    intro p hp
    have h1 : HasFDerivAt (fun p : (layered d wb).Param × E2 => maskL S p.1 + C₀)
        ((maskL S).comp (ContinuousLinearMap.fst ℝ (layered d wb).Param E2)) p :=
      ((maskL S).comp (ContinuousLinearMap.fst ℝ (layered d wb).Param E2)).hasFDerivAt.add_const C₀
    have h2 : ∀ l, HasFDerivAt (fun p : (layered d wb).Param × E2 => (ε l * √(2 * p.2 l)) • e l)
        (((ε l / √(2 * p.2 l)) • ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (layered d wb).Param E2))).smulRight (e l)) p := by
      intro l
      have hne : 2 * p.2 l ≠ 0 := by have := hp l; positivity
      have hs : HasDerivAt (fun y : ℝ => ε l * √(2 * y)) (ε l / √(2 * p.2 l)) (p.2 l) := by
        have := (((hasDerivAt_id' (p.2 l)).const_mul 2).sqrt hne).const_mul (ε l)
        refine this.congr_deriv ?_
        have hsq : √(2 * p.2 l) ≠ 0 := Real.sqrt_ne_zero'.mpr (by have := hp l; positivity)
        field_simp
      have hc : HasFDerivAt (fun p : (layered d wb).Param × E2 => p.2 l)
          ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).comp
            (ContinuousLinearMap.snd ℝ (layered d wb).Param E2)) p :=
        ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (layered d wb).Param E2)).hasFDerivAt
      exact (hs.comp_hasFDerivAt p hc).smul_const (e l)
    exact h1.add (HasFDerivAt.fun_sum fun l _ => h2 l)
  have hPm'1 : ∀ p (g : (layered d wb).Param), Pm' p (g, 0) = maskL S g := by
    intro p g
    simp [hPm']
  have hPm'2 : ∀ p (l : Fin (d ⟨m + 1, hm1⟩)),
      Pm' p (0, EuclideanSpace.single l 1) = (ε l / √(2 * p.2 l)) • e l := by
    intro p l
    simp [hPm', PiLp.single_apply]
  -- the domain
  have hPmc : Continuous Pm := by
    refine (((maskL S).continuous.comp continuous_fst).add continuous_const).add
      (continuous_finsetSum _ fun l _ => ?_)
    exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
      ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).continuous.comp continuous_snd)))).smul
      continuous_const
  set W : Set ((layered d wb).Param × E2) :=
    (⋂ l, {p : (layered d wb).Param × E2 | 0 < p.2 l}) ∩ Pm ⁻¹' U with hW
  have hWo : IsOpen W :=
    (isOpen_iInter_of_finite fun l => isOpen_lt continuous_const
      ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).continuous.comp continuous_snd)).inter
      (hU.preimage hPmc)
  have hWpos : ∀ p ∈ W, ∀ l, 0 < p.2 l := fun p hp l => mem_iInter.mp hp.1 l
  have hΦd : ∀ p ∈ W, DifferentiableAt ℝ Φ (Pm p) := fun p hp =>
    (hΦ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp.2)
  have hfd : ∀ p ∈ W, fderiv ℝ (fun p => Φ (Pm p)) p = (fderiv ℝ Φ (Pm p)).comp (Pm' p) :=
    fun p hp => ((hΦd p hp).hasFDerivAt.comp p (hPm_d p (hWpos p hp))).fderiv
  have hΦW : ContDiffOn ℝ 1 (fun p => Φ (Pm p)) W := by
    refine hΦ.comp (fun p hp => ContDiffAt.contDiffWithinAt ?_) fun p hp => hp.2
    refine (((maskL S).contDiff.comp contDiff_fst).contDiffAt.add contDiffAt_const).add
      (ContDiffAt.sum (f := fun l (p : (layered d wb).Param × E2) => (ε l * √(2 * p.2 l)) • e l)
        fun l _ => ?_)
    have hne : 2 * p.2 l ≠ 0 := by have := hWpos p hp l; positivity
    exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hne).comp p (contDiffAt_const.mul
      ((EuclideanSpace.proj l : E2 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffAt))).smul
      (contDiffAt_const (c := e l))
  -- the hypotheses of `lift_net`
  have hhigh : ∀ p ∈ W, ∀ k, ¬ Low (m + 1) k →
      fderiv ℝ (fun p => Φ (Pm p)) p (EuclideanSpace.single k 1, 0) = 0 := by
    intro p hp k hk
    rw [hfd p hp, ContinuousLinearMap.comp_apply, hPm'1, maskL_single_of_not_low hk, map_zero]
  have hannL : ∀ p ∈ W, ∀ l x,
      A.P1.eval (pa σ p.1 x ⟨⟨m + 1, hm1⟩, l⟩)
          * fderiv ℝ (fun p => Φ (Pm p)) p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) p.1, 0)
        = -((-A.P2).eval (pa σ p.1 x ⟨⟨m + 1, hm1⟩, l⟩)
          * fderiv ℝ (fun p => Φ (Pm p)) p (0, EuclideanSpace.single l 1)) := by
    intro p hp l x
    have hagree : ∀ k, InNet (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) k → p.1 k = Pm p k :=
      fun k hk => (hPm_low p k (low_of_inNet rfl hk)).symm
    rw [hfd p hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPm'1, hPm'2,
      map_smul, smul_eq_mul, maskL_gradient_pa hm1 hσd, pa_congr σ x _ hagree,
      gradient_pa_congr σ x _ hagree, eval_neg]
    have hdef := law_split_rel hm1 hm j l hσ hc A hd hd0 hU hΦ hann (Pm p) hp.2 x
    unfold splitDefect at hdef
    have hdef' : Pm p (eIdx hm1 hm j l) * A.P1.eval (pa σ (Pm p) x ⟨⟨m + 1, hm1⟩, l⟩)
        * fderiv ℝ Φ (Pm p) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) (Pm p))
        - fderiv ℝ Φ (Pm p) (e l) * A.P2.eval (pa σ (Pm p) x ⟨⟨m + 1, hm1⟩, l⟩) = 0 := by
      rw [← weight_eq_eIdx]
      exact hdef
    rw [hPm_e] at hdef'
    have hpos := hWpos p hp l
    have hsq : √(2 * p.2 l) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hεl : ε l * ε l = 1 := by
      simp only [hε]
      rw [div_mul_div_comm, ← sq, ← sq, sq_abs, div_self (pow_ne_zero 2 (hv0 l))]
    have hkv : ε l / √(2 * p.2 l) * (ε l * √(2 * p.2 l)) = 1 := by
      calc ε l / √(2 * p.2 l) * (ε l * √(2 * p.2 l))
          = (ε l * ε l) * (√(2 * p.2 l) / √(2 * p.2 l)) := by ring
        _ = 1 := by rw [hεl, div_self hsq, one_mul]
    linear_combination (ε l / √(2 * p.2 l)) * hdef'
      - A.P1.eval (pa σ (Pm p) x ⟨⟨m + 1, hm1⟩, l⟩)
        * fderiv ℝ Φ (Pm p) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) (Pm p)) * hkv
  rcases lift_net hσ hc hd hd0 hm1 A.hP1 (-A.P2) hlaw hWo hΦW hhigh hannL with hv | ⟨l, hl⟩
  · set n₀ : E2 := WithLp.toLp 2 fun l => θ₀ (eIdx hm1 hm j l) ^ 2 / 2 with hn₀
    have hn₀l : ∀ l, n₀ l = θ₀ (eIdx hm1 hm j l) ^ 2 / 2 := fun l => rfl
    have hsq0 : ∀ l, √(2 * n₀ l) = |θ₀ (eIdx hm1 hm j l)| := by
      intro l
      rw [hn₀l, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq_eq_abs]
    have hPm0 : Pm (θ₀, n₀) = θ₀ := by
      have hs : ∑ l, (ε l * √(2 * n₀ l)) • e l = ∑ l, θ₀ (eIdx hm1 hm j l) • e l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsq0, hε]
        simp only
        rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (hv0 l))]
      simp only [hPm, hC₀]
      rw [hs]
      abel
    have hp₀ : (θ₀, n₀) ∈ W := by
      refine ⟨mem_iInter.mpr fun l => ?_, ?_⟩
      · show 0 < n₀ l
        rw [hn₀l]
        have := hv0 l
        positivity
      · show Pm (θ₀, n₀) ∈ U
        rw [hPm0]
        exact hθ₀
    have h1 := hv (θ₀, n₀) hp₀ (EuclideanSpace.single i 1)
    rw [hfd _ hp₀, ContinuousLinearMap.comp_apply, hPm'2, map_smul, smul_eq_mul, hPm0] at h1
    have hk : ε i / √(2 * n₀ i) ≠ 0 := by
      rw [hsq0, hε]
      simp only
      have := hv0 i
      have : |θ₀ (eIdx hm1 hm j i)| ≠ 0 := abs_ne_zero.mpr this
      positivity
    exact (mul_eq_zero.mp h1).resolve_left hk
  · exact absurd hl (hnex l)

/-- `∂_{v_i} Φ = 0` on all of `U`, by density of the parameters with all `v_l ≠ 0`. -/
theorem fderiv_eIdx_eq_zero_rel (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d))
    (hnex : ∀ l, ¬ ExactCl wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) A.P1 (-A.P2))
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0) :
    ∀ θ ∈ U, ∀ i, fderiv ℝ Φ θ (EuclideanSpace.single (eIdx hm1 hm j i) 1) = 0 := by
  intro θ hθ i
  have hD : Dense (⋂ l, {θ' : (layered d wb).Param | θ' (eIdx hm1 hm j l) ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun l => isOpen_ne_fun
      (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j l) : (layered d wb).Param →L[ℝ] ℝ).continuous
      continuous_const) (fun l => ?_)
    refine dense_ne_zero (f := fun θ' : (layered d wb).Param => θ' (eIdx hm1 hm j l))
      (ContinuousLinearMap.analyticOnNhd (𝕜 := ℝ)
        (EuclideanSpace.proj (eIdx (wb := wb) hm1 hm j l) : (layered d wb).Param →L[ℝ] ℝ) _)
      (e₀ := onesParam) ?_
    show (1 : ℝ) ≠ 0
    exact one_ne_zero
  refine eq_zero_of_dense hU hD
    (F := fun θ' => fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j i) 1))
    (fun θ' hθ' => ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hθ')).clm_apply continuousAt_const) (fun θ' hθ' => ?_) θ hθ
  exact fderiv_eIdx_eq_zero_of_not_exact hm1 hm j hσ hc A hd hd0 hlaw hnex hU hΦ hann hθ'.1
    (fun l => mem_iInter.mp hθ'.2 l) i

/-- **The induction step for `(na-eq:R)` when `R` is not exact at the layer `m + 1`**: the
scalar network ending at a neuron of the layer `m + 2` has only constant laws. -/
theorem noLawAt_succ_of_not_exact (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hlaw : ∀ l, NoLawAt wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d))
    (hnex : ∀ l, ¬ ExactCl wb σ (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) A.P1 (-A.P2)) :
    NoLawAt wb σ (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d) := by
  intro U hU Φ hΦ hann
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hv := fderiv_eIdx_eq_zero_rel hm1 hm j hσ hc A hd hd0 hlaw hnex hU hΦ hann
  have hF : ∀ θ ∈ U, ∀ l x,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ) = 0 := by
    intro θ hθ l
    refine fderiv_gradient_eq_zero_on hm1 hm j hσ hc hd hd0 A.hP1 l hU hΦ
      (fun θ' hθ' x => ?_) θ hθ
    have h1 := law_split_rel hm1 hm j l hσ hc A hd hd0 hU hΦ hann θ' hθ' x
    unfold splitDefect at h1
    have h2 : fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j l) 1) = 0 := hv θ' hθ' l
    have h3 : Graph.weight θ' ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * A.P1.eval (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩)
        * fderiv ℝ Φ θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, l⟩) θ')
        - fderiv ℝ Φ θ' (EuclideanSpace.single (eIdx hm1 hm j l) 1)
          * A.P2.eval (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) = 0 := h1
    rw [h2, zero_mul, sub_zero] at h3
    exact h3
  exact noLawAt_of_parts hm1 hm j hσd hd hlaw hU hΦ hann hv hF

end notExact

end NonPoly

end ConservationLaws
