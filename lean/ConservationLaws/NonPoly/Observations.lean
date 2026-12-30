/-
Equation `na-eq:cn` and the observations of the case "`R ∉ 𝒯` without biases" in the proof of
Theorem `app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`).

* `ExactAt.coeff_mem_varSp` (**`na-eq:cn`**): if `(A, B)` is exact at a neuron `v` without bias,
  and `A`, `B` are Laurent polynomials, then `A_n u^n + t B_{n-2} u^{n-2}` lies in the variation
  space `V` of `u = u_v` for every `n ∈ ℤ`, at every parameter of the open set of exactness. The
  proof is the one of the paper: replacing the row `ω` of `v` by `s ω` multiplies `u` by `s` and
  `t` by `s²` and does not change `V` (`varSp_scaleRow_le`); the coefficients of the Laurent
  polynomial in `s` are recovered from finitely many values of `s`.
* `ExactAt.const_eq_zero_of_layer_one` (**first observation, depth one**): without bias at a
  neuron of the layer `1`, a pair of constants which is exact there is zero.
* `RelCore.natDegree_eq_zero_of_eval` (**third observation**): if `Q(σ) = T` near `0` for
  polynomials `Q`, `T`, then `Q` is constant. Under `RelCore` this is immediate from the
  transcendence of `σ` over `ℝ[z]`, which is part of the structure.
  `RelCore.natDegree_eq_zero_of_eval_comp` is the paper's argument (`PolyComp.lean`) for a
  polynomial `R = -P₂/P₁` of degree at least two; it uses only that `σ` is not a polynomial.
-/
import ConservationLaws.NonPoly.SingleNet
import ConservationLaws.NonPoly.PolyComp
import ConservationLaws.Dilation.RatRel

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric Polynomial

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Scaling the row of a neuron -/

/-- Multiply the row of `v` (its incoming weights and its bias) by `s`. -/
noncomputable def scaleRow (v : LayeredVertex d) (s : ℝ) :
    (layered d wb).Param →L[ℝ] (layered d wb).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun i => if tgt i = v then s * θ i else θ i
      map_add' := fun θ θ' => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c θ => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

theorem scaleRow_apply (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param)
    (i : (layered d wb).Index) : scaleRow v s θ i = if tgt i = v then s * θ i else θ i := by
  simp [scaleRow]

theorem scaleRow_scaleRow (v : LayeredVertex d) (s s' : ℝ) (θ : (layered d wb).Param) :
    scaleRow v s (scaleRow v s' θ) = scaleRow v (s * s') θ := by
  ext i
  simp only [scaleRow_apply]
  split_ifs <;> ring

theorem scaleRow_one (v : LayeredVertex d) (θ : (layered d wb).Param) : scaleRow v 1 θ = θ := by
  ext i
  simp only [scaleRow_apply]
  split_ifs <;> ring

theorem scaleRow_eq_add (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param) :
    scaleRow v s θ = scaleRow v 0 θ + s • (θ - scaleRow v 0 θ) := by
  ext i
  simp only [scaleRow_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  split_ifs <;> ring

theorem continuous_scaleRow (v : LayeredVertex d) (θ : (layered d wb).Param) :
    Continuous fun s : ℝ => scaleRow v s θ := by
  rw [show (fun s : ℝ => scaleRow v s θ) = fun s => scaleRow v 0 θ + s • (θ - scaleRow v 0 θ)
    from funext fun s => scaleRow_eq_add v s θ]
  fun_prop

theorem weight_scaleRow (v a : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param) :
    Graph.weight (scaleRow v s θ) a v = s * Graph.weight θ a v := by
  unfold Graph.weight
  split_ifs with hav
  · rw [scaleRow_apply, ite_eq_left (show tgt (Sum.inl ⟨(a, v), hav⟩ : (layered d wb).Index) = v
      from rfl)]
  · ring

/-- `t(s ω) = s² t(ω)`. -/
theorem tw_scaleRow (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param) :
    tw (scaleRow v s θ) v = s ^ 2 * tw θ v := by
  unfold tw
  simp only [weight_scaleRow, mul_pow, ← Finset.mul_sum]
  ring

/-- Without a bias at `v`, `u_v(s ω) = s u_v(ω)`. -/
theorem pa_scaleRow (σ : ℝ → ℝ) {v : LayeredVertex d} (hv : ¬ (layered d wb).biased v) (s : ℝ)
    (θ : (layered d wb).Param) (x : ℝ) : pa σ (scaleRow v s θ) x v = s * pa σ θ x v := by
  unfold pa
  rw [Graph.pre_eq, Graph.pre_eq, Graph.bias_of_not_biased _ hv, Graph.bias_of_not_biased _ hv,
    add_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [weight_scaleRow]
  by_cases hav : (layered d wb).adj a v
  · have hav' : a.1.val + 1 = v.1.val := hav
    have hact : (layered d wb).act σ (scaleRow v s θ) (fun _ => x) a
        = (layered d wb).act σ θ (fun _ => x) a := by
      unfold Graph.act
      split_ifs with hin
      · rfl
      · have := pa_congr σ (θ := scaleRow v s θ) (θ' := θ) x a (fun i hi => by
          rw [scaleRow_apply, ite_eq_right]
          intro hti
          rcases hi with hi | hi
          · rw [hti] at hi
            omega
          · rw [hti] at hi
            subst hi
            omega)
        unfold pa at this
        rw [this]
    rw [hact]
    ring
  · rw [Graph.weight_of_not_adj θ hav]
    ring

/-- The derivative of `u_v` at `s ω`. -/
theorem fderiv_pa_scaleRow {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) {s : ℝ} (hs : s ≠ 0) (θ g : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ (fun ζ => pa σ ζ x v) (scaleRow v s θ) g
      = s * fderiv ℝ (fun ζ => pa σ ζ x v) θ (scaleRow v s⁻¹ g) := by
  have hf : Differentiable ℝ (fun ζ : (layered d wb).Param => pa σ ζ x v) :=
    (Graph.contDiff_pre hσ (fun _ => x) v).differentiable (by simp)
  have e : (fun ζ : (layered d wb).Param => pa σ ζ x v)
      = fun ζ => s * pa σ (scaleRow v s⁻¹ ζ) x v := by
    funext ζ
    rw [pa_scaleRow σ hv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have h1 : scaleRow v s⁻¹ (scaleRow v s θ) = θ := by
    rw [scaleRow_scaleRow, inv_mul_cancel₀ hs, scaleRow_one]
  have h2 : HasFDerivAt (fun ζ => pa σ ζ x v) (fderiv ℝ (fun ζ => pa σ ζ x v) θ)
      (scaleRow v s⁻¹ (scaleRow v s θ)) := by
    rw [h1]
    exact (hf θ).hasFDerivAt
  have hd : HasFDerivAt (fun ζ => s * pa σ (scaleRow v s⁻¹ ζ) x v)
      (s • (fderiv ℝ (fun ζ => pa σ ζ x v) θ).comp (scaleRow (wb := wb) v s⁻¹)) (scaleRow v s θ) :=
    (h2.comp (scaleRow v s θ) (scaleRow v s⁻¹).hasFDerivAt).const_mul s
  conv_lhs => rw [e]
  rw [hd.fderiv]
  simp

/-- **The variation space does not depend on the scale of the row of `v`.** -/
theorem varSp_scaleRow_le {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) {s : ℝ} (hs : s ≠ 0) (θ : (layered d wb).Param) :
    varSp σ (scaleRow v s θ) v ≤ varSp σ θ v := by
  rintro w ⟨g, rfl⟩
  refine ⟨s • scaleRow v s⁻¹ g, ?_⟩
  funext x
  show fderiv ℝ (fun ζ => pa σ ζ x v) θ (s • scaleRow v s⁻¹ g)
    = fderiv ℝ (fun ζ => pa σ ζ x v) (scaleRow v s θ) g
  rw [map_smul, smul_eq_mul, fderiv_pa_scaleRow hσ hv hs]

/-! ### Equation `na-eq:cn` -/

/-- **Equation `na-eq:cn`** for Laurent pairs. Let `(A, B)` be exact at a neuron `v` without bias,
with `A z = ∑_{e ∈ S} a_e z^e` and `B z = ∑_{e ∈ S} b_e z^e` (for all `z`, with the convention
`0^e = 0` for `e < 0`), and `a_e = b_e = 0` for `e ∉ S`. Then on a nonempty open set of
parameters and a nonempty open set of inputs, `A_n u^n + t B_{n-2} u^{n-2}` coincides with an
element of the variation space of `u = u_v`, for every `n ∈ ℤ`. -/
theorem ExactAt.coeff_mem_varSp {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) {A B : ℝ → ℝ} (hex : ExactAt wb σ v A B) (S : Finset ℤ)
    (a b : ℤ → ℝ) (hA : ∀ z, A z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z, B z = ∑ e ∈ S, b e * z ^ e)
    (ha : ∀ e ∉ S, a e = 0) (hb : ∀ e ∉ S, b e = 0) :
    ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ J : Set ℝ, IsOpen J ∧
      J.Nonempty ∧ ∀ θ ∈ O, ∀ n : ℤ, ∃ w ∈ varSp σ θ v, ∀ x ∈ J,
        w x = a n * pa σ θ x v ^ n + tw θ v * (b (n - 2) * pa σ θ x v ^ (n - 2)) := by
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, -, hid⟩ := hex
  refine ⟨O, hO, hOne, J, hJ, hJne, fun θ hθ n => ?_⟩
  -- the admissible scales
  set I := {s : ℝ | scaleRow v s θ ∈ O} ∩ Ioi 0 with hI
  have hIo : IsOpen I := (hO.preimage (continuous_scaleRow v θ)).inter isOpen_Ioi
  have h1I : (1 : ℝ) ∈ I :=
    ⟨by simp only [mem_ofPred_eq, scaleRow_one]; exact hθ, mem_Ioi.mpr one_pos⟩
  set T := S ∪ S.image (· + 2) with hT
  set c : ℤ → ℝ → ℝ :=
    fun n x => a n * pa σ θ x v ^ n + tw θ v * (b (n - 2) * pa σ θ x v ^ (n - 2)) with hc
  -- the values at the scale `s`
  have hF : ∀ s ∈ I, ∃ w ∈ varSp σ θ v, ∀ x ∈ J, w x = ∑ m ∈ T, s ^ m * c m x := by
    intro s hs
    have hs0 : s ≠ 0 := (show 0 < s from hs.2).ne'
    refine ⟨_, varSp_scaleRow_le hσ hv hs0 θ
      (fderiv_gradient_mem_varSp σ φ (scaleRow v s θ) v), fun x hx => ?_⟩
    rw [hid _ hs.1 x hx, pa_scaleRow σ hv, tw_scaleRow, hA, hB]
    set y := pa σ θ x v
    have e1 : ∑ m ∈ T, s ^ m * c m x = ∑ m ∈ T, a m * (s * y) ^ m
        + s ^ 2 * tw θ v * ∑ m ∈ T, b (m - 2) * (s * y) ^ (m - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hc, mul_zpow]
      have : s ^ m = s ^ 2 * s ^ (m - 2) := by
        rw [← zpow_natCast, ← zpow_add₀ hs0]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    have e2 : ∑ m ∈ T, a m * (s * y) ^ m = ∑ e ∈ S, a e * (s * y) ^ e :=
      (Finset.sum_subset Finset.subset_union_left
        (fun m _ hm => by rw [ha m hm, zero_mul])).symm
    have e3 : ∑ m ∈ T, b (m - 2) * (s * y) ^ (m - 2) = ∑ e ∈ S, b e * (s * y) ^ e := by
      have hsub := Finset.sum_subset (Finset.subset_union_right (s₁ := S) (s₂ := S.image (· + 2)))
        (f := fun m => b (m - 2) * (s * y) ^ (m - 2)) (fun m _ hm => by
          have : m - 2 ∉ S := fun h' => hm (Finset.mem_image.mpr ⟨m - 2, h', by ring⟩)
          rw [hb _ this, zero_mul])
      rw [← hsub, Finset.sum_image (fun p _ q _ hpq => by simpa using hpq)]
      simp
    rw [e1, e2, e3]
  -- points `s_α` at which the powers `s^m`, `m ∈ T`, are independent
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp hIo 1 h1I
  have hU0 : ball (1 : ℝ) δ ⊆ Ioi 0 := fun s hs => (hδI hs).2
  have hindep : ∀ c' : T → ℝ, (∀ s ∈ ball (1 : ℝ) δ, ∑ β : T, s ^ (β : ℤ) * c' β = 0) →
      c' = 0 := by
    intro c' hc'
    refine eq_zero_of_sum_mul_zpow_eq_zero (g := fun β : T => (β : ℤ)) Subtype.val_injective c'
      isOpen_ball ⟨1, mem_ball_self hδ⟩ (Or.inl hU0) (fun s hs => ?_)
    rw [← hc' s hs]
    exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  obtain ⟨pts, hptsU, hdet⟩ :=
    Dilation.exists_det_ne_zero (ball (1 : ℝ) δ) (fun s (β : T) => s ^ (β : ℤ)) hindep
  choose W hW hWx using fun α => hF (pts α) (hδI (hptsU α))
  by_cases hnT : n ∈ T
  · obtain ⟨lam, hlam⟩ := exists_sum_mul_eq_ite _ hdet ⟨n, hnT⟩
    simp only [Matrix.of_apply] at hlam
    refine ⟨∑ α, lam α • W α, Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (hW α),
      fun x hx => ?_⟩
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hWx _ x hx, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort T]
    have hcol : ∀ β : T, ∑ α, lam α * (pts α ^ (β : ℤ) * c β x)
        = c β x * (if β = ⟨n, hnT⟩ then 1 else 0) := by
      intro β
      rw [← hlam β, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · refine ⟨0, Submodule.zero_mem _, fun x _ => ?_⟩
    have hnS : n ∉ S := fun h' => hnT (Finset.mem_union_left _ h')
    have hn2 : n - 2 ∉ S := fun h' =>
      hnT (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n - 2, h', by ring⟩))
    simp [ha n hnS, hb _ hn2]

/-! ### The first observation at depth one -/

/-- **First observation, depth one.** Without bias at a neuron `v` of the layer `1`, if a pair
of constants `(A₀, B₀)` is exact at `v`, then `A₀ = B₀ = 0`: the variations of `u_v = ω x` are
multiples of `x`, and `t` is not constant on an open set. -/
theorem ExactAt.const_eq_zero_of_layer_one {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hk : 1 < h + 1) (j : Fin (d ⟨1, hk⟩))
    (hv : ¬ (layered d wb).biased ⟨⟨1, hk⟩, j⟩) {A₀ B₀ : ℝ}
    (hex : ExactAt wb σ ⟨⟨1, hk⟩, j⟩ (fun _ => A₀) (fun _ => B₀)) : A₀ = 0 ∧ B₀ = 0 := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  set v : LayeredVertex d := ⟨⟨1, hk⟩, j⟩
  obtain ⟨O, hO, hOne, J, hJ, hJne, hmem⟩ := hex.mem_varSp
  -- `A₀ + t B₀ = 0` on `O`
  obtain ⟨x₁, hx₁⟩ := hJne
  obtain ⟨r, hr, hrJ⟩ := Metric.isOpen_iff.mp hJ x₁ hx₁
  have hx₂ : x₁ + r / 2 ∈ J := hrJ (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have hzero : ∀ θ ∈ O, A₀ + tw θ v * B₀ = 0 := by
    intro θ hθ
    obtain ⟨w, ⟨g, rfl⟩, hw⟩ := hmem θ hθ
    have hlin : ∀ x, varMap σ θ v g x
        = (∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ v) * x := by
      intro x
      show fderiv ℝ (fun θ' => pa σ θ' x v) θ g = _
      rw [fderiv_pa_one hσd hd θ g x hk j, Graph.bias_of_not_biased _ hv, add_zero]
    have h1 := hw x₁ hx₁
    have h2 := hw _ hx₂
    rw [hlin] at h1 h2
    have hc : ∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ v = 0 := by
      have : (∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ v) * (r / 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    rw [hc, zero_mul] at h1
    exact h1.symm
  -- a parameter with a nonzero weight into `v`
  set a₀ : LayeredVertex d := ⟨0, ⟨0, hd 0⟩⟩
  have hadj : (layered d wb).adj a₀ v := by
    show (0 : ℕ) + 1 = 1
    rfl
  have hS : Dense {θ : (layered d wb).Param | Graph.weight θ a₀ v ≠ 0} := by
    have han : AnalyticOnNhd ℝ (fun θ : (layered d wb).Param => Graph.weight θ a₀ v) univ := by
      intro θ _
      have e : (fun θ : (layered d wb).Param => Graph.weight θ a₀ v)
          = ⇑(Graph.weightL (G := layered d wb) a₀ v) := by
        funext θ; simp
      rw [e]
      exact ContinuousLinearMap.analyticAt _ _
    refine dense_ne_zero han (e₀ := onesParam) ?_
    rw [weight_onesParam, ite_eq_left hadj]
    exact one_ne_zero
  obtain ⟨θ₀, hθ₀O, hθ₀w⟩ := hS.inter_open_nonempty O hO hOne
  have htw : 0 < tw θ₀ v := by
    unfold tw
    have : Graph.weight θ₀ a₀ v ^ 2 ≤ ∑ a, Graph.weight θ₀ a v ^ 2 :=
      Finset.single_le_sum (f := fun a => Graph.weight θ₀ a v ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a₀)
    have : 0 < Graph.weight θ₀ a₀ v ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hθ₀w))
    linarith
  -- a second scale
  set I := {s : ℝ | scaleRow v s θ₀ ∈ O} with hI
  have hIo : IsOpen I := hO.preimage (continuous_scaleRow v θ₀)
  have h1I : (1 : ℝ) ∈ I := by simp only [hI, mem_ofPred_eq, scaleRow_one]; exact hθ₀O
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp hIo 1 h1I
  have hsI : 1 + δ / 2 ∈ I := hδI (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have e0 := hzero θ₀ hθ₀O
  have e1 := hzero _ hsI
  rw [tw_scaleRow] at e1
  have hB : B₀ = 0 := by
    have : ((1 + δ / 2) ^ 2 - 1) * tw θ₀ v * B₀ = 0 := by linear_combination e1 - e0
    have hne : ((1 + δ / 2) ^ 2 - 1) * tw θ₀ v ≠ 0 := by
      have : 0 < (1 + δ / 2) ^ 2 - 1 := by nlinarith
      positivity
    exact (mul_eq_zero.mp this).resolve_left hne
  refine ⟨?_, hB⟩
  rw [hB, mul_zero, add_zero] at e0
  exact e0

/-! ### The third observation -/

section third

variable {σ : ℝ → ℝ}

/-- **Third observation** (case "`R ∉ 𝒯` without biases"): under `RelCore`, if `Q(σ(z)) = T(z)`
near `0` for polynomials `Q` and `T`, then `Q` is constant. This follows at once from the
transcendence of `σ` over `ℝ[z]` which `RelCore` records. -/
theorem _root_.ConservationLaws.Dilation.RelCore.natDegree_eq_zero_of_eval
    (A : Dilation.RelCore σ) {Q T : ℝ[X]}
    (hQT : ∀ᶠ z in 𝓝 (0 : ℝ), Q.eval (σ z) = T.eval z) : Q.natDegree = 0 := by
  set N := Q.natDegree
  set p : Fin (N + 1) → ℝ[X] := fun i => if (i : ℕ) = 0 then C (Q.coeff 0) - T else C (Q.coeff i)
    with hp
  have hp0 : p = 0 := by
    refine A.htr N p ?_
    filter_upwards [hQT] with z hz
    rw [Fin.sum_univ_succ]
    simp only [hp, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, eval_sub,
      eval_C, pow_zero, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => Q.coeff (i + 1) * σ z ^ (i + 1)) N]
    have hQ : Q.eval (σ z) = Q.coeff 0 + ∑ i ∈ Finset.range N, Q.coeff (i + 1) * σ z ^ (i + 1) := by
      rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
    rw [← hz, hQ]
    ring
  by_contra hN
  have h1 := congrFun hp0 ⟨N, Nat.lt_succ_self N⟩
  simp only [hp, hN, ite_false, Pi.zero_apply, C_eq_zero] at h1
  have : Q = 0 := leadingCoeff_eq_zero.mp h1
  exact hN (by simp [N, this])

/-- Under `RelCore`, `σ` is not a polynomial. -/
theorem _root_.ConservationLaws.Dilation.RelCore.not_isPoly (A : Dilation.RelCore σ) :
    ¬ AnalyticStatement.IsPoly σ := by
  rintro ⟨P, hP⟩
  have h0 : (X : ℝ[X]).natDegree = 0 :=
    A.natDegree_eq_zero_of_eval (T := P) (Filter.Eventually.of_forall fun z => by simp [hP])
  simp at h0

/-- **Third observation, the paper's argument** (`PolyComp.lean`): if `R = -P₂/P₁` is a
polynomial of degree at least two and `Q(σ) = T` for polynomials `Q`, `T`, then `Q` is
constant. -/
theorem _root_.ConservationLaws.Dilation.RelCore.natDegree_eq_zero_of_eval_comp
    (A : Dilation.RelCore σ) (hσ : Differentiable ℝ σ) {R : ℝ[X]} (hR : 2 ≤ R.natDegree)
    (hRP : A.P2 = -(R * A.P1)) {Q T : ℝ[X]} (hQT : ∀ z, Q.eval (σ z) = T.eval z) :
    Q.natDegree = 0 :=
  ConservationLaws.NonPoly.natDegree_eq_zero_of_eval_comp (P₀ := A.P0) hσ A.not_isPoly A.hP1 hR
    (fun z => by
      have := A.hrel z
      rw [hRP] at this
      simp only [eval_neg, eval_mul] at this
      linear_combination -this) hQT

end third

end NonPoly

end ConservationLaws
