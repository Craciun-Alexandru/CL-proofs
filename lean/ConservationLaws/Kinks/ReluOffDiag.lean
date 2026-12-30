/-
**Section `app-sec:open`** (sections/appendix/g-other.tex), "Kinked powers of integer degree in
deep networks": for ReLU networks with at least three layers the balances are not complete on
every open set.

The paper considers the ReLU network `(d, m, 2, 1)` without biases,
`f_θ(x) = c_1 σ(⟨V_1, σ(W x)⟩) + c_2 σ(⟨V_2, σ(W x)⟩)`, on the open set where all entries of
`V_1, V_2` are positive. There the last two layers form a linear network, and the off-diagonal
entry `c_1 c_2 - ⟨V_1, V_2⟩` of its matrix-valued law is a conservation law. At a generic point
of this set its gradient is not a combination of the generators `ζ_{ℓ,k}`.

Here the architecture is `(d_0, d_1, d_2, d_3)` with any widths, `j_1 ≠ j_2` are two neurons of
the second hidden layer, and the law is
`H = ∑_o c_{j_1,o} c_{j_2,o} - ∑_k V_{j_1,k} V_{j_2,k}`, on the open set `U` where all incoming
weights of the neurons `j_1, j_2` are positive.

* `Kinks.hasGradientAt_offDiagLaw`: the gradient of `H` (for any two vertices).
* `Kinks.offDiagGrad_mem_kernel`: `∇H(θ) ∈ N(θ)` for `θ ∈ U` (ReLU, kink set `{0}`).
* `Kinks.isLaw_offDiagLaw`: `H` is a conservation law on `U`.
* `Kinks.offDiagGrad_not_mem_zetaSpan`: if some row `w_{k_0}` of the first layer is nonzero and
  `V_{j_1,k_0} c_{j_2,o} ≠ V_{j_2,k_0} c_{j_1,o}` for some output `o`, then `∇H(θ)` is not in the
  span of the generators `ζ_v(θ)` (`(p, q, r) = (1, 0, 1)`), so `H` is not locally a function
  of the balances near `θ`.
* `Kinks.posSet_subset_closure_generic`: these parameters are dense in `U`.
-/
import ConservationLaws.Peel
import ConservationLaws.SubNetwork
import ConservationLaws.TwoLayer.Known
import ConservationLaws.PolyRes.Scale

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Classical Gradient RealInnerProductSpace Topology
open Finset Graph

/-- The rectified linear unit `max(z, 0)`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

theorem relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right _ _

theorem relu_of_pos {z : ℝ} (hz : 0 < z) : relu z = z := max_eq_left hz.le

theorem relu_eventuallyEq_pos {z : ℝ} (hz : 0 < z) : relu =ᶠ[𝓝 z] id := by
  filter_upwards [lt_mem_nhds hz] with y hy using relu_of_pos hy

theorem relu_eventuallyEq_neg {z : ℝ} (hz : z < 0) : relu =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [gt_mem_nhds hz] with y hy using max_eq_right hy.le

theorem deriv_relu_of_pos {z : ℝ} (hz : 0 < z) : deriv relu z = 1 := by
  rw [(relu_eventuallyEq_pos hz).deriv_eq, deriv_id]

theorem differentiableAt_relu {z : ℝ} (hz : z ∉ ({0} : Set ℝ)) : DifferentiableAt ℝ relu z := by
  rcases lt_or_gt_of_ne (show z ≠ 0 by simpa using hz) with h | h
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (relu_eventuallyEq_neg h)
  · exact differentiableAt_id.congr_of_eventuallyEq (relu_eventuallyEq_pos h)

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The function `H_{a,b}(θ) = ∑_v w_{av} w_{bv} - ∑_c w_{ca} w_{cb}` of two vertices `a, b`. For
two neurons of the last hidden layer it is the entry `(a, b)` of `C^T C - V V^T`, where `C` is
the last weight matrix and `V` the one before. -/
noncomputable def offDiagLaw (a b : V) (θ : G.Param) : ℝ :=
  ∑ v, weight θ a v * weight θ b v - ∑ c, weight θ c a * weight θ c b

/-- The weights of the gradient of `H_{a,b}`. -/
noncomputable def offDiagW (a b : V) (θ : G.Param) (a' v' : V) : ℝ :=
  (if a' = a then weight θ b v' else 0) + (if a' = b then weight θ a v' else 0)
    - (if v' = a then weight θ a' b else 0) - (if v' = b then weight θ a' a else 0)

/-- The gradient of `H_{a,b}`. -/
noncomputable def offDiagGrad (a b : V) (θ : G.Param) : G.Param :=
  paramOf (offDiagW a b θ) fun _ => 0

theorem weight_offDiagGrad (a b : V) (θ : G.Param) {a' v' : V} (h : G.adj a' v') :
    weight (offDiagGrad a b θ) a' v' = offDiagW a b θ a' v' := by
  rw [offDiagGrad, weight_paramOf, ite_eq_left h]

theorem bias_offDiagGrad (a b : V) (θ : G.Param) (v : V) : bias (offDiagGrad a b θ) v = 0 := by
  rw [offDiagGrad, bias_paramOf]
  split_ifs <;> rfl

theorem weight_offDiagGrad_mul (a b : V) (θ ξ : G.Param) (a' v' : V) :
    weight (offDiagGrad a b θ) a' v' * weight ξ a' v' = offDiagW a b θ a' v' * weight ξ a' v' := by
  by_cases h : G.adj a' v'
  · rw [weight_offDiagGrad a b θ h]
  · rw [weight_of_not_adj ξ h, mul_zero, mul_zero]

theorem sum_sum_ite_eq (a : V) (F : V → V → ℝ) :
    ∑ x, ∑ y, (if x = a then F x y else 0) = ∑ y, F a y := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd (mem_univ a) h)]
  simp

/-- **The gradient of `H_{a,b}`.** -/
theorem hasGradientAt_offDiagLaw (a b : V) (θ : G.Param) :
    HasGradientAt (offDiagLaw a b) (offDiagGrad a b θ) θ := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun v _ => (hasFDerivAt_weight a v θ).mul (hasFDerivAt_weight b v θ)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun c _ => (hasFDerivAt_weight c a θ).mul (hasFDerivAt_weight c b θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.sub h2).congr_fderiv ?_
  ext ξ
  simp only [InnerProductSpace.toDual_apply_apply, inner_eq, weight_offDiagGrad_mul,
    bias_offDiagGrad, zero_mul, Finset.sum_const_zero, add_zero, offDiagW]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_sum_ite_eq]
  simp [smul_eq_mul]
  ring

theorem gradient_offDiagLaw (a b : V) (θ : G.Param) :
    ∇ (offDiagLaw a b) θ = offDiagGrad a b θ :=
  (hasGradientAt_offDiagLaw a b θ).gradient

theorem contDiff_offDiagLaw (a b : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (offDiagLaw (G := G) a b) := by
  have hw : ∀ a t : V, ContDiff ℝ n (fun θ : G.Param => weight θ a t) := by
    intro a t
    have h : (fun θ : G.Param => weight θ a t) = fun θ => weightL a t θ :=
      funext fun θ => (weightL_apply a t θ).symm
    rw [h]
    exact (weightL (G := G) a t).contDiff
  unfold offDiagLaw
  exact (ContDiff.sum fun v _ => (hw a v).mul (hw b v)).sub
    (ContDiff.sum fun c _ => (hw c a).mul (hw c b))

/-! ### The three-layer ReLU network -/

variable {d : Fin 4 → ℕ}

local notation "𝓖" => layered d False

/-- The open set `U` of the paper: all incoming weights of the neurons `⟨2, j_1⟩` and
`⟨2, j_2⟩` of the second hidden layer are positive. -/
def posSet (j1 j2 : Fin (d 2)) : Set (𝓖).Param :=
  {θ | ∀ k : Fin (d 1), 0 < weight θ ⟨1, k⟩ ⟨2, j1⟩ ∧ 0 < weight θ ⟨1, k⟩ ⟨2, j2⟩}

theorem isOpen_posSet (j1 j2 : Fin (d 2)) : IsOpen (posSet (d := d) j1 j2) := by
  have hc : ∀ a v : LayeredVertex d, Continuous fun θ : (𝓖).Param => weight θ a v := fun a v =>
    (weightL (G := 𝓖) a v).continuous.congr fun θ => weightL_apply a v θ
  have : posSet (d := d) j1 j2 = ⋂ k : Fin (d 1),
      ({θ : (𝓖).Param | 0 < weight θ ⟨1, k⟩ ⟨2, j1⟩} ∩ {θ | 0 < weight θ ⟨1, k⟩ ⟨2, j2⟩}) := by
    ext θ; simp [posSet]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (hc _ _)).inter (isOpen_lt continuous_const (hc _ _))

theorem layer_ne {a b : LayeredVertex d} (h : a.1.val ≠ b.1.val) : a ≠ b := fun e => h (by rw [e])

/-- The variation of a neuron of the first hidden layer in the direction `∇H` vanishes. -/
theorem dpre_one_offDiag (hd : ∀ ℓ, 0 < d ℓ) (j1 j2 : Fin (d 2)) (θ : (𝓖).Param)
    {x : (𝓖).Input → ℝ} (hx : x ∈ (𝓖).admissible relu {0} θ) (v : LayeredVertex d)
    (hv : v.1.val = 1) :
    (𝓖).dpre relu θ x (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) v = 0 := by
  rw [dpre_eq_of_admissible (fun z hz => differentiableAt_relu hz) hx,
    bias_offDiagGrad, add_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with hadj ha
  · have ha0 : a.1.val = 0 := by have := (layered.adj_iff (withBias := False)).mp hadj; omega
    rw [weight_offDiagGrad _ _ _ hadj, offDiagW,
      ite_eq_right (layer_ne (by simp; omega)),
      ite_eq_right (layer_ne (by simp; omega)),
      ite_eq_right (layer_ne (by simp; omega)),
      ite_eq_right (layer_ne (by simp; omega))]
    ring
  · exact absurd ((layered.isInput_iff hd a).mpr (by
      have := (layered.adj_iff (withBias := False)).mp hadj; omega)) ha
  · rfl

theorem pre_two_eq (θ : (𝓖).Param) (x : (𝓖).Input → ℝ) (j : Fin (d 2)) :
    (𝓖).pre relu θ x ⟨2, j⟩
      = ∑ a, if a.1.val = 1 then weight θ a ⟨2, j⟩ * (𝓖).act relu θ x a else 0 := by
  rw [pre_eq_sum_ite, bias_of_not_biased θ (fun h => h.1), add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (𝓖).adj a ⟨2, j⟩ ↔ a.1.val = 1 := by
    rw [layered.adj_iff]; show a.1.val + 1 = 2 ↔ _; omega
  simp only [this]

/-- The variation of a neuron of the second hidden layer in the direction `∇H`:
`-[v = j_1] u_{j_2} - [v = j_2] u_{j_1}`. -/
theorem dpre_two_offDiag (hd : ∀ ℓ, 0 < d ℓ) (j1 j2 : Fin (d 2)) (θ : (𝓖).Param)
    {x : (𝓖).Input → ℝ} (hx : x ∈ (𝓖).admissible relu {0} θ) (v : LayeredVertex d)
    (hv : v.1.val = 2) :
    (𝓖).dpre relu θ x (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) v
      = -(if v = ⟨2, j1⟩ then (𝓖).pre relu θ x ⟨2, j2⟩ else 0)
        - (if v = ⟨2, j2⟩ then (𝓖).pre relu θ x ⟨2, j1⟩ else 0) := by
  rw [dpre_eq_of_admissible (fun z hz => differentiableAt_relu hz) hx,
    bias_offDiagGrad, add_zero]
  have hterm : ∀ a : LayeredVertex d,
      (if (𝓖).adj a v then weight (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) a v * (𝓖).act relu θ x a
          + weight θ a v * (if (𝓖).IsInput a then 0
            else deriv relu ((𝓖).pre relu θ x a)
              * (𝓖).dpre relu θ x (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) a) else 0)
        = -(if v = ⟨2, j1⟩ then (if a.1.val = 1 then
              weight θ a ⟨2, j2⟩ * (𝓖).act relu θ x a else 0) else 0)
          - (if v = ⟨2, j2⟩ then (if a.1.val = 1 then
              weight θ a ⟨2, j1⟩ * (𝓖).act relu θ x a else 0) else 0) := by
    intro a
    by_cases hadj : (𝓖).adj a v
    · have ha1 : a.1.val = 1 := by have := (layered.adj_iff (withBias := False)).mp hadj; omega
      have hnin : ¬ (𝓖).IsInput a := fun h => by
        have := (layered.isInput_iff hd a).mp h; omega
      rw [ite_eq_left hadj, ite_eq_right hnin,
        dpre_one_offDiag hd j1 j2 θ hx a ha1, mul_zero, mul_zero,
        add_zero, weight_offDiagGrad _ _ _ hadj, offDiagW,
        ite_eq_right (layer_ne (by simp; omega)),
        ite_eq_right (layer_ne (by simp; omega))]
      simp only [ha1, ↓reduceIte]
      split_ifs <;> ring
    · have ha1 : ¬ a.1.val = 1 := fun h => hadj (by
        rw [layered.adj_iff]; omega)
      simp [hadj, ha1]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [pre_two_eq θ x j1, pre_two_eq θ x j2]
  split_ifs <;> simp

/-- On `U`, at an admissible input, the pre-activations of `⟨2, j_1⟩`, `⟨2, j_2⟩` are
positive: the last two layers act linearly. -/
theorem pre_two_pos (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} {θ : (𝓖).Param}
    (hθ : θ ∈ posSet j1 j2) {x : (𝓖).Input → ℝ} (hx : x ∈ (𝓖).admissible relu {0} θ)
    {j : Fin (d 2)} (hj : j = j1 ∨ j = j2) : 0 < (𝓖).pre relu θ x ⟨2, j⟩ := by
  have hne : (𝓖).pre relu θ x ⟨2, j⟩ ≠ 0 := by
    have := hx ⟨2, j⟩ ((layered.isHidden_iff hd _).mpr ⟨by simp, by simp⟩)
    simpa using this
  have hge : 0 ≤ (𝓖).pre relu θ x ⟨2, j⟩ := by
    rw [pre_two_eq]
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs with ha
    · obtain ⟨ℓ, k⟩ := a
      have hℓ : ℓ = 1 := Fin.ext (by simp at ha ⊢; omega)
      subst hℓ
      have hw : 0 < weight θ ⟨1, k⟩ ⟨2, j⟩ := by
        rcases hj with rfl | rfl
        · exact (hθ k).1
        · exact (hθ k).2
      have hnin : ¬ (𝓖).IsInput ⟨1, k⟩ := fun h => by
        have := (layered.isInput_iff hd _).mp h; simp at this
      rw [act_of_not_isInput relu θ x hnin]
      exact mul_nonneg hw.le (relu_nonneg _)
    · exact le_rfl
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- The variation of an output in the direction `∇H` vanishes on `U`. -/
theorem dpre_three_offDiag (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2)
    {θ : (𝓖).Param} (hθ : θ ∈ posSet j1 j2) {x : (𝓖).Input → ℝ}
    (hx : x ∈ (𝓖).admissible relu {0} θ) (v : LayeredVertex d) (hv : v.1.val = 3) :
    (𝓖).dpre relu θ x (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) v = 0 := by
  set u1 := (𝓖).pre relu θ x ⟨2, j1⟩ with hu1
  set u2 := (𝓖).pre relu θ x ⟨2, j2⟩ with hu2
  have hp1 : 0 < u1 := pre_two_pos hd hθ hx (Or.inl rfl)
  have hp2 : 0 < u2 := pre_two_pos hd hθ hx (Or.inr rfl)
  have hn12 : (⟨2, j1⟩ : LayeredVertex d) ≠ ⟨2, j2⟩ := fun h => hj (by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h; exact h)
  have hnin : ∀ j : Fin (d 2), ¬ (𝓖).IsInput ⟨2, j⟩ := fun j h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  have hv1 : v ≠ ⟨2, j1⟩ := layer_ne (by simp; omega)
  have hv2 : v ≠ ⟨2, j2⟩ := layer_ne (by simp; omega)
  have hadj : ∀ j : Fin (d 2), (𝓖).adj ⟨2, j⟩ v := fun j => by
    rw [layered.adj_iff]; show 2 + 1 = v.1.val; omega
  rw [dpre_eq_of_admissible (fun z hz => differentiableAt_relu hz) hx,
    bias_offDiagGrad, add_zero]
  have hterm : ∀ a : LayeredVertex d,
      (if (𝓖).adj a v then weight (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) a v * (𝓖).act relu θ x a
          + weight θ a v * (if (𝓖).IsInput a then 0
            else deriv relu ((𝓖).pre relu θ x a)
              * (𝓖).dpre relu θ x (offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ) a) else 0)
        = (if a = ⟨2, j1⟩ then weight θ ⟨2, j2⟩ v * u1 - weight θ ⟨2, j1⟩ v * u2 else 0)
          + (if a = ⟨2, j2⟩ then weight θ ⟨2, j1⟩ v * u2 - weight θ ⟨2, j2⟩ v * u1 else 0) := by
    intro a
    by_cases ha1 : a = ⟨2, j1⟩
    · subst ha1
      simp only [hadj, hnin, ↓reduceIte, hn12]
      rw [weight_offDiagGrad _ _ _ (hadj j1), offDiagW,
        dpre_two_offDiag hd j1 j2 θ hx _ rfl, act_of_not_isInput relu θ x (hnin j1)]
      simp only [hn12, hv1, hv2, ↓reduceIte, ← hu1, ← hu2, relu_of_pos hp1,
        deriv_relu_of_pos hp1]
      ring
    by_cases ha2 : a = ⟨2, j2⟩
    · subst ha2
      simp only [hadj, hnin, ↓reduceIte, hn12.symm]
      rw [weight_offDiagGrad _ _ _ (hadj j2), offDiagW,
        dpre_two_offDiag hd j1 j2 θ hx _ rfl, act_of_not_isInput relu θ x (hnin j2)]
      simp only [hn12.symm, hv1, hv2, ↓reduceIte, ← hu1, ← hu2, relu_of_pos hp2,
        deriv_relu_of_pos hp2]
      ring
    simp only [ha1, ha2, ↓reduceIte, add_zero]
    by_cases hav : (𝓖).adj a v
    · have ha3 : a.1.val = 2 := by
        have := (layered.adj_iff (withBias := False)).mp hav; omega
      have hnin' : ¬ (𝓖).IsInput a := fun h => by
        have := (layered.isInput_iff hd a).mp h; omega
      rw [ite_eq_left hav, ite_eq_right hnin',
        weight_offDiagGrad _ _ _ hav, offDiagW,
        dpre_two_offDiag hd j1 j2 θ hx a ha3]
      simp [ha1, ha2, hv1, hv2]
    · rw [ite_eq_right hav]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **The gradient of `H` lies in the kernel on `U`.** -/
theorem offDiagGrad_mem_kernel (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2)
    {θ : (𝓖).Param} (hθ : θ ∈ posSet j1 j2) :
    offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ ∈ ((𝓖).family relu {0}).kernel θ := by
  refine (Family.mem_kernel_iff_fderiv _).mpr fun x hx o => ?_
  obtain ⟨⟨ℓ, o'⟩, ho⟩ := o
  have h3 := (layered.isOutput_iff hd (by norm_num) _).mp ho
  exact dpre_three_offDiag hd hj hθ hx ⟨ℓ, o'⟩ h3

/-- **The off-diagonal law** (Section `app-sec:open`): for the ReLU network `(d_0, d_1, d_2, d_3)`
without biases and two neurons `j_1 ≠ j_2` of the second hidden layer,
`H = ∑_o c_{j_1,o} c_{j_2,o} - ∑_k V_{j_1,k} V_{j_2,k}` is a conservation law on the open set
where all incoming weights of `j_1` and `j_2` are positive. -/
theorem isLaw_offDiagLaw (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2) :
    ((𝓖).family relu {0}).IsLaw (posSet j1 j2) (offDiagLaw ⟨2, j1⟩ ⟨2, j2⟩) := by
  refine Family.isLaw_iff.mpr ⟨isOpen_posSet j1 j2, (contDiff_offDiagLaw _ _).contDiffOn,
    fun θ hθ => ?_⟩
  rw [gradient_offDiagLaw]
  exact offDiagGrad_mem_kernel hd hj hθ

/-- **The gradient of `H` is not a combination of the generators** at a parameter where some
row `w_{k_0}` of the first layer is nonzero and `V_{j_1,k_0} c_{j_2,o} ≠ V_{j_2,k_0} c_{j_1,o}` for
some output `o`. (A functional which vanishes on every `ζ_v(θ)`, `v` hidden, but not on
`∇H(θ)`.) -/
theorem offDiagGrad_not_mem_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2)
    (θ : (𝓖).Param) {i : Fin (d 0)} {k : Fin (d 1)} {o : Fin (d 3)}
    (hW : weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hc : weight θ ⟨1, k⟩ ⟨2, j1⟩ * weight θ ⟨2, j2⟩ ⟨3, o⟩
      ≠ weight θ ⟨1, k⟩ ⟨2, j2⟩ * weight θ ⟨2, j1⟩ ⟨3, o⟩) :
    offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ ∉ layered.zetaSpan 1 0 1 θ := by
  set i0 : LayeredVertex d := ⟨0, i⟩
  set k0 : LayeredVertex d := ⟨1, k⟩
  set n1 : LayeredVertex d := ⟨2, j1⟩
  set n2 : LayeredVertex d := ⟨2, j2⟩
  set o0 : LayeredVertex d := ⟨3, o⟩
  set W := weight θ i0 k0
  set V1 := weight θ k0 n1
  set c1 := weight θ n1 o0
  let φ : (𝓖).Param →L[ℝ] ℝ :=
    (c1 * V1 / W) • weightL i0 k0 + c1 • weightL k0 n1 + V1 • weightL n1 o0
  have hφ : ∀ ξ, φ ξ = c1 * V1 / W * weight ξ i0 k0 + c1 * weight ξ k0 n1
      + V1 * weight ξ n1 o0 := fun ξ => by simp [φ]
  have hn12 : n1 ≠ n2 := fun h => hj (by
    simp only [n1, n2, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h; exact h)
  have hik : i0 ≠ k0 := layer_ne (by simp [i0, k0])
  have hi1 : i0 ≠ n1 := layer_ne (by simp [i0, n1])
  have hi2 : i0 ≠ n2 := layer_ne (by simp [i0, n2])
  have hk1 : k0 ≠ n1 := layer_ne (by simp [k0, n1])
  have hk2 : k0 ≠ n2 := layer_ne (by simp [k0, n2])
  have ho1 : o0 ≠ n1 := layer_ne (by simp [o0, n1])
  have ho2 : o0 ≠ n2 := layer_ne (by simp [o0, n2])
  have hko : k0 ≠ o0 := layer_ne (by simp [k0, o0])
  have hio : i0 ≠ o0 := layer_ne (by simp [i0, o0])
  have adj1 : (𝓖).adj i0 k0 := by rw [layered.adj_iff]; rfl
  have adj2 : (𝓖).adj k0 n1 := by rw [layered.adj_iff]; rfl
  have adj3 : (𝓖).adj n1 o0 := by rw [layered.adj_iff]; rfl
  -- `φ` vanishes on the generators
  have hspan : layered.zetaSpan 1 0 1 θ ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro ξ ⟨v, hv, rfl⟩
    have hvl := (layered.isHidden_iff hd v).mp hv
    have hvi : i0 ≠ v := layer_ne (by simp [i0]; omega)
    have hvo : o0 ≠ v := layer_ne (by simp [o0]; omega)
    show φ (zeta 1 0 1 v θ) = 0
    rw [hφ, weight_zeta, weight_zeta, weight_zeta]
    by_cases hvk : k0 = v
    · subst hvk
      simp only [hik, hk1.symm, hko.symm, ↓reduceIte]
      field_simp
      ring
    by_cases hvn : n1 = v
    · subst hvn
      simp only [hi1, hk1, ho1, ↓reduceIte]
      ring
    simp only [hvk, hvi, hvn, hvo, ↓reduceIte]
    ring
  intro hmem
  have h0 : φ (offDiagGrad n1 n2 θ) = 0 := hspan hmem
  rw [hφ, weight_offDiagGrad _ _ _ adj1, weight_offDiagGrad _ _ _ adj2,
    weight_offDiagGrad _ _ _ adj3] at h0
  simp only [offDiagW, hi1, hi2, hk1, hk2, hn12, ho1, ho2, ↓reduceIte] at h0
  apply hc
  linear_combination h0

/-- **Not a function of the balances** (Section `app-sec:open`): at a parameter as in
`offDiagGrad_not_mem_zetaSpan`, `H` does not coincide near `θ` with any function `Ψ` of the
balances `Λ_v` (`(p, q, r) = (1, 0, 1)`, `v` hidden) which is differentiable at `Λ(θ)`. -/
theorem offDiagLaw_not_comp_balVec (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2)
    (θ : (𝓖).Param) {i : Fin (d 0)} {k : Fin (d 1)} {o : Fin (d 3)}
    (hW : weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hc : weight θ ⟨1, k⟩ ⟨2, j1⟩ * weight θ ⟨2, j2⟩ ⟨3, o⟩
      ≠ weight θ ⟨1, k⟩ ⟨2, j2⟩ * weight θ ⟨2, j1⟩ ⟨3, o⟩)
    (Ψ : ((𝓖).Hidden → ℝ) → ℝ) (hΨ : DifferentiableAt ℝ Ψ ((𝓖).balVec 1 0 1 θ)) :
    ¬ (offDiagLaw ⟨2, j1⟩ ⟨2, j2⟩ =ᶠ[𝓝 θ] fun θ' => Ψ ((𝓖).balVec 1 0 1 θ')) := by
  intro hH
  apply offDiagGrad_not_mem_zetaSpan hd hj θ hW hc
  set c : (𝓖).Hidden → ℝ := fun v => fderiv ℝ Ψ ((𝓖).balVec 1 0 1 θ) (Pi.single v 1)
  have heq : offDiagGrad ⟨2, j1⟩ ⟨2, j2⟩ θ = ∑ v : (𝓖).Hidden, c v • zeta 1 0 1 v.1 θ := by
    rw [← gradient_offDiagLaw]
    refine ext_inner_right ℝ fun ζ => ?_
    rw [inner_gradient_of_comp 1 0 1 hH hΨ ζ, sum_inner]
    simp only [c, inner_smul_left, conj_trivial]
    convert rfl
  rw [heq]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨v.1, v.2, rfl⟩)

/-- The parameters of `offDiagGrad_not_mem_zetaSpan` for the first input, the first neuron
of the first hidden layer and the first output. -/
def offDiagGeneric (hd : ∀ ℓ, 0 < d ℓ) (j1 j2 : Fin (d 2)) : Set (𝓖).Param :=
  {θ | weight θ ⟨0, ⟨0, hd 0⟩⟩ ⟨1, ⟨0, hd 1⟩⟩ ≠ 0 ∧
    weight θ ⟨1, ⟨0, hd 1⟩⟩ ⟨2, j1⟩ * weight θ ⟨2, j2⟩ ⟨3, ⟨0, hd 3⟩⟩
      ≠ weight θ ⟨1, ⟨0, hd 1⟩⟩ ⟨2, j2⟩ * weight θ ⟨2, j1⟩ ⟨3, ⟨0, hd 3⟩⟩}

/-- **Genericity**: the parameters of `offDiagGrad_not_mem_zetaSpan` are dense in `U`. -/
theorem posSet_subset_closure_generic (hd : ∀ ℓ, 0 < d ℓ) {j1 j2 : Fin (d 2)} (hj : j1 ≠ j2) :
    posSet j1 j2 ⊆ closure (posSet j1 j2 ∩ offDiagGeneric hd j1 j2) := by
  set i0 : LayeredVertex d := ⟨0, ⟨0, hd 0⟩⟩
  set k0 : LayeredVertex d := ⟨1, ⟨0, hd 1⟩⟩
  set n1 : LayeredVertex d := ⟨2, j1⟩
  set n2 : LayeredVertex d := ⟨2, j2⟩
  set o0 : LayeredVertex d := ⟨3, ⟨0, hd 3⟩⟩
  let g : (𝓖).Param → ℝ := fun θ => weight θ i0 k0 *
    (weight θ k0 n1 * weight θ n2 o0 - weight θ k0 n2 * weight θ n1 o0)
  have hg : AnalyticOnNhd ℝ g Set.univ := fun θ _ => by
    simp only [g]; fun_prop
  have hset : offDiagGeneric hd j1 j2 = {θ | g θ ≠ 0} := by
    ext θ
    simp only [offDiagGeneric, g, mul_ne_zero_iff, sub_ne_zero]
    rfl
  have hn12 : n2 ≠ n1 := fun h => hj (by
    simp only [n1, n2, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h; exact h.symm)
  let θ₀ : (𝓖).Param := paramOf (fun a v => if a = n2 ∧ v = o0 then 2 else 1) fun _ => 0
  have hw : ∀ a v : LayeredVertex d, (𝓖).adj a v →
      weight θ₀ a v = if a = n2 ∧ v = o0 then 2 else 1 := fun a v h => by
    simp only [θ₀, weight_paramOf, ite_eq_left h]
  have hg0 : g θ₀ ≠ 0 := by
    simp only [g]
    rw [hw _ _ (by rw [layered.adj_iff]; rfl), hw _ _ (by rw [layered.adj_iff]; rfl),
      hw _ _ (by rw [layered.adj_iff]; rfl), hw _ _ (by rw [layered.adj_iff]; rfl),
      hw _ _ (by rw [layered.adj_iff]; rfl)]
    have h1 : ¬ (i0 = n2 ∧ k0 = o0) := fun h => absurd h.1 (layer_ne (by simp [i0, n2]))
    have h2 : ¬ (k0 = n2 ∧ n1 = o0) := fun h => absurd h.1 (layer_ne (by simp [k0, n2]))
    have h3 : ¬ (k0 = n2 ∧ n2 = o0) := fun h => absurd h.1 (layer_ne (by simp [k0, n2]))
    simp only [h1, h2, h3, hn12.symm, ↓reduceIte, and_self]
    norm_num
  rw [hset]
  exact (Family.dense_ne_zero_of_analytic hg hg0).open_subset_closure_inter (isOpen_posSet j1 j2)

end Kinks

end ConservationLaws
