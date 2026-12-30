/-
The matrix-valued law of a linear network.
Paper: sections/results.tex, after Theorem `thm:analytic`: "a linear network also conserves the
off-diagonal entries of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`, which couple distinct neurons."

For the network `(d_0, d_1, d_2)` with biases and `σ = id`, and two hidden neurons `j, l`, the
entry `M_{jl} = ∑_i W₁[j,i] W₁[l,i] + b_j b_l - ∑_o W₂[o,j] W₂[o,l]` is a conservation law on
the whole parameter space (`isLaw_balLaw`). Its gradient moves the hidden pre-activations by
`δu_j = u_l`, `δu_l = u_j` and the output weights by `δW₂[:, j] = -W₂[:, l]`,
`δW₂[:, l] = -W₂[:, j]`, and the two changes of the output cancel. For `j ≠ l` the gradient of
`M_{jl}` is not a combination of the gradients of the neuron laws at a parameter where the
incoming weights of neuron `l` vanish and `W₁[j, i] ≠ 0` for some `i` (`balGrad_not_mem_span`).
-/
import ConservationLaws.Backprop
import ConservationLaws.SubNetwork
import ConservationLaws.NeuronLawDAG
import ConservationLaws.Layered

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace LinearBalance

open scoped Classical Gradient RealInnerProductSpace
open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The function `M_{ab}` and its gradient, on any graph -/

/-- `M_{ab}(θ) = ∑_c w_{ca} w_{cb} + b_a b_b - ∑_v w_{av} w_{bv}`; for two hidden neurons of a
network with one hidden layer it is the entry `(a, b)` of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`. -/
noncomputable def balLaw (a b : V) (θ : G.Param) : ℝ :=
  ∑ c, weight θ c a * weight θ c b + bias θ a * bias θ b - ∑ v, weight θ a v * weight θ b v

/-- The weights of the gradient of `M_{ab}`. -/
noncomputable def balW (a b : V) (θ : G.Param) (a' v' : V) : ℝ :=
  (if v' = a then weight θ a' b else 0) + (if v' = b then weight θ a' a else 0)
    - (if a' = a then weight θ b v' else 0) - (if a' = b then weight θ a v' else 0)

/-- The biases of the gradient of `M_{ab}`. -/
noncomputable def balB (a b : V) (θ : G.Param) (v : V) : ℝ :=
  (if v = a then bias θ b else 0) + (if v = b then bias θ a else 0)

/-- The gradient of `M_{ab}`. -/
noncomputable def balGrad (a b : V) (θ : G.Param) : G.Param :=
  paramOf (balW a b θ) (balB a b θ)

theorem weight_balGrad_mul (a b : V) (θ ξ : G.Param) (a' v' : V) :
    weight (balGrad a b θ) a' v' * weight ξ a' v' = balW a b θ a' v' * weight ξ a' v' := by
  rw [balGrad, weight_paramOf]
  split_ifs with h
  · rfl
  · rw [weight_of_not_adj ξ h, mul_zero, mul_zero]

theorem bias_balGrad_mul (a b : V) (θ ξ : G.Param) (v : V) :
    bias (balGrad a b θ) v * bias ξ v = balB a b θ v * bias ξ v := by
  rw [balGrad, bias_paramOf]
  split_ifs with h
  · rfl
  · rw [bias_of_not_biased ξ h, mul_zero, mul_zero]

theorem sum_sum_ite_eq_left (a : V) (F : V → V → ℝ) :
    ∑ x, ∑ y, (if x = a then F x y else 0) = ∑ y, F a y := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd (mem_univ a) h)]
  simp

/-- **The gradient of `M_{ab}`.** -/
theorem hasGradientAt_balLaw (a b : V) (θ : G.Param) :
    HasGradientAt (balLaw a b) (balGrad a b θ) θ := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun c _ => (hasFDerivAt_weight c a θ).mul (hasFDerivAt_weight c b θ)
  have hb := (hasFDerivAt_bias a θ).mul (hasFDerivAt_bias b θ)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun v _ => (hasFDerivAt_weight a v θ).mul (hasFDerivAt_weight b v θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.add hb).sub h2).congr_fderiv ?_
  ext ξ
  simp only [InnerProductSpace.toDual_apply_apply, inner_eq, weight_balGrad_mul,
    bias_balGrad_mul, balW, balB]
  simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_sum_ite_eq_left]
  simp [smul_eq_mul]
  ring

theorem gradient_balLaw (a b : V) (θ : G.Param) : ∇ (balLaw a b) θ = balGrad a b θ :=
  (hasGradientAt_balLaw a b θ).gradient

theorem contDiff_balLaw (a b : V) {n : WithTop ℕ∞} : ContDiff ℝ n (balLaw (G := G) a b) := by
  have hw : ∀ a t : V, ContDiff ℝ n (fun θ : G.Param => weight θ a t) := fun a t => by
    have h : (fun θ : G.Param => weight θ a t) = fun θ => weightL a t θ :=
      funext fun θ => (weightL_apply a t θ).symm
    rw [h]
    exact (weightL (G := G) a t).contDiff
  have hb : ∀ v : V, ContDiff ℝ n (fun θ : G.Param => bias θ v) := fun v => by
    have h : (fun θ : G.Param => bias θ v) = fun θ => biasL v θ :=
      funext fun θ => (biasL_apply v θ).symm
    rw [h]
    exact (biasL (G := G) v).contDiff
  unfold balLaw
  exact ((ContDiff.sum fun c _ => (hw c a).mul (hw c b)).add ((hb a).mul (hb b))).sub
    (ContDiff.sum fun v _ => (hw a v).mul (hw b v))

/-! ### The linear network with one hidden layer -/

variable {d : Fin 3 → ℕ}

local notation "𝓛" => layered d True

theorem layer_ne {a b : LayeredVertex d} (h : a.1.val ≠ b.1.val) : a ≠ b := fun e => h (by rw [e])

/-- The variation of a hidden pre-activation in the direction `∇M_{jl}`:
`δu_v = [v = j] u_l + [v = l] u_j`. -/
theorem dpre_hidden (hd : ∀ ℓ, 0 < d ℓ) (j l : Fin (d 1)) (θ : (𝓛).Param)
    (x : (𝓛).Input → ℝ) (v : LayeredVertex d) (hv : v.1.val = 1) :
    fderiv ℝ (fun θ' : (𝓛).Param => (𝓛).pre id θ' x v) θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ)
      = (if v = ⟨1, j⟩ then (𝓛).pre id θ x ⟨1, l⟩ else 0)
        + (if v = ⟨1, l⟩ then (𝓛).pre id θ x ⟨1, j⟩ else 0) := by
  rw [fderiv_pre_eq differentiable_id]
  have hbv : (𝓛).biased v := ⟨trivial, ⟨0, ⟨0, hd 0⟩⟩, by simp [hv]⟩
  have hterm : ∀ a' : LayeredVertex d,
      weight (balGrad ⟨1, j⟩ ⟨1, l⟩ θ) a' v * (𝓛).act id θ x a'
        + weight θ a' v * (if (𝓛).IsInput a' then 0
          else deriv id ((𝓛).pre id θ x a')
            * fderiv ℝ (fun θ' : (𝓛).Param => (𝓛).pre id θ' x a') θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ))
      = (if v = ⟨1, j⟩ then
            (if (𝓛).adj a' ⟨1, l⟩ then weight θ a' ⟨1, l⟩ * (𝓛).act id θ x a' else 0) else 0)
        + (if v = ⟨1, l⟩ then
            (if (𝓛).adj a' ⟨1, j⟩ then weight θ a' ⟨1, j⟩ * (𝓛).act id θ x a' else 0) else 0) := by
    intro a'
    by_cases hadj : (𝓛).adj a' v
    · have ha0 : a'.1.val = 0 := by have := (layered.adj_iff (withBias := True)).mp hadj; omega
      have hin : (𝓛).IsInput a' := (layered.isInput_iff hd a').mpr ha0
      have hl : (𝓛).adj a' ⟨1, l⟩ := by rw [layered.adj_iff]; simp [ha0]
      have hj : (𝓛).adj a' ⟨1, j⟩ := by rw [layered.adj_iff]; simp [ha0]
      have ha'j : a' ≠ ⟨1, j⟩ := layer_ne (by simp; omega)
      have ha'l : a' ≠ ⟨1, l⟩ := layer_ne (by simp; omega)
      rw [ite_eq_left hin, mul_zero, add_zero, balGrad, weight_paramOf, ite_eq_left hadj, balW,
        ite_eq_right ha'j, ite_eq_right ha'l, ite_eq_left hl, ite_eq_left hj]
      split_ifs <;> ring
    · have hl : ¬ (𝓛).adj a' ⟨1, l⟩ := fun h => hadj (by
        rw [layered.adj_iff] at h ⊢; simp at h; omega)
      have hj : ¬ (𝓛).adj a' ⟨1, j⟩ := fun h => hadj (by
        rw [layered.adj_iff] at h ⊢; simp at h; omega)
      rw [weight_of_not_adj _ hadj, weight_of_not_adj θ hadj]
      simp [hl, hj]
  simp only [hterm, Finset.sum_add_distrib]
  rw [balGrad, bias_paramOf, ite_eq_left hbv, balB, pre_eq_sum_ite id θ x ⟨1, l⟩,
    pre_eq_sum_ite id θ x ⟨1, j⟩]
  by_cases h1 : v = ⟨1, j⟩ <;> by_cases h2 : v = ⟨1, l⟩ <;> simp [h1, h2] <;> split_ifs <;> ring

/-- **The output does not change to first order in the direction `∇M_{jl}`.** -/
theorem dpre_output (hd : ∀ ℓ, 0 < d ℓ) (j l : Fin (d 1)) (θ : (𝓛).Param)
    (x : (𝓛).Input → ℝ) (v : LayeredVertex d) (hv : v.1.val = 2) :
    fderiv ℝ (fun θ' : (𝓛).Param => (𝓛).pre id θ' x v) θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ) = 0 := by
  set uj := (𝓛).pre id θ x ⟨1, j⟩
  set ul := (𝓛).pre id θ x ⟨1, l⟩
  rw [fderiv_pre_eq differentiable_id]
  have hvj : v ≠ ⟨1, j⟩ := layer_ne (by simp; omega)
  have hvl : v ≠ ⟨1, l⟩ := layer_ne (by simp; omega)
  have hterm : ∀ a' : LayeredVertex d,
      weight (balGrad ⟨1, j⟩ ⟨1, l⟩ θ) a' v * (𝓛).act id θ x a'
        + weight θ a' v * (if (𝓛).IsInput a' then 0
          else deriv id ((𝓛).pre id θ x a')
            * fderiv ℝ (fun θ' : (𝓛).Param => (𝓛).pre id θ' x a') θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ))
      = (if a' = ⟨1, j⟩ then weight θ ⟨1, j⟩ v * ul - weight θ ⟨1, l⟩ v * uj else 0)
        + (if a' = ⟨1, l⟩ then weight θ ⟨1, l⟩ v * uj - weight θ ⟨1, j⟩ v * ul else 0) := by
    intro a'
    by_cases hadj : (𝓛).adj a' v
    · have ha1 : a'.1.val = 1 := by have := (layered.adj_iff (withBias := True)).mp hadj; omega
      have hnin : ¬ (𝓛).IsInput a' := fun h => by
        have := (layered.isInput_iff hd a').mp h; omega
      rw [ite_eq_right hnin, deriv_id, one_mul, dpre_hidden hd j l θ x a' ha1, balGrad,
        weight_paramOf, ite_eq_left hadj, balW, ite_eq_right hvj, ite_eq_right hvl,
        act_of_not_isInput id θ x hnin, id]
      by_cases h1 : a' = ⟨1, j⟩ <;> by_cases h2 : a' = ⟨1, l⟩
      · have hjl : j = l := by simpa using h1.symm.trans h2
        subst hjl; subst h1; simp; ring
      · subst h1; simp [h2]; ring
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
    · have h1 : a' ≠ ⟨1, j⟩ := fun h => hadj (by subst h; rw [layered.adj_iff]; simp [hv])
      have h2 : a' ≠ ⟨1, l⟩ := fun h => hadj (by subst h; rw [layered.adj_iff]; simp [hv])
      rw [weight_of_not_adj _ hadj, weight_of_not_adj θ hadj]
      simp [h1, h2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [balGrad, bias_paramOf, balB, ite_eq_right hvj, ite_eq_right hvl]
  simp only [add_zero, ite_self]
  ring

/-- **A linear network conserves every entry of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`** (after Theorem
`thm:analytic`): for the network `(d_0, d_1, d_2)` with positive widths, with biases and with
`σ = id`, and two hidden neurons `j, l` (equal or not),
`M_{jl} = ∑_i W₁[j,i] W₁[l,i] + b_j b_l - ∑_o W₂[o,j] W₂[o,l]` is a conservation law on the whole
parameter space. -/
theorem isLaw_balLaw (hd : ∀ ℓ, 0 < d ℓ) (j l : Fin (d 1)) :
    ((𝓛).family id ∅).IsLaw Set.univ (balLaw ⟨1, j⟩ ⟨1, l⟩) := by
  refine Family.isLaw_iff.mpr ⟨isOpen_univ, (contDiff_balLaw _ _).contDiffOn,
    fun θ _ => ?_⟩
  rw [gradient_balLaw]
  refine (Family.mem_kernel_iff_fderiv _).mpr fun x _ o => ?_
  obtain ⟨⟨ℓ, o'⟩, ho⟩ := o
  exact dpre_output hd j l θ x ⟨ℓ, o'⟩ ((layered.isOutput_iff hd (by norm_num) _).mp ho)

/-- The entry `M_{jl}` written with the weight matrices: `W₁[j, i] = w_{⟨0,i⟩ ⟨1,j⟩}`,
`b_j = b_{⟨1,j⟩}`, `W₂[o, j] = w_{⟨1,j⟩ ⟨2,o⟩}`. -/
theorem balLaw_eq (j l : Fin (d 1)) (θ : (𝓛).Param) :
    balLaw ⟨1, j⟩ ⟨1, l⟩ θ
      = ∑ i : Fin (d 0), weight θ ⟨0, i⟩ ⟨1, j⟩ * weight θ ⟨0, i⟩ ⟨1, l⟩
        + bias θ ⟨1, j⟩ * bias θ ⟨1, l⟩
        - ∑ o : Fin (d 2), weight θ ⟨1, j⟩ ⟨2, o⟩ * weight θ ⟨1, l⟩ ⟨2, o⟩ := by
  have hin : ∀ c : LayeredVertex d, c.1 ≠ 0 →
      weight θ c ⟨1, j⟩ * weight θ c ⟨1, l⟩ = 0 := fun c hc => by
    rw [weight_of_not_adj θ (show ¬ (𝓛).adj c ⟨1, j⟩ by
      rw [layered.adj_iff]; intro h; apply hc; ext
      have h' : c.1.val + 1 = 1 := h
      simp; omega), zero_mul]
  have hout : ∀ v : LayeredVertex d, v.1 ≠ 2 →
      weight θ ⟨1, j⟩ v * weight θ ⟨1, l⟩ v = 0 := fun v hv => by
    rw [weight_of_not_adj θ (show ¬ (𝓛).adj ⟨1, j⟩ v by
      rw [layered.adj_iff]; intro h; apply hv; ext
      have h' : 1 + 1 = v.1.val := h
      simp; omega), zero_mul]
  unfold balLaw
  rw [Fintype.sum_sigma, Fintype.sum_sigma,
    Finset.sum_eq_single (0 : Fin 3) (fun b _ hb => Finset.sum_eq_zero fun i _ => hin _ hb)
      (fun h => absurd (mem_univ _) h),
    Finset.sum_eq_single (2 : Fin 3) (fun b _ hb => Finset.sum_eq_zero fun i _ => hout _ hb)
      (fun h => absurd (mem_univ _) h)]

/-! ### The off-diagonal entries are not functions of the neuron laws -/

/-- **For `j ≠ l`, `∇M_{jl}` is not a combination of the gradients `ζ_v` of the neuron laws**
(for any triple `(p, q, r)`, over all vertices `v`) at a parameter where the incoming weights
`W₁[l, :]` of neuron `l` vanish and `W₁[j, i] ≠ 0` for some `i`. The coordinate `W₁[l, i]`
vanishes on every `ζ_v(θ)` and equals `W₁[j, i]` on `∇M_{jl}(θ)`. -/
theorem balGrad_not_mem_span (j l : Fin (d 1)) (hjl : j ≠ l) (p q r : ℝ) (θ : (𝓛).Param)
    (hl : ∀ i : Fin (d 0), weight θ ⟨0, i⟩ ⟨1, l⟩ = 0) {i : Fin (d 0)}
    (hji : weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ 0) :
    balGrad ⟨1, j⟩ ⟨1, l⟩ θ ∉ Submodule.span ℝ (Set.range fun v : LayeredVertex d =>
      Graph.zeta p q r v θ) := by
  intro hmem
  have hadj : (𝓛).adj ⟨0, i⟩ ⟨1, l⟩ := by rw [layered.adj_iff]; rfl
  have hφ : ∀ ξ ∈ Submodule.span ℝ (Set.range fun v : LayeredVertex d => Graph.zeta p q r v θ),
      weightL (G := 𝓛) ⟨0, i⟩ ⟨1, l⟩ ξ = 0 := by
    intro ξ hξ
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h => by rw [map_smul, h, smul_zero]) hξ
    rintro _ ⟨v, rfl⟩
    rw [weightL_apply, weight_zeta, hl i]
    simp
  have h := hφ _ hmem
  rw [weightL_apply, balGrad, weight_paramOf, ite_eq_left hadj, balW] at h
  have hlj : (⟨1, l⟩ : LayeredVertex d) ≠ ⟨1, j⟩ := fun e => hjl (by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e; exact e.symm)
  rw [ite_eq_right hlj, ite_eq_left rfl, ite_eq_right (layer_ne (by simp)),
    ite_eq_right (layer_ne (by simp))] at h
  exact hji (by linarith)

end LinearBalance

end Appendix

end ConservationLaws
