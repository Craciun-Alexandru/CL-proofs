/-
Affine activations without biases.
Paper: Remark `app-rem:affine` (sections/appendix/b-property-h.tex).

For `σ(z) = z + c` and the network `(d_0, m, n)` without biases,
`f^o_θ(x) = ∑_k a_{ok} (⟨w_k, x⟩ + c)`, the function
`H_{u,v}(θ) = ∑_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩` is a conservation law on the whole parameter
space for all `u, v ∈ ℝ^m` with `∑_k u_k = ∑_k v_k = 0` (`isLaw_lawUV`; the paper has `n = 1`).
In the direction of the gradient of the entry `(j, l)` of `a aᵀ - W Wᵀ` the output changes by
`-c (a_{oj} + a_{ol})` (`dbal_output`), and these changes cancel in `H_{u,v}`.

For `m = 1` the conditions force `u = v = 0`, and the network has no nonconstant law at all:
at every parameter with `a ≠ 0` the kernel `N(θ)` is zero (`kernel_eq_bot_of_width_one`), so
every conservation law on a connected open set is constant (`eq_of_isLaw_width_one`).
-/
import ConservationLaws.Appendix.LinearBalance
import ConservationLaws.ForMathlib.DenseNeZero

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace RemAffine

open scoped Classical Gradient RealInnerProductSpace
open Finset Graph LinearBalance

variable {d : Fin 3 → ℕ}

local notation "𝓖" => layered d False

/-- The affine activation `z ↦ z + c`. -/
def aff (c : ℝ) (z : ℝ) : ℝ := z + c

theorem differentiable_aff (c : ℝ) : Differentiable ℝ (aff c) :=
  differentiable_id.add_const c

theorem deriv_aff (c z : ℝ) : deriv (aff c) z = 1 := by
  have : HasDerivAt (aff c) 1 z := (hasDerivAt_id z).add_const c
  exact this.deriv

/-- **Remark `app-rem:affine`, first sentence.** `σ(z) = z + c` with `c ≠ 0` has property (H)
with `(p, q, r) = (1, c, 1)`, that is `z₀ = -c`, and not property (H₀). -/
theorem propertyH_aff (c : ℝ) : PropertyH (aff c) 1 c 1 ∧
    (c ≠ 0 → ∀ p r, ¬ PropertyH₀ (aff c) p r) := by
  refine ⟨⟨Or.inl one_ne_zero, one_ne_zero, fun z _ => by rw [deriv_aff, aff]; ring⟩, ?_⟩
  intro hc p r h
  have := h.eqn 0 ((differentiable_aff c) 0)
  rw [deriv_aff, aff] at this
  simp at this
  rcases this with h1 | h1
  · exact h.r_ne h1
  · exact hc h1

theorem not_biased (v : LayeredVertex d) : ¬ (𝓖).biased v := fun h => h.1

theorem bias_eq_zero (θ : (𝓖).Param) (v : LayeredVertex d) : bias θ v = 0 :=
  bias_of_not_biased θ (not_biased v)

/-- A sum over all vertices of terms which vanish off the antecedents of `⟨ℓ, k⟩` is a sum over
the layer `ℓ'` below. -/
theorem sum_layer (F : LayeredVertex d → ℝ) {ℓ' ℓ : Fin 3} (hℓ : ℓ'.val + 1 = ℓ.val)
    (k : Fin (d ℓ)) (hF : ∀ a, ¬ (𝓖).adj a ⟨ℓ, k⟩ → F a = 0) :
    ∑ a, F a = ∑ j : Fin (d ℓ'), F ⟨ℓ', j⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single ℓ' (fun m _ hm => Finset.sum_eq_zero fun j _ => hF _ ?_)
    (fun h => absurd (mem_univ _) h)
  intro hadj
  have hadj' : m.val + 1 = ℓ.val := hadj
  exact hm (Fin.ext (by omega))

/-! ### Derivatives of the pre-activations -/

theorem pre_hidden (c : ℝ) (θ : (𝓖).Param) (x : (𝓖).Input → ℝ) (k : Fin (d 1)) :
    (𝓖).pre (aff c) θ x ⟨1, k⟩
      = ∑ i : Fin (d 0), weight θ ⟨0, i⟩ ⟨1, k⟩ * (𝓖).act (aff c) θ x ⟨0, i⟩ := by
  rw [layered.pre_eq_layer (aff c) θ x (ℓ' := 0) (by simp) k, bias_eq_zero, add_zero]

theorem dpre_hidden (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (θ ξ : (𝓖).Param) (x : (𝓖).Input → ℝ)
    (k : Fin (d 1)) :
    fderiv ℝ (fun θ' : (𝓖).Param => (𝓖).pre (aff c) θ' x ⟨1, k⟩) θ ξ
      = ∑ i : Fin (d 0), weight ξ ⟨0, i⟩ ⟨1, k⟩ * (𝓖).act (aff c) θ x ⟨0, i⟩ := by
  rw [fderiv_pre_eq (differentiable_aff c), bias_eq_zero, add_zero]
  rw [sum_layer _ (ℓ' := 0) (by simp) k (fun a ha => by
    rw [weight_of_not_adj ξ ha, weight_of_not_adj θ ha]; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hin : (𝓖).IsInput ⟨0, i⟩ := (layered.isInput_iff hd _).mpr rfl
  rw [ite_eq_left hin, mul_zero, add_zero]

theorem dpre_output (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (θ ξ : (𝓖).Param) (x : (𝓖).Input → ℝ)
    (o : Fin (d 2)) :
    fderiv ℝ (fun θ' : (𝓖).Param => (𝓖).pre (aff c) θ' x ⟨2, o⟩) θ ξ
      = ∑ k : Fin (d 1), (weight ξ ⟨1, k⟩ ⟨2, o⟩ * ((𝓖).pre (aff c) θ x ⟨1, k⟩ + c)
          + weight θ ⟨1, k⟩ ⟨2, o⟩ *
            fderiv ℝ (fun θ' : (𝓖).Param => (𝓖).pre (aff c) θ' x ⟨1, k⟩) θ ξ) := by
  rw [fderiv_pre_eq (differentiable_aff c), bias_eq_zero, add_zero]
  rw [sum_layer _ (ℓ' := 1) (by simp) o (fun a ha => by
    rw [weight_of_not_adj ξ ha, weight_of_not_adj θ ha]; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hin : ¬ (𝓖).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [ite_eq_right hin, deriv_aff, one_mul, act_of_not_isInput _ θ x hin, aff]

/-! ### The direction of the gradient of an entry of `a aᵀ - W Wᵀ` -/

theorem weight_balGrad (a b : LayeredVertex d) (θ : (𝓖).Param) (a' v' : LayeredVertex d)
    (h : (𝓖).adj a' v') : weight (balGrad a b θ) a' v' = balW a b θ a' v' := by
  rw [balGrad, weight_paramOf, ite_eq_left h]

theorem dbal_hidden (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (θ : (𝓖).Param) (x : (𝓖).Input → ℝ)
    (j l k : Fin (d 1)) :
    fderiv ℝ (fun θ' : (𝓖).Param => (𝓖).pre (aff c) θ' x ⟨1, k⟩) θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ)
      = (if k = j then (𝓖).pre (aff c) θ x ⟨1, l⟩ else 0)
        + (if k = l then (𝓖).pre (aff c) θ x ⟨1, j⟩ else 0) := by
  rw [dpre_hidden hd, pre_hidden, pre_hidden]
  have hterm : ∀ i : Fin (d 0), weight (balGrad ⟨1, j⟩ ⟨1, l⟩ θ) ⟨0, i⟩ ⟨1, k⟩
      = (if k = j then weight θ ⟨0, i⟩ ⟨1, l⟩ else 0)
        + (if k = l then weight θ ⟨0, i⟩ ⟨1, j⟩ else 0) := by
    intro i
    rw [weight_balGrad _ _ θ _ _ (by rw [layered.adj_iff]; simp), balW]
    have h1 : (⟨0, i⟩ : LayeredVertex d) ≠ ⟨1, j⟩ := fun h => by simp at h
    have h2 : (⟨0, i⟩ : LayeredVertex d) ≠ ⟨1, l⟩ := fun h => by simp at h
    simp [h1, h2]
  simp only [hterm, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  by_cases hkj : k = j <;> by_cases hkl : k = l <;> simp [hkj, hkl, Finset.sum_ite_irrel]

/-- **The output changes by `-c (a_{oj} + a_{ol})`** in the direction of the gradient of the
entry `(j, l)` of `W Wᵀ - a aᵀ`. -/
theorem dbal_output (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (θ : (𝓖).Param) (x : (𝓖).Input → ℝ)
    (j l : Fin (d 1)) (o : Fin (d 2)) :
    fderiv ℝ (fun θ' : (𝓖).Param => (𝓖).pre (aff c) θ' x ⟨2, o⟩) θ (balGrad ⟨1, j⟩ ⟨1, l⟩ θ)
      = -c * (weight θ ⟨1, j⟩ ⟨2, o⟩ + weight θ ⟨1, l⟩ ⟨2, o⟩) := by
  rw [dpre_output hd]
  have hterm : ∀ k : Fin (d 1), weight (balGrad ⟨1, j⟩ ⟨1, l⟩ θ) ⟨1, k⟩ ⟨2, o⟩
      = -(if k = j then weight θ ⟨1, l⟩ ⟨2, o⟩ else 0)
        - (if k = l then weight θ ⟨1, j⟩ ⟨2, o⟩ else 0) := by
    intro k
    rw [weight_balGrad _ _ θ _ _ (by rw [layered.adj_iff]; simp), balW]
    have h1 : (⟨2, o⟩ : LayeredVertex d) ≠ ⟨1, j⟩ := fun h => by simp at h
    have h2 : (⟨2, o⟩ : LayeredVertex d) ≠ ⟨1, l⟩ := fun h => by simp at h
    simp [h1, h2]
  simp only [hterm, dbal_hidden hd, sub_mul, neg_mul, mul_add, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', mem_univ, ite_true]
  ring

/-! ### The laws `H_{u,v}` -/

/-- `∑_{j,l} u_j v_l (a aᵀ - W Wᵀ)_{jl}`, written with the entries `M_{jl}` of `W Wᵀ - a aᵀ`. -/
noncomputable def lawUV (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) : ℝ :=
  ∑ j, ∑ l, -(u j * v l) * balLaw ⟨1, j⟩ ⟨1, l⟩ θ

/-- **The function `H_{u,v}` of Remark `app-rem:affine`**:
`H_{u,v}(θ) = ∑_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩`, where `a_{ok} = w_{⟨1,k⟩ ⟨2,o⟩}` and
`W[k, i] = w_{⟨0,i⟩ ⟨1,k⟩}`. -/
noncomputable def lawPaper (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) : ℝ :=
  ∑ o : Fin (d 2), (∑ k, u k * weight θ ⟨1, k⟩ ⟨2, o⟩) * (∑ l, v l * weight θ ⟨1, l⟩ ⟨2, o⟩)
    - ∑ i : Fin (d 0), (∑ k, u k * weight θ ⟨0, i⟩ ⟨1, k⟩) * (∑ l, v l * weight θ ⟨0, i⟩ ⟨1, l⟩)

theorem balLaw_eq' (j l : Fin (d 1)) (θ : (𝓖).Param) :
    balLaw ⟨1, j⟩ ⟨1, l⟩ θ
      = ∑ i : Fin (d 0), weight θ ⟨0, i⟩ ⟨1, j⟩ * weight θ ⟨0, i⟩ ⟨1, l⟩
        - ∑ o : Fin (d 2), weight θ ⟨1, j⟩ ⟨2, o⟩ * weight θ ⟨1, l⟩ ⟨2, o⟩ := by
  unfold balLaw
  rw [bias_eq_zero, bias_eq_zero, mul_zero, add_zero,
    sum_layer _ (ℓ' := 0) (by simp) j (fun a ha => by rw [weight_of_not_adj θ ha, zero_mul])]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single (2 : Fin 3) (fun b _ hb => Finset.sum_eq_zero fun i _ => ?_)
    (fun h => absurd (mem_univ _) h)
  have : ¬ (𝓖).adj ⟨1, j⟩ ⟨b, i⟩ := by
    rw [layered.adj_iff]; intro h; apply hb; ext; simp at h ⊢; omega
  rw [weight_of_not_adj θ this, zero_mul]

theorem sum_quad {κ ι : Type*} [Fintype κ] [Fintype ι] (u v : κ → ℝ) (A : κ → ι → ℝ) :
    ∑ o, (∑ j, u j * A j o) * (∑ l, v l * A l o) = ∑ j, ∑ l, u j * v l * ∑ o, A j o * A l o := by
  calc ∑ o, (∑ j, u j * A j o) * (∑ l, v l * A l o)
      = ∑ o, ∑ j, ∑ l, u j * v l * (A j o * A l o) := Finset.sum_congr rfl fun o _ => by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]

theorem lawPaper_eq_lawUV (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) :
    lawPaper u v θ = lawUV u v θ := by
  rw [lawPaper, sum_quad u v (fun k o => weight θ ⟨1, k⟩ ⟨2, o⟩),
    sum_quad u v (fun k i => weight θ ⟨0, i⟩ ⟨1, k⟩), lawUV, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [balLaw_eq']
  ring

theorem hasGradientAt_lawUV (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) :
    HasGradientAt (lawUV u v)
      (∑ j, ∑ l, (-(u j * v l)) • balGrad ⟨1, j⟩ ⟨1, l⟩ θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := HasFDerivAt.fun_sum (u := univ) fun j _ => HasFDerivAt.fun_sum (u := univ)
    fun l _ => (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_balLaw (G := 𝓖) ⟨1, j⟩ ⟨1, l⟩ θ)).const_mul (-(u j * v l))
  refine h.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- **Remark `app-rem:affine`.** For `σ(z) = z + c` and the network `(d_0, m, n)` with positive
widths and without biases, `H_{u,v}(θ) = ∑_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩` is a conservation
law on the whole parameter space for all `u, v ∈ ℝ^m` with `∑_k u_k = ∑_k v_k = 0`. -/
theorem isLaw_lawPaper (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) {u v : Fin (d 1) → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0) :
    ((𝓖).family (aff c) ∅).IsLaw Set.univ (lawPaper u v) := by
  have he : lawPaper u v = lawUV (d := d) u v := funext (lawPaper_eq_lawUV u v)
  rw [he]
  refine Family.isLaw_iff.mpr ⟨isOpen_univ, ?_, fun θ _ => ?_⟩
  · exact (ContDiff.sum fun j _ => ContDiff.sum fun l _ =>
      contDiff_const.mul (contDiff_balLaw _ _)).contDiffOn
  rw [(hasGradientAt_lawUV u v θ).gradient]
  refine (Family.mem_kernel_iff_fderiv _).mpr fun x _ o => ?_
  obtain ⟨⟨ℓ, o'⟩, ho⟩ := o
  have hℓ : ℓ = 2 := Fin.ext ((layered.isOutput_iff hd (by norm_num) _).mp ho)
  subst hℓ
  have hf : (fun θ' => ((𝓖).family (aff c) ∅).f θ' x ⟨⟨2, o'⟩, ho⟩)
      = fun θ' => (𝓖).pre (aff c) θ' x ⟨2, o'⟩ := rfl
  rw [hf, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  simp only [dbal_output hd, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ l, -(u j * v l) * (-c * weight θ ⟨1, j⟩ ⟨2, o'⟩)
      = c * (∑ j, u j * weight θ ⟨1, j⟩ ⟨2, o'⟩) * ∑ l, v l := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∑ j, ∑ l, -(u j * v l) * (-c * weight θ ⟨1, l⟩ ⟨2, o'⟩)
      = c * (∑ j, u j) * ∑ l, v l * weight θ ⟨1, l⟩ ⟨2, o'⟩ := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [h1, h2, hu, hv]
  ring

/-! ### One hidden neuron: no nonconstant law -/

/-- **For `m = 1` the kernel is zero where `a ≠ 0`.** For `σ(z) = z + c` with `c ≠ 0` and the
network `(d_0, 1, n)` without biases, `N(θ) = 0` at every parameter at which the hidden neuron
has a nonzero outgoing weight `a_{o₀}`. -/
theorem kernel_eq_bot_of_width_one (hd : ∀ ℓ, 0 < d ℓ) (h1 : d 1 = 1) {c : ℝ} (hc : c ≠ 0)
    {θ : (𝓖).Param} (o₀ : Fin (d 2)) (ha : weight θ ⟨1, ⟨0, hd 1⟩⟩ ⟨2, o₀⟩ ≠ 0) :
    ((𝓖).family (aff c) ∅).kernel θ = ⊥ := by
  set k₀ : Fin (d 1) := ⟨0, hd 1⟩
  have hk : ∀ k : Fin (d 1), k = k₀ := fun k => Fin.ext (by have := k.isLt; simp [k₀]; omega)
  have hsum : ∀ F : Fin (d 1) → ℝ, ∑ k, F k = F k₀ := fun F =>
    Finset.sum_eq_single k₀ (fun k _ hk' => absurd (hk k) hk') (fun h => absurd (mem_univ _) h)
  refine (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
  have hker := (Family.mem_kernel_iff_fderiv _).mp hξ
  have hout : ∀ o : Fin (d 2), (𝓖).IsOutput ⟨2, o⟩ :=
    fun o => (layered.isOutput_iff hd (by norm_num) _).mpr rfl
  have hD : ∀ (x : (𝓖).Input → ℝ) (o : Fin (d 2)),
      weight ξ ⟨1, k₀⟩ ⟨2, o⟩ * ((𝓖).pre (aff c) θ x ⟨1, k₀⟩ + c)
        + weight θ ⟨1, k₀⟩ ⟨2, o⟩ *
          ∑ i : Fin (d 0), weight ξ ⟨0, i⟩ ⟨1, k₀⟩ * (𝓖).act (aff c) θ x ⟨0, i⟩ = 0 := by
    intro x o
    have := hker x (fun _ _ => Set.notMem_empty _) ⟨⟨2, o⟩, hout o⟩
    rw [show (fun θ' => ((𝓖).family (aff c) ∅).f θ' x ⟨⟨2, o⟩, hout o⟩)
      = fun θ' => (𝓖).pre (aff c) θ' x ⟨2, o⟩ from rfl, dpre_output hd, hsum,
      dpre_hidden hd] at this
    exact this
  -- the inputs `0` and `e_i`
  have hact : ∀ (x : (𝓖).Input → ℝ) (i : Fin (d 0)),
      (𝓖).act (aff c) θ x ⟨0, i⟩ = x ⟨⟨0, i⟩, (layered.isInput_iff hd _).mpr rfl⟩ :=
    fun x i => layered.act_layer_zero hd _ θ x _ rfl
  have hout0 : ∀ o, weight ξ ⟨1, k₀⟩ ⟨2, o⟩ = 0 := by
    intro o
    have := hD 0 o
    simp only [hact, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      pre_hidden] at this
    exact (mul_eq_zero.mp this).resolve_right (by simpa using hc)
  have hin0 : ∀ i, weight ξ ⟨0, i⟩ ⟨1, k₀⟩ = 0 := by
    intro i
    have := hD (fun y => if y.1 = ⟨0, i⟩ then 1 else 0) o₀
    simp only [hout0, zero_mul, zero_add, hact] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ _) h)]
      at this
    simpa [ha] using this
  refine ext_weight_bias (fun a t => ?_) (fun t => by rw [bias_eq_zero, bias_eq_zero])
  rw [weight_zero]
  by_cases hadj : (𝓖).adj a t
  · obtain ⟨ℓa, ia⟩ := a
    obtain ⟨ℓt, it⟩ := t
    have hadj' : ℓa.val + 1 = ℓt.val := hadj
    fin_cases ℓa <;> fin_cases ℓt <;> simp at hadj'
    · rw [hk it]; exact hin0 ia
    · rw [hk ia]; exact hout0 it
  · exact weight_of_not_adj ξ hadj

/-- **Remark `app-rem:affine` needs `m ≥ 2`.** For `σ(z) = z + c` with `c ≠ 0` and the network
`(d_0, 1, n)` with positive widths and without biases, every conservation law on a connected
open set is constant. (For `m = 1` the conditions `∑ u_k = ∑ v_k = 0` force `u = v = 0` and
`H_{u,v} = 0`.) -/
theorem eq_of_isLaw_width_one (hd : ∀ ℓ, 0 < d ℓ) (h1 : d 1 = 1) {c : ℝ} (hc : c ≠ 0)
    {U : Set (𝓖).Param} {H : (𝓖).Param → ℝ} (hH : ((𝓖).family (aff c) ∅).IsLaw U H)
    (hU : IsPreconnected U) {θ θ' : (𝓖).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) :
    H θ = H θ' := by
  set o₀ : Fin (d 2) := ⟨0, hd 2⟩
  have hφ : (weightL (G := 𝓖) ⟨1, ⟨0, hd 1⟩⟩ ⟨2, o₀⟩).toLinearMap ≠ 0 := by
    intro h
    have h' := LinearMap.congr_fun h
      (paramOf (fun _ _ => 1) (fun _ => 0) : (𝓖).Param)
    simp [weight_paramOf, layered.adj_iff] at h'
  have hdense := Module.Dual.dense_setOf_ne_zero hφ
  refine hH.eq_of_kernel_eq_bot hU (S := {θ | weight θ ⟨1, ⟨0, hd 1⟩⟩ ⟨2, o₀⟩ ≠ 0}) ?_
    (fun θ₁ h₁ _ => kernel_eq_bot_of_width_one hd h1 hc o₀ h₁) hθ hθ'
  intro y _
  have : {θ : (𝓖).Param | weight θ ⟨1, ⟨0, hd 1⟩⟩ ⟨2, o₀⟩ ≠ 0}
      = {x | (weightL (G := 𝓖) ⟨1, ⟨0, hd 1⟩⟩ ⟨2, o₀⟩).toLinearMap x ≠ 0} := by
    ext; simp
  rw [this, hdense.closure_eq]
  trivial

end RemAffine

end Appendix

end ConservationLaws
