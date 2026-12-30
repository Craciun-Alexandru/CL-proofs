/-
Symmetric activations without laws: the kernel and the absence of laws.
Paper: Remark `app-rem:const` (sections/appendix/b-property-h.tex), the statements about
networks.

For `σ = σ₀ + c₀` in a network with biases, moving `c₀ ∑_a w_{at}` into the bias of every
vertex `t` (the sum over the antecedents which are not inputs) is a linear automorphism `Φ` of
the parameter space with `f^{σ}_θ = f^{σ₀}_{Φ(θ)}` (`pre_shift`). Hence
`dim N^{σ}(θ) = dim N^{σ₀}(Φ(θ))`: the kernel is as large as for `σ₀`
(`finrank_kernel_add_const`). If `σ₀` is real analytic with property (H) and not affine, then
`σ₀ + c₀` with `c₀ ≠ 0` does not have property (H) (`not_propertyH_add_const`), and by Theorem
`app-thm:analytic` every conservation law of a layered network with biases on a connected
open set is constant (`eq_of_isLaw_add_const`).
-/
import ConservationLaws.Unified.Analytic
import ConservationLaws.SubNetwork

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace RemConstKernel

open scoped Classical Gradient RealInnerProductSpace
open Finset Graph Set Module

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Moving the constant into the biases -/

/-- The parameter with the same weights and with the bias `b_t + c₀ ∑_{a → t, a not an input}
w_{at}` at every biased vertex `t`. -/
noncomputable def shift (c₀ : ℝ) (θ : G.Param) : G.Param :=
  paramOf (fun a t => weight θ a t)
    (fun t => bias θ t + c₀ * ∑ a, if G.IsInput a then 0 else weight θ a t)

theorem weight_shift (c₀ : ℝ) (θ : G.Param) (a t : V) : weight (shift c₀ θ) a t = weight θ a t := by
  rw [shift, weight_paramOf]
  split_ifs with h
  · rfl
  · rw [weight_of_not_adj θ h]

theorem bias_shift (c₀ : ℝ) (θ : G.Param) (t : V) :
    bias (shift c₀ θ) t
      = if G.biased t then bias θ t + c₀ * ∑ a, (if G.IsInput a then 0 else weight θ a t)
        else 0 := by
  rw [shift, bias_paramOf]

theorem shift_shift (c₀ c₁ : ℝ) (θ : G.Param) : shift c₁ (shift c₀ θ) = shift (c₀ + c₁) θ := by
  refine ext_weight_bias (fun a t => by simp [weight_shift]) (fun t => ?_)
  simp only [bias_shift, weight_shift]
  by_cases ht : G.biased t
  · simp only [ht, ite_true]; ring
  · simp [ht]

@[simp] theorem shift_zero (θ : G.Param) : shift 0 θ = θ := by
  refine ext_weight_bias (fun a t => by simp [weight_shift]) (fun t => ?_)
  rw [bias_shift]
  by_cases ht : G.biased t
  · simp [ht]
  · simp [ht, bias_of_not_biased θ ht]

/-- `Φ = shift c₀` as a linear automorphism of the parameter space. -/
noncomputable def shiftEquiv (c₀ : ℝ) : G.Param ≃ₗ[ℝ] G.Param where
  toFun := shift c₀
  invFun := shift (-c₀)
  map_add' θ θ' := by
    refine ext_weight_bias (fun a t => by simp [weight_shift]) (fun t => ?_)
    simp only [bias_add, bias_shift, weight_add]
    split_ifs
    · have : ∀ a, (if G.IsInput a then (0 : ℝ) else weight θ a t + weight θ' a t)
          = (if G.IsInput a then 0 else weight θ a t) + (if G.IsInput a then 0 else weight θ' a t) :=
        fun a => by split_ifs <;> simp
      simp only [this, Finset.sum_add_distrib]
      ring
    · simp
  map_smul' c θ := by
    refine ext_weight_bias (fun a t => by simp [weight_shift]) (fun t => ?_)
    simp only [bias_smul, bias_shift, weight_smul, RingHom.id_apply]
    split_ifs
    · have : ∀ a, (if G.IsInput a then (0 : ℝ) else c * weight θ a t)
          = c * (if G.IsInput a then 0 else weight θ a t) := fun a => by split_ifs <;> simp
      simp only [this, ← Finset.mul_sum]
      ring
    · simp
  left_inv θ := by simp only [shift_shift, add_neg_cancel, shift_zero]
  right_inv θ := by simp only [shift_shift, neg_add_cancel, shift_zero]

/-- **`f^{σ₀ + c₀}_θ = f^{σ₀}_{Φ(θ)}`**, for all pre-activations, in a network with biases. -/
theorem pre_shift (hG : G.WithBiases) (σ₀ : ℝ → ℝ) (c₀ : ℝ) (θ : G.Param)
    (x : G.Input → ℝ) (t : V) :
    G.pre (fun z => σ₀ z + c₀) θ x t = G.pre σ₀ (shift c₀ θ) x t := by
  induction t using G.acyclic.induction with
  | _ t ih =>
    rw [pre_eq_sum_ite, pre_eq_sum_ite]
    have hterm : ∀ a, (if G.adj a t then weight θ a t * G.act (fun z => σ₀ z + c₀) θ x a else 0)
        = (if G.adj a t then weight (shift c₀ θ) a t * G.act σ₀ (shift c₀ θ) x a else 0)
          + c₀ * (if G.IsInput a then 0 else weight θ a t) := by
      intro a
      by_cases hat : G.adj a t
      · rw [ite_eq_left hat, ite_eq_left hat, weight_shift]
        by_cases ha : G.IsInput a
        · simp only [act_of_isInput _ _ x ha, ha, ite_true]; ring
        · simp only [act_of_not_isInput _ _ x ha, ha, ite_false, ih a hat]; ring
      · rw [ite_eq_right hat, ite_eq_right hat, weight_of_not_adj θ hat]
        simp
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [bias_shift]
    by_cases ht : G.biased t
    · rw [ite_eq_left ht]; ring
    · rw [ite_eq_right ht]
      have hno : ¬ ∃ a, G.adj a t := fun h => ht ((hG t).mpr h)
      have : ∑ a, (if G.IsInput a then (0 : ℝ) else weight θ a t) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [weight_of_not_adj θ (fun h => hno ⟨a, h⟩)]; simp
      rw [this, bias_of_not_biased θ ht]; ring

/-- The network with `σ₀ + c₀` is the network with `σ₀` composed with `Φ`. -/
theorem family_add_const (hG : G.WithBiases) (σ₀ : ℝ → ℝ) (c₀ : ℝ) (K : Set ℝ) :
    G.family (fun z => σ₀ z + c₀) K = (G.family σ₀ K).comap (shift c₀) := by
  have hf : ∀ θ, (fun x (o : G.Output) => G.pre (fun z => σ₀ z + c₀) θ x o)
      = fun x (o : G.Output) => G.pre σ₀ (shift c₀ θ) x o :=
    fun θ => funext fun x => funext fun o => pre_shift hG σ₀ c₀ θ x o
  have hd : ∀ θ, G.admissible (fun z => σ₀ z + c₀) K θ = G.admissible σ₀ K (shift c₀ θ) := by
    intro θ; ext x
    simp only [admissible, Set.mem_ofPred_eq, pre_shift hG σ₀ c₀ θ x]
  simp only [Graph.family, Family.comap, Family.mk.injEq]
  exact ⟨funext hf, funext hd⟩

/-- **Remark `app-rem:const`: the kernel is as large as for `σ₀`.** In a network with biases,
`N^{σ₀ + c₀}(θ)` is the preimage of `N^{σ₀}(Φ(θ))` under the linear automorphism `Φ`, so
`dim N^{σ₀ + c₀}(θ) = dim N^{σ₀}(Φ(θ))` for every `θ`. Here `σ₀` is differentiable off the set
`K`. -/
theorem finrank_kernel_add_const (hG : G.WithBiases) {σ₀ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ₀ z) (c₀ : ℝ) (θ : G.Param) :
    (G.family (fun z => σ₀ z + c₀) K).kernel θ
        = ((G.family σ₀ K).kernel (shift c₀ θ)).comap (shiftEquiv (G := G) c₀).toLinearMap ∧
      finrank ℝ ((G.family (fun z => σ₀ z + c₀) K).kernel θ)
        = finrank ℝ ((G.family σ₀ K).kernel (shift c₀ θ)) := by
  let L : G.Param →L[ℝ] G.Param := LinearMap.toContinuousLinearMap (shiftEquiv c₀).toLinearMap
  have hL : ∀ θ, shift c₀ θ = L θ := fun θ => rfl
  have hΦ : HasFDerivAt (shift (G := G) c₀) L θ := by
    have : (shift (G := G) c₀) = L := funext hL
    rw [this]; exact L.hasFDerivAt
  have hker : (G.family (fun z => σ₀ z + c₀) K).kernel θ
      = ((G.family σ₀ K).kernel (shift c₀ θ)).comap (shiftEquiv (G := G) c₀).toLinearMap := by
    ext v
    rw [family_add_const hG σ₀ c₀ K, Submodule.mem_comap,
      Family.mem_kernel_comap_iff (G.family σ₀ K) hΦ.differentiableAt
        (fun x hx i => differentiableAt_pre hK hx (i : V)), hΦ.fderiv]
    rfl
  refine ⟨hker, ?_⟩
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-! ### No law if `σ₀` is analytic and not affine -/

theorem deriv_pow_form (c z₀ : ℝ) (n : ℕ) (z : ℝ) :
    deriv (fun z => c * (z - z₀) ^ n) z = c * (n * (z - z₀) ^ (n - 1)) := by
  simp

theorem deriv_exp_form (c γ z : ℝ) :
    deriv (fun z => c * Real.exp (γ * z)) z = c * (γ * Real.exp (γ * z)) := by
  have := (((hasDerivAt_id z).const_mul γ).exp).const_mul c
  simpa [mul_comm] using this.deriv

/-- **If `σ₀` is real analytic with property (H) and not affine, then `σ₀ + c₀` with `c₀ ≠ 0`
does not have property (H).** -/
theorem not_propertyH_add_const {σ₀ : ℝ → ℝ} (hσ₀ : AnalyticOnNhd ℝ σ₀ univ)
    (hH : ∃ p q r, PropertyH σ₀ p q r) (haff : ¬ ∃ a b : ℝ, σ₀ = fun z => a * z + b)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) : ¬ ∃ p q r, PropertyH (fun z => σ₀ z + c₀) p q r := by
  intro hH'
  have hne : ∀ f : ℝ → ℝ, (¬ ∃ a b : ℝ, f = fun z => a * z + b) → f ≠ 0 := fun f hf h0 =>
    hf ⟨0, 0, by rw [h0]; funext z; simp⟩
  have hσ : AnalyticOnNhd ℝ (fun z => σ₀ z + c₀) univ := hσ₀.add analyticOnNhd_const
  have haff' : ¬ ∃ a b : ℝ, (fun z => σ₀ z + c₀) = fun z => a * z + b := by
    rintro ⟨a, b, hab⟩
    exact haff ⟨a, b - c₀, funext fun z => by have := congrFun hab z; linarith⟩
  have hd : ∀ z, deriv (fun z => σ₀ z + c₀) z = deriv σ₀ z := fun z => by simp
  rcases (analytic_propertyH_iff hσ₀ (hne _ haff)).mp hH with
    ⟨c', z₁, m, hc', hm, h0⟩ | ⟨c', γ', hc', hγ', h0⟩ <;>
  rcases (analytic_propertyH_iff hσ (hne _ haff')).mp hH' with
    ⟨c, z₀, n, hc, hn, h1⟩ | ⟨c, γ, hc, hγ, h1⟩
  · -- two powers; `m ≥ 2` since `σ₀` is not affine
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      subst this
      exact haff ⟨c', -(c' * z₁), by rw [h0]; funext z; ring⟩
    have hdz : deriv (fun z => σ₀ z + c₀) z₁ = 0 := by
      rw [hd, h0, deriv_pow_form]; simp; right; right; omega
    rw [h1, deriv_pow_form] at hdz
    by_cases hn1 : n = 1
    · subst hn1; simp [hc] at hdz
    · have hz : z₁ = z₀ := by
        rcases mul_eq_zero.mp hdz with h | h
        · exact absurd h hc
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h (by exact_mod_cast hn)
          · exact sub_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp h)
      have := congrFun h1 z₁
      rw [h0] at this
      simp only [hz, sub_self, zero_pow hn, zero_pow hm, mul_zero, zero_add] at this
      exact hc₀ this
  · -- `σ₀` a power with `m ≥ 2`, `σ₀ + c₀` an exponential
    have hm2 : m ≠ 1 := by
      rintro rfl
      exact haff ⟨c', -(c' * z₁), by rw [h0]; funext z; ring⟩
    have hdz : deriv (fun z => σ₀ z + c₀) z₁ = 0 := by
      rw [hd, h0, deriv_pow_form]; simp; right; right; omega
    rw [h1, deriv_exp_form] at hdz
    simp [hc, hγ, Real.exp_ne_zero] at hdz
  · -- `σ₀` an exponential, `σ₀ + c₀` a power
    have hd0 : ∀ z, deriv (fun z => σ₀ z + c₀) z = c' * (γ' * Real.exp (γ' * z)) := fun z => by
      rw [hd, h0, deriv_exp_form]
    by_cases hn1 : n = 1
    · subst hn1
      have e0 := hd0 0
      have e1 := hd0 1
      rw [h1, deriv_pow_form] at e0 e1
      simp at e0 e1
      have : Real.exp γ' = 1 := by
        have h' : c' * (γ' * Real.exp γ') = c' * γ' := by rw [← e1, e0]
        have hcg : c' * γ' ≠ 0 := mul_ne_zero hc' hγ'
        field_simp at h'
        exact (mul_right_injective₀ hcg (by linarith [h'] : c' * γ' * Real.exp γ' = c' * γ' * 1))
      exact hγ' (by simpa using this)
    · have e := hd0 z₀
      rw [h1, deriv_pow_form] at e
      have e' : c' * (γ' * Real.exp (γ' * z₀)) = 0 := by
        rw [← e, sub_self, zero_pow (show n - 1 ≠ 0 by omega)]; simp
      simp [hc', hγ', Real.exp_ne_zero] at e'
  · -- two exponentials
    have hd0 : ∀ z, c * (γ * Real.exp (γ * z)) = c' * (γ' * Real.exp (γ' * z)) := fun z => by
      rw [← deriv_exp_form, ← deriv_exp_form, ← h1, ← h0, hd]
    have hv : ∀ z, c * Real.exp (γ * z) = c' * Real.exp (γ' * z) + c₀ := fun z => by
      have := congrFun h1 z; rw [h0] at this; simp at this; linarith
    -- `γ (σ₀ + c₀) = γ' σ₀`
    have hrel : ∀ z, γ * (c' * Real.exp (γ' * z) + c₀) = γ' * (c' * Real.exp (γ' * z)) :=
      fun z => by rw [← hv z]; linear_combination hd0 z
    have h01 := hrel 0
    have h11 := hrel 1
    simp only [mul_zero, Real.exp_zero, mul_one] at h01 h11
    have hγeq : (γ - γ') * c' * (Real.exp γ' - 1) = 0 := by linear_combination h11 - h01
    have hE : Real.exp γ' - 1 ≠ 0 := by
      intro h; apply hγ'; have : Real.exp γ' = 1 := by linarith
      simpa using this
    have : γ = γ' := by
      rcases mul_eq_zero.mp hγeq with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · exact absurd h hc'
      · exact absurd h hE
    subst this
    have : γ * c₀ = 0 := by linear_combination h01
    rcases mul_eq_zero.mp this with h | h
    · exact hγ h
    · exact hc₀ h

/-- **Remark `app-rem:const`: no nonconstant law.** Let `σ₀` be real analytic with property (H)
and not affine, and `c₀ ≠ 0`. For the layered network `(d_0, …, d_h)`, `h ≥ 2`, with positive
widths and with biases, and the activation `σ₀ + c₀`, every conservation law on a connected open
set is constant (Theorem `app-thm:analytic`). -/
theorem eq_of_isLaw_add_const {σ₀ : ℝ → ℝ} (hσ₀ : AnalyticOnNhd ℝ σ₀ univ)
    (hH : ∃ p q r, PropertyH σ₀ p q r) (haff : ¬ ∃ a b : ℝ, σ₀ = fun z => a * z + b)
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ)
    {U : Set (layered d True).Param} (hconn : IsPreconnected U)
    {H : (layered d True).Param → ℝ}
    (hlaw : ((layered d True).family (fun z => σ₀ z + c₀) ∅).IsLaw U H)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hσ : AnalyticOnNhd ℝ (fun z => σ₀ z + c₀) univ := hσ₀.add analyticOnNhd_const
  have hc : ¬ ∃ c : ℝ, (fun z => σ₀ z + c₀) = fun _ => c := by
    rintro ⟨c, hcst⟩
    exact haff ⟨0, c - c₀, funext fun z => by have := congrFun hcst z; simp at this ⊢; linarith⟩
  exact AnalyticStatement.noLaw_withBiases_unified hσ hc (not_propertyH_add_const hσ₀ hH haff hc₀)
    d hh hd hlaw.isOpen hconn hlaw.contDiffOn (fun θ hθ x o => hlaw.orth θ hθ x (fun v _ => by
      simp) o) hθ hθ'

end RemConstKernel

end Appendix

end ConservationLaws
