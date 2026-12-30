/-
The lower bound for a network which factors through a sub-network.
Paper: the lower bound in the proof of Proposition `app-prop:bottleneck`
(sections/appendix/d-monomial.tex); Lemma `dag-lem:T` (sections/appendix/h-dag.tex) for the
homogeneity of the polynomial `T` of a private module.

* `exists_le_lieDim_of_factor_gradient`: the abstract lower bound of `FunctionMultiple.lean`
  (`exists_le_lieDim_of_factor`) for functions `F k θ = T(θ) z'_k(ρ θ)^R`: the fields are the
  gradients, and the coordinates `π` are the maps `S_c = P + c (1 - P)`, where `P = ε ρ` is the
  orthogonal projection to the parameters of the head (`scaleMap`).
* `Graph.IsPrivateModule.tau_smul`, `Graph.IsPrivateModule.moduleT_smul`: the polynomial `T` of
  a private module is homogeneous of degree `scaleExp r L + 1` in all its weights together.
* `Graph.exists_le_lieRank_of_factor`: the lower bound for a network whose output is
  `T(θ) u^R`, where `u` is the output of a sub-network.
-/
import ConservationLaws.FunctionMultiple
import ConservationLaws.InputReduction
import ConservationLaws.ModuleT

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped Classical RealInnerProductSpace Gradient Topology ContDiff
open Set Module

/-! ### Part 1: the abstract lower bound for gradients -/

section gradient

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The map `S_c = P + c (1 - P)`, where `P = ε ρ`. -/
noncomputable def scaleMap (ρ : E →L[ℝ] E') (ε : E' →L[ℝ] E) (c : ℝ) : E →L[ℝ] E :=
  ε.comp ρ + c • (ContinuousLinearMap.id ℝ E - ε.comp ρ)

theorem scaleMap_apply (ρ : E →L[ℝ] E') (ε : E' →L[ℝ] E) (c : ℝ) (θ : E) :
    scaleMap ρ ε c θ = ε (ρ θ) + c • (θ - ε (ρ θ)) := rfl

section

variable {ρ : E →L[ℝ] E'} {ε : E' →L[ℝ] E}

theorem rho_scaleMap (hρε : ∀ η, ρ (ε η) = η) (c : ℝ) (θ : E) :
    ρ (scaleMap ρ ε c θ) = ρ θ := by
  simp only [scaleMap_apply, map_add, map_smul, map_sub, hρε, sub_self, smul_zero, add_zero]

theorem scaleMap_ext (hρε : ∀ η, ρ (ε η) = η) (c : ℝ) (η : E') :
    scaleMap ρ ε c (ε η) = ε η := by
  simp only [scaleMap_apply, hρε, sub_self, smul_zero, add_zero]

theorem scaleMap_of_ker (c : ℝ) {v : E} (hv : ρ v = 0) : scaleMap ρ ε c v = c • v := by
  simp only [scaleMap_apply, hv, map_zero, sub_zero, zero_add]

theorem scaleMap_scaleMap (hρε : ∀ η, ρ (ε η) = η) (c d : ℝ) (θ : E) :
    scaleMap ρ ε c (scaleMap ρ ε d θ) = scaleMap ρ ε (c * d) θ := by
  simp only [scaleMap_apply, map_add, map_smul, map_sub, hρε, sub_self, smul_zero, add_zero]
  module

theorem scaleMap_one (θ : E) : scaleMap ρ ε 1 θ = θ := by
  simp only [scaleMap_apply, one_smul, add_sub_cancel]

/-- `S_c` is self-adjoint. -/
theorem inner_scaleMap (hadj : ∀ η ξ, ⟪ε η, ξ⟫ = ⟪η, ρ ξ⟫) (c : ℝ) (a b : E) :
    ⟪scaleMap ρ ε c a, b⟫ = ⟪a, scaleMap ρ ε c b⟫ := by
  have h1 : ⟪ε (ρ a), b⟫ = ⟪ρ a, ρ b⟫ := hadj _ _
  have h2 : ⟪a, ε (ρ b)⟫ = ⟪ρ a, ρ b⟫ := by rw [real_inner_comm, hadj, real_inner_comm]
  simp only [scaleMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, h1, h2]

/-- For `c ≠ 0` the map `S_c` is invertible, with inverse `S_{1/c}`. -/
noncomputable def scaleEquiv (ρ : E →L[ℝ] E') (ε : E' →L[ℝ] E) (hρε : ∀ η, ρ (ε η) = η) {c : ℝ}
    (hc : c ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (scaleMap ρ ε c) (scaleMap ρ ε c⁻¹)
    (ContinuousLinearMap.ext fun θ => by
      show scaleMap ρ ε c (scaleMap ρ ε c⁻¹ θ) = θ
      rw [scaleMap_scaleMap hρε, mul_inv_cancel₀ hc, scaleMap_one])
    (ContinuousLinearMap.ext fun θ => by
      show scaleMap ρ ε c⁻¹ (scaleMap ρ ε c θ) = θ
      rw [scaleMap_scaleMap hρε, inv_mul_cancel₀ hc, scaleMap_one])

theorem scaleEquiv_apply (hρε : ∀ η, ρ (ε η) = η) {c : ℝ} (hc : c ≠ 0) (θ : E) :
    scaleEquiv ρ ε hρε hc θ = scaleMap ρ ε c θ := rfl

end

/-- A vector `g` with `Df(θ) ξ = ⟨g, ξ⟩` for all `ξ` is the gradient of `f` at `θ`. -/
theorem gradient_eq_of_forall_inner {f : E → ℝ} {θ g : E}
    (h : ∀ ξ, fderiv ℝ f θ ξ = ⟪g, ξ⟫) : ∇ f θ = g := by
  refine ext_inner_right ℝ fun ξ => ?_
  rw [inner_gradient_left, h]

/-- The gradient of `f ∘ ρ` is `ε (∇ f ∘ ρ)`, where `ε` is the adjoint of `ρ`. -/
theorem gradient_comp_clm {ρ : E →L[ℝ] E'} {ε : E' →L[ℝ] E}
    (hadj : ∀ η ξ, ⟪ε η, ξ⟫ = ⟪η, ρ ξ⟫) {f : E' → ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f (ρ θ)) : ∇ (fun θ => f (ρ θ)) θ = ε (∇ f (ρ θ)) := by
  refine gradient_eq_of_forall_inner fun ξ => ?_
  have h := (hf.hasFDerivAt.comp θ ρ.hasFDerivAt).fderiv
  rw [show (fun θ => f (ρ θ)) = f ∘ ρ from rfl, h, hadj, inner_gradient_left]
  rfl

/-- The gradient of `T z^R`. -/
theorem gradient_mul_pow {T z : E → ℝ} {θ : E} (R : ℕ) (hT : DifferentiableAt ℝ T θ)
    (hz : DifferentiableAt ℝ z θ) :
    ∇ (fun θ => T θ * z θ ^ R) θ
      = ((R : ℝ) * T θ * z θ ^ (R - 1)) • ∇ z θ + (z θ ^ R) • ∇ T θ := by
  refine gradient_eq_of_forall_inner fun ξ => ?_
  have h := (hT.hasFDerivAt.mul (hz.hasFDerivAt.pow R)).fderiv
  rw [show (fun θ => T θ * z θ ^ R) = (T * fun x => z x ^ R) from rfl, h]
  simp [inner_add_left, real_inner_smul_left]
  ring

/-- If `T` does not change in the directions `ε η`, then `ρ (∇ T) = 0`. -/
theorem rho_gradient_eq_zero {ρ : E →L[ℝ] E'} {ε : E' →L[ℝ] E}
    (hadj : ∀ η ξ, ⟪ε η, ξ⟫ = ⟪η, ρ ξ⟫) {T : E → ℝ} {θ : E} (hT : DifferentiableAt ℝ T θ)
    (hTp : ∀ η, T (θ + ε η) = T θ) : ρ (∇ T θ) = 0 := by
  have key : ∀ η, fderiv ℝ T θ (ε η) = 0 := by
    have h1 : HasFDerivAt (fun η : E' => T (θ + ε η)) ((fderiv ℝ T θ).comp ε) 0 := by
      have hT' : HasFDerivAt T (fderiv ℝ T θ) (θ + ε 0) := by
        rw [map_zero, add_zero]; exact hT.hasFDerivAt
      exact hT'.comp (0 : E') (ε.hasFDerivAt.const_add θ)
    have h2 : HasFDerivAt (fun η : E' => T (θ + ε η)) (0 : E' →L[ℝ] ℝ) 0 := by
      simp only [hTp]; exact hasFDerivAt_const _ _
    intro η
    exact DFunLike.congr_fun (h1.unique h2) η
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← hadj, real_inner_comm, inner_gradient_left, key]

/-- If `T ∘ S_c = c^n T` and `T` does not change in the directions `ε η`, then
`c ∇T(S_c θ) = c^n ∇T(θ)`. -/
theorem smul_gradient_scaleMap {ρ : E →L[ℝ] E'} {ε : E' →L[ℝ] E}
    (hadj : ∀ η ξ, ⟪ε η, ξ⟫ = ⟪η, ρ ξ⟫) {T : E → ℝ} (hT : Differentiable ℝ T)
    (hTp : ∀ θ η, T (θ + ε η) = T θ) {c : ℝ} {n : ℕ}
    (hTs : ∀ θ, T (scaleMap ρ ε c θ) = c ^ n * T θ) (θ : E) :
    c • ∇ T (scaleMap ρ ε c θ) = c ^ n • ∇ T θ := by
  have h0 : scaleMap ρ ε c (∇ T (scaleMap ρ ε c θ)) = c ^ n • ∇ T θ := by
    refine ext_inner_right ℝ fun ξ => ?_
    rw [inner_scaleMap hadj, inner_gradient_left, real_inner_smul_left, inner_gradient_left]
    have h1 : HasFDerivAt (fun θ => T (scaleMap ρ ε c θ))
        ((fderiv ℝ T (scaleMap ρ ε c θ)).comp (scaleMap ρ ε c)) θ :=
      (hT _).hasFDerivAt.comp θ (scaleMap ρ ε c).hasFDerivAt
    have h2 : HasFDerivAt (fun θ => T (scaleMap ρ ε c θ)) (c ^ n • fderiv ℝ T θ) θ := by
      simp only [hTs]; exact (hT θ).hasFDerivAt.const_mul (c ^ n)
    exact DFunLike.congr_fun (h1.unique h2) ξ
  rwa [scaleMap_of_ker c (rho_gradient_eq_zero hadj (hT _) (hTp _))] at h0

/-- **The abstract lower bound, for gradients** (the lower bound in the proof of Proposition
`app-prop:bottleneck`, sections/appendix/d-monomial.tex). Let `F k θ = T(θ) z'_k(ρ θ)^R`, where
`ρ` is a linear map with right inverse and adjoint `ε` (the projection to the parameters of the
head), and `T` (the tail) does not depend on the head parameters and is homogeneous of degree
`n` in the others. Then every value of `dim ev Lie{∇ z'_k}` is attained or exceeded by
`dim ev_θ Lie{∇ F_k}` at some point `θ`. -/
theorem exists_le_lieDim_of_factor_gradient {I : Type*}
    {F : I → E → ℝ} {T : E → ℝ} {z' : I → E' → ℝ} {R n : ℕ} (hR : 1 ≤ R)
    (ρ : E →L[ℝ] E') (ε : E' →L[ℝ] E)
    (hadj : ∀ η ξ, ⟪ε η, ξ⟫ = ⟪η, ρ ξ⟫) (hρε : ∀ η, ρ (ε η) = η)
    (hT : AnalyticOnNhd ℝ T Set.univ) (hz' : ∀ k, AnalyticOnNhd ℝ (z' k) Set.univ)
    (hT0 : ∃ θ, T θ ≠ 0)
    (hF : ∀ k θ, F k θ = T θ * z' k (ρ θ) ^ R)
    (hTp : ∀ θ η, T (θ + ε η) = T θ)
    (hTs : ∀ c θ, T (ε (ρ θ) + c • (θ - ε (ρ θ))) = c ^ n * T θ)
    (p₀ : E') : ∃ θ : E, lieDim (fun k => ∇ (z' k)) p₀ ≤ lieDim (fun k => ∇ (F k)) θ := by
  have hTd : Differentiable ℝ T := fun θ => (hT θ (mem_univ θ)).differentiableAt
  have hz'd : ∀ k, Differentiable ℝ (z' k) := fun k η => (hz' k η (mem_univ η)).differentiableAt
  have hza : ∀ k, AnalyticOnNhd ℝ (fun θ => z' k (ρ θ)) univ := fun k θ _ =>
    (hz' k (ρ θ) (mem_univ _)).comp (ρ.analyticAt θ)
  have hFe : ∀ k, F k = fun θ => T θ * z' k (ρ θ) ^ R := fun k => funext (hF k)
  have hX : ∀ k θ, ∇ (F k) θ = ((R : ℝ) * T θ * z' k (ρ θ) ^ (R - 1)) • ε (∇ (z' k) (ρ θ))
      + (z' k (ρ θ) ^ R) • ∇ T θ := by
    intro k θ
    rw [hFe, gradient_mul_pow (z := fun θ => z' k (ρ θ)) R (hTd θ)
      (hza k θ (mem_univ θ)).differentiableAt, gradient_comp_clm hadj (hz'd k _)]
  refine exists_le_lieDim_of_factor (X := fun k => ∇ (F k))
    (Y := fun k θ => ε (∇ (z' k) (ρ θ))) (N := ∇ T) (T := T) (z := fun k θ => z' k (ρ θ))
    (R := R) hR (Y' := fun k => ∇ (z' k)) ρ ?_ ?_ ?_ hT hza
    (fun k => analyticOnNhd_gradient (hz' k)) hT0 ?_ (fun k θ => hρε _)
    (fun η => ⟨ε η, hρε η⟩) ?_ p₀
  · intro k
    rw [hFe]
    exact (analyticOnNhd_gradient fun θ _ =>
      (hT θ (mem_univ θ)).fun_mul ((hza k θ (mem_univ θ)).fun_pow R)).contDiff
  · intro k
    exact ε.contDiff.comp ((analyticOnNhd_gradient (hz' k)).contDiff.comp ρ.contDiff)
  · exact (analyticOnNhd_gradient hT).contDiff
  · intro k h θ
    have h0 : z' k = fun _ => 0 := funext fun η => by
      have := h (ε η); rwa [hρε] at this
    have h1 : ∇ (z' k) (ρ θ) = 0 := by
      rw [h0]; exact gradient_eq_of_forall_inner fun ξ => by simp
    show ε (∇ (z' k) (ρ θ)) = 0
    rw [h1, map_zero]
  · intro c hc
    have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc
    refine ⟨scaleEquiv ρ ε hρε hc, (c ^ n)⁻¹, inv_ne_zero hcn, fun k θ => ?_⟩
    have hTs' : ∀ θ, T (scaleMap ρ ε c θ) = c ^ n * T θ := fun θ => by
      rw [scaleMap_apply]; exact hTs c θ
    have hg := smul_gradient_scaleMap hadj hTd hTp hTs' θ
    show scaleMap ρ ε c (∇ (F k) θ) = (c ^ n)⁻¹ • (((R : ℝ) * T (scaleMap ρ ε c θ)
        * z' k (ρ (scaleMap ρ ε c θ)) ^ (R - 1)) • ε (∇ (z' k) (ρ (scaleMap ρ ε c θ)))
      + (c ^ 2 * z' k (ρ (scaleMap ρ ε c θ)) ^ R) • ∇ T (scaleMap ρ ε c θ))
    rw [hX, map_add, map_smul, map_smul, scaleMap_ext hρε,
      scaleMap_of_ker c (rho_gradient_eq_zero hadj (hTd θ) (hTp θ)), rho_scaleMap hρε, hTs' θ]
    have e : (c ^ 2 * z' k (ρ θ) ^ R) • ∇ T (scaleMap ρ ε c θ)
        = (c * z' k (ρ θ) ^ R * c ^ n) • ∇ T θ := by
      rw [show c ^ 2 * z' k (ρ θ) ^ R = (c * z' k (ρ θ) ^ R) * c by ring, mul_smul, hg, smul_smul]
    rw [e]
    simp only [smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp

end gradient

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-! ### Part 2: homogeneity of `T` in all its weights -/

/-- The degree of `τ_b` in all the weights of the module, for a neuron `b` of level `k`:
`e_0 = 0`, `e_{k+1} = r (e_k + 1)`. -/
def scaleExp (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => r * (scaleExp r k + 1)

@[simp] theorem scaleExp_zero (r : ℕ) : scaleExp r 0 = 0 := rfl

theorem scaleExp_succ (r k : ℕ) : scaleExp r (k + 1) = r * (scaleExp r k + 1) := rfl

namespace IsPrivateModule

variable {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t)
include M

/-- **`τ_b` is homogeneous of degree `scaleExp r (lev b)` in the weights of the edges into the
module**: if `θ'` has `c` times the weights of `θ` on the edges into `B`, then
`τ_b(θ') = c^{e_{lev(b)}} τ_b(θ)`. -/
theorem tau_smul (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight θ' a b = c * weight θ a b) {b : V} (hb : b ∈ B) :
    G.tau B r θ' b = c ^ scaleExp r (M.lev b) * G.tau B r θ b := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    obtain ⟨k, hk⟩ : ∃ k, M.lev b = k + 1 := ⟨M.lev b - 1, by have := M.one_le_lev hb; omega⟩
    have hterm : ∀ a, weight θ' a b * G.tau B r θ' a
        = c ^ (scaleExp r k + 1) * (weight θ a b * G.tau B r θ a) := by
      intro a
      by_cases ha : G.adj a b
      · have hlev : M.lev a = k := by have := M.lev_eq_of_adj hb ha; omega
        rcases M.ant b hb a ha with haB | rfl
        · rw [ih a ha haB, hlev, h a b hb]; ring
        · have hk0 : k = 0 := by rw [← hlev, M.lev_entry]
          rw [tau_of_notMem r θ M.entry_notMem, tau_of_notMem r θ' M.entry_notMem, h _ b hb, hk0]
          simp
      · rw [weight_of_not_adj θ ha, weight_of_not_adj θ' ha]; ring
    rw [tau_of_mem r θ' hb, tau_of_mem r θ hb, hk]
    simp only [hterm, ← Finset.mul_sum, mul_pow]
    rw [← pow_mul, scaleExp_succ, mul_comm r]

/-- **`T` is homogeneous of degree `scaleExp r L + 1` in all its weights**: if `θ'` has `c`
times the weights of `θ` on the edges into `B` and on the edges from `B` to `t`, then
`T(θ') = c^{e_L + 1} T(θ)`. -/
theorem moduleT_smul (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight θ' a b = c * weight θ a b)
    (ht : ∀ b ∈ B, weight θ' b t = c * weight θ b t) :
    G.moduleT B t r θ' = c ^ (scaleExp r M.depth + 1) * G.moduleT B t r θ := by
  unfold moduleT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hbt : G.adj b t
  · rw [ht b hb, M.tau_smul r h hb, M.lev_eq_depth hb hbt]; ring
  · rw [weight_of_not_adj θ hbt, weight_of_not_adj θ' hbt]; ring

end IsPrivateModule

/-! ### Part 3: a network which factors through a sub-network -/

/-- The restriction of an input of `G` to the inputs of the sub-network. -/
def xres {ι : V' → V} (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (x : G.Input → ℝ) :
    G'.Input → ℝ := fun v => x ⟨ι v.1, (hinp v.1).mp v.2⟩

theorem xres_xext {ι : V' → V} (hι : Function.Injective ι)
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (x' : G'.Input → ℝ) :
    xres hinp (xext hinp x') = x' :=
  funext fun v => xext_apply hι hinp x' v.1 v.2

/-- The pre-activations of the sub-network inside the network, if no edge enters the
sub-network from outside and there are no biases. -/
theorem pre_embed_restr {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (hclosed : ∀ a v', G.adj a (ι v') → a ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (v : V') :
    G.pre σ θ x (ι v) = G'.pre σ (restr ι θ) (xres hinp x) v :=
  pre_embed hι hadj hinp σ (fun a v => weight_restr hadj θ a v)
    (fun v => by rw [bias_restr, bias_of_not_biased θ (hnb _)])
    (fun a ha v => weight_of_not_adj θ fun h => ha (hclosed a v h)) (fun v hv => rfl) v

/-- **The lower bound for a network which factors through a sub-network** (the lower bound in
the proof of Proposition `app-prop:bottleneck`, sections/appendix/d-monomial.tex). Let `G'` be a
sub-network of `G` without edges entering from outside, with the single output `u'`, and let
the output of `G` be `T(θ) u^R`, where `u` is the pre-activation of `ι u'` and the analytic
function `T ≠ 0` does not depend on the parameters of `G'` and is homogeneous of degree `n` in
the other parameters. Then every value of `K` of the sub-network is attained or exceeded by `K`
of the network at some parameter. -/
theorem exists_le_lieRank_of_factor {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v))
    (hclosed : ∀ a v', G.adj a (ι v') → a ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v)
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    {u' : V'} (hu' : G'.IsOutput u') (huniq' : ∀ o', G'.IsOutput o' → o' = u')
    {o : V} (ho : G.IsOutput o) (huniq : ∀ o₁, G.IsOutput o₁ → o₁ = o)
    {T : G.Param → ℝ} (hT : AnalyticOnNhd ℝ T Set.univ) (hT0 : ∃ θ, T θ ≠ 0)
    {R n : ℕ} (hR : 1 ≤ R)
    (hf : ∀ θ x, G.pre σ θ x o = T θ * G.pre σ θ x (ι u') ^ R)
    (hTp : ∀ θ (η : G'.Param), T (θ + ext ι η) = T θ)
    (hTs : ∀ c θ, T (ext ι (restr (G' := G') ι θ) + c • (θ - ext ι (restr (G' := G') ι θ)))
      = c ^ n * T θ)
    (p₀ : G'.Param) :
    ∃ θ : G.Param, (G'.family σ ∅).lieRank p₀ ≤ (G.family σ ∅).lieRank θ := by
  obtain ⟨θ, hθ⟩ := exists_le_lieDim_of_factor_gradient
    (F := fun (x : G.Input → ℝ) θ => G.pre σ θ x o) (T := T)
    (z' := fun (x : G.Input → ℝ) p => G'.pre σ p (xres hinp x) u') (R := R) (n := n) hR
    (restrL ι) (extL ι) (fun η ξ => inner_ext hι hadj η ξ)
    (fun η => restr_ext hι hadj hnb' η) hT
    (fun x p _ => analyticAt_pre hσ (xres hinp x) u' p) hT0
    (fun x θ => by
      rw [hf, pre_embed_restr hι hadj hinp hclosed hnb]; rfl)
    (fun θ η => hTp θ η) (fun c θ => hTs c θ) p₀
  refine ⟨θ, ?_⟩
  rw [Family.lieRank_eq, Family.lieRank_eq]
  refine le_trans (Submodule.finrank_mono (lieEval_mono ?_ p₀))
    (hθ.trans (Submodule.finrank_mono (lieEval_mono ?_ θ)))
  · rintro ⟨x', o', ho'⟩
    have e : (⟨o', ho'⟩ : G'.Output) = ⟨u', hu'⟩ := Subtype.ext (huniq' o' ho')
    rw [e]
    have h : LieSpan (fun x : G.Input → ℝ => ∇ (fun p => G'.pre σ p (xres hinp x) u'))
        (∇ (fun p => G'.pre σ p (xres hinp (xext hinp x')) u')) :=
      LieSpan.gen (B := fun x : G.Input → ℝ => ∇ (fun p => G'.pre σ p (xres hinp x) u'))
        (xext hinp x')
    rw [xres_xext hι] at h
    exact h
  · intro x
    exact LieSpan.gen (B := (G.family σ ∅).gens) (x, ⟨o, ho⟩)

end Graph

end ConservationLaws
