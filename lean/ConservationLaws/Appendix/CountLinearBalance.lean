/-
The off-diagonal entries of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂` are not functions of the neuron laws, at
every parameter at which the two neurons are independent.
Paper: sections/results.tex, after Theorem `thm:analytic`: "a linear network also conserves the
off-diagonal entries of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`, which couple distinct neurons."

For the network `(d_0, d_1, d_2)` with biases and `σ = id`, the entry `M_{jl}` is a law
(`LinearBalance.isLaw_balLaw`). For a hidden neuron `k` let `x_k = (W₁[k, :], b_k, W₂[:, k])`.
The neuron laws of the linear network are the functions `Λ_k` with the triples `(p, 0, p)`
(property (H) for `σ = id` forces `q = 0` and `p = r`).

* `CountLinear.balGrad_not_mem_span`: for `j ≠ l`, if `x_l` and `x_j` are linearly independent,
  then `∇M_{jl}(θ)` is not a combination of the gradients `ζ_k(θ)` of the neuron laws `Λ_k`,
  `k` running through the hidden neurons. The block of neuron `j` of `∑_k c_k ζ_k` is
  `c_j p (W₁[j, :], b_j, -W₂[:, j])`, while that of `∇M_{jl}` is `(W₁[l, :], b_l, -W₂[:, l])`.
* `CountLinear.not_locally_function`: hence `M_{jl}` is not, on any neighbourhood of such a
  parameter, a `C¹` function of the neuron laws.
-/
import ConservationLaws.Appendix.LinearBalance

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace CountLinear

open scoped Classical Gradient RealInnerProductSpace Topology
open Finset Graph LinearBalance

variable {d : Fin 3 → ℕ}

local notation "𝓛" => layered d True

/-- The vector `x_k = (W₁[k, :], b_k, W₂[:, k])` of the parameters of the hidden neuron `k`. -/
noncomputable def neuronVec (θ : (𝓛).Param) (k : Fin (d 1)) :
    Fin (d 0) ⊕ Unit ⊕ Fin (d 2) → ℝ :=
  Sum.elim (fun i => weight θ ⟨0, i⟩ ⟨1, k⟩)
    (Sum.elim (fun _ => bias θ ⟨1, k⟩) fun o => weight θ ⟨1, k⟩ ⟨2, o⟩)

theorem adj01 (i : Fin (d 0)) (k : Fin (d 1)) : (𝓛).adj ⟨0, i⟩ ⟨1, k⟩ := by
  rw [layered.adj_iff]; rfl

theorem adj12 (k : Fin (d 1)) (o : Fin (d 2)) : (𝓛).adj ⟨1, k⟩ ⟨2, o⟩ := by
  rw [layered.adj_iff]; rfl

theorem biased1 (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) : (𝓛).biased ⟨1, k⟩ :=
  ⟨trivial, ⟨0, ⟨0, hd 0⟩⟩, rfl⟩

/-- **For `j ≠ l`, `∇M_{jl}` is not a combination of the gradients of the neuron laws** at
every parameter at which `x_l = (W₁[l, :], b_l, W₂[:, l])` and `x_j = (W₁[j, :], b_j, W₂[:, j])`
are linearly independent. Here `ζ_k = ∇Λ_k` for the triple `(p, 0, p)` (for `p = 1`,
`Λ_k = ½‖W₁[k, :]‖² + ½ b_k² - ½‖W₂[:, k]‖²`), `k` running through the hidden neurons. -/
theorem balGrad_not_mem_span (hd : ∀ ℓ, 0 < d ℓ) {j l : Fin (d 1)} (hjl : j ≠ l) (p : ℝ)
    (θ : (𝓛).Param) (hli : LinearIndependent ℝ ![neuronVec θ l, neuronVec θ j]) :
    balGrad ⟨1, j⟩ ⟨1, l⟩ θ ∉ Submodule.span ℝ (Set.range fun k : Fin (d 1) =>
      Graph.zeta p 0 p ⟨1, k⟩ θ) := by
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hjl' : (⟨1, j⟩ : LayeredVertex d) ≠ ⟨1, l⟩ := fun e => hjl (by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e; exact e)
  have hsig : ∀ k : Fin (d 1), ((⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩) ↔ j = k := fun k => by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  have h01 : ∀ (i : Fin (d 0)) (k : Fin (d 1)), (⟨0, i⟩ : LayeredVertex d) ≠ ⟨1, k⟩ :=
    fun i k => layer_ne (by simp)
  have h21 : ∀ (o : Fin (d 2)) (k : Fin (d 1)), (⟨2, o⟩ : LayeredVertex d) ≠ ⟨1, k⟩ :=
    fun o k => layer_ne (by simp)
  -- the block of neuron `j`
  have hw : ∀ i : Fin (d 0), weight θ ⟨0, i⟩ ⟨1, l⟩ = c j * p * weight θ ⟨0, i⟩ ⟨1, j⟩ := by
    intro i
    have h := congrArg (fun ξ => weight ξ ⟨0, i⟩ ⟨1, j⟩) hc
    simp only [weight_sum, weight_smul, weight_zeta, hsig, h01, ite_false, add_zero] at h
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)] at h
    rw [balGrad, weight_paramOf, ite_eq_left (adj01 i j), balW, ite_eq_left rfl, ite_eq_right hjl',
      ite_eq_right (h01 i j), ite_eq_right (h01 i l)] at h
    simp only [ite_true] at h
    linarith
  have hb : bias θ ⟨1, l⟩ = c j * p * bias θ ⟨1, j⟩ := by
    have h := congrArg (fun ξ => bias ξ ⟨1, j⟩) hc
    simp only [bias_sum, bias_smul, bias_zeta, hsig] at h
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)] at h
    simp only [balGrad, bias_paramOf, biased1 hd j, balB, ite_true, hjl', ite_false,
      add_zero] at h
    linarith
  have hw2 : ∀ o : Fin (d 2), weight θ ⟨1, l⟩ ⟨2, o⟩ = c j * p * weight θ ⟨1, j⟩ ⟨2, o⟩ := by
    intro o
    have h := congrArg (fun ξ => weight ξ ⟨1, j⟩ ⟨2, o⟩) hc
    simp only [weight_sum, weight_smul, weight_zeta, hsig, h21, ite_false, zero_add] at h
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)] at h
    rw [balGrad, weight_paramOf, ite_eq_left (adj12 j o), balW, ite_eq_right (h21 o j),
      ite_eq_right (h21 o l), ite_eq_left rfl, ite_eq_right hjl'] at h
    simp only [ite_true] at h
    linarith
  have hvec : neuronVec θ l = (c j * p) • neuronVec θ j := by
    funext x
    rcases x with i | _ | o
    · simp [neuronVec, hw i]
    · simp [neuronVec, hb]
    · simp [neuronVec, hw2 o]
  have := LinearIndependent.pair_iff.mp hli 1 (-(c j * p)) (by rw [hvec]; module)
  exact one_ne_zero this.1

/-- **`M_{jl}` is not locally a `C¹` function of the neuron laws** (for `j ≠ l`, at every
parameter `θ` at which `x_l` and `x_j` are linearly independent): there is no neighbourhood `V`
of `θ`, open set `W` and function `Ψ` of class `C¹` on `W` with `M_{jl} = Ψ((Λ_k)_k)` on `V`.
Here `Λ_k` are the neuron laws with the triple `(p, 0, p)`. -/
theorem not_locally_function (hd : ∀ ℓ, 0 < d ℓ) {j l : Fin (d 1)} (hjl : j ≠ l) (p : ℝ)
    (θ : (𝓛).Param) (hli : LinearIndependent ℝ ![neuronVec θ l, neuronVec θ j]) :
    ¬ ∃ V ∈ 𝓝 θ, ∃ W : Set (Fin (d 1) → ℝ), IsOpen W ∧ ∃ Ψ : (Fin (d 1) → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ' ∈ V, (fun k => Lambda p 0 p ⟨1, k⟩ θ') ∈ W ∧
        balLaw ⟨1, j⟩ ⟨1, l⟩ θ' = Ψ fun k => Lambda p 0 p ⟨1, k⟩ θ' := by
  rintro ⟨V, hV, W, hW, Ψ, hΨ, hEq⟩
  apply balGrad_not_mem_span hd hjl p θ hli
  set Λ : (𝓛).Param → Fin (d 1) → ℝ := fun θ' k => Lambda p 0 p ⟨1, k⟩ θ' with hΛ
  have hΛd : ∀ k, HasFDerivAt (fun θ' => Λ θ' k) (fderiv ℝ (fun θ' => Λ θ' k) θ) θ := fun k =>
    ((contDiff_Lambda (G := 𝓛) p 0 p ⟨1, k⟩ (n := 1)).differentiable one_ne_zero θ).hasFDerivAt
  have hΛ' := hasFDerivAt_pi.mpr hΛd
  have hΨd : DifferentiableAt ℝ Ψ (Λ θ) :=
    (hΨ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hEq θ (mem_of_mem_nhds hV)).1)
  have hcomp := hΨd.hasFDerivAt.comp θ hΛ'
  have hev : balLaw (G := 𝓛) ⟨1, j⟩ ⟨1, l⟩ =ᶠ[𝓝 θ] fun θ' => Ψ (Λ θ') := by
    filter_upwards [hV] with θ' hθ' using (hEq θ' hθ').2
  have hfd : fderiv ℝ (balLaw (G := 𝓛) ⟨1, j⟩ ⟨1, l⟩) θ
      = (fderiv ℝ Ψ (Λ θ)).comp (ContinuousLinearMap.pi fun k =>
          fderiv ℝ (fun θ' => Λ θ' k) θ) := by
    rw [hev.fderiv_eq]
    exact hcomp.fderiv
  set c : Fin (d 1) → ℝ := fun k => fderiv ℝ Ψ (Λ θ) (Pi.single k 1) with hcdef
  have hgrad : balGrad ⟨1, j⟩ ⟨1, l⟩ θ = ∑ k, c k • Graph.zeta p 0 p ⟨1, k⟩ θ := by
    rw [← gradient_balLaw]
    refine ext_inner_right ℝ fun ξ => ?_
    rw [inner_gradient_left, hfd, sum_inner]
    have hv : (ContinuousLinearMap.pi fun k => fderiv ℝ (fun θ' => Λ θ' k) θ) ξ
        = ∑ k, (fderiv ℝ (fun θ' => Λ θ' k) θ ξ) • (Pi.single k (1 : ℝ) : Fin (d 1) → ℝ) := by
      funext k'
      simp [Finset.sum_apply, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, inner_smul_left, ← gradient_Lambda, inner_gradient_left]
    simp only [hcdef, hΛ, conj_trivial]
    ring
  rw [hgrad]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end CountLinear

end Appendix

end ConservationLaws
