/-
The first two outputs of a recurrent network with one hidden layer.
Paper: Theorem `thm:recurrent`, steps (ii) and (iii) of the proof.

* `y_1` is the output of the feedforward network `G` at the input `x_1` and does not involve
  `W` (`out_zero`, `field_zero`). Hence a law of the recurrent network, restricted to a slice
  `W = const`, is a law of the feedforward network (`sliceLaw`).
* The derivative of `y_2` in a direction `(0, M)` of the recurrent weights is
  `∑_k V_{ok} σ'(u_{2,k}) (M h_1)_k` (`inner_embW_field_one`).

The graph `G` is assumed to have one hidden layer: every antecedent of an output is hidden
(`OutOfHidden`) and every antecedent of a hidden neuron is an input (`HiddenOfInput`). For the
fully connected architecture `(d_0, d_1, d_2)` both hold (`layered_outOfHidden`,
`layered_hiddenOfInput`).
-/
import ConservationLaws.Recurrent.Law
import ConservationLaws.Layered

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

variable {V : Type*} [Fintype V] {G : Graph V}

/-- Every antecedent of an output is a hidden neuron. -/
def OutOfHidden (G : Graph V) : Prop := ∀ a o : V, G.IsOutput o → G.adj a o → G.IsHidden a

/-- Every antecedent of a hidden neuron is an input. -/
def HiddenOfInput (G : Graph V) : Prop := ∀ a v : V, G.IsHidden v → G.adj a v → G.IsInput a

theorem layered_outOfHidden {d : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) :
    OutOfHidden (layered d wb) := by
  intro a o ho hao
  have h2 := (layered.isOutput_iff hd (by norm_num) o).mp ho
  have h1 : a.1.val + 1 = o.1.val := hao
  exact (layered.isHidden_iff hd a).mpr ⟨by omega, by omega⟩

theorem layered_hiddenOfInput {d : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (wb : Prop) :
    HiddenOfInput (layered d wb) := by
  intro a v hv hav
  have h2 := (layered.isHidden_iff hd v).mp hv
  have h1 : a.1.val + 1 = v.1.val := hav
  exact (layered.isInput_iff hd a).mpr (by omega)

theorem not_isInput_of_isHidden {v : V} (hv : G.IsHidden v) : ¬ G.IsInput v :=
  fun h => hv.1.elim fun a ha => h a ha

theorem output_ne_hidden (o : G.Output) (v : G.Hidden) : (o : V) ≠ v.1 := by
  intro h
  obtain ⟨t, ht⟩ := v.2.2
  exact o.2.2 t (h ▸ ht)

/-! ### `y_1` is the feedforward network -/

/-- `h_1 = σ(U x_1 + b)`. -/
theorem hid_one (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (v : G.Hidden) :
    hid G σ θ xs 1 v = σ (G.pre σ (eta θ) (xs 0) v) := by
  simp [hid]

/-- `y_1 = V σ(U x_1 + b) + c` is the output of the feedforward network at `x_1`. -/
theorem out_zero (hG : OutOfHidden G) (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (o : G.Output) : out G σ θ xs 0 o = G.pre σ (eta θ) (xs 0) o := by
  rw [out, Graph.pre_eq]
  congr 1
  rw [← Fintype.sum_subtype_add_sum_subtype G.IsHidden]
  have h0 : ∑ a : {a : V // ¬ G.IsHidden a}, Graph.weight (eta θ) a o
      * G.act σ (eta θ) (xs 0) a = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ G.adj a o := fun h => a.2 (hG a o o.2 h)
    rw [Graph.weight_of_not_adj _ this, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hid_one, Graph.act_of_not_isInput σ _ _ (not_isInput_of_isHidden v.2)]

/-- **Step (ii)**: the field `∇_θ y^o_1` is the field of the feedforward network in the
coordinates of `η`, and `0` in the coordinates of `W`. -/
theorem field_zero (hG : OutOfHidden G) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (o : G.Output) :
    (family G σ).field θ (0, xs) o = embEta ((G.family σ ∅).field (eta θ) (xs 0) o) := by
  have h : (fun θ' => (family G σ).f θ' (0, xs) o)
      = fun θ' => G.pre σ (eta θ') (xs 0) o := funext fun θ' => out_zero hG σ θ' xs o
  unfold Family.field
  rw [h]
  exact gradient_comp_eta (Graph.differentiableAt_pre (K := ∅) (fun z _ => hσ z)
    (by simp [Graph.admissible]) (o : V))

/-! ### Slices `W = const` -/

/-- The slice of an open set at the recurrent weights `W`. -/
def slice (Ω : Set (RParam G)) (W : WSpace G) : Set G.Param :=
  {η | embEta η + embW W ∈ Ω}

theorem isOpen_slice {Ω : Set (RParam G)} (hΩ : IsOpen Ω) (W : WSpace G) :
    IsOpen (slice Ω W) :=
  hΩ.preimage ((embEta : G.Param →L[ℝ] RParam G).continuous.add continuous_const)

theorem fderiv_slice {H : RParam G → ℝ} {W : WSpace G} {η : G.Param}
    (hH : DifferentiableAt ℝ H (embEta η + embW W)) :
    fderiv ℝ (fun η' => H (embEta η' + embW W)) η
      = (fderiv ℝ H (embEta η + embW W)).comp (embEta : G.Param →L[ℝ] RParam G) := by
  have hl : HasFDerivAt (fun η' : G.Param => embEta η' + embW W)
      (embEta : G.Param →L[ℝ] RParam G) η :=
    (embEta : G.Param →L[ℝ] RParam G).hasFDerivAt.add_const _
  exact (hH.hasFDerivAt.comp η hl).fderiv

/-- **Step (ii)**: restricted to a slice `W = const`, a law of the recurrent network (for
`t = 1`) is a law of the feedforward network. -/
theorem sliceLaw (hG : OutOfHidden G) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {Ω : Set (RParam G)} (hΩ : IsOpen Ω) {H : RParam G → ℝ} (hH1 : ContDiffOn ℝ 1 H Ω)
    (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0) (W : WSpace G) :
    ContDiffOn ℝ 1 (fun η => H (embEta η + embW W)) (slice Ω W) ∧
      ∀ η ∈ slice Ω W, ∀ x o,
        ⟪∇ (fun η => H (embEta η + embW W)) η, (G.family σ ∅).field η x o⟫ = 0 := by
  refine ⟨hH1.comp (((embEta : G.Param →L[ℝ] RParam G).contDiff.add
    contDiff_const).contDiffOn) fun η hη => hη, fun η hη x o => ?_⟩
  have hd : DifferentiableAt ℝ H (embEta η + embW W) :=
    (hH1.differentiableOn one_ne_zero _ hη).differentiableAt (hΩ.mem_nhds hη)
  have h := horth _ hη (fun _ => x) o
  rw [field_zero hG hσ] at h
  simp only [map_add, eta_embEta, eta_embW, add_zero] at h
  rw [real_inner_comm, inner_gradient_eq_fderiv, fderiv_slice hd,
    ContinuousLinearMap.comp_apply, ← inner_gradient_eq_fderiv, real_inner_comm, h]

/-- At a point where the law is differentiable, a vanishing derivative of the slice
function in every direction of `η` gives `fderiv H θ (η', 0) = 0`. -/
theorem fderiv_embEta_eq_zero {H : RParam G → ℝ} {θ : RParam G}
    (hH : DifferentiableAt ℝ H θ)
    (h0 : fderiv ℝ (fun η' => H (embEta η' + embW (wpart θ))) (eta θ) = 0) (ξ : G.Param) :
    fderiv ℝ H θ (embEta ξ) = 0 := by
  have hθ : embEta (eta θ) + embW (wpart θ) = θ := embEta_add_embW θ
  rw [← hθ] at hH
  have := congrArg (fun L => L ξ) (fderiv_slice hH)
  simp only [h0, hθ] at this
  simpa using this.symm

/-! ### The derivative of `y_2` in the recurrent weights -/

theorem hid_one_line (σ : ℝ → ℝ) (θ : RParam G) (M : WSpace G) (τ : ℝ)
    (xs : ℕ → G.Input → ℝ) (v : G.Hidden) :
    hid G σ (θ + τ • embW M) xs 1 v = hid G σ θ xs 1 v := by
  simp [hid_one]

/-- **Step (iii)**: the derivative of `y^o_2` in the direction `(0, M)` is
`∑_k V_{ok} σ'(u_{2,k}) (M h_1)_k`. -/
theorem inner_embW_field_one {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : RParam G)
    (M : WSpace G) (xs : ℕ → G.Input → ℝ) (o : G.Output) :
    ⟪embW M, (family G σ).field θ (1, xs) o⟫
      = ∑ v : G.Hidden, Graph.weight (eta θ) v o * (deriv σ (preR G σ θ xs 1 v)
          * ∑ j, M (v, j) * hid G σ θ xs 1 j) := by
  refine inner_gradient_eq_of_hasDerivAt_line (differentiable_out hσ xs 1 o θ) ?_
  have hu : ∀ v, HasDerivAt (fun τ : ℝ => preR G σ (θ + τ • embW M) xs 1 v)
      (∑ j, M (v, j) * hid G σ θ xs 1 j) 0 := by
    intro v
    have hfun : (fun τ : ℝ => preR G σ (θ + τ • embW M) xs 1 v)
        = fun τ => ∑ j, (θ (Sum.inr (v, j)) + τ * M (v, j)) * hid G σ θ xs 1 j
          + G.pre σ (eta θ) (xs 1) v := by
      funext τ
      simp [preR, hid_one_line]
    rw [hfun]
    refine ((HasDerivAt.fun_sum (u := univ) fun j _ =>
      ((((hasDerivAt_id (0 : ℝ)).mul_const (M (v, j))).const_add
        (θ (Sum.inr (v, j)))).mul_const (hid G σ θ xs 1 j))).add_const _).congr_deriv ?_
    simp
  have hh : ∀ v, HasDerivAt (fun τ : ℝ => hid G σ (θ + τ • embW M) xs 2 v)
      (deriv σ (preR G σ θ xs 1 v) * ∑ j, M (v, j) * hid G σ θ xs 1 j) 0 := by
    intro v
    exact (hσ _).hasDerivAt.comp_of_eq (0 : ℝ) (hu v) (by rw [zero_smul, add_zero]; rfl)
  have hfun : (fun τ : ℝ => out G σ (θ + τ • embW M) xs 1 o)
      = fun τ => ∑ v : G.Hidden, Graph.weight (eta θ) v o * hid G σ (θ + τ • embW M) xs 2 v
        + Graph.bias (eta θ) o := by
    funext τ
    simp [out]
  show HasDerivAt (fun τ : ℝ => out G σ (θ + τ • embW M) xs 1 o) _ 0
  rw [hfun]
  exact (HasDerivAt.fun_sum (u := univ) fun v _ => (hh v).const_mul _).add_const _

end Recurrent

end ConservationLaws
