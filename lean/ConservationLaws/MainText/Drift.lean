/-
**Proposition `prop:drift`** (Drift), sections/results.tex.

The fully connected network of architecture `(d_0, …, d_h)`, with biases (`wb = True`) or
without (`wb = False`), with a `C¹` activation `σ`; the data are `(x_j, y_j)`, `j < N`, the loss
is `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)` with `ℓ(·, y)` of class `C¹`, and gradient flow is a curve
with `θ'(t) = -∇L(θ(t))`. For a hidden neuron `v`, `Λ_v` is the function `Graph.Lambda p q r v`
(equation `eq:balance`), `u_v(x)` its pre-activation, `Δ` the defect
`(p z + q) σ'(z) - r σ(z)` (`Drift.defect`), and `δ_v(x_j)` the derivative of
`ℓ(f_θ(x_j), y_j)` with respect to the activation `σ(u_v(x_j))` (`Drift.gPartial`).

For the integrated bound, `t ↦ δ_v(x_j)(θ(t))` is continuous on `[0, T]`, hence integrable:
`δ_v(x_j)` is continuous in `θ` when `σ` and `ℓ` are `C¹` (`continuous_gPartial`).
-/
import ConservationLaws.Drift.Flow
import ConservationLaws.Drift.Softplus
import ConservationLaws.NetworkRegularity
import ConservationLaws.Layered
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace DriftLaw

open Graph Drift
open scoped RealInnerProductSpace Gradient Topology Classical
open Set MeasureTheory

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Continuity of `δ_v` in the parameter -/

theorem mem_admissible_empty (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) :
    x ∈ G.admissible σ ∅ θ := fun _ _ => notMem_empty _

/-- For a `C¹` activation, `∂u_t/∂a_v` is continuous in the parameter. -/
theorem continuous_actPartial {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (x : G.Input → ℝ) (v t : V) :
    Continuous fun θ : G.Param => actPartial G σ θ x v t := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ.differentiable one_ne_zero) z
  have hσc : Continuous σ := hσ.continuous
  have hσ' : Continuous (deriv σ) := hσ.continuous_deriv le_rfl
  induction t using G.acyclic.induction with
  | _ t ih =>
    have e : (fun θ : G.Param => actPartial G σ θ x v t) = fun θ =>
        ∑ a, if G.adj a t then weight θ a t * ((if G.IsInput a then 0
          else deriv σ (G.pre σ θ x a) * actPartial G σ θ x v a) + if a = v then 1 else 0)
        else 0 :=
      funext fun θ => actPartial_eq hK (mem_admissible_empty σ θ x) v t
    rw [e]
    refine continuous_finsetSum _ fun a _ => ?_
    refine continuous_if_const _ (fun hat => ?_) (fun _ => continuous_const)
    have hw : Continuous fun θ : G.Param => weight θ a t := by
      rw [weight_eq_weightL]; exact (weightL (G := G) a t).continuous
    exact hw.mul ((continuous_if_const _ (fun _ => continuous_const)
      (fun _ => (hσ'.comp (continuous_pre hσc x a)).mul (ih a hat))).add continuous_const)

/-- **`δ_v(x)` is continuous in the parameter** for a `C¹` activation and a `C¹` function `g`
of the outputs. -/
theorem continuous_gPartial {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (x : G.Input → ℝ) (v : V)
    {g : (G.Output → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous fun θ : G.Param => gPartial G σ θ x v g := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ.differentiable one_ne_zero) z
  have e : (fun θ : G.Param => gPartial G σ θ x v g) = fun θ =>
      ∑ o : G.Output, fderiv ℝ g (fun o : G.Output => G.pre σ θ x o) (Pi.single o 1)
        * actPartial G σ θ x v o :=
    funext fun θ => gPartial_eq hK (mem_admissible_empty σ θ x) v
      ((hg.differentiable one_ne_zero) _)
  rw [e]
  refine continuous_finsetSum _ fun o _ => Continuous.mul ?_ (continuous_actPartial hσ x v o)
  have hout : Continuous fun θ : G.Param => fun o : G.Output => G.pre σ θ x o :=
    continuous_pi fun o => continuous_pre hσ.continuous x o
  exact ((hg.continuous_fderiv one_ne_zero).comp hout).clm_apply continuous_const

/-! ### Softplus is `C¹` -/

theorem contDiff_softplusβ (β : ℝ) : ContDiff ℝ 1 (softplusβ β) := by
  unfold softplusβ
  refine ContDiff.div_const (ContDiff.log ?_ fun z => ?_) β
  · exact contDiff_const.add ((contDiff_const.mul contDiff_id).exp)
  · have := Real.exp_pos (β * z); positivity

/-! ### The proposition -/

variable {hl : ℕ} {d : Fin (hl + 1) → ℕ} {wb : Prop}

theorem biased_or (v : LayeredVertex d) (hv : (layered d wb).IsHidden v) {q : ℝ}
    (hq : wb ∨ q = 0) : (layered d wb).biased v ∨ q = 0 := by
  rcases hq with hq | hq
  · obtain ⟨⟨a, ha⟩, -⟩ := hv
    exact Or.inl ⟨hq, a, ha⟩
  · exact Or.inr hq

/-- **Proposition `prop:drift`, equation `eq:drift`.** Let `σ` be `C¹`, let `v` be a hidden
neuron of the fully connected network, let `p, q, r` be real numbers with `q = 0` if there are
no biases, and let the loss `L(θ) = ∑_j ℓ(f_θ(x_j), y_j)` have `ℓ(·, y)` of class `C¹`. If the
curve `θ` satisfies `θ'(t) = -∇L(θ(t))` at `t` (within any set `s`, e.g. `s = [0, T]` for a
one-sided derivative at an end point), then at `t`
`d/dt Λ_v(θ(t)) = -∑_j δ_v(x_j) Δ(u_v(x_j))`, all quantities at `θ(t)`. -/
theorem drift {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (p q r : ℝ) {v : LayeredVertex d}
    (hv : (layered d wb).IsHidden v) (hq : wb ∨ q = 0) {𝒴 : Type*} {N : ℕ}
    (xs : Fin N → (layered d wb).Input → ℝ) (ys : Fin N → 𝒴)
    {ℓ : ((layered d wb).Output → ℝ) → 𝒴 → ℝ} (hℓ : ∀ y, ContDiff ℝ 1 fun z => ℓ z y)
    {θ : ℝ → (layered d wb).Param} {s : Set ℝ} {t : ℝ}
    (hflow : HasDerivWithinAt θ
      (-∇ (loss (layered d wb) σ xs fun j z => ℓ z (ys j)) (θ t)) s t) :
    HasDerivWithinAt (fun t => Lambda p q r v (θ t))
      (-∑ j, gPartial (layered d wb) σ (θ t) (xs j) v (fun z => ℓ z (ys j))
        * defect σ p q r ((layered d wb).pre σ (θ t) (xs j) v)) s t := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z _ => (hσ.differentiable one_ne_zero) z
  have h1 : HasFDerivAt (Lambda (G := layered d wb) p q r v)
      (InnerProductSpace.toDual ℝ (layered d wb).Param (zeta p q r v (θ t))) (θ t) :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_Lambda p q r v (θ t))
  refine (h1.comp_hasDerivWithinAt t hflow).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right,
    inner_zeta_gradient_loss p q r hK hv (biased_or v hv hq)
      (fun j => mem_admissible_empty σ (θ t) (xs j))
      (fun j => ((hℓ (ys j)).differentiable one_ne_zero) _)]

/-- **Proposition `prop:drift`, softplus.** For `σ(z) = β⁻¹ log(1 + e^{βz})` with `β > 0` and
the triple `(p, q, r) = (1, 0, 1)`: `|Δ| ≤ (log 2)/β`, and for a hidden neuron `v` and a
curve with `θ'(t) = -∇L(θ(t))` on `[0, T]` (one-sided derivatives at `0` and `T`),
`|Λ_v(θ(T)) - Λ_v(θ(0))| ≤ (log 2)/β ∫_0^T ∑_j |δ_v(x_j)| dt`. -/
theorem drift_softplus {β : ℝ} (hβ : 0 < β) {v : LayeredVertex d}
    (hv : (layered d wb).IsHidden v) {𝒴 : Type*} {N : ℕ}
    (xs : Fin N → (layered d wb).Input → ℝ) (ys : Fin N → 𝒴)
    {ℓ : ((layered d wb).Output → ℝ) → 𝒴 → ℝ} (hℓ : ∀ y, ContDiff ℝ 1 fun z => ℓ z y)
    {θ : ℝ → (layered d wb).Param} {T : ℝ} (hT : 0 ≤ T)
    (hflow : ∀ t ∈ Icc 0 T, HasDerivWithinAt θ
      (-∇ (loss (layered d wb) (softplusβ β) xs fun j z => ℓ z (ys j)) (θ t)) (Icc 0 T) t) :
    (∀ z, |defect (softplusβ β) 1 0 1 z| ≤ Real.log 2 / β) ∧
    |Lambda 1 0 1 v (θ T) - Lambda 1 0 1 v (θ 0)|
      ≤ Real.log 2 / β * ∫ t in (0 : ℝ)..T,
          ∑ j, |gPartial (layered d wb) (softplusβ β) (θ t) (xs j) v (fun z => ℓ z (ys j))| := by
  have hσ := contDiff_softplusβ β
  have hM : ∀ z, |defect (softplusβ β) 1 0 1 z| ≤ Real.log 2 / β :=
    abs_defect_softplusβ_le hβ
  refine ⟨hM, ?_⟩
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => Lambda 1 0 1 v (θ s))
      (-∑ j, gPartial (layered d wb) (softplusβ β) (θ t) (xs j) v (fun z => ℓ z (ys j))
        * defect (softplusβ β) 1 0 1 ((layered d wb).pre (softplusβ β) (θ t) (xs j) v))
      (Icc 0 T) t :=
    fun t ht => drift hσ 1 0 1 hv (Or.inr rfl) xs ys hℓ (hflow t ht)
  have hθc : ContinuousOn θ (Icc 0 T) := fun t ht => (hflow t ht).continuousWithinAt
  have hint : IntegrableOn (fun t => ∑ j,
      |gPartial (layered d wb) (softplusβ β) (θ t) (xs j) v (fun z => ℓ z (ys j))|) (Icc 0 T) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact ((continuous_gPartial hσ (xs j) v (hℓ (ys j))).comp_continuousOn hθc).abs
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.abs_sub_le_integral_of_abs_deriv_le
    (f := fun s => Lambda 1 0 1 v (θ s))
    (φ := fun t => Real.log 2 / β * ∑ j,
      |gPartial (layered d wb) (softplusβ β) (θ t) (xs j) v (fun z => ℓ z (ys j))|) hT
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hint.const_mul _) ?_
  intro t _
  rw [abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm (Real.log 2 / β)]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)

end DriftLaw

end MainText

end ConservationLaws
