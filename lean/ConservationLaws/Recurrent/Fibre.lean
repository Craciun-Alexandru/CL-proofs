/-
Moves inside the fibres of the neuron laws of a network with one hidden layer, for steps (iii)
and (iv) of the proof of Theorem `thm:recurrent`.

Let `L_k(η) = p/2 (‖U[k,:]‖² + b_k²) + q b_k - r/2 ‖V[:,k]‖²` be the neuron laws of the
feedforward network (`Graph.Lambda`). Scaling the column `V[:,k]` by `μ_k` changes only `L_k`,
and by `-r/2 (μ_k² - 1) ‖V[:,k]‖²`. Hence, if `r ≠ 0` and no column of `V` vanishes, the
parameter `F(η, ℓ)`, obtained from `η` by scaling the columns of `V` by
`μ_k = √(2 (L_k(η) + r/2 ‖V[:,k]‖² - ℓ_k) / (r ‖V[:,k]‖²))`, has `L(F(η, ℓ)) = ℓ` and
`F(η, L(η)) = η`, and it depends smoothly on `(η, ℓ)` (`Lambda_Fib`, `Fib_self`,
`differentiableAt_Fib`). It does not change `U`, `b`, `c`, and so not the pre-activations of the
hidden neurons.
-/
import ConservationLaws.Recurrent.Moves
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set

variable {V : Type*} [Fintype V] {G : Graph V}

/-- `‖V[:,k]‖²`, the squared norm of the outgoing weights of the hidden neuron `k`. -/
noncomputable def outSq (k : G.Hidden) (η : G.Param) : ℝ := ∑ t, Graph.weight η k t ^ 2

/-- The parameter `η` with the outgoing weights of every hidden neuron `k` scaled by `μ_k`. -/
noncomputable def scaleV (μ : G.Hidden → ℝ) (η : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => (if h : G.IsHidden e.1.1 then μ ⟨e.1.1, h⟩ else 1) * η (Sum.inl e)
    | Sum.inr u => η (Sum.inr u)

theorem weight_scaleV (μ : G.Hidden → ℝ) (η : G.Param) (a t : V) :
    Graph.weight (scaleV μ η) a t
      = (if h : G.IsHidden a then μ ⟨a, h⟩ else 1) * Graph.weight η a t := by
  unfold Graph.weight
  split_ifs <;> simp_all [scaleV]

theorem bias_scaleV (μ : G.Hidden → ℝ) (η : G.Param) (v : V) :
    Graph.bias (scaleV μ η) v = Graph.bias η v := by
  unfold Graph.bias
  split_ifs <;> simp_all [scaleV]

theorem scaleV_one (η : G.Param) : scaleV (fun _ => 1) η = η := by
  ext i
  rcases i with e | u
  · simp only [scaleV]; split_ifs <;> simp
  · simp [scaleV]

theorem outSq_scaleV (μ : G.Hidden → ℝ) (η : G.Param) (k : G.Hidden) :
    outSq k (scaleV μ η) = μ k ^ 2 * outSq k η := by
  simp only [outSq, weight_scaleV, k.2, ↓reduceDIte, mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- In a network with one hidden layer the weights into a hidden neuron come from inputs, so
scaling `V` does not change them. -/
theorem weight_scaleV_hidden (hG' : HiddenOfInput G) (μ : G.Hidden → ℝ) (η : G.Param) (a : V)
    {v : V} (hv : G.IsHidden v) : Graph.weight (scaleV μ η) a v = Graph.weight η a v := by
  rw [weight_scaleV]
  by_cases hav : G.adj a v
  · have ha : ¬ G.IsHidden a := fun h => not_isInput_of_isHidden h (hG' a v hv hav)
    simp [ha]
  · simp [Graph.weight_of_not_adj _ hav]

theorem pre_scaleV (hG' : HiddenOfInput G) (σ : ℝ → ℝ) (μ : G.Hidden → ℝ) (η : G.Param)
    (x : G.Input → ℝ) {v : V} (hv : G.IsHidden v) :
    G.pre σ (scaleV μ η) x v = G.pre σ η x v := by
  rw [pre_hidden hG' σ _ _ hv, pre_hidden hG' σ _ _ hv]
  simp [weight_scaleV_hidden hG' μ η _ hv, bias_scaleV]

/-- Scaling the columns of `V` changes `L_k` by `-r/2 (μ_k² - 1) ‖V[:,k]‖²`. -/
theorem Lambda_scaleV (hG' : HiddenOfInput G) (p q r : ℝ) (μ : G.Hidden → ℝ) (η : G.Param)
    (k : G.Hidden) :
    G.Lambda p q r k (scaleV μ η)
      = G.Lambda p q r k η + r / 2 * outSq k η - r / 2 * (μ k ^ 2 * outSq k η) := by
  rw [← outSq_scaleV]
  simp only [Graph.Lambda, outSq, weight_scaleV_hidden hG' μ η _ k.2, bias_scaleV]
  ring

/-- The factor `μ_k(η, ℓ)`. -/
noncomputable def muF (p q r : ℝ) (η : G.Param) (ℓ : G.Hidden → ℝ) (k : G.Hidden) : ℝ :=
  Real.sqrt (2 * (G.Lambda p q r k η + r / 2 * outSq k η - ℓ k) / (r * outSq k η))

/-- The parameter `F(η, ℓ)` in the fibre `L = ℓ`. -/
noncomputable def Fib (p q r : ℝ) (η : G.Param) (ℓ : G.Hidden → ℝ) : G.Param :=
  scaleV (muF p q r η ℓ) η

/-- The values `(L_k(η))_k` of the neuron laws. -/
noncomputable def lawVec (p q r : ℝ) (η : G.Param) : G.Hidden → ℝ :=
  fun k => G.Lambda p q r k η

/-- The open set of the pairs `(η, ℓ)` at which `F` is defined. -/
def PSet (p q r : ℝ) : Set (G.Param × (G.Hidden → ℝ)) :=
  {x | ∀ k : G.Hidden,
    0 < (G.Lambda p q r k x.1 + r / 2 * outSq k x.1 - x.2 k) * (r * outSq k x.1)}

theorem contDiff_weight (a t : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun η : G.Param => Graph.weight η a t := by
  have h : (fun η : G.Param => Graph.weight η a t) = fun η => Graph.weightL a t η :=
    funext fun η => (Graph.weightL_apply a t η).symm
  rw [h]
  exact (Graph.weightL (G := G) a t).contDiff

theorem contDiff_outSq (k : G.Hidden) {n : WithTop ℕ∞} : ContDiff ℝ n (outSq (G := G) k) :=
  ContDiff.sum fun _ _ => (contDiff_weight _ _).pow 2

theorem continuous_outSq (k : G.Hidden) : Continuous (outSq (G := G) k) :=
  (contDiff_outSq k (n := 0)).continuous

theorem isOpen_PSet (p q r : ℝ) : IsOpen (PSet (G := G) p q r) := by
  have : PSet (G := G) p q r = ⋂ k : G.Hidden, {x : G.Param × (G.Hidden → ℝ) |
      0 < (G.Lambda p q r k x.1 + r / 2 * outSq k x.1 - x.2 k) * (r * outSq k x.1)} := by
    ext x; simp [PSet]
  rw [this]
  refine isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ?_
  have hL : Continuous fun x : G.Param × (G.Hidden → ℝ) => G.Lambda p q r k x.1 :=
    ((Graph.contDiff_Lambda (G := G) p q r k.1 (n := 0)).continuous).comp continuous_fst
  have hO : Continuous fun x : G.Param × (G.Hidden → ℝ) => outSq k x.1 :=
    (continuous_outSq (G := G) k).comp continuous_fst
  have hℓ : Continuous fun x : G.Param × (G.Hidden → ℝ) => x.2 k :=
    (continuous_apply k).comp continuous_snd
  exact ((hL.add (continuous_const.mul hO)).sub hℓ).mul (continuous_const.mul hO)

theorem arg_pos {p q r : ℝ} {x : G.Param × (G.Hidden → ℝ)} (hx : x ∈ PSet p q r)
    (k : G.Hidden) :
    0 < 2 * (G.Lambda p q r k x.1 + r / 2 * outSq k x.1 - x.2 k) / (r * outSq k x.1) := by
  have h := hx k
  have hne : r * outSq k x.1 ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  have : 2 * (G.Lambda p q r k x.1 + r / 2 * outSq k x.1 - x.2 k) / (r * outSq k x.1)
      = 2 * ((G.Lambda p q r k x.1 + r / 2 * outSq k x.1 - x.2 k) * (r * outSq k x.1))
        / (r * outSq k x.1) ^ 2 := by
    field_simp
  rw [this]
  exact div_pos (mul_pos two_pos h) (pow_two_pos_of_ne_zero hne)

theorem rOut_ne {p q r : ℝ} {x : G.Param × (G.Hidden → ℝ)} (hx : x ∈ PSet p q r)
    (k : G.Hidden) : r * outSq k x.1 ≠ 0 := fun h0 => by
  have h := hx k
  rw [h0, mul_zero] at h
  exact lt_irrefl 0 h

/-- **`L(F(η, ℓ)) = ℓ`.** -/
theorem Lambda_Fib (hG' : HiddenOfInput G) {p q r : ℝ} {x : G.Param × (G.Hidden → ℝ)}
    (hx : x ∈ PSet p q r) (k : G.Hidden) : G.Lambda p q r k (Fib p q r x.1 x.2) = x.2 k := by
  rw [Fib, Lambda_scaleV hG', muF, Real.sq_sqrt (arg_pos hx k).le]
  have hne := rOut_ne hx k
  have hr : r ≠ 0 := left_ne_zero_of_mul hne
  have ho : outSq k x.1 ≠ 0 := right_ne_zero_of_mul hne
  field_simp
  ring

/-- `(η, L(η)) ∈ P` if `r ≠ 0` and no column of `V` vanishes. -/
theorem mem_PSet_self {p q r : ℝ} (hr : r ≠ 0) {η : G.Param} (hV : ∀ k, outSq k η ≠ 0) :
    (η, lawVec p q r η) ∈ PSet (G := G) p q r := by
  intro k
  simp only [lawVec, add_sub_cancel_left]
  have : r / 2 * outSq k η * (r * outSq k η) = (r * outSq k η) ^ 2 / 2 := by ring
  rw [this]
  exact div_pos (pow_two_pos_of_ne_zero (mul_ne_zero hr (hV k))) two_pos

/-- **`F(η, L(η)) = η`.** -/
theorem Fib_self {p q r : ℝ} (hr : r ≠ 0) {η : G.Param} (hV : ∀ k, outSq k η ≠ 0) :
    Fib p q r η (lawVec p q r η) = η := by
  have : muF p q r η (lawVec p q r η) = fun _ => 1 := by
    funext k
    simp only [muF, lawVec, add_sub_cancel_left]
    have h : 2 * (r / 2 * outSq k η) / (r * outSq k η) = 1 := by
      field_simp [hr, hV k]
    rw [h, Real.sqrt_one]
  rw [Fib, this, scaleV_one]

theorem differentiableAt_muF {p q r : ℝ} {x : G.Param × (G.Hidden → ℝ)} (hx : x ∈ PSet p q r)
    (k : G.Hidden) :
    DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => muF p q r y.1 y.2 k) x := by
  have hL : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => G.Lambda p q r k y.1) x :=
    ((Graph.contDiff_Lambda (G := G) p q r k.1 (n := 1)).differentiable one_ne_zero _).comp x
      differentiableAt_fst
  have hO : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => outSq k y.1) x :=
    ((contDiff_outSq (G := G) k (n := 1)).differentiable one_ne_zero _).comp x differentiableAt_fst
  have hℓ : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => y.2 k) x :=
    (differentiableAt_apply k _).comp x differentiableAt_snd
  have h1 : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) =>
      2 * (G.Lambda p q r k y.1 + r / 2 * outSq k y.1 - y.2 k)) x :=
    ((hL.add (hO.const_mul (r / 2))).sub hℓ).const_mul 2
  have h2 : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => r * outSq k y.1) x :=
    hO.const_mul r
  have h3 : DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) =>
      2 * (G.Lambda p q r k y.1 + r / 2 * outSq k y.1 - y.2 k) / (r * outSq k y.1)) x :=
    (h1.mul (h2.inv (rOut_ne hx k))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => div_eq_mul_inv _ _)
  exact h3.sqrt (arg_pos hx k).ne'

/-- **`F` is differentiable on `P`.** -/
theorem differentiableAt_Fib {p q r : ℝ} {x : G.Param × (G.Hidden → ℝ)}
    (hx : x ∈ PSet p q r) :
    DifferentiableAt ℝ (fun y : G.Param × (G.Hidden → ℝ) => Fib p q r y.1 y.2) x := by
  rw [differentiableAt_euclidean]
  intro i
  rcases i with e | u
  · simp only [Fib, scaleV]
    split_ifs with h
    · exact (differentiableAt_muF hx _).mul
        ((differentiableAt_coord _ _).comp x differentiableAt_fst)
    · exact (differentiableAt_const _).mul
        ((differentiableAt_coord _ _).comp x differentiableAt_fst)
  · simp only [Fib, scaleV]
    exact (differentiableAt_coord _ _).comp x differentiableAt_fst

theorem outSq_Fib (p q r : ℝ) (η : G.Param) (ℓ : G.Hidden → ℝ) (k : G.Hidden) :
    outSq k (Fib p q r η ℓ) = muF p q r η ℓ k ^ 2 * outSq k η :=
  outSq_scaleV _ _ _

end Recurrent

end ConservationLaws
