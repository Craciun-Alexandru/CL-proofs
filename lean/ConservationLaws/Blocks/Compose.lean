/-
Compositions of blocks: the laws of one block are laws of the composition.
Paper: Proposition `prop:glue` (a).

A block is a parametrized family `F_θ₁ : Y → ℝ^κ`. In the composition the block receives the
input `y(θ₂, x)` and its output is processed further by `Ψ(θ₂, x, ·)`; here `θ₂` collects all
parameters which do not belong to the block, so that the parameter space of the composition is
the orthogonal sum `E₁ ⊕ E₂`. The functions `y` and `Ψ` may depend on `θ₂` and `x` in any way
(for instance through skip connections).
-/
import ConservationLaws.Abstract
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology
open Set

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {X Y κ ι : Type*} [Fintype κ]

/-- The composition of the block `F` with the rest of the network: the block receives the input
`y(θ₂, x)`, and the output of the composition is `Ψ(θ₂, x, F_{θ₁}(y(θ₂, x)))`. The parameter
is `θ = (θ₁, θ₂) ∈ E₁ ⊕ E₂`, and `dom` is the set of the admissible inputs of the
composition. -/
def comp (F : Family E₁ Y κ) (y : E₂ → X → Y) (Ψ : E₂ → X → (κ → ℝ) → ι → ℝ)
    (dom : WithLp 2 (E₁ × E₂) → Set X) : Family (WithLp 2 (E₁ × E₂)) X ι where
  f θ x := Ψ θ.snd x (F.f θ.fst (y θ.snd x))
  dom := dom

/-- The gradient of a function of the first component `θ₁` only is `(∇H(θ₁), 0)`. -/
theorem gradient_comp_fst {H : E₁ → ℝ} {θ : WithLp 2 (E₁ × E₂)}
    (hH : DifferentiableAt ℝ H θ.fst) :
    ∇ (fun θ' : WithLp 2 (E₁ × E₂) => H θ'.fst) θ = WithLp.toLp 2 (∇ H θ.fst, 0) := by
  refine ext_inner_left ℝ fun w => ?_
  have h : fderiv ℝ (fun θ' : WithLp 2 (E₁ × E₂) => H θ'.fst) θ
      = (fderiv ℝ H θ.fst).comp (WithLp.fstL 2 ℝ E₁ E₂) :=
    (hH.hasFDerivAt.comp θ (WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt).fderiv
  rw [inner_gradient_eq_fderiv, h, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    ← inner_gradient_eq_fderiv, WithLp.prod_inner_apply]
  simp

/-- **Proposition `prop:glue` (a).** Let `H` be a conservation law of the block `F` on `U`. Then
`θ ↦ H(θ₁)` is a conservation law of the composition on `{θ : θ₁ ∈ U}`. The hypotheses: at an
admissible input of the composition the block receives an admissible input, the block is
differentiable in its parameter at its admissible inputs, and the rest of the network is
differentiable in the output of the block. By the chain rule the derivative of an output in the
direction `(∇H(θ₁), 0)` is a linear combination of the numbers
`⟨∇H(θ₁), ∇_{θ₁} F^j_{θ₁}(y)⟩ = 0`. -/
theorem isLaw_comp {F : Family E₁ Y κ} {y : E₂ → X → Y} {Ψ : E₂ → X → (κ → ℝ) → ι → ℝ}
    {dom : WithLp 2 (E₁ × E₂) → Set X}
    (hdom : ∀ θ, ∀ x ∈ dom θ, y θ.snd x ∈ F.dom θ.fst)
    (hF : ∀ θ₁ z, z ∈ F.dom θ₁ → ∀ j, DifferentiableAt ℝ (fun θ₁' => F.f θ₁' z j) θ₁)
    (hΨ : ∀ θ₂ x z i, DifferentiableAt ℝ (fun z' => Ψ θ₂ x z' i) z)
    {U : Set E₁} {H : E₁ → ℝ} (hH : F.IsLaw U H) :
    (comp F y Ψ dom).IsLaw {θ | θ.fst ∈ U} (fun θ => H θ.fst) where
  isOpen := hH.isOpen.preimage (WithLp.fstL 2 ℝ E₁ E₂).continuous
  contDiffOn := hH.contDiffOn.comp (WithLp.fstL 2 ℝ E₁ E₂).contDiff.contDiffOn
    fun _ h => h
  orth := by
    intro θ hθ x hx i
    have hHd : DifferentiableAt ℝ H θ.fst :=
      (hH.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (hH.isOpen.mem_nhds hθ)
    rw [gradient_comp_fst hHd]
    set v := ∇ H θ.fst with hv
    set z := y θ.snd x with hz
    have hzdom : z ∈ F.dom θ.fst := hdom θ x hx
    by_cases hd : DifferentiableAt ℝ (fun θ' => (comp F y Ψ dom).f θ' x i) θ
    · refine inner_gradient_eq_of_hasDerivAt_line hd ?_
      -- the curve of block outputs has derivative zero
      have hcurve : HasDerivAt (fun τ : ℝ => F.f (θ.fst + τ • v) z) 0 0 := by
        refine hasDerivAt_pi.mpr fun j => ?_
        have h1 : HasFDerivAt (fun θ₁' => F.f θ₁' z j)
            (fderiv ℝ (fun θ₁' => F.f θ₁' z j) (θ.fst + (0 : ℝ) • v)) (θ.fst + (0 : ℝ) • v) := by
          simpa using (hF θ.fst z hzdom j).hasFDerivAt
        have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v
          |>.const_add θ.fst)
        have h3 : fderiv ℝ (fun θ₁' => F.f θ₁' z j) θ.fst v = 0 := by
          rw [← inner_gradient_eq_fderiv]
          exact hH.orth θ.fst hθ z hzdom j
        simp only [zero_smul, add_zero, one_smul, h3] at h2
        exact h2
      have hΨ' := (hΨ θ.snd x (F.f (θ.fst + (0 : ℝ) • v) z) i).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hcurve
      have e : (fun τ : ℝ => (comp F y Ψ dom).f (θ + τ • WithLp.toLp 2 (v, (0 : E₂))) x i)
          = (fun z' => Ψ θ.snd x z' i) ∘ fun τ : ℝ => F.f (θ.fst + τ • v) z := by
        funext τ
        simp [comp, hz]
      rw [e]
      simpa using hΨ'
    · have : ∇ (fun θ' => (comp F y Ψ dom).f θ' x i) θ = 0 := by
        rw [gradient, fderiv_zero_of_not_differentiableAt hd, map_zero]
      simp only [Family.field, this, inner_zero_right]

end Blocks

end ConservationLaws
