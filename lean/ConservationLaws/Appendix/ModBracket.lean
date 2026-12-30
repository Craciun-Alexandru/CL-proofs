/-
The module of a family of vector fields: the remark after equation `app-m-eq:module` of
Appendix `app-sec:laws`, "Multiplication by functions" (sections/appendix/d-monomial.tex).

For a family of vector fields `𝒳 = (B k)_k`, let `𝓜` be the set of finite sums `∑_i φ_i Z_i` with
`Z_i ∈ Lie(𝒳)` and coefficients `φ_i` analytic (or smooth). By equation `app-m-eq:module`
(`MonoModule.lieBracket_smul_smul`), `𝓜` is closed under brackets, and at every point its
elements take the same values as `Lie(𝒳)`.

* `ModBracket.InModule P B`: the finite sums `∑_i φ_i Z_i` with `Z_i ∈ Lie(B)` and coefficients
  in a class `P` of functions.
* `ModBracket.InModule.lieBracket_of_class`, `ModBracket.eval_eq_of_class`: the two statements
  for a class `P` of smooth functions containing the constants, closed under products and under
  `φ ↦ Zφ` for `Z ∈ Lie(B)`.
* `ModBracket.InModule.lieBracket_smooth`, `ModBracket.eval_eq_smooth`: smooth fields, smooth
  coefficients.
* `ModBracket.InModule.lieBracket_analytic`, `ModBracket.eval_eq_analytic`: analytic fields,
  analytic coefficients.
-/
import ConservationLaws.Appendix.MonoModule
import ConservationLaws.Generic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace ModBracket

open scoped ContDiff
open Set VectorField

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

/-- **The module of a family of vector fields** (Appendix `app-sec:laws`): the finite sums
`∑_i φ_i Z_i` with coefficients `φ_i` in the class `P` and `Z_i ∈ Lie(B)`. -/
inductive InModule (P : (E → ℝ) → Prop) (B : I → E → E) : (E → E) → Prop
  | zero : InModule P B 0
  | term {φ : E → ℝ} (hφ : P φ) {Z : E → E} (hZ : LieSpan B Z) :
      InModule P B fun θ => φ θ • Z θ
  | add {Y Y' : E → E} : InModule P B Y → InModule P B Y' → InModule P B (Y + Y')

variable {P : (E → ℝ) → Prop} {B : I → E → E}

/-- Every finite sum `∑_i φ_i Z_i` belongs to the module. -/
theorem InModule.sum {κ : Type*} (s : Finset κ) {φ : κ → E → ℝ} (hφ : ∀ i ∈ s, P (φ i))
    {Z : κ → E → E} (hZ : ∀ i ∈ s, LieSpan B (Z i)) :
    InModule P B fun θ => ∑ i ∈ s, φ i θ • Z i θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert (InModule.zero : InModule P B 0) using 1
    funext θ; simp
  | insert a s ha ih =>
    have e : (fun θ => ∑ i ∈ insert a s, φ i θ • Z i θ)
        = (fun θ => φ a θ • Z a θ) + fun θ => ∑ i ∈ s, φ i θ • Z i θ := by
      funext θ; simp [Finset.sum_insert ha]
    rw [e]
    exact .add (.term (hφ a (by simp)) (hZ a (by simp)))
      (ih (fun i hi => hφ i (by simp [hi])) (fun i hi => hZ i (by simp [hi])))

theorem InModule.contDiff (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hP : ∀ φ, P φ → ContDiff ℝ ∞ φ)
    {Y : E → E} (hY : InModule P B Y) : ContDiff ℝ ∞ Y := by
  induction hY with
  | zero => exact contDiff_const
  | term hφ hZ => exact (hP _ hφ).smul (hZ.contDiff hB)
  | add _ _ ih ih' => exact ih.add ih'

/-- **`𝓜` is closed under brackets**, for a class `P` of smooth coefficients which contains the
constants and is closed under products and under the derivations `φ ↦ Zφ = Dφ · Z`,
`Z ∈ Lie(B)`, of smooth fields `B k`. -/
theorem InModule.lieBracket_of_class (hB : ∀ k, ContDiff ℝ ∞ (B k))
    (hP : ∀ φ, P φ → ContDiff ℝ ∞ φ) (hconst : ∀ c : ℝ, P fun _ => c)
    (hmul : ∀ φ φ', P φ → P φ' → P fun θ => φ θ * φ' θ)
    (hder : ∀ φ, P φ → ∀ Z, LieSpan B Z → P fun θ => fderiv ℝ φ θ (Z θ))
    {Y Y' : E → E} (hY : InModule P B Y) (hY' : InModule P B Y') :
    InModule P B (lieBracket ℝ Y Y') := by
  have hd : ∀ {Y}, InModule P B Y → ∀ θ, DifferentiableAt ℝ Y θ := fun h θ =>
    ((h.contDiff hB hP).differentiable (by simp)) θ
  induction hY with
  | zero => rw [lieBracket_zero_left]; exact .zero
  | @add Y₁ Y₂ h1 h2 ih1 ih2 =>
    have e : lieBracket ℝ (Y₁ + Y₂) Y' = lieBracket ℝ Y₁ Y' + lieBracket ℝ Y₂ Y' := by
      funext θ; exact lieBracket_add_left (hd h1 θ) (hd h2 θ)
    rw [e]; exact .add ih1 ih2
  | @term φ hφ Z hZ =>
    induction hY' with
    | zero => rw [lieBracket_zero_right]; exact .zero
    | @add Y₁ Y₂ h1 h2 ih1 ih2 =>
      have e : lieBracket ℝ (fun θ => φ θ • Z θ) (Y₁ + Y₂)
          = lieBracket ℝ (fun θ => φ θ • Z θ) Y₁ + lieBracket ℝ (fun θ => φ θ • Z θ) Y₂ := by
        funext θ; exact lieBracket_add_right (hd h1 θ) (hd h2 θ)
      rw [e]; exact .add ih1 ih2
    | @term φ' hφ' Z' hZ' =>
      have dφ := fun θ => ((hP φ hφ).differentiable (by simp)) θ
      have dφ' := fun θ => ((hP φ' hφ').differentiable (by simp)) θ
      have dZ := fun θ => ((hZ.contDiff hB).differentiable (by simp)) θ
      have dZ' := fun θ => ((hZ'.contDiff hB).differentiable (by simp)) θ
      have e : lieBracket ℝ (fun θ => φ θ • Z θ) (fun θ => φ' θ • Z' θ)
          = ((fun θ => (φ θ * φ' θ) • lieBracket ℝ Z Z' θ)
            + fun θ => (φ θ * fderiv ℝ φ' θ (Z θ)) • Z' θ)
            + fun θ => (-1 * (φ' θ * fderiv ℝ φ θ (Z' θ))) • Z θ := by
        funext θ
        rw [MonoModule.lieBracket_smul_smul (dφ θ) (dφ' θ) (dZ θ) (dZ' θ)]
        simp only [Pi.add_apply, neg_one_mul, neg_smul]
        abel
      rw [e]
      refine .add (.add (.term (hmul _ _ hφ hφ') (.bracket hZ hZ'))
        (.term (hmul _ _ hφ (hder _ hφ' Z hZ)) hZ'))
        (.term (hmul _ _ (hconst (-1)) (hmul _ _ hφ' (hder _ hφ Z' hZ'))) hZ)

theorem InModule.const_smul (hconst : ∀ c : ℝ, P fun _ => c)
    (hmul : ∀ φ φ', P φ → P φ' → P fun θ => φ θ * φ' θ) {Y : E → E} (hY : InModule P B Y)
    (c : ℝ) : InModule P B (c • Y) := by
  induction hY with
  | zero => simpa using InModule.zero
  | @term φ hφ Z hZ =>
    have e : c • (fun θ => φ θ • Z θ) = fun θ => (c * φ θ) • Z θ := by
      funext θ; simp [smul_smul]
    rw [e]; exact .term (hmul _ _ (hconst c) hφ) hZ
  | add _ _ ih ih' => rw [smul_add]; exact .add ih ih'

/-- **`𝓜` takes the same values as `Lie(B)`**: for a class `P` containing the constants and
closed under products, `{Y(θ) : Y ∈ 𝓜} = ev_θ Lie(B)` at every point `θ`. -/
theorem eval_eq_of_class (hconst : ∀ c : ℝ, P fun _ => c)
    (hmul : ∀ φ φ', P φ → P φ' → P fun θ => φ θ * φ' θ) (θ : E) :
    {v | ∃ Y, InModule P B Y ∧ Y θ = v} = (lieEval B θ : Set E) := by
  ext v
  constructor
  · rintro ⟨Y, hY, rfl⟩
    induction hY with
    | zero => exact (lieEval B θ).zero_mem
    | term _ hZ => exact (lieEval B θ).smul_mem _ (hZ.mem_lieEval θ)
    | add _ _ ih ih' => exact (lieEval B θ).add_mem ih ih'
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨Z, hZ, rfl⟩ := hw
      exact ⟨_, .term (hconst 1) hZ, by simp⟩
    | zero => exact ⟨0, .zero, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨Y, hY, rfl⟩ := ha
      obtain ⟨Y', hY', rfl⟩ := hb
      exact ⟨Y + Y', .add hY hY', rfl⟩
    | smul c a _ ha =>
      obtain ⟨Y, hY, rfl⟩ := ha
      exact ⟨c • Y, hY.const_smul hconst hmul c, rfl⟩

/-! ### Smooth coefficients -/

/-- **`𝓜` is closed under brackets**, smooth fields `B k` and smooth coefficients. -/
theorem InModule.lieBracket_smooth (hB : ∀ k, ContDiff ℝ ∞ (B k)) {Y Y' : E → E}
    (hY : InModule (fun φ => ContDiff ℝ ∞ φ) B Y) (hY' : InModule (fun φ => ContDiff ℝ ∞ φ) B Y') :
    InModule (fun φ => ContDiff ℝ ∞ φ) B (lieBracket ℝ Y Y') :=
  hY.lieBracket_of_class hB (fun _ h => h) (fun _ => contDiff_const) (fun _ _ h h' => h.mul h')
    (fun _ h Z hZ => (h.fderiv_right (m := ∞) (by simp)).clm_apply (hZ.contDiff hB)) hY'

/-- **`𝓜` takes the same values as `Lie(B)`**, smooth coefficients. -/
theorem eval_eq_smooth (θ : E) :
    {v | ∃ Y, InModule (fun φ => ContDiff ℝ ∞ φ) B Y ∧ Y θ = v} = (lieEval B θ : Set E) :=
  eval_eq_of_class (fun _ => contDiff_const) (fun _ _ h h' => h.mul h') θ

end General

/-! ### Analytic coefficients -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Type*} {B : I → E → E}

theorem lieSpan_analyticOnNhd (hB : ∀ k, AnalyticOnNhd ℝ (B k) univ) {Z : E → E}
    (hZ : LieSpan B Z) : AnalyticOnNhd ℝ Z univ := by
  induction hZ with
  | gen k => exact hB k
  | add _ _ ih ih' => exact ih.add ih'
  | smul c _ ih => exact fun x hx => (ih x hx).const_smul
  | bracket _ _ ih ih' => exact analyticOnNhd_lieBracket ih ih'

theorem analyticOnNhd_fderiv_apply {φ : E → ℝ} (hφ : AnalyticOnNhd ℝ φ univ) {Z : E → E}
    (hZ : AnalyticOnNhd ℝ Z univ) : AnalyticOnNhd ℝ (fun θ => fderiv ℝ φ θ (Z θ)) univ := by
  intro x _
  have hb := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).analyticAt_bilinear (fderiv ℝ φ x, Z x)
  exact AnalyticAt.comp (g := fun q : (E →L[ℝ] ℝ) × E => q.1 q.2)
    (f := fun x => (fderiv ℝ φ x, Z x)) hb ((hφ.fderiv x (mem_univ x)).prod (hZ x (mem_univ x)))

/-- **`𝓜` is closed under brackets** (Appendix `app-sec:laws`, after equation
`app-m-eq:module`): for analytic fields `B k`, the finite sums `∑_i φ_i Z_i` with analytic `φ_i`
and `Z_i ∈ Lie(B)` are closed under brackets. -/
theorem InModule.lieBracket_analytic (hB : ∀ k, AnalyticOnNhd ℝ (B k) univ) {Y Y' : E → E}
    (hY : InModule (fun φ => AnalyticOnNhd ℝ φ univ) B Y)
    (hY' : InModule (fun φ => AnalyticOnNhd ℝ φ univ) B Y') :
    InModule (fun φ => AnalyticOnNhd ℝ φ univ) B (lieBracket ℝ Y Y') :=
  hY.lieBracket_of_class (fun k => (hB k).contDiff) (fun _ h => h.contDiff)
    (fun _ => analyticOnNhd_const) (fun _ _ h h' x hx => (h x hx).mul (h' x hx))
    (fun _ h _ hZ => analyticOnNhd_fderiv_apply h (lieSpan_analyticOnNhd hB hZ)) hY'

/-- **`𝓜` takes the same values as `Lie(B)`** (Appendix `app-sec:laws`): at every point `θ`,
`{Y(θ) : Y ∈ 𝓜} = ev_θ Lie(B)`, analytic coefficients. -/
theorem eval_eq_analytic (θ : E) :
    {v | ∃ Y, InModule (fun φ => AnalyticOnNhd ℝ φ univ) B Y ∧ Y θ = v}
      = (lieEval B θ : Set E) :=
  eval_eq_of_class (fun _ => analyticOnNhd_const) (fun _ _ h h' x hx => (h x hx).mul (h' x hx)) θ

end Analytic

end ModBracket

end Appendix

end ConservationLaws
