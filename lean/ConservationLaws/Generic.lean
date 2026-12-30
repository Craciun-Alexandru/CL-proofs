/-
The generic value of `K(θ)`.
Paper: Section `app-sec:monosetup` (sections/appendix/d-monomial.tex): "The function `K(θ)`
takes its maximal value outside of a proper algebraic subset".

For analytic vector fields `B k` on a finite-dimensional real inner product space:
`exists_analytic_le_lieDim`: for every point `p₀` there is an analytic function `g` with
`g(p₀) ≠ 0` such that `dim ev_p Lie{B k} ≥ dim ev_{p₀} Lie{B k}` wherever `g(p) ≠ 0`. So a lower
bound for `K` at one point holds outside of the zero set of a nonzero analytic function, in
particular on an open dense set (`Family.dense_ne_zero_of_analytic`).

The paper says "proper algebraic subset" (the fields of a polynomial network are polynomial).
Here the exceptional set is the zero set of a real-analytic function which is not identically
zero; for the polynomial fields of a monomial network this function is a polynomial, which is
not formalized.
-/
import ConservationLaws.Lift
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff RealInnerProductSpace Classical
open Set Module VectorField

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I : Type*}

/-- The bracket of analytic vector fields is analytic. -/
theorem analyticOnNhd_lieBracket {V W : E → E} (hV : AnalyticOnNhd ℝ V univ)
    (hW : AnalyticOnNhd ℝ W univ) : AnalyticOnNhd ℝ (lieBracket ℝ V W) univ := by
  intro x _
  have key : ∀ {V W : E → E}, AnalyticOnNhd ℝ V univ → AnalyticOnNhd ℝ W univ →
      AnalyticAt ℝ (fun x => fderiv ℝ W x (V x)) x := by
    intro V W hV hW
    have hb := (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).analyticAt_bilinear (fderiv ℝ W x, V x)
    exact AnalyticAt.comp (g := fun q : (E →L[ℝ] E) × E => q.1 q.2)
      (f := fun x => (fderiv ℝ W x, V x)) hb ((hW.fderiv x (mem_univ x)).prod (hV x (mem_univ x)))
  exact (key hV hW).sub (key hW hV)

theorem analyticOnNhd_word {B : I → E → E} (hB : ∀ k, AnalyticOnNhd ℝ (B k) univ)
    (w : List I) : AnalyticOnNhd ℝ (word B w) univ := by
  induction w with
  | nil => exact analyticOnNhd_const
  | cons k w ih =>
    cases w with
    | nil => exact hB k
    | cons k' w => exact analyticOnNhd_lieBracket (hB k) ih

/-- **The generic value of the rank is its maximum** (`app-sec:monosetup`). For analytic fields
`B k` and a point `p₀` there is an analytic function `g` with `g(p₀) ≠ 0` such that
`dim ev_{p₀} Lie{B k} ≤ dim ev_p Lie{B k}` at all `p` with `g(p) ≠ 0`. -/
theorem exists_analytic_le_lieDim {B : I → E → E} (hB : ∀ k, AnalyticOnNhd ℝ (B k) univ)
    (p₀ : E) :
    ∃ g : E → ℝ, AnalyticOnNhd ℝ g univ ∧ g p₀ ≠ 0 ∧ ∀ p, g p ≠ 0 → lieDim B p₀ ≤ lieDim B p := by
  classical
  have hsm : ∀ k, ContDiff ℝ ∞ (B k) := fun k => (hB k).contDiff
  obtain ⟨β, hβsub, hβspan, hβli⟩ :=
    exists_linearIndependent ℝ {v | ∃ w : List I, w ≠ [] ∧ word B w p₀ = v}
  have : Fintype β := hβli.setFinite.fintype
  choose ws hws_ne hws using fun a : β => hβsub a.2
  have hcard : lieDim B p₀ = Fintype.card β := by
    unfold lieDim
    rw [lieEval_eq_span_word hsm, ← hβspan]
    have := finrank_span_eq_card hβli
    rwa [Subtype.range_coe] at this
  set v : E → β → E := fun p a => word B (ws a) p with hv
  have hli0 : LinearIndependent ℝ (v p₀) := by
    have : v p₀ = fun a : β => (a : E) := funext hws
    rw [this]; exact hβli
  set M : E → Matrix β β ℝ := fun p => Matrix.of fun a b => ⟪v p₀ a, v p b⟫ with hM
  refine ⟨fun p => (M p).det, ?_, ?_, ?_⟩
  · intro p _
    have hent : ∀ a b, AnalyticAt ℝ (fun p => M p a b) p := by
      intro a b
      exact ((innerSL ℝ (v p₀ a)).analyticAt _).comp (analyticOnNhd_word hB (ws b) p (mem_univ p))
    simp only [Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun τ _ => ?_
    have hprod : AnalyticAt ℝ (fun p => ∏ a, M p (τ a) a) p :=
      Finset.analyticAt_fun_prod _ fun a _ => hent _ _
    exact analyticAt_const.fun_mul hprod
  · have : M p₀ = Matrix.gram ℝ (v p₀) := by
      ext a b; simp [hM, Matrix.gram]
    simp only [this]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli0
  · intro p hp
    have hli' : LinearIndependent ℝ (v p) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : (M p).mulVec c = 0 := by
        funext a
        have : (M p).mulVec c a = ⟪v p₀ a, ∑ b, c b • v p b⟫ := by
          simp [Matrix.mulVec, dotProduct, hM, inner_sum, inner_smul_right, mul_comm]
        rw [this, hc, inner_zero_right]; rfl
      have := Matrix.eq_zero_of_mulVec_eq_zero hp hmul
      exact fun j => congrFun this j
    have hle : Submodule.span ℝ (range (v p)) ≤ lieEval B p := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact (lieSpan_word _ (hws_ne a)).mem_lieEval _
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli'] at this
    rw [hcard]
    exact this

end

/-- **The generic value of `K` for a network with analytic activation**: for every parameter
`θ₀` there is an analytic function `g` on the parameter space with `g(θ₀) ≠ 0` such that
`K(θ) ≥ K(θ₀)` wherever `g(θ) ≠ 0`. -/
theorem Graph.exists_analytic_le_lieRank {V : Type*} [Fintype V] (G : Graph V) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (θ₀ : G.Param) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g univ ∧ g θ₀ ≠ 0 ∧
      ∀ θ, g θ ≠ 0 → (G.family σ ∅).lieRank θ₀ ≤ (G.family σ ∅).lieRank θ := by
  obtain ⟨g, hg, hg0, h⟩ := exists_analytic_le_lieDim (B := (G.family σ ∅).gens)
    (fun k => G.analyticOnNhd_field hσ k.1 k.2) θ₀
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  rw [Family.lieRank_eq, Family.lieRank_eq]
  exact h θ hθ

end ConservationLaws
