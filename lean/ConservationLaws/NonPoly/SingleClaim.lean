/-
The claim in the proof of Lemma `na-lem:single` (Appendix `sec:appendix-nolaw`,
sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), in a form without networks.

In the coordinates `(t, θ')` of the proof, `G_y` are vector fields which involve only `θ'`, and
`(∂_t + G_y) ψ = h_y(t)` for a smooth `ψ(t, θ')` and functions `h_y` of `t` alone. The claim:

  *the functions `∂_t^i (h_y - h_{y'})`, for all `i ≥ 0` and all `y, y'`, lie in one
  finite-dimensional space*,

namely, for fixed `θ'`, in the span of the functions `t ↦ ∂_{θ'_l} ψ(t, θ')`.

The proof is the paper's: `X_0 = G_y - G_{y'}`, `X_{i+1} = [G_{y'}, X_i]` (the bracket with
`∂_t + G_{y'}`, since the `X_i` do not depend on `t`), and `X_i ψ = ∂_t^i (h_y - h_{y'})` by
induction, because `X_i` annihilates functions of `t` and `∂_t` commutes with `X_i`.

* `NonPoly.exists_field_eq_iteratedDeriv`: for every `i` there is a smooth vector field `X_i`
  on the `θ'`-space with `dψ(0, X_i) = ∂_t^i (h - h')` on the domain;
* `NonPoly.iteratedDeriv_sub_mem_span`: hence, for fixed `θ'`, every `∂_t^i (h - h')` is a linear
  combination of the functions `t ↦ ∂_{e_l} ψ(t, θ')`, `e_l` a basis.
-/
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace NonPoly

open Set Filter VectorField
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative at `s = 0` of `s ↦ f(p + s v)`. -/
theorem hasDerivAt_line {F : ℝ × E → ℝ} {p v : ℝ × E} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F p v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hF' : HasFDerivAt F (fderiv ℝ F p) (p + (0 : ℝ) • v) := by
    simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℝ) hl

/-- **The claim in the proof of Lemma `na-lem:single`.** Let `ψ` be smooth on an open set
`D ⊆ ℝ × E`, and let `G, G'` be smooth vector fields on `E` with `(∂_t + G) ψ = h(t)` and
`(∂_t + G') ψ = h'(t)` on `D`. Then for every `i` there is a smooth vector field `X` on `E` with
`X ψ = ∂_t^i (h - h')` on `D`. -/
theorem exists_field_eq_iteratedDeriv {ψ : ℝ × E → ℝ} {D : Set (ℝ × E)} (hD : IsOpen D)
    (hψ : ContDiffOn ℝ ∞ ψ D) {G G' : E → E} (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G')
    {h h' : ℝ → ℝ} (hh : ∀ p ∈ D, fderiv ℝ ψ p (1, G p.2) = h p.1)
    (hh' : ∀ p ∈ D, fderiv ℝ ψ p (1, G' p.2) = h' p.1) (i : ℕ) :
    ∃ X : E → E, ContDiff ℝ ∞ X ∧ ∀ p ∈ D, fderiv ℝ ψ p (0, X p.2) = iteratedDeriv i (h - h') p.1 := by
  -- regularity of `ψ` and of its derivative on `D`
  have hψ1 : ∀ p ∈ D, ContDiffAt ℝ ∞ ψ p := fun p hp => hψ.contDiffAt (hD.mem_nhds hp)
  have hdψ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) D := hψ.fderiv_of_isOpen hD le_rfl
  have hdψd : ∀ p ∈ D, DifferentiableAt ℝ (fderiv ℝ ψ) p := fun p hp =>
    ((hdψ.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp))
  have hsymm : ∀ p ∈ D, ∀ v w : ℝ × E, fderiv ℝ (fderiv ℝ ψ) p v w = fderiv ℝ (fderiv ℝ ψ) p w v :=
    fun p hp v w => (((hψ1 p hp).of_le (by exact_mod_cast le_top :
      ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).isSymmSndFDerivAt (by simp)) v w
  -- the derivative of `p ↦ dψ(p) (a, Y(p.2))`
  have hderiv : ∀ (a : ℝ) {Y : E → E}, ContDiff ℝ ∞ Y → ∀ p ∈ D, ∀ v : ℝ × E,
      HasDerivAt (fun s : ℝ => fderiv ℝ ψ (p + s • v) (a, Y (p + s • v).2))
        (fderiv ℝ (fderiv ℝ ψ) p v (a, Y p.2) + fderiv ℝ ψ p (0, fderiv ℝ Y p.2 v.2)) 0 := by
    intro a Y hY p hp v
    have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
    have hg : HasFDerivAt (fun q : ℝ × E => ((a : ℝ), Y q.2))
        ((0 : ℝ × E →L[ℝ] ℝ).prod ((fderiv ℝ Y p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
      (hasFDerivAt_const a p).prodMk ((hYd p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    have hF : HasFDerivAt (fun q : ℝ × E => fderiv ℝ ψ q (a, Y q.2)) _ p :=
      (hdψd p hp).hasFDerivAt.clm_apply hg
    have := hasDerivAt_line (v := v) hF.differentiableAt
    rw [hF.fderiv] at this
    simpa [add_comm] using this
  induction i with
  | zero =>
    refine ⟨G - G', hG.sub hG', fun p hp => ?_⟩
    have e : ((0 : ℝ), (G - G') p.2) = ((1 : ℝ), G p.2) - (1, G' p.2) := by simp
    rw [iteratedDeriv_zero, e, map_sub, hh p hp, hh' p hp, Pi.sub_apply]
  | succ i ih =>
    obtain ⟨X, hX, hXeq⟩ := ih
    refine ⟨lieBracket ℝ G' X, hG'.lieBracket_vectorField hX (by simp), fun p hp => ?_⟩
    set K := iteratedDeriv i (h - h') with hK
    -- the derivative of `X ψ = K(t)` in the direction `(1, G')`
    have h1 := hderiv 0 hX p hp (1, G' p.2)
    have hev1 : (fun s : ℝ => fderiv ℝ ψ (p + s • ((1 : ℝ), G' p.2)) (0, X (p + s • ((1 : ℝ),
        G' p.2)).2)) =ᶠ[𝓝 0] fun s => K (p.1 + s) := by
      have hc : Continuous fun s : ℝ => p + s • ((1 : ℝ), G' p.2) := by fun_prop
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • ((1 : ℝ), G' p.2) ∈ D :=
        hc.continuousAt.eventually_mem (by simpa using hD.mem_nhds hp)
      filter_upwards [hmem] with s hs
      rw [hXeq _ hs]
      simp
    have hK1 : HasDerivAt (fun s => K (p.1 + s)) (fderiv ℝ (fderiv ℝ ψ) p (1, G' p.2) (0, X p.2)
        + fderiv ℝ ψ p (0, fderiv ℝ X p.2 (G' p.2))) 0 := h1.congr_of_eventuallyEq hev1.symm
    have hK2 : HasDerivAt K (fderiv ℝ (fderiv ℝ ψ) p (1, G' p.2) (0, X p.2)
        + fderiv ℝ ψ p (0, fderiv ℝ X p.2 (G' p.2))) p.1 := by
      have hK1' : HasDerivAt (fun s => K (p.1 + s)) (fderiv ℝ (fderiv ℝ ψ) p (1, G' p.2) (0, X p.2)
          + fderiv ℝ ψ p (0, fderiv ℝ X p.2 (G' p.2))) (p.1 - p.1) := by
        rw [sub_self]; exact hK1
      have := HasDerivAt.comp (h := fun u : ℝ => u - p.1) p.1 hK1' ((hasDerivAt_id' p.1).sub_const p.1)
      have e : ((fun s => K (p.1 + s)) ∘ fun u : ℝ => u - p.1) = K := by
        funext u; simp
      rw [e, mul_one] at this
      exact this
    -- the derivative of `(∂_t + G') ψ = h'(t)` in the direction `(0, X)`
    have h2 := hderiv 1 hG' p hp (0, X p.2)
    have hev2 : (fun s : ℝ => fderiv ℝ ψ (p + s • ((0 : ℝ), X p.2)) (1, G' (p + s • ((0 : ℝ),
        X p.2)).2)) =ᶠ[𝓝 0] fun _ => h' p.1 := by
      have hc : Continuous fun s : ℝ => p + s • ((0 : ℝ), X p.2) := by fun_prop
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), p + s • ((0 : ℝ), X p.2) ∈ D :=
        hc.continuousAt.eventually_mem (by simpa using hD.mem_nhds hp)
      filter_upwards [hmem] with s hs
      rw [hh' _ hs]
      simp
    have h0 : fderiv ℝ (fderiv ℝ ψ) p (0, X p.2) (1, G' p.2)
        + fderiv ℝ ψ p (0, fderiv ℝ G' p.2 (X p.2)) = 0 :=
      h2.unique ((hasDerivAt_const (0 : ℝ) (h' p.1)).congr_of_eventuallyEq hev2)
    rw [iteratedDeriv_succ, ← hK, hK2.deriv, hsymm p hp (1, G' p.2) (0, X p.2)]
    have e : ((0 : ℝ), lieBracket ℝ G' X p.2)
        = ((0 : ℝ), fderiv ℝ X p.2 (G' p.2)) - (0, fderiv ℝ G' p.2 (X p.2)) := by
      simp [lieBracket]
    rw [e, map_sub]
    linear_combination -h0

/-- **The claim, in the form of the paper**: for fixed `θ' = b`, every `∂_t^i (h - h')` is, on the
slice `{t : (t, b) ∈ D}`, a linear combination of the functions `t ↦ ∂_{e_l} ψ(t, b)`, where
`(e_l)` is a basis of `E`. These functions do not depend on `i`, `h`, `h'`. -/
theorem iteratedDeriv_sub_mem_span {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E)
    {ψ : ℝ × E → ℝ} {D : Set (ℝ × E)} (hD : IsOpen D)
    (hψ : ContDiffOn ℝ ∞ ψ D) {G G' : E → E} (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G')
    {h h' : ℝ → ℝ} (hh : ∀ p ∈ D, fderiv ℝ ψ p (1, G p.2) = h p.1)
    (hh' : ∀ p ∈ D, fderiv ℝ ψ p (1, G' p.2) = h' p.1) (i : ℕ) (b : E) :
    ∃ c : ι → ℝ, ∀ t : ℝ, (t, b) ∈ D →
      iteratedDeriv i (h - h') t = ∑ l, c l * fderiv ℝ ψ (t, b) (0, B l) := by
  obtain ⟨X, -, hX⟩ := exists_field_eq_iteratedDeriv hD hψ hG hG' hh hh' i
  refine ⟨fun l => B.repr (X b) l, fun t ht => ?_⟩
  rw [← hX (t, b) ht]
  conv_lhs => rw [← B.sum_repr (X b)]
  have e : ((0 : ℝ), ∑ l, B.repr (X b) l • B l) = ∑ l, B.repr (X b) l • ((0 : ℝ), B l) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]

end NonPoly

end ConservationLaws
