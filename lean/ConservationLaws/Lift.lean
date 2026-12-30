/-
Lifting ranks from the limit `ε = 0`.
Paper: Lemma `app-m-lem:lift` (sections/appendix/e-monomial-proof.tex), its abstract content.

Let `W ε k`, `k ∈ I`, be vector fields on `E` which depend on a parameter `ε ∈ Λ`, jointly
smoothly in `(ε, p)`. The paper argues with polynomials in `ε` and a non-vanishing minor. Here:

* `word_paramField`: treat `ε` as an extra coordinate in which no field moves; the word `w` in
  the fields `(0, W ε k)` on `Λ × E` is `(0, word (W ε) w)`. Hence the words are jointly smooth
  in `(ε, p)` (`contDiff_word_param`).
* `eventually_lieDim_le`: **the dimension of `ev_p Lie{W ε k}` is lower semicontinuous in
  `ε`**: `dim ev_p Lie{W ε₀ k} ≤ dim ev_p Lie{W ε k}` for all `ε` near `ε₀`.

The second half of the proof of Lemma `app-m-lem:lift` ("for `ε > 0` the fields `X̃_x` are the
fields `X_x` in other affine coordinates") is `lieDim_eq_of_equiv` in `FieldLemmas.lean`.
-/
import ConservationLaws.Rates

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff
open Set Module VectorField Filter

variable {Λ E : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : Type*}

/-- The fields `(0, W ε k)` on `Λ × E`: the parameter is an extra coordinate in which no field
moves. -/
def paramField (W : Λ → I → E → E) (k : I) : Λ × E → Λ × E := fun q => (0, W q.1 k q.2)

section

variable {W : Λ → I → E → E} (hW : ∀ k, ContDiff ℝ ∞ fun q : Λ × E => W q.1 k q.2)
include hW

theorem contDiff_paramField (k : I) : ContDiff ℝ ∞ (paramField W k) :=
  contDiff_const.prodMk (hW k)

theorem contDiff_param (ε : Λ) (k : I) : ContDiff ℝ ∞ (W ε k) :=
  (hW k).comp (contDiff_const.prodMk contDiff_id)

/-- The word `w` in the fields `(0, W ε k)` on `Λ × E` is `(0, word (W ε) w)`. -/
theorem word_paramField {w : List I} (hw : w ≠ []) (q : Λ × E) :
    word (paramField W) w q = (0, word (W q.1) w q.2) := by
  induction w generalizing q with
  | nil => exact absurd rfl hw
  | cons k w ih =>
    cases w with
    | nil => rfl
    | cons k' w =>
      have ih' := ih (by simp)
      set w₁ := k' :: w with hw₁
      have hQ : ContDiff ℝ ∞ fun q : Λ × E => (word (paramField W) w₁ q).2 :=
        contDiff_snd.comp (contDiff_word (contDiff_paramField hW) w₁)
      have hword : word (paramField W) w₁
          = fun q : Λ × E => ((fun _ : Λ => (0 : Λ)) q.1, (word (paramField W) w₁ q).2) := by
        funext q
        rw [ih' q]
      have hgen : paramField W k
          = fun q : Λ × E => ((fun _ : Λ => (0 : Λ)) q.1, W q.1 k q.2) := rfl
      rw [word_cons _ k (by simp [hw₁]), word_cons _ k (by simp [hw₁]), hword, hgen,
        lieBracket_prod (differentiable_const _) (differentiable_const _)
          (hW k).differentiable_top hQ.differentiable_top q]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [lieBracket_eq]
        have e1 : (fun b : E => word (W q.1) w₁ b)
            = fun b : E => (word (paramField W) w₁ (q.1, b)).2 := by
          funext b; rw [ih' (q.1, b)]
        have e2 : word (W q.1) w₁ q.2 = (word (paramField W) w₁ q).2 := by rw [ih' q]
        have e1' : word (W q.1) w₁ = fun b : E => (word (paramField W) w₁ (q.1, b)).2 := e1
        rw [e1', fderiv_comp_prodMk_left hQ.differentiable_top,
          fderiv_comp_prodMk_left (f := fun q : Λ × E => W q.1 k q.2) (hW k).differentiable_top]

/-- The words in the fields `W ε k` are jointly smooth in `(ε, p)`. -/
theorem contDiff_word_param (w : List I) :
    ContDiff ℝ ∞ fun q : Λ × E => word (W q.1) w q.2 := by
  cases w with
  | nil => exact contDiff_const
  | cons k w =>
    have h := contDiff_snd.comp (contDiff_word (contDiff_paramField hW) (k :: w))
    have e : (fun q : Λ × E => word (W q.1) (k :: w) q.2)
        = Prod.snd ∘ word (paramField W) (k :: w) := by
      funext q
      rw [Function.comp_apply, word_paramField hW (by simp) q]
    rw [e]
    exact h

/-- **Lemma `app-m-lem:lift`, first half: the dimension of `ev_p Lie{W ε k}` is lower
semicontinuous in the parameter** (and in the point). If the fields `W ε k` are jointly smooth
in `(ε, p)`, then `dim ev_{p₀} Lie{W ε₀ k} ≤ dim ev_p Lie{W ε k}` for all `(ε, p)` near
`(ε₀, p₀)`. -/
theorem eventually_lieDim_le' [FiniteDimensional ℝ E] (ε₀ : Λ) (p₀ : E) :
    ∀ᶠ q : Λ × E in 𝓝 (ε₀, p₀), lieDim (W ε₀) p₀ ≤ lieDim (W q.1) q.2 := by
  classical
  have hsm := contDiff_param hW
  obtain ⟨β, hβsub, hβspan, hβli⟩ :=
    exists_linearIndependent ℝ {v | ∃ w : List I, w ≠ [] ∧ word (W ε₀) w p₀ = v}
  have : Fintype β := hβli.setFinite.fintype
  choose ws hws_ne hws using fun a : β => hβsub a.2
  have hcard : lieDim (W ε₀) p₀ = Fintype.card β := by
    unfold lieDim
    rw [lieEval_eq_span_word (hsm ε₀), ← hβspan]
    have := finrank_span_eq_card hβli
    rwa [Subtype.range_coe] at this
  have hcont : ContinuousAt (fun q : Λ × E => fun a : β => word (W q.1) (ws a) q.2) (ε₀, p₀) :=
    continuousAt_pi.mpr fun a => (contDiff_word_param hW (ws a)).continuous.continuousAt
  have hli0 : LinearIndependent ℝ fun a : β => word (W ε₀) (ws a) p₀ := by
    have : (fun a : β => word (W ε₀) (ws a) p₀) = fun a : β => (a : E) := funext hws
    rw [this]; exact hβli
  filter_upwards [hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli0)] with q hq
  have hle : Submodule.span ℝ (range fun a : β => word (W q.1) (ws a) q.2)
      ≤ lieEval (W q.1) q.2 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact (lieSpan_word _ (hws_ne a)).mem_lieEval _
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hq] at this
  rw [hcard]
  exact this

/-- Lower semicontinuity in the parameter at a fixed point `p`. -/
theorem eventually_lieDim_le [FiniteDimensional ℝ E] (ε₀ : Λ) (p : E) :
    ∀ᶠ ε in 𝓝 ε₀, lieDim (W ε₀) p ≤ lieDim (W ε) p := by
  have h := eventually_lieDim_le' hW ε₀ p
  have hc : Tendsto (fun ε : Λ => (ε, p)) (𝓝 ε₀) (𝓝 (ε₀, p)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact hc.eventually h

end

end ConservationLaws
