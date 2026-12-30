/-
Theorem `app-bias-thm` for `h = 1`. A network `(d_0, d_1)` with biases computes the affine map
`x ↦ W_1 x + b_1`; it has no hidden neuron, so `S = 0`, and `K = D` at every parameter. Hence the
two cases of the theorem agree: `K = D - S = D`, and every conservation law on a preconnected open
set is constant.
-/
import ConservationLaws.Poly.Base
import ConservationLaws.NoLawC1
import ConservationLaws.MainText.Classification

namespace ConservationLaws.Appendix.PolyBThmOne

open Set Module
open scoped Classical

/-- A network with one layer of weights has no hidden neuron. -/
theorem card_hidden_eq_zero (d : Fin 2 → ℕ) (wb : Prop) :
    Fintype.card (layered d wb).Hidden = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun v => ?_⟩
  obtain ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ := v.2
  have h1 := (PolyBase.layer_one_of_adj ha).2
  have h2 := (PolyBase.layer_one_of_adj ht).1
  omega

/-- **Theorem `app-bias-thm`, the case `h = 1`.** Let `d = (d_0, d_1)` have positive widths, with
biases, and let `σ` be a polynomial of degree `r ≥ 2`. Then `S = 0`, `K = D - S = D` at every
parameter, and every conservation law on a preconnected open set is constant. -/
theorem thm_one (d : Fin 2 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (P : Polynomial ℝ) (_hP : 2 ≤ P.natDegree) :
    Fintype.card (layered d True).Hidden = 0 ∧
    (∀ θ, ((layered d True).family (fun z => P.eval z) ∅).lieRank θ
      = finrank ℝ (layered d True).Param - Fintype.card (layered d True).Hidden) ∧
    ∀ (U : Set (layered d True).Param) (H : (layered d True).Param → ℝ),
      IsPreconnected U → ((layered d True).family (fun z => P.eval z) ∅).IsLaw U H →
        ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := by
  have hK : ∀ θ, ((layered d True).family (fun z => P.eval z) ∅).lieRank θ
      = finrank ℝ (layered d True).Param :=
    PolyBase.lieRank_one_layer hd _ (Polynomial.differentiable P)
  refine ⟨card_hidden_eq_zero d True, fun θ => by rw [hK, card_hidden_eq_zero, Nat.sub_zero],
    fun U H hconn hL θ hθ θ' hθ' => ?_⟩
  exact (layered d True).eq_of_lieRank_eq_finrank_one (AnalyticOnNhd.eval_polynomial P) (hK 0)
    hL.isOpen hconn hL.contDiffOn (MainText.FC.orth_of_isLaw hL) hθ hθ'

end ConservationLaws.Appendix.PolyBThmOne
