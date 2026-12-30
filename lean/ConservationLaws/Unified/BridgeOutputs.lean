/-
The tower of case (M) and the fully connected network on a graph, with several outputs.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Proposition
`app-m-prop:main`, Theorem `app-m-thm:ext`.

For widths `D : ℕ → ℕ` and `L : ℕ`, the network `(D 0, …, D L, D (L + 1))` with the activation
`z ^ r` in the hidden layers and no biases has the `D (L + 1)` outputs
`(towerM D r L).pre (D (L + 1)) x i`, on the parameters `towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)`
(the weight matrices `W_1, …, W_{L+1}`). This file compares them with the graph network
`layered (layerWidths D L) False`, as `Unified/Bridge.lean` does for one output.

* `paramEquiv'`: the identification of the parameter spaces, by a bijection of the coordinates.
* `pre_out_eq'`: at a real value `t` of `δ`, the output `i` evaluated at an input `x` is the
  output `i` of the graph network at the real input `x(t)`.
* `field_paramEquiv'`: hence the gradient of the output `i` evaluated at `δ = t` is the field of
  the graph network at `x(t)` and the output `i`.
* `lieDim_coeffFam_pre_le_lieRank`: the Lie algebra of the coefficient fields of all outputs has a
  value of dimension at most `K(θ)`.
* `layered.exists_le_lieRank_of_pre`: the rank condition for the coefficient fields gives the
  lower bound `K(θ) ≥ D - S` for the graph network.
-/
import ConservationLaws.Unified.Bridge

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical

namespace Unified

open MvPolynomial Module
open scoped Classical RealInnerProductSpace Gradient ContDiff

variable {D : ℕ → ℕ} {L : ℕ}

/-! ### The parameters -/

/-- The index of the weights `W_1, …, W_{L+1}` as an index of the parameters of the graph
network: the entry `(i, k)` of `W_{ℓ+1}` is the weight of the edge from the neuron `k` of the
layer `ℓ` to the neuron `i` of the layer `ℓ + 1`. -/
def paramIdx' (s : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)) : (towerGraph D L).Index :=
  Sum.inl ⟨towerEdge D L (L + 1) (by omega) s, towerEdge_adj (L + 1) _ s⟩

theorem paramIdx'_injective : Function.Injective (paramIdx' (D := D) (L := L)) := by
  intro s s' e
  simp only [paramIdx', Sum.inl.injEq] at e
  exact towerEdge_injective (L + 1) _ (congrArg Subtype.val e)

theorem card_index_towerGraph' :
    Fintype.card (towerGraph D L).Index
      = Fintype.card (towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)) := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ), layered.finrank_param, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_towerIdx]
  refine (Fin.sum_univ_eq_sum_range (fun i => D i * D (i + 1)) (L + 1)).trans ?_
  rw [Finset.sum_range_succ, mul_comm (D L)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The bijection of the coordinates. -/
noncomputable def idxEquiv' :
    towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) ≃ (towerGraph D L).Index :=
  Equiv.ofBijective paramIdx'
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨paramIdx'_injective, card_index_towerGraph'.symm⟩)

/-- **The identification of the parameter spaces**: a parameter `(W_1, …, W_{L+1})` is the
parameter of the graph network with the same weights. -/
noncomputable def paramEquiv' :
    (towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ) ≃L[ℝ] (towerGraph D L).Param :=
  ((LinearEquiv.funCongrLeft ℝ ℝ idxEquiv'.symm).trans
    (WithLp.linearEquiv 2 ℝ ((towerGraph D L).Index → ℝ)).symm).toContinuousLinearEquiv

theorem paramEquiv'_apply (θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ)
    (i : (towerGraph D L).Index) : paramEquiv' θ i = θ (idxEquiv'.symm i) := rfl

theorem paramEquiv'_symm_apply (η : (towerGraph D L).Param)
    (s : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)) :
    paramEquiv'.symm η s = η (idxEquiv' s) := by
  obtain ⟨θ, rfl⟩ := paramEquiv'.surjective η
  rw [ContinuousLinearEquiv.symm_apply_apply, paramEquiv'_apply, Equiv.symm_apply_apply]

theorem inner_paramEquiv' (θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ)
    (ξ : (towerGraph D L).Param) :
    ⟪paramEquiv' θ, ξ⟫ = ∑ s, θ s * paramEquiv'.symm ξ s := by
  rw [PiLp.inner_apply, ← idxEquiv'.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [paramEquiv'_apply, Equiv.symm_apply_apply, paramEquiv'_symm_apply]
  simp [mul_comm]

/-! ### The outputs -/

theorem wts_eq_symm' (η : (towerGraph D L).Param) :
    wts η (L + 1) (by omega) = paramEquiv'.symm η := by
  funext s
  exact (weight_eq_of_adj η (towerEdge_adj (L + 1) _ s)).trans (paramEquiv'_symm_apply η s).symm

/-- The output neuron `i`. -/
def outV' (i : Fin (D (L + 1))) : LayeredVertex (layerWidths D L) :=
  ⟨⟨L + 1, by omega⟩, i⟩

/-- **The output `i` of the tower at `δ = t` is the output `i` of the graph network at `x(t)`.** -/
theorem pre_out_eq' (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (r : ℕ) (η : (towerGraph D L).Param)
    (x : Inputs (D 0)) (t : ℝ) (i : Fin (D (L + 1))) :
    (towerGraph D L).pre (fun z => z ^ r) η (realInput x t) (outV' i)
      = MvPolynomial.eval (paramEquiv'.symm η)
          (((towerM D r L).pre (D (L + 1)) x i).eval (C t)) := by
  rw [PS.eval_eval_C, ← wts_eq_symm', outV',
    layered.pre_eq_layer _ _ _ (ℓ' := ⟨L, by omega⟩) rfl,
    Graph.bias_of_not_biased η (fun h => h.1), add_zero, FeatSys.pre, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, act_eq_evalReal hpos r η x t L (by omega) j]
  exact congrArg₂ (· * ·)
    (PS.evalReal_var (ι := towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)) (wts η (L + 1) (by omega))
      t (Sum.inr (i, j))).symm
    (PS.evalReal_lift (ι' := towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L)) Sum.inl
      (wts η (L + 1) (by omega)) t ((towerM D r L).a x j)).symm

/-- The output `i` of the graph network, as an output of the family. -/
def outO' (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (i : Fin (D (L + 1))) : (towerGraph D L).Output :=
  ⟨outV' i, (layered.isOutput_iff hpos (Nat.succ_pos L) _).2 rfl⟩

/-- **The field of the graph network at `x(t)` and the output `i` is the gradient of the output
`i` of the tower at `δ = t`**, transported by the identification of the parameter spaces. -/
theorem field_paramEquiv' (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (r : ℕ) (x : Inputs (D 0)) (t : ℝ)
    (i : Fin (D (L + 1))) (θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ) :
    ((towerGraph D L).family (fun z => z ^ r) ∅).field (paramEquiv' θ) (realInput x t)
        (outO' hpos i)
      = paramEquiv'
          (polyEval (fun s => pderiv s (((towerM D r L).pre (D (L + 1)) x i).eval (C t))) θ) := by
  have e : (fun η => ((towerGraph D L).family (fun z => z ^ r) ∅).f η (realInput x t)
      (outO' hpos i)) = fun η => MvPolynomial.eval (paramEquiv'.symm η)
        (((towerM D r L).pre (D (L + 1)) x i).eval (C t)) :=
    funext fun η => pre_out_eq' hpos r η x t i
  rw [Family.field, e]
  exact gradient_eval_symm _ inner_paramEquiv' _ θ

/-- **The Lie algebra of the coefficient fields of all outputs is no larger than that of the graph
network**: `dim ev_θ Lie{∇_θ (u_{x,i})_j} ≤ K(θ)` at the corresponding parameter
(`app-m-thm:ext`). -/
theorem lieDim_coeffFam_pre_le_lieRank (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (r N : ℕ)
    (θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ) :
    lieDim (coeffFam N fun k : Inputs (D 0) × Fin (D (L + 1)) =>
        (towerM D r L).pre (D (L + 1)) k.1 k.2) θ
      ≤ ((towerGraph D L).family (fun z => z ^ r) ∅).lieRank (paramEquiv' θ) := by
  set Φ := (paramEquiv' : (towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ) ≃L[ℝ] _)
  set F := (towerGraph D L).family (fun z => z ^ r) ∅
  set g := fun k : Inputs (D 0) × Fin (D (L + 1)) => (towerM D r L).pre (D (L + 1)) k.1 k.2
  set B := coeffFam N g
  let B' : (Inputs (D 0) × Fin (D (L + 1))) × Fin N → (towerGraph D L).Param →
      (towerGraph D L).Param :=
    fun k η => Φ (B k (Φ.symm η))
  have hB : ∀ k, ContDiff ℝ ∞ (B k) := fun k => contDiff_polyEval _
  have hB' : ∀ k, ContDiff ℝ ∞ (B' k) := fun k =>
    Φ.contDiff.comp ((hB k).comp Φ.symm.contDiff)
  have hspan : ∀ k, LieSpan F.gens (B' k) := by
    intro k
    obtain ⟨M, t, a, hk⟩ := coeffFam_eq_sum N g k
    have : B' k = ∑ s, a s • F.gens (realInput k.1.1 (t s), outO' hpos k.1.2) := by
      funext η
      simp only [B', B, hk, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have := field_paramEquiv' hpos r k.1.1 (t s) k.1.2 (Φ.symm η)
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      exact this.symm
    rw [this]
    exact LieSpan.sum _ Finset.univ_nonempty fun s _ => (LieSpan.gen _).smul (a s)
  have e := lieDim_eq_of_equiv Φ 0 hB hB' (fun k p => by simp [B']) θ
  rw [add_zero] at e
  rw [← e, Family.lieRank_eq]
  exact Submodule.finrank_mono (lieEval_mono hspan _)

/-! ### The lower bound -/

/-- **The rank condition for the coefficient fields of all outputs gives the lower bound for the
graph network**, for the widths `(D 0, …, D L, D (L + 1))` (`app-m-thm:ext`). -/
theorem exists_le_lieRank_of_pre {r L : ℕ} (D : ℕ → ℕ) (hpos : ∀ ℓ, 0 < layerWidths D L ℓ)
    {N : ℕ}
    (hc : ∃ θ : towerIdx D L ⊕ Fin (D (L + 1)) × Fin (D L) → ℝ,
      Fintype.card (towerIdx D L) + D (L + 1) * D L ≤
        lieDim (coeffFam N fun k : Inputs (D 0) × Fin (D (L + 1)) =>
          (towerM D r L).pre (D (L + 1)) k.1 k.2) θ
        + Fintype.card (towerM D r L).κ + Fintype.card (towerM D r L).τ) :
    ∃ θ : (towerGraph D L).Param,
      finrank ℝ (towerGraph D L).Param
        ≤ ((towerGraph D L).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (towerGraph D L).Hidden := by
  obtain ⟨θ, hθ⟩ := hc
  refine ⟨paramEquiv' θ, ?_⟩
  have h2 := lieDim_coeffFam_pre_le_lieRank hpos r N θ
  have h3 := card_κ_add_card_τ_towerM D r L
  rw [finrank_euclideanSpace, card_index_towerGraph', Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, card_hidden_towerGraph hpos, ← h3]
  omega

end Unified

/-- **The rank condition for the coefficient fields implies the lower bound `K(θ) ≥ D - S`**
(case (M) of `app-sec:cases`, several outputs, `app-m-thm:ext`): if the coefficient fields of the
outputs of the network `(d_0, …, d_h)` with the activation `z ^ r` in the hidden layers, evaluated
at truncated power series, satisfy the rank condition, then the real network `layered d False`
has a parameter with `K(θ) + S ≥ D`. -/
theorem layered.exists_le_lieRank_of_pre {r h : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) {N : ℕ}
    (hc : ∃ θ : Unified.towerIdx (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1)
        ⊕ Fin ((fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1 + 1))
          × Fin ((fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1)) → ℝ,
      Fintype.card (Unified.towerIdx (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1))
          + (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1 + 1)
            * (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1) ≤
        lieDim (Unified.coeffFam N fun k : Unified.Inputs
            ((fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) 0)
              × Fin ((fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1 + 1)) =>
          (Unified.towerM (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) r (h - 1)).pre
            ((fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) (h - 1 + 1)) k.1 k.2) θ
        + Fintype.card
            (Unified.towerM (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) r (h - 1)).κ
        + Fintype.card
            (Unified.towerM (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) r (h - 1)).τ) :
    ∃ θ : (layered d False).Param,
      Module.finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 := ⟨h - 1, by omega⟩
  set D : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 then d ⟨i, hi⟩ else 1 with hD
  have e : d = Unified.layerWidths D L := funext fun ℓ => by
    show d ℓ = (if hi : (ℓ : ℕ) < L + 1 + 1 then d ⟨ℓ, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true ℓ.isLt)]
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths D L ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have key : ∀ d' : Fin (L + 1 + 1) → ℕ, d' = Unified.layerWidths D L →
      ∃ θ : (layered d' False).Param,
        Module.finrank ℝ (layered d' False).Param
          ≤ ((layered d' False).family (fun z => z ^ r) ∅).lieRank θ
            + Fintype.card (layered d' False).Hidden := by
    rintro _ rfl
    exact Unified.exists_le_lieRank_of_pre D hpos' hc
  exact key d e

end ConservationLaws
