/-
The tower of case (M) and the fully connected network on a graph.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Proposition
`app-m-prop:main`.

For widths `D : ℕ → ℕ` and `L : ℕ`, the network `(D 0, …, D L, D (L + 1))` with
`D (L + 1) = 1`, the activation `z ^ r` and no biases is described twice: by the readout of the
feature system `towerM D r L`, evaluated at truncated power series, and by the graph
`layered (layerWidths D L) False`, evaluated at real inputs.

* `paramEquiv`: the identification of the parameter spaces, by a bijection of the coordinates.
* `pre_out_eq`: at a real value `t` of `δ`, the readout evaluated at an input `x` is the output
  of the graph network at the real input `x(t)`.
* `field_paramEquiv`: hence the gradient of the readout evaluated at `δ = t` is the field of the
  graph network at `x(t)`.
* `lieDim_coeffFam_le_lieRank`: every coefficient field is a linear combination of fields of the
  graph network (`coeffFam_eq_sum`), so the Lie algebra of the coefficient fields has a value of
  dimension at most `K(θ)`.
* `layered.exists_le_lieRank_of_complete`: the rank condition `Complete` of the tower gives the
  lower bound `K(θ) ≥ D - S` for the graph network.
-/
import ConservationLaws.Unified.Interpolation
import ConservationLaws.Unified.Tower
import ConservationLaws.BottleneckLayered
import ConservationLaws.FieldLemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical

namespace Unified

open MvPolynomial Module
open scoped Classical RealInnerProductSpace Gradient ContDiff

/-! ### Counting the balances of the tower -/

/-- The tower has one balance for every hidden neuron: `D 1 + ⋯ + D ℓ`. -/
theorem card_κ_add_card_τ_towerM (D : ℕ → ℕ) (r : ℕ) :
    ∀ ℓ, Fintype.card (towerM D r ℓ).κ + Fintype.card (towerM D r ℓ).τ
      = ∑ i ∈ Finset.range ℓ, D (i + 1)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    show Fintype.card (inputSys (D 0)).κ + Fintype.card (inputSys (D 0)).τ = 0
    simp [Fintype.card_eq_zero]
  | ℓ + 1 => by
    rw [Finset.sum_range_succ, ← card_κ_add_card_τ_towerM D r ℓ]
    show Fintype.card ((towerM D r ℓ).κ ⊕ (towerM D r ℓ).τ) + Fintype.card (Fin (D (ℓ + 1))) = _
    rw [Fintype.card_sum, Fintype.card_fin]

/-! ### The graph -/

/-- The widths `(D 0, …, D (L + 1))` as an architecture. -/
abbrev layerWidths (D : ℕ → ℕ) (L : ℕ) : Fin (L + 1 + 1) → ℕ := fun ℓ => D ℓ

/-- The graph of the network `(D 0, …, D (L + 1))` without biases. -/
abbrev towerGraph (D : ℕ → ℕ) (L : ℕ) : Graph (LayeredVertex (layerWidths D L)) :=
  layered (layerWidths D L) False

variable (D : ℕ → ℕ) (L : ℕ)

/-- The edge of the graph carrying the weight with the index `s` of the tower: the entry
`(i, k)` of `W_{ℓ+1}` is the weight of the edge from the neuron `k` of the layer `ℓ` to the
neuron `i` of the layer `ℓ + 1`. -/
def towerEdge : ∀ ℓ, ℓ < L + 1 + 1 → towerIdx D ℓ →
    LayeredVertex (layerWidths D L) × LayeredVertex (layerWidths D L)
  | 0, _ => fun s => (s : Empty).elim
  | ℓ + 1, hℓ => Sum.elim (towerEdge ℓ (by omega)) fun q =>
      (⟨⟨ℓ, by omega⟩, q.2⟩, ⟨⟨ℓ + 1, hℓ⟩, q.1⟩)

variable {D L}

theorem towerEdge_inl {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1 + 1) (s : towerIdx D ℓ) :
    towerEdge D L (ℓ + 1) hℓ (Sum.inl s) = towerEdge D L ℓ (by omega) s := rfl

theorem towerEdge_inr {ℓ : ℕ} (hℓ : ℓ + 1 < L + 1 + 1) (q : Fin (D (ℓ + 1)) × Fin (D ℓ)) :
    towerEdge D L (ℓ + 1) hℓ (Sum.inr q) = (⟨⟨ℓ, by omega⟩, q.2⟩, ⟨⟨ℓ + 1, hℓ⟩, q.1⟩) := rfl

theorem towerEdge_adj : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1 + 1) (s : towerIdx D ℓ),
    ((towerEdge D L ℓ hℓ s).1.1 : ℕ) + 1 = (towerEdge D L ℓ hℓ s).2.1
  | 0, _, s => (s : Empty).elim
  | ℓ + 1, hℓ, s => by
    rcases s with s | q
    · exact towerEdge_adj ℓ _ s
    · rfl

theorem towerEdge_snd_le : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1 + 1) (s : towerIdx D ℓ),
    ((towerEdge D L ℓ hℓ s).2.1 : ℕ) ≤ ℓ
  | 0, _, s => (s : Empty).elim
  | ℓ + 1, hℓ, s => by
    rcases s with s | q
    · exact (towerEdge_snd_le ℓ _ s).trans (Nat.le_succ ℓ)
    · exact le_rfl

theorem towerEdge_injective : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1 + 1),
    Function.Injective (towerEdge D L ℓ hℓ)
  | 0, _, s, _, _ => (s : Empty).elim
  | ℓ + 1, hℓ, s, s', e => by
    rcases s with s | ⟨i, k⟩ <;> rcases s' with s' | ⟨i', k'⟩
    · exact congrArg Sum.inl (towerEdge_injective ℓ _ e)
    · have h1 := towerEdge_snd_le (D := D) (L := L) ℓ (by omega) s
      have h2 := congrArg (fun p => (p.2.1 : ℕ)) e
      simp only [towerEdge_inl, towerEdge_inr] at h2
      omega
    · have h1 := towerEdge_snd_le (D := D) (L := L) ℓ (by omega) s'
      have h2 := congrArg (fun p => (p.2.1 : ℕ)) e
      simp only [towerEdge_inl, towerEdge_inr] at h2
      omega
    · simp only [towerEdge_inr, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e
      rw [e.1, e.2]

/-- The index of the parameters of the readout of `towerM D r L` as an index of the parameters of
the graph network: the weights of the tower, and the output weights `w_k` on the edges from the
layer `L` to the output. -/
def paramIdx (h1 : D (L + 1) = 1) : towerIdx D L ⊕ Fin (D L) → (towerGraph D L).Index
  | Sum.inl s => Sum.inl ⟨towerEdge D L L (by omega) s, towerEdge_adj L _ s⟩
  | Sum.inr k => Sum.inl ⟨(⟨⟨L, by omega⟩, k⟩, ⟨⟨L + 1, by omega⟩, ⟨0, by
      show 0 < D (L + 1)
      omega⟩⟩), rfl⟩

theorem paramIdx_injective (h1 : D (L + 1) = 1) : Function.Injective (paramIdx (D := D) h1) := by
  rintro (s | k) (s' | k') e <;> simp only [paramIdx, Sum.inl.injEq] at e <;>
    have e' := congrArg Subtype.val e <;> simp only at e'
  · exact congrArg Sum.inl (towerEdge_injective L _ e')
  · have h1 := towerEdge_snd_le (D := D) (L := L) L (by omega) s
    have h2 := congrArg (fun p => (p.2.1 : ℕ)) e'
    simp only at h2
    omega
  · have h1 := towerEdge_snd_le (D := D) (L := L) L (by omega) s'
    have h2 := congrArg (fun p => (p.2.1 : ℕ)) e'
    simp only at h2
    omega
  · simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e'
    rw [e'.1]

theorem card_index_towerGraph (h1 : D (L + 1) = 1) :
    Fintype.card (towerGraph D L).Index = Fintype.card (towerIdx D L ⊕ Fin (D L)) := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ), layered.finrank_param, Fintype.card_sum,
    Fintype.card_fin, card_towerIdx]
  refine (Fin.sum_univ_eq_sum_range (fun i => D i * D (i + 1)) (L + 1)).trans ?_
  rw [Finset.sum_range_succ, h1, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The bijection of the coordinates. -/
noncomputable def idxEquiv (h1 : D (L + 1) = 1) :
    towerIdx D L ⊕ Fin (D L) ≃ (towerGraph D L).Index :=
  Equiv.ofBijective (paramIdx h1)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨paramIdx_injective h1, (card_index_towerGraph h1).symm⟩)

/-- **The identification of the parameter spaces**: a parameter of the readout of the tower is
the parameter of the graph network with the same weights. -/
noncomputable def paramEquiv (h1 : D (L + 1) = 1) :
    (towerIdx D L ⊕ Fin (D L) → ℝ) ≃L[ℝ] (towerGraph D L).Param :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (idxEquiv h1).symm).trans
    (WithLp.linearEquiv 2 ℝ ((towerGraph D L).Index → ℝ)).symm).toContinuousLinearEquiv

theorem paramEquiv_apply (h1 : D (L + 1) = 1) (θ : towerIdx D L ⊕ Fin (D L) → ℝ)
    (i : (towerGraph D L).Index) : paramEquiv h1 θ i = θ ((idxEquiv h1).symm i) := rfl

theorem paramEquiv_symm_apply (h1 : D (L + 1) = 1) (η : (towerGraph D L).Param)
    (s : towerIdx D L ⊕ Fin (D L)) : (paramEquiv h1).symm η s = η (idxEquiv h1 s) := by
  obtain ⟨θ, rfl⟩ := (paramEquiv h1).surjective η
  rw [ContinuousLinearEquiv.symm_apply_apply, paramEquiv_apply, Equiv.symm_apply_apply]

theorem inner_paramEquiv (h1 : D (L + 1) = 1) (θ : towerIdx D L ⊕ Fin (D L) → ℝ)
    (ξ : (towerGraph D L).Param) :
    ⟪paramEquiv h1 θ, ξ⟫ = ∑ s, θ s * (paramEquiv h1).symm ξ s := by
  rw [PiLp.inner_apply, ← (idxEquiv h1).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [paramEquiv_apply, Equiv.symm_apply_apply, paramEquiv_symm_apply]
  simp [mul_comm]

/-! ### The forward pass -/

theorem weight_eq_of_adj {V : Type*} [Fintype V] {G : Graph V} (η : G.Param) {a v : V}
    (h : G.adj a v) : Graph.weight η a v = η (Sum.inl ⟨(a, v), h⟩) :=
  dite_eq_left_of_eq_true (eq_true h)

/-- The weights of `W_1, …, W_ℓ` read off a parameter of the graph. -/
noncomputable def wts (η : (towerGraph D L).Param) (ℓ : ℕ) (hℓ : ℓ < L + 1 + 1) :
    towerIdx D ℓ → ℝ :=
  fun s => Graph.weight η (towerEdge D L ℓ hℓ s).1 (towerEdge D L ℓ hℓ s).2

/-- The real input `x(t)`: the entries of the input evaluated at `δ = t`. -/
noncomputable def realInput (x : Inputs (D 0)) (t : ℝ) : (towerGraph D L).Input → ℝ :=
  fun v => if h0 : (v.1.1 : ℕ) = 0 then (x.1 (Fin.cast (congrArg D h0) v.1.2)).eval t else 0

theorem PS.evalReal_map_C {ι : Type*} (θ : ι → ℝ) (t : ℝ) (p : Polynomial ℝ) :
    PS.evalReal θ t (Polynomial.map (C : ℝ →+* MvPolynomial ι ℝ) p) = p.eval t := by
  rw [PS.evalReal_apply, Polynomial.eval₂_map]
  have : (MvPolynomial.eval θ).comp (C : ℝ →+* MvPolynomial ι ℝ) = RingHom.id ℝ :=
    RingHom.ext fun a => eval_C a
  rw [this]
  rfl

/-- **The tower evaluated at `δ = t` is the graph network at the real input `x(t)`**: the
activation of the neuron `k` of the layer `ℓ`. -/
theorem act_eq_evalReal (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (r : ℕ) (η : (towerGraph D L).Param)
    (x : Inputs (D 0)) (t : ℝ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1 + 1) (k : Fin (D ℓ)),
      (towerGraph D L).act (fun z => z ^ r) η (realInput x t) ⟨⟨ℓ, hℓ⟩, k⟩
        = PS.evalReal (wts η ℓ hℓ) t ((towerM D r ℓ).a x k)
  | 0, hℓ, k => by
    rw [layered.act_layer_zero hpos _ _ _ _ rfl]
    show _ = PS.evalReal (wts η 0 hℓ) t
      (Polynomial.map (C : ℝ →+* MvPolynomial (towerIdx D 0) ℝ) (x.1 k))
    rw [PS.evalReal_map_C]
    simp [realInput]
  | ℓ + 1, hℓ, k => by
    rw [layered.act_layer_pos hpos _ _ _ _ (Nat.succ_pos ℓ),
      layered.pre_eq_layer _ _ _ (ℓ' := ⟨ℓ, by omega⟩) rfl,
      Graph.bias_of_not_biased η (fun h => h.1), add_zero]
    show _ = PS.evalReal (ι := towerIdx D ℓ ⊕ Fin (D (ℓ + 1)) × Fin (D ℓ)) (wts η (ℓ + 1) hℓ) t
      ((towerM D r ℓ).pre (D (ℓ + 1)) x k ^ r)
    rw [map_pow, FeatSys.pre, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, act_eq_evalReal hpos r η x t ℓ (by omega) j]
    exact congrArg₂ (· * ·)
      (PS.evalReal_var (ι := towerIdx D ℓ ⊕ Fin (D (ℓ + 1)) × Fin (D ℓ)) (wts η (ℓ + 1) hℓ) t
        (Sum.inr (k, j))).symm
      (PS.evalReal_lift (ι' := towerIdx D ℓ ⊕ Fin (D (ℓ + 1)) × Fin (D ℓ)) Sum.inl
        (wts η (ℓ + 1) hℓ) t ((towerM D r ℓ).a x j)).symm

/-- The output neuron. -/
def outV (h1 : D (L + 1) = 1) : LayeredVertex (layerWidths D L) :=
  ⟨⟨L + 1, by omega⟩, ⟨0, by show 0 < D (L + 1); omega⟩⟩

theorem wts_eq_symm (h1 : D (L + 1) = 1) (η : (towerGraph D L).Param) :
    wts η L (by omega) = (paramEquiv h1).symm η ∘ Sum.inl := by
  funext s
  rw [Function.comp_apply, paramEquiv_symm_apply]
  exact weight_eq_of_adj η (towerEdge_adj L _ s)

theorem weight_out_eq_symm (h1 : D (L + 1) = 1) (η : (towerGraph D L).Param) (k : Fin (D L)) :
    Graph.weight η (⟨⟨L, by omega⟩, k⟩ : LayeredVertex (layerWidths D L)) (outV h1)
      = (paramEquiv h1).symm η (Sum.inr k) := by
  rw [paramEquiv_symm_apply]
  exact weight_eq_of_adj (G := towerGraph D L) η (a := ⟨⟨L, by omega⟩, k⟩) (v := outV h1) rfl

/-- **The readout of the tower at `δ = t` is the output of the graph network at `x(t)`.** -/
theorem pre_out_eq (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (h1 : D (L + 1) = 1) (r : ℕ)
    (η : (towerGraph D L).Param) (x : Inputs (D 0)) (t : ℝ) :
    (towerGraph D L).pre (fun z => z ^ r) η (realInput x t) (outV h1)
      = MvPolynomial.eval ((paramEquiv h1).symm η) (((towerM D r L).readout x).eval (C t)) := by
  rw [PS.eval_eval_C, outV, layered.pre_eq_layer _ _ _ (ℓ' := ⟨L, by omega⟩) rfl,
    Graph.bias_of_not_biased η (fun h => h.1), add_zero, FeatSys.readout, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, PS.evalReal_var, PS.evalReal_lift, ← wts_eq_symm h1,
    ← act_eq_evalReal hpos r η x t L (by omega) k, ← weight_out_eq_symm h1]
  rfl

/-! ### The fields -/

/-- The gradient of `η ↦ Q(π η)` for a coordinate identification `π⁻¹ = Φ` which preserves the
inner product. -/
theorem gradient_eval_symm {σ ι' : Type*} [Fintype σ] [Fintype ι']
    (Φ : (σ → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι') (hΦ : ∀ θ ξ, ⟪Φ θ, ξ⟫ = ∑ s, θ s * Φ.symm ξ s)
    (Q : MvPolynomial σ ℝ) (θ : σ → ℝ) :
    ∇ (fun η => MvPolynomial.eval (Φ.symm η) Q) (Φ θ) = Φ (polyEval (fun s => pderiv s Q) θ) := by
  refine gradient_eq_of_forall_inner fun ξ => ?_
  have hd := (hasFDerivAt_eval Q (Φ.symm (Φ θ))).comp (Φ θ)
    (Φ.symm : EuclideanSpace ℝ ι' →L[ℝ] (σ → ℝ)).hasFDerivAt
  rw [show (fun η => MvPolynomial.eval (Φ.symm η) Q) = (fun y => MvPolynomial.eval y Q) ∘ Φ.symm
    from rfl, hd.fderiv, hΦ, ContinuousLinearMap.comp_apply, evalFDeriv_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [polyEval_apply, mul_comm]
  rfl

/-- The output of the graph network, as an output of the family. -/
def outO (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (h1 : D (L + 1) = 1) : (towerGraph D L).Output :=
  ⟨outV h1, (layered.isOutput_iff hpos (Nat.succ_pos L) _).2 rfl⟩

/-- **The field of the graph network at `x(t)` is the gradient of the readout at `δ = t`**,
transported by the identification of the parameter spaces. -/
theorem field_paramEquiv (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (h1 : D (L + 1) = 1) (r : ℕ)
    (x : Inputs (D 0)) (t : ℝ) (θ : towerIdx D L ⊕ Fin (D L) → ℝ) :
    ((towerGraph D L).family (fun z => z ^ r) ∅).field (paramEquiv h1 θ) (realInput x t)
        (outO hpos h1)
      = paramEquiv h1
          (polyEval (fun s => pderiv s (((towerM D r L).readout x).eval (C t))) θ) := by
  have e : (fun η => ((towerGraph D L).family (fun z => z ^ r) ∅).f η (realInput x t)
      (outO hpos h1)) = fun η => MvPolynomial.eval ((paramEquiv h1).symm η)
        (((towerM D r L).readout x).eval (C t)) :=
    funext fun η => pre_out_eq hpos h1 r η x t
  rw [Family.field, e]
  exact gradient_eval_symm _ (inner_paramEquiv h1) _ θ

/-- **The Lie algebra of the coefficient fields is no larger than that of the graph network**:
`dim ev_θ Lie{∇_θ (u_x)_j} ≤ K(θ)` at the corresponding parameter. -/
theorem lieDim_coeffFam_le_lieRank (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) (h1 : D (L + 1) = 1)
    (r N : ℕ) (θ : towerIdx D L ⊕ Fin (D L) → ℝ) :
    lieDim (coeffFam N (towerM D r L).readout) θ
      ≤ ((towerGraph D L).family (fun z => z ^ r) ∅).lieRank (paramEquiv h1 θ) := by
  set Φ := paramEquiv h1
  set F := (towerGraph D L).family (fun z => z ^ r) ∅
  set B := coeffFam N (towerM D r L).readout
  let B' : Inputs (D 0) × Fin N → (towerGraph D L).Param → (towerGraph D L).Param :=
    fun k η => Φ (B k (Φ.symm η))
  have hB : ∀ k, ContDiff ℝ ∞ (B k) := fun k => contDiff_polyEval _
  have hB' : ∀ k, ContDiff ℝ ∞ (B' k) := fun k =>
    Φ.contDiff.comp ((hB k).comp Φ.symm.contDiff)
  have hspan : ∀ k, LieSpan F.gens (B' k) := by
    intro k
    obtain ⟨M, t, a, hk⟩ := coeffFam_eq_sum N (towerM D r L).readout k
    have : B' k = ∑ s, a s • F.gens (realInput k.1 (t s), outO hpos h1) := by
      funext η
      simp only [B', B, hk, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have := field_paramEquiv hpos h1 r k.1 (t s) (Φ.symm η)
      rw [ContinuousLinearEquiv.apply_symm_apply] at this
      exact this.symm
    rw [this]
    exact LieSpan.sum _ Finset.univ_nonempty fun s _ => (LieSpan.gen _).smul (a s)
  have e := lieDim_eq_of_equiv Φ 0 hB hB' (fun k p => by simp [B']) θ
  rw [add_zero] at e
  rw [← e, Family.lieRank_eq]
  exact Submodule.finrank_mono (lieEval_mono hspan _)

/-! ### The lower bound -/

theorem card_hidden_towerGraph (hpos : ∀ ℓ, 0 < layerWidths D L ℓ) :
    Fintype.card (towerGraph D L).Hidden = ∑ i ∈ Finset.range L, D (i + 1) := by
  rw [layered.card_hidden hpos]
  refine (Fin.sum_univ_eq_sum_range (fun i => if 0 < i ∧ i < L + 1 then D i else 0)
    (L + 1 + 1)).trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [lt_self_iff_false, and_false, ite_false, add_zero, false_and]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [ite_eq_left_iff.2 fun h => absurd ⟨Nat.succ_pos i, by omega⟩ h]

/-- **The rank condition of the tower gives the lower bound for the graph network**, for the
widths `(D 0, …, D L, 1)`. -/
theorem exists_le_lieRank_of_complete {r L : ℕ} (D : ℕ → ℕ) (hpos : ∀ ℓ, 0 < layerWidths D L ℓ)
    (h1 : D (L + 1) = 1) {N : ℕ} (hc : (towerM D r L).Complete N) :
    ∃ θ : (towerGraph D L).Param,
      finrank ℝ (towerGraph D L).Param
        ≤ ((towerGraph D L).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (towerGraph D L).Hidden := by
  obtain ⟨θ, hθ⟩ := hc
  refine ⟨paramEquiv h1 θ, ?_⟩
  have h2 := lieDim_coeffFam_le_lieRank hpos h1 r N θ
  have h3 := card_κ_add_card_τ_towerM D r L
  rw [finrank_euclideanSpace, Fintype.card_congr (idxEquiv h1).symm, Fintype.card_sum,
    Fintype.card_fin, card_hidden_towerGraph hpos, ← h3]
  omega

end Unified

/-- **Proposition `app-m-prop:main` implies the lower bound `K(θ) ≥ D - S`** (case (M) of
`app-sec:cases`): if the coefficient fields of the network `(d_0, …, d_{h-1}, 1)` with the
activation `z ^ r`, evaluated at truncated power series, satisfy the rank condition, then the
real network `layered d False` has a parameter with `K(θ) + S ≥ D`. -/
theorem layered.exists_le_lieRank_of_complete {r h : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ) {N : ℕ}
    (hc : (Unified.towerM (fun i => if hi : i < h + 1 then d ⟨i, hi⟩ else 1) r (h - 1)).Complete
      N) :
    ∃ θ : (layered d False).Param,
      Module.finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 := ⟨h - 1, by omega⟩
  set D : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 then d ⟨i, hi⟩ else 1 with hD
  have e : d = Unified.layerWidths D L := funext fun ℓ => by
    show d ℓ = (if hi : (ℓ : ℕ) < L + 1 + 1 then d ⟨ℓ, hi⟩ else 1)
    rw [dite_eq_left_of_eq_true (eq_true ℓ.isLt)]
  have h1 : D (L + 1) = 1 := by
    show (if hi : L + 1 < L + 1 + 1 then d ⟨L + 1, hi⟩ else 1) = 1
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact hlast
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths D L ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have key : ∀ d' : Fin (L + 1 + 1) → ℕ, d' = Unified.layerWidths D L →
      ∃ θ : (layered d' False).Param,
        Module.finrank ℝ (layered d' False).Param
          ≤ ((layered d' False).family (fun z => z ^ r) ∅).lieRank θ
            + Fintype.card (layered d' False).Hidden := by
    rintro _ rfl
    exact Unified.exists_le_lieRank_of_complete D hpos' h1 hc
  exact key d e

end ConservationLaws
