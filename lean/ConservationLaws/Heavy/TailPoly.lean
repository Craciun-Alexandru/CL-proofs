/-
**The tail as a polynomial** (blueprint `polynomial-heavy` §3.4, §5.1): for the tail network
`H = layered (dt d) wb` (widths `(d_1, …, d_{h+1})`, with or without biases) and the polynomial
activation `σ = P`, the polynomial `F(Z; y) = H(σ(Z); y)` in the variables
`Z ∈ ℝ^{d_1}` and `y` = the tail parameters (`TY d wb = (layered (dt d) wb).Index`).

* `tailPoly hd P`: the polynomial `F`, and `tailPoly_eval`: its value is the tail output
  `pre σ ϑ (tin σ(Z)) oT`.
* `tailPoly_pderiv_y`: `∂F/∂y_l` evaluates to the tail gradient.
* `Jt_eq_eval`: `∂F/∂Z_i` evaluates to `Jt` of `Heavy/FastNZ.lean` (via the network
  `(1, d_1, …, d_{h+1})` at the input `1`, whose gradient at the first weights is `Jt`).
-/
import ConservationLaws.Poly.B2.NetPoly
import ConservationLaws.Heavy.FastNZ
import ConservationLaws.Heavy.PrimitiveData
import ConservationLaws.ForMathlib.PolyFieldEval

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial PolySplit PolyNet PolyRead PolyB2 Graph Finset
open scoped Classical

section generic

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The unit vector of an index (with the instances of `Backprop.lean`). -/
noncomputable def sI (i : G.Index) : G.Param := EuclideanSpace.single i 1

theorem field_apply_sI (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o : G.Output) (i : G.Index) :
    (G.family σ ∅).field θ x o i = fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x o) θ (sI i) :=
  Graph.field_apply σ θ x o i

theorem weight_sI_edge (e : G.Edge) (a v : V) :
    weight (sI (Sum.inl e : G.Index)) a v = if (a, v) = e.1 then 1 else 0 :=
  weight_single_edge e a v

theorem bias_sI_edge (e : G.Edge) (v : V) : bias (sI (Sum.inl e : G.Index)) v = 0 :=
  bias_single_edge e v

theorem sI_apply (i j : G.Index) : (sI i : G.Param) j = if j = i then 1 else 0 := by
  simp [sI, EuclideanSpace.single, Pi.single_apply]

end generic

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The tail parameter index `Y`. -/
abbrev TY (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := (layered (dt d) wb).Index

/-- The variables `(Z, y)` of the tail polynomial. -/
abbrev TV (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := Fin (dt d 0) ⊕ TY d wb

/-- The tail input `σ(Z)` as polynomials (zero at the vertices outside layer `0`). -/
noncomputable def tinSub (P : Polynomial ℝ) (u : (layered (dt d) wb).Input) :
    MvPolynomial (TV d wb) ℝ :=
  if h0 : u.1.1 = 0 then
    Polynomial.aeval (X (Sum.inl (Fin.cast (congrArg (dt d) h0) u.1.2)) : MvPolynomial (TV d wb) ℝ) P
  else 0

/-- **The tail polynomial** `F(Z; y) = H(σ(Z); y)`. -/
noncomputable def tailPoly (hd : ∀ ℓ, 0 < d ℓ) (P : Polynomial ℝ) : MvPolynomial (TV d wb) ℝ :=
  bind₁ (Sum.elim (tinSub P) fun i => X (Sum.inr i))
    (isPolyFn_pre (G := layered (dt d) wb) P (oT hd)).choose

/-- The coordinates `(Z, y)`. -/
def zy (Z : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) : TV d wb → ℝ :=
  Sum.elim Z fun i => ϑ i

theorem eval_aeval_X {τ : Type*} (x : τ → ℝ) (a : τ) (P : Polynomial ℝ) :
    eval x (Polynomial.aeval (X a : MvPolynomial τ ℝ) P) = P.eval (x a) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

variable (hd : ∀ ℓ, 0 < d ℓ) (P : Polynomial ℝ)

/-- **Evaluation of the tail polynomial**: `F(Z; ϑ) = H(σ(Z); ϑ)`. -/
theorem tailPoly_eval (Z : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    eval (zy Z ϑ) (tailPoly hd P) =
      (layered (dt d) wb).pre (σP P) ϑ (tin fun j => P.eval (Z j)) (oT hd) := by
  have hp := (isPolyFn_pre (G := layered (dt d) wb) P (oT hd)).choose_spec
    (tin fun j => P.eval (Z j), ϑ)
  refine Eq.trans ?_ hp.symm
  rw [tailPoly]
  show eval₂Hom (RingHom.id ℝ) (zy Z ϑ) (bind₁ _ _) = _
  rw [eval₂Hom_bind₁]
  refine congrArg (fun x => eval₂Hom (RingHom.id ℝ) x _) (funext fun i => ?_)
  rcases i with u | i
  · simp only [xθ, Sum.elim_inl, tinSub, tin]
    split_ifs with h0
    · exact eval_aeval_X (zy Z ϑ) _ P
    · simp
  · simp [xθ, zy]

/-! ### The gradient in `y` -/

variable (hh : 0 < h)

theorem hasDerivAt_eval_line {τ : Type*} [Fintype τ] (p : MvPolynomial τ ℝ) (x v : τ → ℝ) :
    HasDerivAt (fun s : ℝ => eval (x + s • v) p) (∑ j, v j * eval x (pderiv j p)) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have := (hasFDerivAt_eval p x).comp_hasDerivAt_of_eq 0 hl (by simp)
  rwa [evalFDeriv_apply] at this

/-- **`∂F/∂y_l` is the tail gradient** at the input `σ(Z)`. -/
theorem tailPoly_pderiv_y (Z : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) (l : TY d wb) :
    eval (zy Z ϑ) (pderiv (Sum.inr l) (tailPoly hd P)) =
      ((layered (dt d) wb).family (σP P) ∅).field ϑ (tin fun j => P.eval (Z j)) (outT hd hh) l := by
  set e : (layered (dt d) wb).Param := sI l
  have h1 := hasDerivAt_eval_line (tailPoly hd P) (zy Z ϑ) (Sum.elim 0 (Pi.single l (1 : ℝ)) : TV d wb → ℝ)
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Sum.elim_inr,
    Pi.single_apply] at h1
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)] at h1
  simp only [↓reduceIte, one_mul] at h1
  have e1 : (fun s : ℝ => eval (zy Z ϑ + s • (Sum.elim 0 (Pi.single l (1 : ℝ)) : TV d wb → ℝ)) (tailPoly hd P)) =
      fun s => (layered (dt d) wb).pre (σP P) (ϑ + s • e) (tin fun j => P.eval (Z j)) (oT hd) := by
    funext s
    rw [← tailPoly_eval]
    refine congrArg (fun x => eval x (tailPoly hd P)) (funext fun i => ?_)
    rcases i with i | i
    · simp [zy]
    · simp [zy, e, sI_apply, Pi.single_apply]
  rw [e1] at h1
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  have h2 : HasDerivAt
      (fun s : ℝ => (layered (dt d) wb).pre (σP P) (ϑ + s • e) (tin fun j => P.eval (Z j)) (oT hd))
      (fderiv ℝ (fun θ' => (layered (dt d) wb).pre (σP P) θ' (tin fun j => P.eval (Z j)) (oT hd))
        ϑ e) 0 := by
    have hl : HasDerivAt (fun s : ℝ => ϑ + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add ϑ
    exact (differentiableAt_pre' hσ ϑ _ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [h1.unique h2, field_apply_sI]
  rfl

/-! ### The gradient in `Z` -/

variable (hd0 : d 0 = 1)

/-- The first-layer edge `inp → (1, i)` of the network `(1, d_1, …)`. -/
def eI (i : Fin (dt d 0)) : (layered d wb).Edge :=
  ⟨(inp hd0, ι d ⟨0, i⟩), by simp [layered.adj_iff, inp, ι]⟩

theorem weight_inp (ξ : (layered d wb).Param) (i : Fin (dt d 0)) :
    weight ξ (inp hd0) (ι d ⟨0, i⟩) = ξ (Sum.inl (eI hd0 i)) := by
  unfold weight
  rw [dif_pos (show (layered d wb).adj (inp hd0) (ι d ⟨0, i⟩) from (eI hd0 i).2)]
  rfl

theorem wt_add_single (θ : (layered d wb).Param) (s : ℝ) (i : Fin (dt d 0)) :
    wt hd0 (θ + s • sI (Sum.inl (eI hd0 i))) = wt hd0 θ + s • Pi.single i 1 := by
  funext j
  simp only [wt, weight_add, weight_smul, weight_sI_edge, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp [eI]
  · have : ι d ⟨0, j⟩ ≠ ι d ⟨0, i⟩ := fun e => hji (ι0_eq_iff.mp e)
    simp [eI, hji, this]

theorem bt_add_single (θ : (layered d wb).Param) (s : ℝ) (i : Fin (dt d 0)) :
    bt (θ + s • sI (Sum.inl (eI hd0 i))) = bt θ := by
  funext j
  simp only [bt, bias_add, bias_smul, bias_sI_edge, mul_zero, add_zero]

include hd in
theorem tP_single (i : Fin (dt d 0)) :
    tP (sI (Sum.inl (eI hd0 i)) : (layered d wb).Param) = 0 := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_tP, weight_sI_edge, if_neg]
    · rw [← weightL_apply, map_zero]
    · intro e
      have := congrArg (fun p => p.1.1.val) e
      simp [eI, ι, inp] at this
  · rw [show bias (0 : (layered (dt d) wb).Param) v = 0 by rw [← biasL_apply, map_zero]]
    by_cases hv : v.1 = 0
    · refine bias_of_not_biased _ fun hb => ?_
      obtain ⟨a, ha⟩ := hb.2
      rw [hv] at ha; simp at ha
    · rw [bias_tP hd _ hv, bias_sI_edge]

include hd in
theorem tP_add_single (θ : (layered d wb).Param) (s : ℝ) (i : Fin (dt d 0)) :
    tP (θ + s • sI (Sum.inl (eI hd0 i))) = tP θ := by
  rw [← tPL_apply, map_add, map_smul]
  simp only [tPL_apply]
  rw [tP_single hd hd0, smul_zero, add_zero]

include hh in
/-- The network output at the input `1` is the tail polynomial at `Z = u¹ = w + b`. -/
theorem pre_out_eq (θ : (layered d wb).Param) :
    (layered d wb).pre (σP P) θ (xs 1) (ι d (oT hd)) =
      eval (zy (u1 hd0 θ 1) (tP θ)) (tailPoly hd P) := by
  rw [tailPoly_eval, (act_pre_ι hd (σP P) θ (xs 1) h (oT hd) rfl).2 (by omega), Aof_xs hd hd0]
  rfl

include hh hd0 in
/-- **`∂F/∂Z_i` is `Jt`** (the gradient of `Z ↦ H(σ(Z); ϑ)` used in `fast_chain`, `nz_chain`). -/
theorem Jt_eq_eval (Z : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) (i : Fin (dt d 0)) :
    Jt hd (σP P) ϑ Z i = eval (zy Z ϑ) (Jg (tailPoly hd P) i) := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  set θ : (layered d wb).Param := Φ hd0 Z (0, ϑ)
  have hu : u1 hd0 θ 1 = Z := by
    funext j
    simp only [u1, θ, wt_Φ, bt_eq_bfull, btY_Φ, bfull, mul_one]
    split_ifs <;> simp
  have hT : tP θ = ϑ := tP_Φ hd hd0 _ _
  set e : (layered d wb).Param := sI (Sum.inl (eI hd0 i))
  -- the polynomial side
  have h1 := hasDerivAt_eval_line (tailPoly hd P) (zy Z ϑ)
    (Sum.elim (Pi.single i (1 : ℝ)) 0 : TV d wb → ℝ)
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    sum_const_zero, add_zero, Pi.single_apply] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1
  simp only [↓reduceIte, one_mul] at h1
  -- the network side
  have e1 : (fun s : ℝ => eval (zy Z ϑ + s • (Sum.elim (Pi.single i (1 : ℝ)) 0 : TV d wb → ℝ)) (tailPoly hd P)) =
      fun s => (layered d wb).pre (σP P) (θ + s • e) (xs 1) (ι d (oT hd)) := by
    funext s
    rw [pre_out_eq hd P hh hd0, tP_add_single hd hd0, hT]
    refine congrArg (fun x => eval x (tailPoly hd P)) (funext fun v => ?_)
    rcases v with j | j
    · simp only [zy, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u1, e,
        wt_add_single hd0, bt_add_single hd0]
      rw [← hu]
      simp [u1]
      ring
    · simp [zy]
  rw [e1] at h1
  have h2 : HasDerivAt (fun s : ℝ => (layered d wb).pre (σP P) (θ + s • e) (xs 1) (ι d (oT hd)))
      (fderiv ℝ (fun θ' => (layered d wb).pre (σP P) θ' (xs 1) (ι d (oT hd))) θ e) 0 := by
    have hl : HasDerivAt (fun s : ℝ => θ + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    exact (differentiableAt_pre' hσ θ _ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h3 : fderiv ℝ (fun θ' => (layered d wb).pre (σP P) θ' (xs 1) (ι d (oT hd))) θ e =
      Jt hd (σP P) ϑ Z i := by
    calc fderiv ℝ (fun θ' => (layered d wb).pre (σP P) θ' (xs 1) (ι d (oT hd))) θ e
        = ((layered d wb).family (σP P) ∅).field θ (xs 1) (outF hd hh) (Sum.inl (eI hd0 i)) :=
          (field_apply_sI (σP P) θ (xs 1) (outF hd hh) (Sum.inl (eI hd0 i))).symm
      _ = wt hd0 (((layered d wb).family (σP P) ∅).field θ (xs 1) (outF hd hh)) i :=
          (weight_inp hd0 _ i).symm
      _ = 1 * gf hd (σP P) (u1 hd0 θ 1) (tP θ) i := congrFun (wt_field hd hd0 hh hσ θ 1) i
      _ = Jt hd (σP P) ϑ Z i := by rw [hu, hT, one_mul]; rfl
  rw [Jg, h1.unique h2, h3]

end Heavy

end ConservationLaws
