/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Lift.ThinLie
import ConservationLaws.Poly.ThinPow
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Step

/-!
# One neuron in the first hidden layer, no biases (the thin step)

The network `(1, 1, d_2, …, d_h, 1)` without biases is the tail `(1, d_2, …, d_h, 1)` (also
without biases) preceded by one scalar weight `v`. In the coordinates `(ϑ, v)` (`ϑ` the tail
parameter, `v` the first weight) the gradient at the input `x` is

  `X_x(ϑ, v) = (B_{vx}(ϑ), φ_{vx}(ϑ) / v)`,

with `B_z(ϑ) = ∇_ϑ G(σ(z); ϑ)` the tail gradient at the tail input `A = σ(z)` and
`φ_z(ϑ) = z σ'(z) G'(σ(z); ϑ)` (`G' = ∂G/∂A`). This is the situation of `ThinLie`: the step
"if the tail has full rank, so has the network" reduces (`ThinLie.exists_lieDim_eq`) to

* the base `{B_z}` has full rank: this is the full rank of the tail, since the tail gradient is
  polynomial in `A` and `σ` takes infinitely many values (Lagrange interpolation,
  `lieSpan_of_nodes`);
* no relation `δ(B_z(ϑ)) = m φ_z(ϑ)` (all `z`) with `m ≠ 0`, on an open set of tails.

The second point depends on the activation. For `σ(z) = a z^n + c` (`a c ≠ 0`, `n ≥ 2`) and a
tail of depth at least two it is Lemma N(G) (`ThinPow.lemma_NG`): `z σ'(z) = n (σ(z) − c)`,
the left side is a polynomial in `A^n` and `G'(A)` is `A^{n−1}` times a polynomial in `A^n`.

Main results:
* `PolyThin.thin_of_Rd`: the step for a polynomial activation, with the relation condition as a
  hypothesis on an open set;
* `PolyThin.onePower_thin` (**Theorem C-thin**, blueprint `polynomial-heavy` §6.1, "One
  neuron, no column: `FR_h(1, 0)`").
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyThin

open PolySplit PolyNet PolyRead PolyStep PolyLine Graph Finset Module Polynomial Set
open scoped Classical ContDiff Topology Matrix

/-! ### Lagrange interpolation in a Lie span -/

section lagrange

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lagrange interpolation in a Lie span.** If `t ↦ P_t` is a polynomial curve of fields of
degree at most `N` and `N + 1` of its values at distinct nodes lie in the Lie span of `{B_k}`,
then all its values do. -/
theorem lieSpan_of_nodes {B : I → E → E} {P : ℝ → E → E} {N : ℕ} {c : Fin (N + 1) → E → E}
    (hP : ∀ t, P t = ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k) {s : Fin (N + 1) → ℝ}
    (hs : Function.Injective s) (hB : ∀ i, LieSpan B (P (s i))) (t : ℝ) : LieSpan B (P t) := by
  set V := Matrix.vandermonde s
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hs)
  have hc : ∀ k, c k = ∑ i, V⁻¹ k i • P (s i) := by
    intro k
    simp only [hP, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ k' : Fin (N + 1), ∑ i : Fin (N + 1), (V⁻¹ k i * s i ^ (k' : ℕ)) • c k'
        = ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) k k') • c k' := by
      intro k'
      rw [← Finset.sum_smul, ← Matrix.nonsing_inv_mul V hV, Matrix.mul_apply]
      rfl
    simp only [this, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hP t]
  refine LieSpan.sum _ Finset.univ_nonempty fun k _ => ?_
  rw [hc k]
  exact (LieSpan.sum _ Finset.univ_nonempty fun i _ => (hB i).smul _).smul _

/-- Version with the nodes in an infinite set. -/
theorem lieSpan_of_infinite {B : I → E → E} {P : ℝ → E → E} {N : ℕ} {c : Fin (N + 1) → E → E}
    (hP : ∀ t, P t = ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k) {S : Set ℝ} (hS : S.Infinite)
    (hB : ∀ A ∈ S, LieSpan B (P A)) (t : ℝ) : LieSpan B (P t) := by
  let e := hS.natEmbedding
  refine lieSpan_of_nodes hP (s := fun i => (e i).1) (fun i j hij => ?_) (fun i => hB _ (e i).2) t
  exact Fin.ext (e.injective (Subtype.ext hij))

end lagrange

/-! ### The coordinates `(ϑ, v)` -/

section coords

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hd1 : d 1 = 1)

/-- The tail parameter space. -/
abbrev Tt (d : Fin (h + 2) → ℕ) : Type := (layered (dt d) False).Param

include hd1 in
theorem dt_zero : dt d 0 = 1 := by
  simp only [dt, Fin.succ_zero_eq_one]; exact hd1

include hd1 in
/-- The unique first hidden neuron. -/
def i0 : Fin (dt d 0) := ⟨0, by rw [dt_zero hd1]; omega⟩

include hd1 in
theorem eq_i0 (i : Fin (dt d 0)) : i = i0 hd1 :=
  Fin.ext (by have := i.isLt; have h1 := dt_zero hd1; simp [i0]; omega)

/-- `θ ↦ (ϑ, v)`, as a continuous linear map. -/
noncomputable def πL : (layered d False).Param →L[ℝ] Tt d × ℝ :=
  (tPL (d := d) (wb := False)).prod ((ContinuousLinearMap.proj (i0 hd1)).comp (wtL hd0))

/-- `(ϑ, v) ↦ θ`, as a continuous linear map. -/
noncomputable def ψL : Tt d × ℝ →L[ℝ] (layered d False).Param :=
  (ΦL (wb := False) hd0).comp
    ((ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ (Tt d) ℝ).prod
      ((0 : Tt d × ℝ →L[ℝ] (FB d False → ℝ)).prod (ContinuousLinearMap.fst ℝ (Tt d) ℝ)))

theorem ψL_apply (p : Tt d × ℝ) : ψL hd0 p = Φ hd0 (fun _ => p.2) (0, p.1) := by
  simp [ψL, ΦL_apply]

theorem πL_apply (θ : (layered d False).Param) : πL hd0 hd1 θ = (tP θ, wt hd0 θ (i0 hd1)) := rfl

theorem btY_eq_zero (θ : (layered d False).Param) : btY θ = 0 := funext fun r => r.2.elim

include hd in
theorem ψL_πL (θ : (layered d False).Param) : ψL hd0 (πL hd0 hd1 θ) = θ := by
  rw [ψL_apply, πL_apply]
  conv_rhs => rw [← Φ_coords hd hd0 θ]
  rw [btY_eq_zero]
  congr 1
  funext j
  rw [eq_i0 hd1 j]

include hd in
theorem πL_ψL (p : Tt d × ℝ) : πL hd0 hd1 (ψL hd0 p) = p := by
  rw [ψL_apply, πL_apply, tP_Φ hd hd0, wt_Φ]

/-- **The coordinates `θ ↦ (ϑ, v)`**: the tail parameter and the first weight. -/
noncomputable def π : (layered d False).Param ≃L[ℝ] Tt d × ℝ :=
  ContinuousLinearEquiv.equivOfInverse (πL hd0 hd1) (ψL hd0) (ψL_πL hd hd0 hd1) (πL_ψL hd hd0 hd1)

theorem π_apply (θ : (layered d False).Param) : π hd hd0 hd1 θ = (tP θ, wt hd0 θ (i0 hd1)) := rfl

theorem π_symm_apply (p : Tt d × ℝ) : (π hd hd0 hd1).symm p = Φ hd0 (fun _ => p.2) (0, p.1) :=
  ψL_apply hd0 p

variable (hh : 0 < h) (P : ℝ[X])

/-- The gradient at the input `x`, in the coordinates `(ϑ, v)`. -/
noncomputable def X (x : ℝ) (q : Tt d × ℝ) : Tt d × ℝ :=
  π hd hd0 hd1 (F hd hh (σP P) ((π hd hd0 hd1).symm q) x)

/-- The base fields: the tail gradient at the tail input `σ(z)`. -/
noncomputable def B (z : ℝ) (ϑ : Tt d) : Tt d := tfield hd hh (σP P) (fun _ => z) ϑ

/-- The forcing: `φ_z(ϑ) = z σ'(z) G'(σ(z); ϑ)`. -/
noncomputable def φ (z : ℝ) (ϑ : Tt d) : ℝ := z * gf hd (σP P) (fun _ => z) ϑ (i0 hd1)

theorem X_apply (x : ℝ) (ϑ : Tt d) (v : ℝ) :
    X hd hd0 hd1 hh P x (ϑ, v)
      = (B hd hh P (v * x) ϑ, x * gf hd (σP P) (fun _ => v * x) ϑ (i0 hd1)) := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  set θ := (π hd hd0 hd1).symm (ϑ, v)
  have hθ : θ = Φ hd0 (fun _ => v) (0, ϑ) := π_symm_apply hd hd0 hd1 _
  have hT : tP θ = ϑ := by rw [hθ, tP_Φ hd hd0]
  have hu : u1 hd0 θ x = fun _ => v * x := by
    funext i
    rw [u1, bt_eq_bfull, hθ, wt_Φ, btY_Φ]
    simp [bfull, mul_comm]
  rw [X, π_apply, F, tP_field hd hd0 hh hσ, wt_field hd hd0 hh hσ, hu, hT]
  rfl

theorem X_one (z : ℝ) (ϑ : Tt d) :
    X hd hd0 hd1 hh P z (ϑ, 1) = (B hd hh P z ϑ, φ hd hd1 P z ϑ) := by
  rw [X_apply]; simp only [one_mul]; rfl

theorem X_rel (x : ℝ) (q : Tt d × ℝ) (hq : q.2 ≠ 0) :
    X hd hd0 hd1 hh P x q
      = (B hd hh P (q.2 * x) q.1, φ hd hd1 P (q.2 * x) q.1 / q.2) := by
  obtain ⟨ϑ, v⟩ := q
  rw [X_apply]
  simp only [φ]
  congr 1
  field_simp

theorem contDiff_X (x : ℝ) : ContDiff ℝ ∞ (X hd hd0 hd1 hh P x) :=
  (π hd hd0 hd1).contDiff.comp (((layered d False).contDiff_field (analyticOnNhd_poly P)
    (xs x) (outF hd hh)).comp (π hd hd0 hd1).symm.contDiff)

include hd0 hd1 in
theorem contDiff_B (z : ℝ) : ContDiff ℝ ∞ (B hd hh P z) := by
  have e : B hd hh P z = fun ϑ => (X hd hd0 hd1 hh P z (ϑ, 1)).1 := by
    funext ϑ; rw [X_one]
  rw [e]
  exact contDiff_fst.comp ((contDiff_X hd hd0 hd1 hh P z).comp (contDiff_id.prodMk contDiff_const))

include hd0 hh in
theorem contDiff_φ (z : ℝ) : ContDiff ℝ ∞ (φ hd hd1 P z) := by
  have e : φ hd hd1 P z = fun ϑ => (X hd hd0 hd1 hh P z (ϑ, 1)).2 := by
    funext ϑ; rw [X_one]
  rw [e]
  exact contDiff_snd.comp ((contDiff_X hd hd0 hd1 hh P z).comp (contDiff_id.prodMk contDiff_const))

end coords

/-! ### Genericity of full rank on the tail -/

/-- For a polynomial activation, a network without biases of full rank at one parameter has full
rank on a dense open set (the proof of `AnalyticNonPoly.generic_of_fullRank`). -/
theorem generic_full {H : ℕ} {e : Fin (H + 1) → ℕ} (P : ℝ[X]) {θ₀ : (layered e False).Param}
    (h0 : ((layered e False).family (σP P) ∅).lieRank θ₀ = finrank ℝ (layered e False).Param) :
    IsOpen {θ | ((layered e False).family (σP P) ∅).lieRank θ
        = finrank ℝ (layered e False).Param} ∧
      Dense {θ | ((layered e False).family (σP P) ∅).lieRank θ
        = finrank ℝ (layered e False).Param} := by
  have hσ := analyticOnNhd_poly P
  have hle : ∀ θ, ((layered e False).family (σP P) ∅).lieRank θ
      ≤ finrank ℝ (layered e False).Param := fun θ => Submodule.finrank_le _
  have hset : {θ | ((layered e False).family (σP P) ∅).lieRank θ
        = finrank ℝ (layered e False).Param}
      = {θ | finrank ℝ (layered e False).Param
        ≤ ((layered e False).family (σP P) ∅).lieRank θ} := by
    ext θ
    exact ⟨fun e => e.ge, fun e => le_antisymm (hle θ) e⟩
  refine ⟨hset ▸ Family.isOpen_setOf_le_lieRank
    (fun x o => (layered e False).contDiff_field hσ x o) _, ?_⟩
  obtain ⟨g, hg, hg0, hgK⟩ := (layered e False).exists_analytic_le_lieRank hσ θ₀
  refine (Family.dense_ne_zero_of_analytic hg hg0).mono fun θ hθ => ?_
  exact le_antisymm (hle θ) (h0 ▸ hgK θ hθ)

/-! ### The step -/

section main

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hd1 : d 1 = 1)
  (hh : 0 < h) (hdl : d (Fin.last (h + 1)) = 1) (P : ℝ[X])

include hd1 in
theorem fun_eq_const {M : Type*} (f : Fin (dt d 0) → M) : f = fun _ => f (i0 hd1) := by
  funext j; rw [eq_i0 hd1 j]

/-- The gradient at `(ϑ, 1)` is polynomial in the input, of degree bounded independently of `ϑ`. -/
theorem exists_poly_X : ∃ N : ℕ, ∀ ϑ : Tt d, ∃ c : Fin (N + 1) → Tt d × ℝ,
    ∀ z, X hd hd0 hd1 hh P z (ϑ, 1) = ∑ k : Fin (N + 1), z ^ (k : ℕ) • c k := by
  obtain ⟨N, hN⟩ := exists_polyLe_field (G := layered d False) P
  refine ⟨N, fun ϑ => ?_⟩
  have e : ∀ t : ℝ, (0 : (layered d False).Input → ℝ) + t • xs 1 = xs t := fun t => by
    funext u; simp [xs]
  obtain ⟨c, hc⟩ := polyLe_lin (N := N)
    (fun t => F hd hh (σP P) ((π hd hd0 hd1).symm (ϑ, 1)) t)
    (fun i => by
      have := hN ((π hd hd0 hd1).symm (ϑ, 1)) 0 (xs 1) (outF hd hh) i
      simp only [e] at this
      exact this)
    ((π hd hd0 hd1 : (layered d False).Param →L[ℝ] Tt d × ℝ) :
      (layered d False).Param →ₗ[ℝ] Tt d × ℝ)
  exact ⟨c, fun z => hc z⟩

include hdl in
/-- The Lie rank of the network is the Lie rank of `{X_x}` in the coordinates `(ϑ, v)`. -/
theorem lieRank_eq_lieDim (θ : (layered d False).Param) :
    ((layered d False).family (σP P) ∅).lieRank θ
      = lieDim (X hd hd0 hd1 hh P) (π hd hd0 hd1 θ) := by
  set G := (layered d False).family (σP P) ∅
  have hgens : ∀ k, ContDiff ℝ ∞ (G.gens k) := fun k =>
    (layered d False).contDiff_field (analyticOnNhd_poly P) k.1 k.2
  have hrel := lieDim_eq_of_equiv (π hd hd0 hd1) 0 hgens
    (B' := fun k => X hd hd0 hd1 hh P (k.1 (inpI hd hd0)))
    (fun k => contDiff_X hd hd0 hd1 hh P _)
    (fun k p => by
      rw [add_zero]
      simp only [X, ContinuousLinearEquiv.symm_apply_apply, F]
      congr 1
      show G.field p k.1 k.2 = _
      rw [← outF_eq hd hh hdl k.2, ← x_eq hd hd0 k.1]) θ
  rw [add_zero] at hrel
  rw [Family.lieRank_eq, ← hrel]
  have hE : lieEval (fun k : ((layered d False).Input → ℝ) × (layered d False).Output =>
      X hd hd0 hd1 hh P (k.1 (inpI hd hd0))) (π hd hd0 hd1 θ)
      = lieEval (X hd hd0 hd1 hh P) (π hd hd0 hd1 θ) :=
    le_antisymm (lieEval_mono (fun k => LieSpan.gen _) _)
      (lieEval_mono (fun x => LieSpan.gen (B := fun k : ((layered d False).Input → ℝ) ×
        (layered d False).Output => X hd hd0 hd1 hh P (k.1 (inpI hd hd0))) (xs x, outF hd hh)) _)
  unfold lieDim
  rw [hE]

include hd1 hdl in
/-- **The base has full rank where the tail has**: the tail gradient is polynomial in the tail
input `A` and `σ` takes infinitely many values. -/
theorem lieDim_B (hS : (range (σP P)).Infinite) (ϑ : Tt d)
    (hfull : ((layered (dt d) False).family (σP P) ∅).lieRank ϑ = finrank ℝ (Tt d)) :
    lieDim (B hd hh P) ϑ = finrank ℝ (Tt d) := by
  set G := (layered (dt d) False).family (σP P) ∅
  set T : ℝ → Tt d → Tt d := fun A ϑ' => G.field ϑ' (tin fun _ => A) (outT hd hh) with hTdef
  obtain ⟨N, hN⟩ := exists_polyLe_field (G := layered (dt d) False) P
  have e : ∀ A : ℝ, (0 : (layered (dt d) False).Input → ℝ) + A • tin (fun _ => (1 : ℝ))
      = tin fun _ => A := fun A => by
    rw [zero_add, ← tin_smul]; congr 1; funext j; simp
  have hc : ∀ ϑ', ∃ c : Fin (N + 1) → Tt d, ∀ A, T A ϑ' = ∑ k : Fin (N + 1), A ^ (k : ℕ) • c k :=
    fun ϑ' => by
      obtain ⟨c, hc⟩ := polyLe_lin (N := N) (fun A => T A ϑ') (fun i => by
        have := hN ϑ' 0 (tin fun _ => 1) (outT hd hh) i
        simp only [e] at this
        exact this) LinearMap.id
      exact ⟨c, fun A => by simpa using hc A⟩
  have hT : ∀ A, T A = ∑ k : Fin (N + 1), A ^ (k : ℕ) • coeffField T N k := fun A => by
    funext ϑ'
    obtain ⟨c, hc⟩ := hc ϑ'
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [hc A]
    congr 1; funext k; rw [coeffField_apply_eq hc]
  have hspan : ∀ A, LieSpan (B hd hh P) (T A) := lieSpan_of_infinite hT hS fun A hA => by
    obtain ⟨z, rfl⟩ := hA
    exact LieSpan.gen z
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [← hfull, Family.lieRank_eq]
  refine Submodule.finrank_mono (lieEval_mono (fun k => ?_) ϑ)
  have hk : G.gens k = T (k.1 ⟨⟨0, i0 hd1⟩, (layered.isInput_iff (dt_pos hd) _).mpr rfl⟩) := by
    funext ϑ'
    show G.field ϑ' k.1 k.2 = _
    rw [out_eq hd hh hdl k.2]
    conv_lhs => rw [tin_eq hd k.1, fun_eq_const hd1 (fun j => k.1 ⟨⟨0, j⟩, _⟩)]
  rw [hk]
  exact hspan _

/-- The open set of tails where Lemma N(G) can be applied: `G'(A) ≢ 0`. -/
def Ωt : Set (Tt d) := {ϑ | ∃ A : Fin (dt d 0) → ℝ, Gi hd (σP P) ϑ (tin A) (i0 hd1) ≠ 0}

theorem isOpen_Ωt : IsOpen (Ωt hd hd1 P) := by
  have hc : ∀ A, Continuous fun ϑ : Tt d => Gi hd (σP P) ϑ (tin A) (i0 hd1) := by
    intro A
    have hσ' : Continuous (deriv (σP P)) := by
      have : deriv (σP P) = fun z => (derivative P).eval z := funext fun z => Polynomial.deriv P
      rw [this]; exact (derivative P).continuous
    unfold Gi
    refine continuous_finsetSum _ fun t _ => ?_
    have hw : Continuous fun θ : Tt d => weight θ ⟨0, i0 hd1⟩ t := by
      rw [weight_eq_weightL]; exact (weightL (G := layered (dt d) False) _ t).continuous
    exact hw.mul (Graph.continuous_back P.continuous hσ' _ _ _)
  simp only [Ωt, setOf_exists]
  exact isOpen_iUnion fun A => isOpen_ne_fun (hc A) continuous_const

include hh in
theorem Ωt_nonempty (hn2 : 2 ≤ P.natDegree) : (Ωt hd hd1 P).Nonempty :=
  ⟨_, (PolyWitness.gne_chain (wb := False) hd hh P 1 one_pos hn2).1 (i0 hd1)⟩

include hd0 hdl in
/-- **The thin step, for a polynomial activation.** Let `d = (1, 1, d_2, …, d_h, 1)` (no biases),
`σ` a polynomial with infinitely many values. If the tail `(1, d_2, …, d_h, 1)` has full rank at
some parameter, and on a nonempty open set `U` of tails there is no relation
`δ(B_z(ϑ)) = m φ_z(ϑ)` (all `z`) with `m ≠ 0`, then the network has full rank at some
parameter. -/
theorem thin_of_Rd (hS : (range (σP P)).Infinite) {U : Set (Tt d)} (hU : IsOpen U)
    (hUne : U.Nonempty)
    (hRd : ∀ ϑ ∈ U, ∀ (δ : Tt d →L[ℝ] ℝ) (m : ℝ),
      (∀ z, δ (B hd hh P z ϑ) = m * φ hd hd1 P z ϑ) → m = 0)
    (htail : ∃ ϑ : Tt d, ((layered (dt d) False).family (σP P) ∅).lieRank ϑ = finrank ℝ (Tt d)) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (σP P) ∅).lieRank θ = finrank ℝ (layered d False).Param := by
  obtain ⟨ϑ₀, h0⟩ := htail
  obtain ⟨hOF, hDF⟩ := generic_full P h0
  have hO : IsOpen (U ∩ {ϑ | ((layered (dt d) False).family (σP P) ∅).lieRank ϑ
      = finrank ℝ (Tt d)}) := hU.inter hOF
  have hOne := hDF.inter_open_nonempty U hU hUne
  obtain ⟨N, hN⟩ := exists_poly_X hd hd0 hd1 hh P
  have hBp : ∀ ϑ, ∃ c : Fin (N + 1) → Tt d, ∀ z, B hd hh P z ϑ
      = ∑ k : Fin (N + 1), z ^ (k : ℕ) • c k := fun ϑ => by
    obtain ⟨c, hc⟩ := hN ϑ
    refine ⟨fun k => (c k).1, fun z => ?_⟩
    have := congrArg Prod.fst (hc z)
    rw [X_one] at this
    simpa [Prod.fst_sum] using this
  have hφp : ∀ ϑ, ∃ c : Fin (N + 1) → ℝ, ∀ z, φ hd hd1 P z ϑ
      = ∑ k : Fin (N + 1), z ^ (k : ℕ) • c k := fun ϑ => by
    obtain ⟨c, hc⟩ := hN ϑ
    refine ⟨fun k => (c k).2, fun z => ?_⟩
    have := congrArg Prod.snd (hc z)
    rw [X_one] at this
    simpa [Prod.snd_sum] using this
  obtain ⟨b, hb, hfull⟩ := ThinLie.exists_lieDim_eq (contDiff_B hd hd0 hd1 hh P)
    (contDiff_φ hd hd0 hd1 hh P) hBp hφp (contDiff_X hd hd0 hd1 hh P) (X_rel hd hd0 hd1 hh P)
    hO hOne (fun b hb => lieDim_B hd hd1 hh hdl P hS b hb.2) (fun b hb => hRd b hb.1)
  refine ⟨(π hd hd0 hd1).symm (b, 2), ?_⟩
  rw [lieRank_eq_lieDim hd hd0 hd1 hh hdl P, ContinuousLinearEquiv.apply_symm_apply, hfull,
    (π hd hd0 hd1).toLinearEquiv.finrank_eq]

end main

/-! ### Theorem C-thin: `σ(z) = a z^n + c` -/

section onePower

variable {a c : ℝ} {n : ℕ}

/-- The polynomial `a X^n + c`. -/
noncomputable abbrev Pn (a c : ℝ) (n : ℕ) : ℝ[X] := C a * Polynomial.X ^ n + C c

theorem σP_Pn : σP (Pn a c n) = fun z => a * z ^ n + c := by
  funext z; simp

theorem natDegree_Pn (ha : a ≠ 0) : (Pn a c n).natDegree = n := by
  rw [Pn, natDegree_add_C, natDegree_C_mul_X_pow n a ha]

theorem range_Pn_infinite (ha : a ≠ 0) (hn : n ≠ 0) : (range (σP (Pn a c n))).Infinite := by
  have hinj : Function.Injective fun i : ℕ => σP (Pn a c n) (i : ℝ) := by
    intro i j hij
    have hij' : a * (i : ℝ) ^ n + c = a * (j : ℝ) ^ n + c := by
      have e := congrFun (σP_Pn (a := a) (c := c) (n := n))
      rw [← e, ← e]; exact hij
    have h1 : ((i ^ n : ℕ) : ℝ) = ((j ^ n : ℕ) : ℝ) := by
      push_cast
      have := mul_left_cancel₀ ha (add_right_cancel hij')
      exact this
    exact Nat.pow_left_injective hn (Nat.cast_injective h1)
  exact (Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd1 : d 1 = 1)

include hd in
theorem tin_const (A : ℝ) :
    (tin (wb := False) fun _ => A : (layered (dt d) False).Input → ℝ) = ThinPow.xA A := by
  funext u
  have hu : u.1.1 = 0 := Fin.ext ((layered.isInput_iff (dt_pos hd) _).mp u.2)
  simp [tin, ThinPow.xA, hu]

include hd1 in
/-- **Lemma N(G) for the thin step**: for `σ = a z^n + c` (`a c ≠ 0`, `n ≥ 2`) and a tail of
depth at least two with `G' ≢ 0`, there is no relation `δ(B_z) = m φ_z` with `m ≠ 0`. -/
theorem rd_onePower (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n) (hH : 2 ≤ h) (hh : 0 < h)
    (ϑ : Tt d) (hϑ : ϑ ∈ Ωt hd hd1 (Pn a c n)) (δ : Tt d →L[ℝ] ℝ) (m : ℝ)
    (hrel : ∀ z, δ (B hd hh (Pn a c n) z ϑ) = m * φ hd hd1 (Pn a c n) z ϑ) : m = 0 := by
  have he := dt_pos hd
  have ho : (outT (d := d) (wb := False) hd hh).1.1.val = h := by simp [outT, oT]
  obtain ⟨Q, hQ⟩ := ThinPow.pw_field (a := a) (c := c) he hH (by omega : 1 ≤ n) ϑ
    (outT hd hh) ho δ
  obtain ⟨R, hR⟩ := ThinPow.pw1_Gi (a := a) (c := c) he hH (by omega : 1 ≤ n) ϑ (oT hd)
    (by simp [oT]) ⟨0, i0 hd1⟩ rfl
  have hG : ∀ A : ℝ, Gi hd (σP (Pn a c n)) ϑ (tin fun _ => A) (i0 hd1)
      = A ^ (n - 1) * R.eval (A ^ n) := fun A => by
    rw [← hR A, Gi, tin_const hd]
    rfl
  have hB : ∀ z, δ (B hd hh (Pn a c n) z ϑ) = Q.eval (σP (Pn a c n) z ^ n) := fun z => by
    rw [← hQ, B, tfield, tin_const hd]
    rfl
  have hder : ∀ z, z * deriv (σP (Pn a c n)) z = n * (σP (Pn a c n) z - c) := fun z => by
    rw [Polynomial.deriv]
    simp only [Pn, derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow, eval_add,
      eval_mul, eval_C, eval_pow, eval_X]
    have := mul_pow_sub_one (show n ≠ 0 by omega) z
    rw [← this]
    ring
  have hNG := ThinPow.lemma_NG (m := m * n) (Q := Q) (Pi0 := R) hn hc (range_Pn_infinite ha
    (by omega : n ≠ 0)) (by
      rintro _ ⟨z, rfl⟩
      rw [← hB z, hrel z, φ, gf, hG]
      have := hder z
      calc m * (z * (deriv (σP (Pn a c n)) z * ((σP (Pn a c n) z) ^ (n - 1)
            * R.eval ((σP (Pn a c n) z) ^ n))))
          = m * (z * deriv (σP (Pn a c n)) z) * ((σP (Pn a c n) z) ^ (n - 1)
            * R.eval ((σP (Pn a c n) z) ^ n)) := by ring
        _ = _ := by rw [this]; ring)
  rcases hNG with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact h1
    · exact absurd (by exact_mod_cast h1 : n = 0) (by omega)
  · exfalso
    obtain ⟨A, hA⟩ := hϑ
    apply hA
    rw [fun_eq_const hd1 A, hG, h0, eval_zero, mul_zero]

/-- **Theorem C-thin** (blueprint `polynomial-heavy` §6.1, "One neuron, no column:
`FR_h(1, 0)`"): for `σ(z) = a z^n + c` with `a c ≠ 0` and `n ≥ 2`, if the tail
`(1, d_2, …, d_h, 1)` (depth at least two, no biases) has full Lie rank at some parameter, then so
has the network `(1, 1, d_2, …, d_h, 1)` without biases. -/
theorem onePower_thin (a c : ℝ) (n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n) {h : ℕ}
    (hH : 2 ≤ h) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hd1 : d 1 = 1)
    (hdl : d (Fin.last (h + 1)) = 1)
    (htail : ∃ ϑ : (layered (dt d) False).Param,
      ((layered (dt d) False).family (fun z => a * z ^ n + c) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) False).Param) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => a * z ^ n + c) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  have hh : 0 < h := by omega
  rw [← σP_Pn] at htail ⊢
  exact thin_of_Rd hd hd0 hd1 hh hdl (Pn a c n) (range_Pn_infinite ha (by omega))
    (isOpen_Ωt hd hd1 (Pn a c n)) (Ωt_nonempty hd hd1 hh (Pn a c n) (by rw [natDegree_Pn ha]; exact hn))
    (fun ϑ hϑ δ m hrel => rd_onePower hd hd1 ha hc hn hH hh ϑ hϑ δ m hrel) htail

end onePower

/-! ### Theorem B2-thin: two positive powers -/

section twoPowers

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd1 : d 1 = 1)

include hd1 in
/-- **The relation step for B2-thin** (`Reading.reading` with one first neuron): if `P` has a
nonzero coefficient of degree `0 < r < deg P` and `G' ≢ 0`, there is no relation
`δ(B_z) = m φ_z` with `m ≠ 0`. -/
theorem rd_twoPowers (P : ℝ[X]) {r : ℕ} (hr0 : 0 < r) (hrn : r < P.natDegree)
    (hr : P.coeff r ≠ 0) (hh : 0 < h) (ϑ : Tt d) (hϑ : ϑ ∈ Ωt hd hd1 P) (δ : Tt d →L[ℝ] ℝ)
    (m : ℝ) (hrel : ∀ z, δ (B hd hh P z ϑ) = m * φ hd hd1 P z ϑ) : m = 0 := by
  have hn2 : 2 ≤ P.natDegree := by omega
  have hone : ∀ i : Fin (dt d 0), i ≠ i0 hd1 → False := fun i hi => hi (eq_i0 hd1 i)
  have hid : Reading.Ident P 0 0 (fun _ _ => m) (fun i A => Gi hd (σP P) ϑ (tin A) i)
      (fun A => (-δ) (((layered (dt d) False).family (σP P) ∅).field ϑ (tin A) (outT hd hh))) := by
    intro z
    have hS : Reading.Sv P 0 z = fun _ => σP P (z (i0 hd1)) := funext fun l => by
      rw [eq_i0 hd1 l]; simp [Reading.Sv]
    have hM : ((fun _ _ => m : Matrix (Fin (dt d 0)) (Fin (dt d 0)) ℝ) *ᵥ z) (i0 hd1)
        = m * z (i0 hd1) := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (i0 hd1) (fun i _ hi => (hone i hi).elim) (by simp)]
    rw [hS, Finset.sum_eq_single (i0 hd1) (fun i _ hi => (hone i hi).elim) (by simp), hM]
    have := hrel (z (i0 hd1))
    simp only [B, tfield, φ, gf, Polynomial.deriv] at this
    simp only [Pi.zero_apply, add_zero]
    have e2 : ∀ y, (-δ) y = -(δ y) := fun y => rfl
    rw [e2, this]
    ring
  obtain ⟨hM0, -, -⟩ := Reading.reading rfl hn2 (fun k => sepPoly_Gi hd P ϑ k)
    (sepPoly_R hd hh P ϑ (-δ)) hid (fun _ _ => rfl)
    (fun i => by rw [eq_i0 hd1 i]; exact hϑ)
    (fun _ i k hik => (hik ((eq_i0 hd1 i).trans (eq_i0 hd1 k).symm)).elim)
    (fun i _ heq => by
      have := congrArg (fun p : ℝ[X] => p.coeff r) heq
      simp only [Pi.zero_apply, zero_div, sub_zero, C_0, coeff_add, coeff_C_mul, coeff_X_pow,
        coeff_C, if_neg hrn.ne, if_neg hr0.ne', mul_zero, add_zero] at this
      exact hr this)
  exact congrFun (congrFun hM0 (i0 hd1)) (i0 hd1)

/-- **Theorem B2-thin** (blueprint `polynomial-deep` §4.1): for a polynomial `P` with two
nonzero coefficients of degrees `0 < r < s`, if the tail `(1, d_2, …, d_h, 1)` (no biases) has
full Lie rank at some parameter, then so has the network `(1, 1, d_2, …, d_h, 1)` without
biases. -/
theorem twoPowers_thin (P : ℝ[X]) {r s : ℕ} (hr0 : 0 < r) (hrs : r < s) (hr : P.coeff r ≠ 0)
    (hs : P.coeff s ≠ 0) {h : ℕ} (hh : 0 < h) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : d 0 = 1) (hd1 : d 1 = 1) (hdl : d (Fin.last (h + 1)) = 1)
    (htail : ∃ ϑ : (layered (dt d) False).Param,
      ((layered (dt d) False).family (fun z => P.eval z) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) False).Param) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => P.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  have hsn : s ≤ P.natDegree := le_natDegree_of_ne_zero hs
  have hS : (range (σP P)).Infinite :=
    (Reading.infinite_range_eval (σ := P) (by omega) 0).mono (by rintro _ ⟨u, rfl⟩; exact ⟨u + 0, rfl⟩)
  exact thin_of_Rd hd hd0 hd1 hh hdl P hS (isOpen_Ωt hd hd1 P)
    (Ωt_nonempty hd hd1 hh P (by omega))
    (fun ϑ hϑ δ m hrel => rd_twoPowers hd hd1 P hr0 (by omega) hr hh ϑ hϑ δ m hrel) htail

end twoPowers

end PolyThin

end ConservationLaws
