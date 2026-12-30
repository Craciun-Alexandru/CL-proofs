/-
Changes of coordinates for the fields `app-bias-eq:Y` (Appendix E, Section `app-bias-sec`, the
case `σ = a z^n + c`, `c ≠ 0`).

* `fderiv_word_related`: if a smooth map `Ψ` carries the fields `B k` to the fields `B' k` on an
  open set (`DΨ(p) B_k(p) = B'_k(Ψ p)`), it carries every word in the `B k` to the same word in
  the `B' k`; hence `dim ev_{Ψ p} Lie{B'} ≤ dim ev_p Lie{B}` (`lieDim_le_of_fderiv_related`).
  This is the invariance of brackets under a change of coordinates used for the coordinates
  `τ_i` of the paper.
-/
import ConservationLaws.Poly.BiasClaim

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open Set Module VectorField Filter
open scoped Topology ContDiff

section related

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {I : Type*}

/-- The derivative of a relation `DΨ(q) W(q) = W'(Ψ q)` which holds near `p`:
`DΨ(p) (DW(p) u) + D²Ψ(p)(u, W p) = DW'(Ψ p) (DΨ(p) u)`. -/
theorem fderiv_related_apply {Ψ : E → E'} (hΨ : ContDiff ℝ ∞ Ψ) {W : E → E} {W' : E' → E'}
    (hW : Differentiable ℝ W) (hW' : Differentiable ℝ W') {p : E}
    (h : ∀ᶠ q in 𝓝 p, fderiv ℝ Ψ q (W q) = W' (Ψ q)) (u : E) :
    fderiv ℝ Ψ p (fderiv ℝ W p u) + fderiv ℝ (fderiv ℝ Ψ) p u (W p)
      = fderiv ℝ W' (Ψ p) (fderiv ℝ Ψ p u) := by
  have hΨ1 : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h1 : fderiv ℝ (fun q => fderiv ℝ Ψ q (W q)) p
      = (fderiv ℝ Ψ p).comp (fderiv ℝ W p) + (fderiv ℝ (fderiv ℝ Ψ) p).flip (W p) :=
    fderiv_clm_apply (hΨ1 p) (hW p)
  have h2 : fderiv ℝ (fun q => W' (Ψ q)) p = (fderiv ℝ W' (Ψ p)).comp (fderiv ℝ Ψ p) :=
    fderiv_comp p (hW' _) (hΨ.differentiable (by simp) p)
  have h3 : fderiv ℝ (fun q => fderiv ℝ Ψ q (W q)) p = fderiv ℝ (fun q => W' (Ψ q)) p :=
    Filter.EventuallyEq.fderiv_eq h
  have := DFunLike.congr_fun h3 u
  rw [h1, h2] at this
  simpa using this

/-- **Brackets are natural under a change of coordinates**: if `DΨ(q) V(q) = V'(Ψ q)` and
`DΨ(q) W(q) = W'(Ψ q)` near `p`, then `DΨ(p) [V, W](p) = [V', W'](Ψ p)`. -/
theorem fderiv_lieBracket_related {Ψ : E → E'} (hΨ : ContDiff ℝ ∞ Ψ) {V W : E → E}
    {V' W' : E' → E'} (hV : Differentiable ℝ V) (hW : Differentiable ℝ W)
    (hV' : Differentiable ℝ V') (hW' : Differentiable ℝ W') {p : E}
    (hVV' : ∀ᶠ q in 𝓝 p, fderiv ℝ Ψ q (V q) = V' (Ψ q))
    (hWW' : ∀ᶠ q in 𝓝 p, fderiv ℝ Ψ q (W q) = W' (Ψ q)) :
    fderiv ℝ Ψ p (lieBracket ℝ V W p) = lieBracket ℝ V' W' (Ψ p) := by
  have hs : IsSymmSndFDerivAt ℝ Ψ p :=
    (hΨ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have e1 := fderiv_related_apply hΨ hW hW' hWW' (V p)
  have e2 := fderiv_related_apply hΨ hV hV' hVV' (W p)
  rw [lieBracket_eq, lieBracket_eq]
  simp only
  rw [map_sub, ← hVV'.self_of_nhds, ← hWW'.self_of_nhds, ← e1, ← e2, hs (V p) (W p)]
  abel

/-- **Words are natural under a change of coordinates.** If `DΨ(q) B_k(q) = B'_k(Ψ q)` on an
open set `U`, then `DΨ(p) w(p) = w'(Ψ p)` for every word `w` in the `B k` and the same word `w'`
in the `B' k`, and every `p ∈ U`. -/
theorem fderiv_word_related {Ψ : E → E'} (hΨ : ContDiff ℝ ∞ Ψ) {U : Set E} (hU : IsOpen U)
    {B : I → E → E} {B' : I → E' → E'} (hB : ∀ k, ContDiff ℝ ∞ (B k))
    (hB' : ∀ k, ContDiff ℝ ∞ (B' k)) (h : ∀ k, ∀ p ∈ U, fderiv ℝ Ψ p (B k p) = B' k (Ψ p))
    (w : List I) : ∀ p ∈ U, fderiv ℝ Ψ p (word B w p) = word B' w (Ψ p) := by
  induction w with
  | nil => intro p _; simp
  | cons k w ih =>
    cases w with
    | nil => exact h k
    | cons k' w =>
      intro p hp
      rw [word_cons_cons, word_cons_cons]
      exact fderiv_lieBracket_related hΨ (hB k).differentiable_top
        (contDiff_word hB _).differentiable_top (hB' k).differentiable_top
        (contDiff_word hB' _).differentiable_top
        (eventually_of_mem (hU.mem_nhds hp) (h k)) (eventually_of_mem (hU.mem_nhds hp) ih)

/-- `DΨ(p)` maps `ev_p Lie{B}` onto `ev_{Ψ p} Lie{B'}`, under the assumptions of
`fderiv_word_related`. -/
theorem map_lieEval_of_fderiv_related {Ψ : E → E'} (hΨ : ContDiff ℝ ∞ Ψ) {U : Set E}
    (hU : IsOpen U) {B : I → E → E} {B' : I → E' → E'} (hB : ∀ k, ContDiff ℝ ∞ (B k))
    (hB' : ∀ k, ContDiff ℝ ∞ (B' k)) (h : ∀ k, ∀ p ∈ U, fderiv ℝ Ψ p (B k p) = B' k (Ψ p))
    {p : E} (hp : p ∈ U) :
    (lieEval B p).map (fderiv ℝ Ψ p : E →ₗ[ℝ] E') = lieEval B' (Ψ p) := by
  rw [lieEval_eq_span_word hB, lieEval_eq_span_word hB', Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (fderiv_word_related hΨ hU hB hB' h w p hp).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, fderiv_word_related hΨ hU hB hB' h w p hp⟩

/-- Ranks found after a change of coordinates are lower bounds. -/
theorem lieDim_le_of_fderiv_related [FiniteDimensional ℝ E] {Ψ : E → E'} (hΨ : ContDiff ℝ ∞ Ψ)
    {U : Set E} (hU : IsOpen U) {B : I → E → E} {B' : I → E' → E'}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hB' : ∀ k, ContDiff ℝ ∞ (B' k))
    (h : ∀ k, ∀ p ∈ U, fderiv ℝ Ψ p (B k p) = B' k (Ψ p)) {p : E} (hp : p ∈ U) :
    lieDim B' (Ψ p) ≤ lieDim B p := by
  unfold lieDim
  rw [← map_lieEval_of_fderiv_related hΨ hU hB hB' h hp]
  exact Submodule.finrank_map_le _ _

end related

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Polynomial
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-! ### The coordinates `σ_i = τ_i + r c ⟨w_i, b_2⟩` -/

section coords

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : ℝ[X]) (hwb : wb)

/-- `⟨w_i(θ), w_i(η)⟩`, where `w_i` is the column `i` of the first weights of the tail. -/
noncomputable def wdot (θ η : (layered (dt d) wb).Param) (i : Fin (dt d 0)) : ℝ :=
  ∑ t, weight θ ⟨0, i⟩ t * weight η ⟨0, i⟩ t

/-- `⟨w_i(θ), b_2(η)⟩`, where `b_2` are the biases of the first layer of the tail. -/
noncomputable def wbias (θ η : (layered (dt d) wb).Param) (i : Fin (dt d 0)) : ℝ :=
  ∑ t, weight θ ⟨0, i⟩ t * bias η t

/-- **The coordinates of the paper, shifted**: `σ_i = b_i² / 2 - (n/2) ‖w_i‖² + n c ⟨w_i, b_2⟩`,
that is `σ_i = τ_i + n c ⟨w_i, b_2⟩` with the coordinate `τ_i` of the paper (`n` is the degree
of `σ`). The other coordinates are kept. -/
noncomputable def sCoord (κ c : ℝ) (y : Yt d wb) : Yt d wb :=
  (fun r => y.1 r ^ 2 / 2 - κ / 2 * wdot y.2 y.2 r.1 + κ * c * wbias y.2 y.2 r.1, y.2)

/-- **The fields `app-bias-eq:Y` in the coordinates `(σ, ϑ)`**:
`σ̇_i = n c ⟨∇_{w_i} G(A; ϑ), b_2⟩`, `ϑ̇ = ∇_ϑ G(A; ϑ)`. They do not involve `b`. -/
noncomputable def Ys (c : ℝ) (A : Fin (dt d 0) → ℝ) (y : Yt d wb) : Yt d wb :=
  (fun r => (P.natDegree : ℝ) * c * wbias (((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A)
    (outT hd hh)) y.2 r.1, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh))

theorem hasFDerivAt_wdot (θ : (layered (dt d) wb).Param) (i : Fin (dt d 0)) :
    HasFDerivAt (fun η : (layered (dt d) wb).Param => wdot η η i)
      (∑ t, (weight θ ⟨0, i⟩ t • weightL (G := layered (dt d) wb) ⟨0, i⟩ t
        + weight θ ⟨0, i⟩ t • weightL (G := layered (dt d) wb) ⟨0, i⟩ t)) θ := by
  have e : (fun η : (layered (dt d) wb).Param => wdot η η i) = fun η =>
      ∑ t, weightL (G := layered (dt d) wb) ⟨0, i⟩ t η * weightL (G := layered (dt d) wb) ⟨0, i⟩ t η := by
    funext η; simp [wdot]
  rw [e]
  refine HasFDerivAt.fun_sum fun t _ => ?_
  have h1 := (weightL (G := layered (dt d) wb) ⟨0, i⟩ t).hasFDerivAt (x := θ)
  convert h1.mul h1 using 1
  simp

theorem hasFDerivAt_wbias (θ : (layered (dt d) wb).Param) (i : Fin (dt d 0)) :
    HasFDerivAt (fun η : (layered (dt d) wb).Param => wbias η η i)
      (∑ t, (weight θ ⟨0, i⟩ t • biasL (G := layered (dt d) wb) t
        + bias θ t • weightL (G := layered (dt d) wb) ⟨0, i⟩ t)) θ := by
  have e : (fun η : (layered (dt d) wb).Param => wbias η η i) = fun η =>
      ∑ t, weightL (G := layered (dt d) wb) ⟨0, i⟩ t η * biasL (G := layered (dt d) wb) t η := by
    funext η; simp [wbias]
  rw [e]
  refine HasFDerivAt.fun_sum fun t _ => ?_
  have h1 := (weightL (G := layered (dt d) wb) ⟨0, i⟩ t).hasFDerivAt (x := θ)
  have h2 := (biasL (G := layered (dt d) wb) t).hasFDerivAt (x := θ)
  convert h1.mul h2 using 1
  simp

/-- The derivative of the coordinate change. -/
theorem fderiv_sCoord_apply (κ c : ℝ) (y v : Yt d wb) :
    fderiv ℝ (sCoord κ c) y v = (fun r => y.1 r * v.1 r - κ * wdot y.2 v.2 r.1
      + κ * c * (wbias v.2 y.2 r.1 + wbias y.2 v.2 r.1), v.2) := by
  have hr : ∀ r : FB d wb, ∃ L : Yt d wb →L[ℝ] ℝ, HasFDerivAt (fun y : Yt d wb =>
      y.1 r ^ 2 / 2 - κ / 2 * wdot y.2 y.2 r.1 + κ * c * wbias y.2 y.2 r.1) L y ∧
      ∀ v : Yt d wb, L v = y.1 r * v.1 r - κ * wdot y.2 v.2 r.1
        + κ * c * (wbias v.2 y.2 r.1 + wbias y.2 v.2 r.1) := by
    intro r
    have h1 : HasFDerivAt (fun y : Yt d wb => y.1 r)
        ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _)) y :=
      ((ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ (FB d wb → ℝ)
        (layered (dt d) wb).Param)).hasFDerivAt
    have h2 := (h1.pow 2).const_mul (1 / 2 : ℝ)
    have h3 := ((hasFDerivAt_wdot y.2 r.1).comp y hasFDerivAt_snd).const_mul (κ / 2)
    have h4 := ((hasFDerivAt_wbias y.2 r.1).comp y hasFDerivAt_snd).const_mul (κ * c)
    refine ⟨_, ((h2.sub h3).add h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_), fun v => ?_⟩
    · change z.1 r ^ 2 / 2 - κ / 2 * wdot z.2 z.2 r.1 + κ * c * wbias z.2 z.2 r.1
        = 1 / 2 * z.1 r ^ 2 - κ / 2 * wdot z.2 z.2 r.1 + κ * c * wbias z.2 z.2 r.1
      ring
    simp [wdot, wbias, Finset.mul_sum]
    ring_nf
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  choose L hL hLv using hr
  have hfull : HasFDerivAt (sCoord (d := d) (wb := wb) κ c)
      ((ContinuousLinearMap.pi L).prod (ContinuousLinearMap.snd ℝ _ _)) y :=
    (hasFDerivAt_pi.mpr hL).prodMk hasFDerivAt_snd
  rw [hfull.fderiv]
  refine Prod.ext (funext fun r => ?_) rfl
  exact hLv r v

end coords

end PolyBias

end ConservationLaws
