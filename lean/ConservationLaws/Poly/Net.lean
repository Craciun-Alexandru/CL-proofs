/-
The network `(1, d_1, …, d_{h+1})` in the coordinates `(w, y)`, `y = (b, ϑ)`, of
blueprint `polynomial` §2: the gradient at the scalar input `x` is
`(x g(x w, y), q(x w, y))` (`coords_field`), with `g, q` analytic (`analyticOnNhd_gN`,
`analyticOnNhd_qN`) and, for a polynomial activation, `t ↦ (t g(t v, y), q(t v, y))` polynomial
of bounded degree (`hpoly_net`). This is the form required by `PolyFrame` and Lemma TS.
-/
import ConservationLaws.Poly.Coords
import ConservationLaws.Poly.Frame
import ConservationLaws.NetworkRegularity
import Mathlib.Analysis.Analytic.Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyNet

open PolySplit PolyFrame PolyLine Graph Graph.Bi Finset Module Polynomial
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The fast coordinates `w ∈ ℝ^{d_1}`. -/
abbrev Vt (d : Fin (h + 2) → ℕ) : Type := Fin (dt d 0) → ℝ

/-! ### Linear maps -/

section linear

variable (hd0 : d 0 = 1)

/-- The first weights, as a continuous linear map. -/
noncomputable def wtL : (layered d wb).Param →L[ℝ] Vt d :=
  LinearMap.toContinuousLinearMap
    { toFun := wt hd0
      map_add' := fun a b => funext fun i => by simp [wt]
      map_smul' := fun c a => funext fun i => by simp [wt] }

/-- The first biases, as a continuous linear map. -/
noncomputable def btYL : (layered d wb).Param →L[ℝ] (FB d wb → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := btY
      map_add' := fun a b => funext fun i => by simp [btY, bt]
      map_smul' := fun c a => funext fun i => by simp [btY, bt] }

/-- The tail parameter, as a continuous linear map. -/
noncomputable def tPL : (layered d wb).Param →L[ℝ] (layered (dt d) wb).Param :=
  restrBL (G := layered d wb) (G' := layered (dt d) wb) (ι d)

theorem tPL_apply (θ : (layered d wb).Param) : tPL θ = tP θ := rfl

/-- The coordinates `θ ↦ (w, (b, ϑ))`. -/
noncomputable def ρ0 : (layered d wb).Param →L[ℝ] Vt d × Yt d wb :=
  (wtL hd0).prod ((btYL (d := d)).prod tPL)

theorem ρ0_apply (θ : (layered d wb).Param) : ρ0 hd0 θ = (wt hd0 θ, (btY θ, tP θ)) := rfl

/-- `Φ` as a continuous linear map. -/
noncomputable def ΦL : Vt d × Yt d wb →L[ℝ] (layered d wb).Param :=
  (∑ i, ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Vt d) (Yt d wb))).smulRight
      (eW (wb := wb) hd0 i))
    + (∑ r : FB d wb, ((ContinuousLinearMap.proj r).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Vt d) (Yt d wb)))).smulRight (eB (wb := wb) r.1))
    + (extBL (G := layered d wb) (ι d)).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ (Vt d) (Yt d wb)))

theorem ΦL_apply (p : Vt d × Yt d wb) : ΦL hd0 p = Φ hd0 p.1 p.2 := by
  simp [ΦL, Φ]

theorem ρ0_injective (hd : ∀ ℓ, 0 < d ℓ) : Function.Injective (ρ0 (wb := wb) hd0) := by
  intro a b e
  rw [← Φ_coords hd hd0 a, ← Φ_coords hd hd0 b]
  rw [ρ0_apply, ρ0_apply] at e
  simp only [Prod.mk.injEq] at e
  rw [e.1, e.2.1, e.2.2]

end linear

/-! ### The maps `g` and `q` -/

section gq

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (σ : ℝ → ℝ)

/-- The gradient of the network at the scalar input `x`. -/
noncomputable def F (θ : (layered d wb).Param) (x : ℝ) : (layered d wb).Param :=
  ((layered d wb).family σ ∅).field θ (xs x) (outF hd hh)

/-- `g(z, y)`: the first-weight part of the gradient at the input `1` and first weights `z`. -/
noncomputable def gN (p : Vt d × Yt d wb) : Vt d := wt hd0 (F hd hh σ (Φ hd0 p.1 p.2) 1)

/-- `q(z, y)`: the slow part of the gradient at the input `1` and first weights `z`. -/
noncomputable def qN (p : Vt d × Yt d wb) : Yt d wb :=
  (btY (F hd hh σ (Φ hd0 p.1 p.2) 1), tP (F hd hh σ (Φ hd0 p.1 p.2) 1))

theorem u1_Φ (θ : (layered d wb).Param) (x : ℝ) :
    u1 hd0 (Φ hd0 (x • wt hd0 θ) (btY θ, tP θ)) 1 = u1 hd0 θ x := by
  funext i
  simp only [u1, wt_Φ, bt_eq_bfull, btY_Φ, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← bt_eq_bfull]
  ring

variable {σ} (hσ : Differentiable ℝ σ)
include hσ

/-- **The gradient in the coordinates** (blueprint §2 and the application of Lemma TS): at the
scalar input `x`, `(∇_w f, ∇_y f) = (x g(x w, y), q(x w, y))`. -/
theorem coords_field (θ : (layered d wb).Param) (x : ℝ) :
    ρ0 hd0 (F hd hh σ θ x) = (x • gN hd hd0 hh σ (x • wt hd0 θ, (btY θ, tP θ)),
      qN hd hd0 hh σ (x • wt hd0 θ, (btY θ, tP θ))) := by
  rw [ρ0_apply]
  have hT : tP (Φ hd0 (x • wt hd0 θ) (btY θ, tP θ)) = tP θ := tP_Φ hd hd0 _ _
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [gN, F, wt_field hd hd0 hh hσ, u1_Φ, hT]
    funext i; simp
  · simp only [qN, F]
    funext r
    simp only [btY]
    rw [bt_field hd hd0 hh hσ, bt_field hd hd0 hh hσ, u1_Φ, hT]
  · simp only [qN, F]
    rw [tP_field hd hd0 hh hσ, tP_field hd hd0 hh hσ, u1_Φ, hT]

/-- The frozen system at the parameter `Φ(v, y)` is the gradient: `(t g(t v, y), q(t v, y))` is
the gradient at the input `t`, in coordinates. -/
theorem frozen_eq (v : Vt d) (y : Yt d wb) (t : ℝ) :
    (t • gN hd hd0 hh σ (t • v, y), qN hd hd0 hh σ (t • v, y))
      = ρ0 hd0 (F hd hh σ (Φ hd0 v y) t) := by
  rw [coords_field hd hd0 hh hσ, wt_Φ, btY_Φ, tP_Φ hd hd0]

end gq

/-! ### Polynomial in the input, analytic in the parameter -/

theorem euclid_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A linear image of a curve with polynomial coordinates is a polynomial curve. -/
theorem polyLe_lin {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] {N : ℕ}
    (G : ℝ → EuclideanSpace ℝ ι) (hG : ∀ i, PolyLe (fun t => G t i) N)
    (ℓ : EuclideanSpace ℝ ι →ₗ[ℝ] M) :
    ∃ c : Fin (N + 1) → M, ∀ t : ℝ, ℓ (G t) = ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k := by
  choose p hpd hp using hG
  simp only at hp
  refine ⟨fun k => ∑ i, (p i).coeff k • ℓ (EuclideanSpace.single i 1), fun t => ?_⟩
  conv_lhs => rw [euclid_sum (G t)]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp i t, eval_eq_sum_range' (Nat.lt_succ_of_le (hpd i)), Finset.sum_smul,
    ← Fin.sum_univ_eq_sum_range (fun k => ((p i).coeff k * t ^ k) • ℓ (EuclideanSpace.single i 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

section poly

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- **The frozen fields are polynomial in `t` of bounded degree** (needed for the coefficient
fields, blueprint Step N1). -/
theorem hpoly_net : ∃ N, 2 ≤ N ∧
    HPoly (gN (wb := wb) hd hd0 hh fun z => P.eval z) (qN hd hd0 hh fun z => P.eval z) N := by
  obtain ⟨N, hN⟩ := exists_polyLe_field (G := layered d wb) P
  refine ⟨N + 2, by omega, fun v y => ?_⟩
  have hc := polyLe_lin (N := N + 2)
    (fun t => F hd hh (fun z => P.eval z) (Φ hd0 v y) t)
    (fun i => by
      have e : ∀ t : ℝ, (0 : (layered d wb).Input → ℝ) + t • xs 1 = xs t := fun t => by
        funext u; simp [xs]
      have := hN (Φ hd0 v y) 0 (xs 1) (outF hd hh) i
      simp only [e] at this
      exact this.mono (by omega))
    (ρ0 (wb := wb) hd0 : (layered d wb).Param →ₗ[ℝ] Vt d × Yt d wb)
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, fun t => by rw [frozen_eq hd hd0 hh (Polynomial.differentiable P)]; exact hc t⟩

theorem analyticOnNhd_poly : AnalyticOnNhd ℝ (fun z => P.eval z) Set.univ := fun z _ => by
  simpa [Polynomial.coe_aeval_eq_eval] using
    AnalyticAt.aeval_polynomial (analyticAt_id (𝕜 := ℝ) (z := z)) P

theorem analyticOnNhd_F1 :
    AnalyticOnNhd ℝ (fun p : Vt d × Yt d wb =>
      F (wb := wb) hd hh (fun z => P.eval z) (Φ hd0 p.1 p.2) 1) Set.univ := by
  intro p _
  have h1 := (layered d wb).analyticOnNhd_field (analyticOnNhd_poly P)
    (xs 1) (outF hd hh) (ΦL hd0 p) (Set.mem_univ _)
  have h2 := h1.comp ((ΦL (wb := wb) hd0).analyticAt p)
  have e : (fun p : Vt d × Yt d wb => F (wb := wb) hd hh (fun z => P.eval z) (Φ hd0 p.1 p.2) 1)
      = (fun θ => ((layered d wb).family (fun z => P.eval z) ∅).field θ (xs 1) (outF hd hh))
        ∘ ΦL hd0 := by
    funext p; simp only [Function.comp, ΦL_apply, F]
  rw [e]; exact h2

theorem analyticOnNhd_gN :
    AnalyticOnNhd ℝ (gN (wb := wb) hd hd0 hh fun z => P.eval z) Set.univ := fun p hp =>
  ((wtL (wb := wb) hd0).analyticAt _).comp (analyticOnNhd_F1 hd hd0 hh P p hp)

theorem analyticOnNhd_qN :
    AnalyticOnNhd ℝ (qN (wb := wb) hd hd0 hh fun z => P.eval z) Set.univ := fun p hp => by
  have e : (qN (wb := wb) hd hd0 hh fun z => P.eval z) =
      ⇑((btYL (d := d) (wb := wb)).prod (tPL (d := d) (wb := wb))) ∘
        (fun p : Vt d × Yt d wb => F (wb := wb) hd hh (fun z => P.eval z) (Φ hd0 p.1 p.2) 1) :=
    rfl
  rw [e]
  exact (ContinuousLinearMap.analyticAt _ _).comp (analyticOnNhd_F1 hd hd0 hh P p hp)

end poly

end PolyNet

end ConservationLaws
