/-
The splitting of a law in the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem, equations `na-eq:law` and
`na-eq:three`), at the network level.

Let `o` be a neuron of the layer `m + 2`, `u_i` the pre-activations of the layer `m + 1`,
`v_i = w_{i o}`, and let `Φ` be `C¹` on an open set `U` and annihilated by all `∇u_o(x)`. By
the formula for the variation of `u_o` this is equation `na-eq:law`
`∂_β Φ + Σ_i (σ(u_i) ∂_{v_i} Φ + v_i σ'(u_i) F_i^x Φ) = 0` (`law_rowScale`). For the row of
`u_i` we scale this row by `s` and apply Lemma `na-lem:sep` for scales `s ≠ 1` near `1`
(`sepRelI_dense`, `sepRatDeriv_dense`), with the repaired space `repSpace` (it contains the
constants, `V_{m+1}` and the terms of the neurons `j ≠ i`, and does not depend on the row of
`u_i`). The identities obtained at the scaled parameters pass to `s = 1` by continuity, then to
all parameters of `U` by density of the parameters where `u_i` is not constant, and to all
inputs by analyticity in `x`.

* `RelData`: equation `na-eq:R` in polynomial form `P₂ σ' + P₁ σ + P₀ = 0` (`R = -P₂/P₁`,
  `q = -P₀/P₁`), `P₁, P₂ ≠ 0`, for `σ` not rational (`Indep2`). Unlike the library's `RelCore`,
  `σ` need not be transcendental.
* `law_split_rel`: the first identity of `na-eq:three` with the denominator cleared,
  `v_i P₁(u_i) F_i^x Φ = P₂(u_i) ∂_{v_i} Φ`.
* `law_split_ratDeriv`: if `σ'` is rational, `∂_{v_i} Φ = 0`.
-/
import ConservationLaws.NonPoly.RowScale
import ConservationLaws.NonPoly.Several

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Lemma `na-lem:sep` for generic scales -/

/-- **Equation `na-eq:R` in polynomial form**: `P₂ σ' + P₁ σ + P₀ = 0` on `ℝ` with `P₁ ≠ 0`,
`P₂ ≠ 0`, for `σ` not rational. In the paper `R = -P₂/P₁` and `q = -P₀/P₁`. -/
structure RelData (σ : ℝ → ℝ) where
  P0 : ℝ[X]
  P1 : ℝ[X]
  P2 : ℝ[X]
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0
  hP1 : P1 ≠ 0
  hP2 : P2 ≠ 0
  hind : Indep2 σ

/-- **Lemma `na-lem:sep`, case `(na-eq:R)`, for generic scales**, for `σ` not rational. -/
theorem sepRelI_dense {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ) {g : ℝ → ℝ}
    (hg : g ∈ An (Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Icc (0 : ℝ) 1)) (s₁ : ℝ) :
    ∀ᶠ s in 𝓝[≠] s₁, ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Icc (0 : ℝ) 1, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, y x * A.P1.eval (s * g x) = α x * A.P2.eval (s * g x) := by
  set D := max A.P0.natDegree (max A.P1.natDegree A.P2.natDegree)
  have h0D : ∀ s, (scl A.P0 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_left _ _)
  have h1D : ∀ s, (scl A.P1 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2D : ∀ s, (scl A.P2 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hind : Indep2 (deriv σ) := indep2_of_indepOne
    (indepOne_deriv_of_rel (indepOne_of_indep2 A.hind) A.hrel A.hP1)
  filter_upwards [sep_dense hσ.deriv hind hg hgc (powSpace g V D) (powSpace_le_An hg hV D) s₁]
    with s hs α hα y hy v hv hrelα x hx
  have h0 : (fun x => (scl A.P1 s).eval (g x) * v x - (scl A.P0 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl A.P1 s).eval (g x) * v x) - (fun x => (scl A.P0 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hv)
      (eval_mul_mem_powSpace _ (h0D s) hα)
  have h1 : (fun x => (scl A.P1 s).eval (g x) * y x - (scl A.P2 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl A.P1 s).eval (g x) * y x) - (fun x => (scl A.P2 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hy)
      (eval_mul_mem_powSpace _ (h2D s) hα)
  have h := hs _ h0 _ h1 (fun x hx => by
    have hr := hrelα x hx
    have hR := A.hrel (s * g x)
    simp only [eval_scl]
    linear_combination (A.P1.eval (s * g x)) * hr - α x * hR) x hx
  simp only [eval_scl] at h
  linarith

/-- **Lemma `na-lem:sep`, case `σ'` rational, for generic scales.** -/
theorem sepRatDeriv_dense {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ)
    {P Q : ℝ[X]} (hQ : ∀ z : ℝ, Q.eval z ≠ 0) (hdσ : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z)
    {g : ℝ → ℝ} (hg : g ∈ An (Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Icc (0 : ℝ) 1)) (s₁ : ℝ) :
    ∀ᶠ s in 𝓝[≠] s₁, ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Icc (0 : ℝ) 1, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, α x = 0 := by
  set D := max P.natDegree Q.natDegree
  have hPD : ∀ s, (scl P s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_left _ _)
  have hQD : ∀ s, (scl Q s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_right _ _)
  filter_upwards [sep_dense hσ hind hg hgc (powSpace g V D) (powSpace_le_An hg hV D) s₁]
    with s hs α hα y hy v hv hrel x hx
  have h0 : (fun x => (scl P s).eval (g x) * y x + (scl Q s).eval (g x) * v x)
      ∈ powSpace g V D := by
    show (fun x => (scl P s).eval (g x) * y x) + (fun x => (scl Q s).eval (g x) * v x) ∈ _
    exact Submodule.add_mem _ (eval_mul_mem_powSpace _ (hPD s) hy)
      (eval_mul_mem_powSpace _ (hQD s) hv)
  have h1 : (fun x => (scl Q s).eval (g x) * α x) ∈ powSpace g V D :=
    eval_mul_mem_powSpace _ (hQD s) hα
  have h := hs _ h0 _ h1 (fun x hx => by
    have hr := hrel x hx
    rw [hdσ] at hr
    have hq := hQ (s * g x)
    have e : y x * (P.eval (s * g x) / Q.eval (s * g x)) * Q.eval (s * g x)
        = y x * P.eval (s * g x) := by
      rw [mul_assoc, div_mul_cancel₀ _ hq]
    simp only [eval_scl]
    linear_combination (Q.eval (s * g x)) * hr - e) x hx
  simp only [eval_scl] at h
  exact (mul_eq_zero.mp h).resolve_left (hQ _)

/-! ### Equation `na-eq:law` at a scaled row -/

/-- The variation of a neuron `o` of the layer `m + 2`: equation `na-eq:law`. -/
theorem fderiv_pa_out {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))
    (θ g : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ g
      = ∑ l : Fin (d ⟨m + 1, hm1⟩),
          (Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
            + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
                * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θ g))
        + Graph.bias g ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
  rw [fderiv_pa_succ (k := m + 1) hσ hd θ g x hm j]
  simp only [show m + 1 ≠ 0 from Nat.succ_ne_zero m, ↓reduceIte]

/-- **Equation `na-eq:law` at the parameter with the row of `u_i` scaled by `s`**, written as a
relation `α σ(s u_i) + y σ'(s u_i) + v = 0` with `v` in the space of the row of `u_i`. -/
theorem law_rowScale {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))
    (i : Fin (d ⟨m + 1, hm1⟩)) (θ : (layered d wb).Param) (s : ℝ) (g : (layered d wb).Param)
    (hlaw : ∀ x, fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1 + 1, hm⟩, j⟩)
      (rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ) g = 0) :
    ∃ v ∈ repSpace σ θ m hm1 i, ∀ x,
      Graph.weight g ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * σ (s * pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
        + (Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) (rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ) g)
          * deriv σ (s * pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
        + v x = 0 := by
  set θs := rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) s θ with hθs
  have hNe : ∀ l, l ≠ i →
      (⟨⟨m + 1, hm1⟩, l⟩ : LayeredVertex d) ≠ ⟨⟨m + 1, hm1⟩, i⟩ := by
    intro l hl e
    exact hl (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  have hu : ∀ l, l ≠ i → ∀ x, pa σ θs x ⟨⟨m + 1, hm1⟩, l⟩ = pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩ :=
    fun l hl x => pa_rowScale_of_ne (v := ⟨⟨m + 1, hm1⟩, i⟩) (w := ⟨⟨m + 1, hm1⟩, l⟩) σ le_rfl
      (hNe l hl) s θ x
  have hw : ∀ l, Graph.weight θs ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
      = Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
    intro l
    rw [hθs, weight_rowScale, ite_eq_right]
    intro e
    have := congrArg (fun v : LayeredVertex d => v.1.val) e
    simp at this
  have hagree : ∀ idx, (tgt idx).1.val ≤ m → θs idx = θ idx := by
    intro idx hidx
    refine rowScale_apply_of_ne (fun e => ?_) s θ
    rw [e] at hidx
    have : m + 1 ≤ m := hidx
    omega
  have hy : ∀ l, (fun x => fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g)
      ∈ lowSpace σ θ m (by omega) := fun l => fderiv_mem_lowSpace hσ hd hm1 l hagree g
  refine ⟨fun x => ∑ l ∈ Finset.univ.erase i,
      (Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
        + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
            * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g))
      + Graph.bias g ⟨⟨m + 1 + 1, hm⟩, j⟩, ?_, fun x => ?_⟩
  · have e : (fun x => ∑ l ∈ Finset.univ.erase i,
        (Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
            * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
          + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
            * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
              * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g))
        + Graph.bias g ⟨⟨m + 1 + 1, hm⟩, j⟩)
        = (∑ l ∈ Finset.univ.erase i, fun x =>
            Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
            + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
                * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g))
          + fun _ => Graph.bias g ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
      funext x
      simp [Finset.sum_apply]
    rw [e]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun l hl => ?_)
      (lowSpace_le_repSpace σ θ m hm1 i (const_mem_lowSpace σ θ m _ _))
    exact term_mem_repSpace σ θ m hm1 (Finset.ne_of_mem_erase hl) _ _ (hy l)
  · have h0 := hlaw x
    rw [fderiv_pa_out hσ hd hm1 hm j θs g x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      pa_rowScale_self, hw] at h0
    have hsum : ∑ l ∈ Finset.univ.erase i,
        (Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
            * σ (pa σ θs x ⟨⟨m + 1, hm1⟩, l⟩)
          + Graph.weight θs ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
            * (deriv σ (pa σ θs x ⟨⟨m + 1, hm1⟩, l⟩)
              * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g))
        = ∑ l ∈ Finset.univ.erase i,
          (Graph.weight g ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
            + Graph.weight θ ⟨⟨m + 1, hm1⟩, l⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * (deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩)
                * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, l⟩) θs g)) :=
      Finset.sum_congr rfl fun l hl => by rw [hu l (Finset.ne_of_mem_erase hl), hw]
    rw [hsum] at h0
    linear_combination h0

/-! ### Density and continuity -/

/-- A function continuous at the points of an open set `U` which vanishes on a dense subset of
`U` vanishes on `U`. -/
theorem eq_zero_of_dense {E : Type*} [TopologicalSpace E] {U D : Set E} (hU : IsOpen U)
    (hD : Dense D) {F : E → ℝ} (hF : ∀ θ ∈ U, ContinuousAt F θ) (h0 : ∀ θ ∈ U ∩ D, F θ = 0) :
    ∀ θ ∈ U, F θ = 0 := by
  intro θ hθ
  by_contra hne
  have hcont : ContinuousOn F U := fun θ hθ => (hF θ hθ).continuousWithinAt
  have ho := hcont.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
  obtain ⟨θ', ⟨hθ'U, hθ'ne⟩, hθ'D⟩ := hD.inter_open_nonempty _ ho ⟨θ, hθ, hne⟩
  exact hθ'ne (h0 θ' ⟨hθ'U, hθ'D⟩)

/-- A pre-activation which is not constant on `ℝ` is not constant on `[0, 1]`. -/
theorem nonconst_Icc {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d wb).Param)
    (v : LayeredVertex d) (hnc : ∃ x x', pa σ θ x v ≠ pa σ θ x' v) :
    ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pa σ θ x v = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, x', hxx⟩ := hnc
  have han : AnalyticOnNhd ℝ (fun x => pa σ θ x v) univ := fun x _ =>
    analyticAt_pa_input hσ θ v x
  have hev : (fun x => pa σ θ x v) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => c := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with y hy
    exact hc y hy
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ _) hev
  exact hxx ((heq (mem_univ x)).trans (heq (mem_univ x')).symm)

/-- The set of parameters at which `u_v` is not constant on `[0, 1]` is dense, for `v` in a
layer `m + 1`. -/
theorem dense_nonconst_Icc {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ}
    (hm : m + 1 < h + 1) (i : Fin (d ⟨m + 1, hm⟩)) :
    Dense {θ : (layered d wb).Param |
      ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pa σ θ x ⟨⟨m + 1, hm⟩, i⟩ = c} :=
  (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm i (e₀ := onesParam)
    (fun _ _ => rfl)).mono fun θ hθ => nonconst_Icc hσ θ _ hθ

/-- The edge from `a` to `v` as a coordinate. -/
def edgeIdxOf (a v : LayeredVertex d) (hav : (layered d wb).adj a v) : (layered d wb).Index :=
  Sum.inl ⟨(a, v), hav⟩

theorem weight_eq_fderiv (Φ : (layered d wb).Param → ℝ) (θ : (layered d wb).Param)
    (a v : LayeredVertex d) (hav : (layered d wb).adj a v) :
    Graph.weight (∇ Φ θ) a v = fderiv ℝ Φ θ (EuclideanSpace.single (edgeIdxOf a v hav) 1) := by
  rw [fderiv_single_eq]
  exact weight_eq_apply (∇ Φ θ) ⟨(a, v), hav⟩

theorem continuous_weight (a v : LayeredVertex d) :
    Continuous fun θ : (layered d wb).Param => Graph.weight θ a v := by
  by_cases hav : (layered d wb).adj a v
  · have e : (fun θ : (layered d wb).Param => Graph.weight θ a v)
        = fun θ => EuclideanSpace.proj (edgeIdxOf a v hav) θ :=
      funext fun θ => weight_eq_apply θ ⟨(a, v), hav⟩
    rw [e]
    exact (EuclideanSpace.proj _).continuous
  · simp only [Graph.weight_of_not_adj _ hav]
    exact continuous_const

/-! ### The identities of `na-eq:three` -/

section split

variable {σ : ℝ → ℝ} {m : ℕ} (hm1 : m + 1 < h + 1) (hm : m + 1 + 1 < h + 1)
  (j : Fin (d ⟨m + 1 + 1, hm⟩)) (i : Fin (d ⟨m + 1, hm1⟩))

/-- The left side minus the right side of the first identity of `na-eq:three`. -/
noncomputable def splitDefect (P₁ P₂ : ℝ[X]) (σ : ℝ → ℝ) (Φ : (layered d wb).Param → ℝ)
    (θ : (layered d wb).Param) (x : ℝ) : ℝ :=
  Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
      * P₁.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
      * fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ)
    - fderiv ℝ Φ θ (EuclideanSpace.single (edgeIdxOf _ _ (show (layered d wb).adj
        ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)) 1)
      * P₂.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)

theorem continuousAt_splitDefect (hσ : AnalyticOnNhd ℝ σ univ) (P₁ P₂ : ℝ[X])
    {U : Set (layered d wb).Param} (hU : IsOpen U) {Φ : (layered d wb).Param → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ U) (x : ℝ) {θ : (layered d wb).Param} (hθ : θ ∈ U) :
    ContinuousAt (fun θ' => splitDefect hm1 hm j i P₁ P₂ σ Φ θ' x) θ := by
  have hσc : Continuous σ := hσ.continuous
  have hpa : Continuous fun θ' : (layered d wb).Param => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩ :=
    Graph.continuous_pre hσc (fun _ => x) _
  have hdΦ : ContinuousAt (fderiv ℝ Φ) θ :=
    (hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hθ)
  have hgrad : Continuous fun θ' : (layered d wb).Param =>
      ∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, i⟩) θ' :=
    (contDiff_gradient_of_contDiff (Graph.contDiff_pre hσ.contDiff (fun _ => x) _)).continuous
  unfold splitDefect
  refine ContinuousAt.sub (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_)
    (ContinuousAt.mul ?_ ?_)
  · exact (continuous_weight _ _).continuousAt
  · exact (P₁.continuous.comp hpa).continuousAt
  · exact hdΦ.clm_apply hgrad.continuousAt
  · exact hdΦ.clm_apply continuousAt_const
  · exact (P₂.continuous.comp hpa).continuousAt

/-- **The first identity of `na-eq:three`**, with the denominator cleared: if `Φ` is
annihilated by all `∇u_o(x)` on `U`, then `v_i P₁(u_i) F_i^x Φ = P₂(u_i) ∂_{v_i} Φ` on `U`,
for all inputs `x`. -/
theorem law_split_rel (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {U : Set (layered d wb).Param} (hU : IsOpen U)
    {Φ : (layered d wb).Param → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0) :
    ∀ θ ∈ U, ∀ x : ℝ, splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  -- at parameters where `u_i` is not constant on `[0, 1]`, for `x ∈ [0, 1]`
  have hA : ∀ θ ∈ U, (¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ = c) →
      ∀ x ∈ Icc (0 : ℝ) 1, splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x = 0 := by
    intro θ hθ hnc
    have hg : (fun x => pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩) ∈ An (Icc (0 : ℝ) 1) := fun x _ =>
      analyticAt_pa_input hσ θ _ x
    have hev1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ ∈ U := by
      refine nhdsWithin_le_nhds ?_
      refine (continuous_rowScale _ θ).continuousAt.preimage_mem_nhds ?_
      rw [rowScale_one]
      exact hU.mem_nhds hθ
    have hev2 := sepRelI_dense hσ A hg hnc (repSpace σ θ m hm1 i)
      (repSpace_le_An hσ θ m hm1 i _) 1
    have hevJ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[≠] (1 : ℝ),
        splitDefect hm1 hm j i A.P1 A.P2 σ Φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ) x = 0 := by
      intro x hx
      filter_upwards [hev1, hev2] with s hsU hs
      set θs := rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) s θ with hθs
      obtain ⟨v, hv, hrel⟩ := law_rowScale hσd hd hm1 hm j i θ s (∇ Φ θs) (fun x => by
        rw [← fderiv_gradient_comm]
        exact hann θs hsU x)
      have hαmem : (fun _ => Graph.weight (∇ Φ θs) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
          ∈ repSpace σ θ m hm1 i :=
        lowSpace_le_repSpace σ θ m hm1 i (const_mem_lowSpace σ θ m _ _)
      have hymem : (fun x => Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) θs (∇ Φ θs))
          ∈ repSpace σ θ m hm1 i := by
        refine lowSpace_le_repSpace σ θ m hm1 i ?_
        have hagree : ∀ idx, (tgt idx).1.val ≤ m → θs idx = θ idx := by
          intro idx hidx
          refine rowScale_apply_of_ne (fun e => ?_) s θ
          rw [e] at hidx
          have : m + 1 ≤ m := hidx
          omega
        exact Submodule.smul_mem _ (Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
          (fderiv_mem_lowSpace hσd hd hm1 i hagree (∇ Φ θs))
      have hconc := hs _ hαmem _ hymem v hv (fun x _ => hrel x) x hx
      have hw : Graph.weight θs ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          = Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ := by
        rw [hθs, weight_rowScale, ite_eq_right]
        intro e
        have := congrArg (fun v : LayeredVertex d => v.1.val) e
        simp at this
      unfold splitDefect
      rw [hw, pa_rowScale_self, fderiv_gradient_comm, ← weight_eq_fderiv]
      linear_combination hconc
    intro x hx
    have hlim : Tendsto (fun s => splitDefect hm1 hm j i A.P1 A.P2 σ Φ
        (rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ) x) (𝓝[≠] (1 : ℝ))
        (𝓝 (splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x)) := by
      have hc1 : Tendsto (fun s => rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) s θ)
          (𝓝[≠] (1 : ℝ)) (𝓝 θ) := by
        have := (continuous_rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) θ).tendsto 1
        rw [rowScale_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (continuousAt_splitDefect hm1 hm j i hσ A.P1 A.P2 hU hΦ x hθ).tendsto.comp hc1
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [hevJ x hx] with s hs
      exact hs.symm))
  -- all parameters of `U`, for `x ∈ [0, 1]`
  have hB : ∀ θ ∈ U, ∀ x ∈ Icc (0 : ℝ) 1, splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x = 0 := by
    intro θ hθ x hx
    exact eq_zero_of_dense hU (dense_nonconst_Icc hσ hc hd hd0 hm1 i)
      (fun θ' hθ' => continuousAt_splitDefect hm1 hm j i hσ A.P1 A.P2 hU hΦ x hθ')
      (fun θ' hθ' => hA θ' hθ'.1 hθ'.2 x hx) θ hθ
  -- all inputs
  intro θ hθ x
  have han : AnalyticOnNhd ℝ (fun x => splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x) univ := by
    intro x _
    unfold splitDefect
    have hp := analyticAt_pa_input hσ θ ⟨⟨m + 1, hm1⟩, i⟩ x
    refine AnalyticAt.sub (AnalyticAt.mul (AnalyticAt.mul analyticAt_const ?_) ?_)
      (AnalyticAt.mul analyticAt_const ?_)
    · exact (AnalyticOnNhd.eval_polynomial A.P1 _ (mem_univ _)).comp hp
    · exact analyticAt_fderiv_gradient_pa hσ Φ θ _ x
    · exact (AnalyticOnNhd.eval_polynomial A.P2 _ (mem_univ _)).comp hp
  have hev : (fun x => splitDefect hm1 hm j i A.P1 A.P2 σ Φ θ x) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun _ => 0 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with y hy
    exact hB θ hθ y hy
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ _) hev (mem_univ x)

/-- **Equation `na-eq:law` when `σ'` is rational**: `∂_{v_i} Φ = 0` on `U`. -/
theorem law_split_ratDeriv (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hind : Indep2 σ) {P Q : ℝ[X]} (hQ : ∀ z : ℝ, Q.eval z ≠ 0)
    (hdσ : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {U : Set (layered d wb).Param} (hU : IsOpen U)
    {Φ : (layered d wb).Param → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U)
    (hann : ∀ θ ∈ U, ∀ x : ℝ,
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = 0) :
    ∀ θ ∈ U, Graph.weight (∇ Φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set e := edgeIdxOf (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) ⟨⟨m + 1 + 1, hm⟩, j⟩
    (show (layered d wb).adj ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl) with he
  have hcont : ∀ θ ∈ U, ContinuousAt (fun θ' => fderiv ℝ Φ θ' (EuclideanSpace.single e 1)) θ :=
    fun θ hθ => ((hΦ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
      (hU.mem_nhds hθ)).clm_apply continuousAt_const
  have hA : ∀ θ ∈ U, (¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ = c) →
      fderiv ℝ Φ θ (EuclideanSpace.single e 1) = 0 := by
    intro θ hθ hnc
    have hg : (fun x => pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩) ∈ An (Icc (0 : ℝ) 1) := fun x _ =>
      analyticAt_pa_input hσ θ _ x
    have hev1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ ∈ U := by
      refine nhdsWithin_le_nhds ?_
      refine (continuous_rowScale _ θ).continuousAt.preimage_mem_nhds ?_
      rw [rowScale_one]
      exact hU.mem_nhds hθ
    have hev2 := sepRatDeriv_dense hσ hind hQ hdσ hg hnc (repSpace σ θ m hm1 i)
      (repSpace_le_An hσ θ m hm1 i _) 1
    have hevJ : ∀ᶠ s in 𝓝[≠] (1 : ℝ),
        fderiv ℝ Φ (rowScale ⟨⟨m + 1, hm1⟩, i⟩ s θ) (EuclideanSpace.single e 1) = 0 := by
      filter_upwards [hev1, hev2] with s hsU hs
      set θs := rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) s θ with hθs
      obtain ⟨v, hv, hrel⟩ := law_rowScale hσd hd hm1 hm j i θ s (∇ Φ θs) (fun x => by
        rw [← fderiv_gradient_comm]
        exact hann θs hsU x)
      have hαmem : (fun _ => Graph.weight (∇ Φ θs) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
          ∈ repSpace σ θ m hm1 i :=
        lowSpace_le_repSpace σ θ m hm1 i (const_mem_lowSpace σ θ m _ _)
      have hymem : (fun x => Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm1⟩, i⟩) θs (∇ Φ θs))
          ∈ repSpace σ θ m hm1 i := by
        refine lowSpace_le_repSpace σ θ m hm1 i ?_
        have hagree : ∀ idx, (tgt idx).1.val ≤ m → θs idx = θ idx := by
          intro idx hidx
          refine rowScale_apply_of_ne (fun e => ?_) s θ
          rw [e] at hidx
          have : m + 1 ≤ m := hidx
          omega
        exact Submodule.smul_mem _ (Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
          (fderiv_mem_lowSpace hσd hd hm1 i hagree (∇ Φ θs))
      have hconc := hs _ hαmem _ hymem v hv (fun x _ => hrel x) 0 ⟨le_rfl, zero_le_one⟩
      rw [he, ← weight_eq_fderiv]
      exact hconc
    have hc1 : Tendsto (fun s => rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) s θ)
        (𝓝[≠] (1 : ℝ)) (𝓝 θ) := by
      have := (continuous_rowScale (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) θ).tendsto 1
      rw [rowScale_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hcont θ hθ).tendsto.comp hc1) (tendsto_const_nhds.congr' (by
      filter_upwards [hevJ] with s hs
      exact hs.symm))
  intro θ hθ
  rw [weight_eq_fderiv Φ θ _ _
    (show (layered d wb).adj ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)]
  exact eq_zero_of_dense hU (dense_nonconst_Icc hσ hc hd hd0 hm1 i) hcont
    (fun θ' hθ' => hA θ' hθ'.1 hθ'.2) θ hθ

end split

end NonPoly

end ConservationLaws
