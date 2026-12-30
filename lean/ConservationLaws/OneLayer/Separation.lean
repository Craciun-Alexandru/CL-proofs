/-
Step (i) of the proof of Proposition `prop:onelayer`: Lemma `na-lem:sep` for one row of the
two-layer network with biases.

Let `σ` be real analytic and not rational with `P₂ σ' + P₁ σ + P₀ = 0` (`NonPoly.RelData`; in
the paper `R σ' = σ - Q` with `R = -P₂/P₁`, `Q = -P₀/P₁`), and let `H` be a conservation law
on `U`. For the row `(w_k, b_k)` with `w_k ≠ 0` and every input `x`,
`a_k F_k(x) P₁(u_k(x)) = ∂_{a_k} H · P₂(u_k(x))`, `F_k(x) = ⟨∇_{w_k} H, x⟩ + ∂_{b_k} H`,
that is `a_k F_k = -R(u_k) ∂_{a_k} H` with the denominator cleared.

Proof as in the paper: on the segment `x + t e`, `t ∈ [0, 1]`, with `⟨w_k, e⟩ = 1`, the equation
of the law at the parameter with the row `(w_k, b_k)` scaled by `s` is a relation
`α σ(s g) + y σ'(s g) + v = 0` with `g(t) = u_k(x + t e)`, where `α, y, v` lie in a
finite-dimensional space of analytic functions which does not depend on `s` (the constants, `t`,
and `σ(u_j)`, `σ'(u_j)`, `t σ'(u_j)` for all `j`). Lemma `na-lem:sep` for generic scales
(`NonPoly.sepRelI_dense`) gives the identity at the scaled parameters for all `s ≠ 1` near `1`,
and it passes to `s = 1` by continuity.
-/
import ConservationLaws.OneLayer.Coords

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Polynomial _root_.ConservationLaws.Dilation

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

/-- The linear part `⟨w_k, e⟩` of `u_k`. -/
noncomputable def lw (θ : (layered D True).Param) (k : Fin (D 1))
    (e : (layered D True).Input → ℝ) : ℝ :=
  ∑ i, θ (iW hd k i) * e i

theorem u_line (θ : (layered D True).Param) (k : Fin (D 1)) (x e : (layered D True).Input → ℝ)
    (t : ℝ) : u hd θ k (x + t • e) = u hd θ k x + t * lw hd θ k e := by
  unfold u lw
  have h1 : ∑ i, θ (iW hd k i) * (x + t • e) i
      = ∑ i, θ (iW hd k i) * x i + t * ∑ i, θ (iW hd k i) * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  ring

theorem continuous_coord (idx : (layered D True).Index) :
    Continuous fun θ : (layered D True).Param => θ idx :=
  (EuclideanSpace.proj idx : (layered D True).Param →L[ℝ] ℝ).continuous

theorem continuous_u (k : Fin (D 1)) (x : (layered D True).Input → ℝ) :
    Continuous fun θ : (layered D True).Param => u hd θ k x := by
  unfold u
  exact (continuous_finsetSum _ fun i _ => (continuous_coord (iW hd k i)).mul continuous_const).add
    (continuous_coord _)

/-! ### Scaling the row of the hidden neuron `k` -/

@[simp] theorem tgt_iW (k : Fin (D 1)) (i : (layered D True).Input) :
    NonPoly.tgt (iW hd k i) = ⟨1, k⟩ := rfl

@[simp] theorem tgt_iB (k : Fin (D 1)) : NonPoly.tgt (iB hd k) = ⟨1, k⟩ := rfl

@[simp] theorem tgt_iA (k : Fin (D 1)) : NonPoly.tgt (iA hd k) = outV hd := rfl

theorem outV_ne_one (k : Fin (D 1)) : outV hd ≠ (⟨1, k⟩ : LayeredVertex D) := by
  intro h
  have := congrArg (fun v : LayeredVertex D => v.1.val) h
  simp [outV] at this

theorem rowScale_iA (k j : Fin (D 1)) (s : ℝ) (θ : (layered D True).Param) :
    NonPoly.rowScale (⟨1, k⟩ : LayeredVertex D) s θ (iA hd j) = θ (iA hd j) :=
  NonPoly.rowScale_apply_of_ne (show NonPoly.tgt (iA hd j) ≠ ⟨1, k⟩ from outV_ne_one hd k) s θ

theorem u_rowScale_self (k : Fin (D 1)) (s : ℝ) (θ : (layered D True).Param)
    (x : (layered D True).Input → ℝ) :
    u hd (NonPoly.rowScale (⟨1, k⟩ : LayeredVertex D) s θ) k x = s * u hd θ k x := by
  simp only [u, NonPoly.rowScale_apply, tgt_iW, tgt_iB, ite_true]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]

theorem u_rowScale_ne {k j : Fin (D 1)} (hjk : j ≠ k) (s : ℝ) (θ : (layered D True).Param)
    (x : (layered D True).Input → ℝ) :
    u hd (NonPoly.rowScale (⟨1, k⟩ : LayeredVertex D) s θ) j x = u hd θ j x := by
  have hne : (⟨1, j⟩ : LayeredVertex D) ≠ ⟨1, k⟩ := by
    intro h
    exact hjk (by simpa using h)
  simp only [u, NonPoly.rowScale_apply, tgt_iW, tgt_iB, hne, ite_false]

/-! ### The space of coefficients -/

section space

variable (σ : ℝ → ℝ) (θ : (layered D True).Param) (x e : (layered D True).Input → ℝ)

/-- The functions spanning the space of coefficients: `1`, `t`, and `σ(u_j)`, `σ'(u_j)`,
`t σ'(u_j)` along the segment `x + t e`, for all hidden neurons `j`. -/
noncomputable def fam : Fin 2 ⊕ (Fin (D 1) × Fin 3) → ℝ → ℝ :=
  Sum.elim ![fun _ => 1, fun t => t] fun p =>
    ![fun t => σ (u hd θ p.1 (x + t • e)), fun t => deriv σ (u hd θ p.1 (x + t • e)),
      fun t => t * deriv σ (u hd θ p.1 (x + t • e))] p.2

/-- The space of coefficients; it does not depend on the scale of any row. -/
noncomputable def coefSpace : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range (fam hd σ θ x e))

instance : Module.Finite ℝ (coefSpace hd σ θ x e) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem fam_mem (j) : fam hd σ θ x e j ∈ coefSpace hd σ θ x e :=
  Submodule.subset_span ⟨j, rfl⟩

theorem analyticAt_u_line (j : Fin (D 1)) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => u hd θ j (x + t • e)) t := by
  have h : (fun t : ℝ => u hd θ j (x + t • e)) = fun t => u hd θ j x + t * lw hd θ j e :=
    funext fun t => u_line hd θ j x e t
  rw [h]
  exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)

theorem coefSpace_le_An (hσ : AnalyticOnNhd ℝ σ univ) :
    coefSpace hd σ θ x e ≤ An (Icc (0 : ℝ) 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩ t _
  rcases j with j | ⟨j, l⟩
  · fin_cases j
    · exact analyticAt_const
    · exact analyticAt_id
  · have h1 : AnalyticAt ℝ (fun t => σ (u hd θ j (x + t • e))) t :=
      (hσ _ (mem_univ _)).comp (f := fun t => u hd θ j (x + t • e)) (analyticAt_u_line hd θ x e j t)
    have h2 : AnalyticAt ℝ (fun t => deriv σ (u hd θ j (x + t • e))) t :=
      (hσ.deriv _ (mem_univ _)).comp (f := fun t => u hd θ j (x + t • e))
        (analyticAt_u_line hd θ x e j t)
    fin_cases l
    · exact h1
    · exact h2
    · exact analyticAt_id.mul h2

end space

/-! ### The identity -/

/-- `a_k F_k(x) P₁(u_k(x)) - ∂_{a_k} H · P₂(u_k(x))` at the parameter `θ`. -/
noncomputable def sepDefect (P₁ P₂ : ℝ[X]) (H : (layered D True).Param → ℝ) (k : Fin (D 1))
    (x : (layered D True).Input → ℝ) (θ : (layered D True).Param) : ℝ :=
  θ (iA hd k) * u hd (∇ H θ) k x * P₁.eval (u hd θ k x) - (∇ H θ) (iA hd k) * P₂.eval (u hd θ k x)

theorem continuousAt_sepDefect (P₁ P₂ : ℝ[X]) {U : Set (layered D True).Param} (hU : IsOpen U)
    {H : (layered D True).Param → ℝ} (hH : ContDiffOn ℝ 1 H U) (k : Fin (D 1))
    (x : (layered D True).Input → ℝ) {θ : (layered D True).Param} (hθ : θ ∈ U) :
    ContinuousAt (sepDefect hd P₁ P₂ H k x) θ := by
  have hg : ContinuousAt (∇ H) θ :=
    (Family.continuousOn_gradient hU hH).continuousAt (hU.mem_nhds hθ)
  have hgc : ∀ idx, ContinuousAt (fun θ' => (∇ H θ') idx) θ := fun idx =>
    (continuous_coord idx).continuousAt.comp hg
  have hgu : ContinuousAt (fun θ' => u hd (∇ H θ') k x) θ := by
    unfold u
    exact (tendsto_finsetSum _ fun i _ => (hgc (iW hd k i)).mul continuousAt_const).add
      (hgc (iB hd k))
  have hu := (continuous_u hd k x).continuousAt (x := θ)
  unfold sepDefect
  exact (((continuous_coord _).continuousAt.mul hgu).mul
    ((P₁.continuous.continuousAt).comp hu)).sub ((hgc _).mul ((P₂.continuous.continuousAt).comp hu))

/-- **Step (i) of Proposition `prop:onelayer`: Lemma `na-lem:sep` for the row `(w_k, b_k)`.**
If `w_k ≠ 0`, then for every input `x`,
`a_k F_k(x) P₁(u_k(x)) = ∂_{a_k} H · P₂(u_k(x))`, where `F_k(x) = ⟨∇_{w_k} H, x⟩ + ∂_{b_k} H`. -/
theorem separation {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
    {U : Set (layered D True).Param} (hU : IsOpen U) {H : (layered D True).Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered D True).family σ ∅).field θ x o⟫ = 0)
    {θ : (layered D True).Param} (hθ : θ ∈ U) (k : Fin (D 1))
    (hw : ∃ i, θ (iW hd k i) ≠ 0) (x : (layered D True).Input → ℝ) :
    θ (iA hd k) * u hd (∇ H θ) k x * A.P1.eval (u hd θ k x)
      = (∇ H θ) (iA hd k) * A.P2.eval (u hd θ k x) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  obtain ⟨i₀, hi₀⟩ := hw
  -- the direction `e` with `⟨w_k, e⟩ = 1`
  set e : (layered D True).Input → ℝ := Pi.single i₀ (θ (iW hd k i₀))⁻¹ with he
  have hle : lw hd θ k e = 1 := by
    simp only [lw, he, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact mul_inv_cancel₀ hi₀
  set g : ℝ → ℝ := fun t => u hd θ k x + t with hg
  have hgline : ∀ t, u hd θ k (x + t • e) = g t := fun t => by
    rw [u_line, hle, mul_one]
  have hgA : g ∈ An (Icc (0 : ℝ) 1) := fun t _ => analyticAt_const.add analyticAt_id
  have hgc : ¬ ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, g t = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    simp only [hg] at h0 h1
    linarith
  set V := coefSpace hd σ θ x e
  have hsep := NonPoly.sepRelI_dense hσ A hgA hgc V (coefSpace_le_An hd σ θ x e hσ) 1
  set θs : ℝ → (layered D True).Param := fun s =>
    NonPoly.rowScale (⟨1, k⟩ : LayeredVertex D) s θ with hθs
  have hθs1 : θs 1 = θ := NonPoly.rowScale_one _ θ
  have hcont : Continuous θs := NonPoly.continuous_rowScale _ θ
  have hev1 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), θs s ∈ U := by
    refine nhdsWithin_le_nhds ?_
    refine hcont.continuousAt.preimage_mem_nhds ?_
    rw [hθs1]
    exact hU.mem_nhds hθ
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℝ), sepDefect hd A.P1 A.P2 H k x (θs s) = 0 := by
    filter_upwards [hev1, hsep] with s hsU hs
    set ξ := ∇ H (θs s) with hξ
    -- the equation of the law at `θs s` along the segment
    have hrel : ∀ t ∈ Icc (0 : ℝ) 1,
        (fun _ => ξ (iA hd k)) t * σ (s * g t)
          + (fun t => θ (iA hd k) * (u hd ξ k x + t * lw hd ξ k e)) t * deriv σ (s * g t)
          + (fun t => ∑ j ∈ univ.erase k, (ξ (iA hd j) * σ (u hd θ j (x + t • e))
              + θ (iA hd j) * deriv σ (u hd θ j (x + t • e))
                * (u hd ξ j x + t * lw hd ξ j e)) + ξ (iO hd)) t = 0 := by
      intro t _
      have h0 := law_coord hd hσd hlaw hsU (x + t • e)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
      rw [u_rowScale_self, rowScale_iA, hgline, u_line] at h0
      have hsum : ∑ j ∈ univ.erase k, (ξ (iA hd j) * σ (u hd (θs s) j (x + t • e))
            + (θs s) (iA hd j) * deriv σ (u hd (θs s) j (x + t • e)) * u hd ξ j (x + t • e))
          = ∑ j ∈ univ.erase k, (ξ (iA hd j) * σ (u hd θ j (x + t • e))
            + θ (iA hd j) * deriv σ (u hd θ j (x + t • e))
              * (u hd ξ j x + t * lw hd ξ j e)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [u_rowScale_ne hd (Finset.ne_of_mem_erase hj), rowScale_iA, u_line hd ξ j x e t]
      rw [hsum] at h0
      simp only
      linear_combination h0
    have hαmem : (fun _ : ℝ => ξ (iA hd k)) ∈ V := by
      have := Submodule.smul_mem V (ξ (iA hd k)) (fam_mem hd σ θ x e (Sum.inl 0))
      convert this using 1
      funext t
      simp [fam]
    have hymem : (fun t => θ (iA hd k) * (u hd ξ k x + t * lw hd ξ k e)) ∈ V := by
      have := Submodule.add_mem V
        (Submodule.smul_mem V (θ (iA hd k) * u hd ξ k x) (fam_mem hd σ θ x e (Sum.inl 0)))
        (Submodule.smul_mem V (θ (iA hd k) * lw hd ξ k e) (fam_mem hd σ θ x e (Sum.inl 1)))
      convert this using 1
      funext t
      simp [fam]
      ring
    have hvmem : (fun t => ∑ j ∈ univ.erase k, (ξ (iA hd j) * σ (u hd θ j (x + t • e))
        + θ (iA hd j) * deriv σ (u hd θ j (x + t • e)) * (u hd ξ j x + t * lw hd ξ j e))
          + ξ (iO hd)) ∈ V := by
      have hterm : ∀ j : Fin (D 1), (fun t => ξ (iA hd j) * σ (u hd θ j (x + t • e))
          + θ (iA hd j) * deriv σ (u hd θ j (x + t • e)) * (u hd ξ j x + t * lw hd ξ j e))
            ∈ V := by
        intro j
        have := Submodule.add_mem V (Submodule.add_mem V
          (Submodule.smul_mem V (ξ (iA hd j)) (fam_mem hd σ θ x e (Sum.inr (j, 0))))
          (Submodule.smul_mem V (θ (iA hd j) * u hd ξ j x)
            (fam_mem hd σ θ x e (Sum.inr (j, 1)))))
          (Submodule.smul_mem V (θ (iA hd j) * lw hd ξ j e) (fam_mem hd σ θ x e (Sum.inr (j, 2))))
        convert this using 1
        funext t
        simp [fam]
        ring
      have hc := Submodule.smul_mem V (ξ (iO hd)) (fam_mem hd σ θ x e (Sum.inl 0))
      have := Submodule.add_mem V (Submodule.sum_mem V (t := univ.erase k) fun j _ => hterm j) hc
      convert this using 1
      funext t
      simp [fam, Finset.sum_apply]
    have h := hs _ hαmem _ hymem _ hvmem hrel 0 ⟨le_rfl, zero_le_one⟩
    simp only [hg, zero_mul, add_zero] at h
    unfold sepDefect
    rw [rowScale_iA, u_rowScale_self]
    linear_combination h
  have hlim : Tendsto (fun s => sepDefect hd A.P1 A.P2 H k x (θs s)) (𝓝[≠] (1 : ℝ))
      (𝓝 (sepDefect hd A.P1 A.P2 H k x θ)) := by
    have hc1 : Tendsto θs (𝓝[≠] (1 : ℝ)) (𝓝 θ) := by
      have := hcont.tendsto 1
      rw [hθs1] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (continuousAt_sepDefect hd A.P1 A.P2 hU hH k x hθ).tendsto.comp hc1
  have h0 : sepDefect hd A.P1 A.P2 H k x θ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with s hs
      exact hs.symm))
  unfold sepDefect at h0
  linear_combination h0

end OneLayer

end ConservationLaws
