/-
**The theorem of Frobenius for commuting vector fields**: first integrals.

Project-independent; a candidate for Mathlib.

Let `Y : E → (V →L E)` be `C^n` (`n ≥ 1`) on a real Banach space, such that the fields `Y(·) a`,
`a ∈ V`, commute near `x₀` (`DY(x)(Y(x) a) b = DY(x)(Y(x) b) a`), and let `P : E →L V` with
`P ∘ Y(x₀) = id`. Then there is `H : E → ker P`, `C^n` near `x₀`, with `DH(x)(Y(x) a) = 0` near
`x₀` for all `a`, and `DH(x₀) k = k` for `k ∈ ker P`: the components of `H` are a complete set of
independent first integrals of the fields. Moreover, arbitrarily small open neighbourhoods `U` of
`x₀` are *plaque neighbourhoods*: `x₀ + H x ∈ U` for `x ∈ U`, and every function `G` differentiable
on `U` and killed by the fields on `U` satisfies `G x = G (x₀ + H x)` on `U`, so it is a function
of `H` on all of `U`.

Proof: `(a, k) ↦ Φ (a, x₀ + k)` (the time-one flow map of `Frobenius.exists_flowMap`) has
derivative `(b, k) ↦ Y(x₀) b + k` at `(0, 0)`, which is invertible; `H` is the second component
of its local inverse.
-/
import ConservationLaws.ForMathlib.Frobenius.FlowMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

open Set Filter Topology
open scoped ContDiff

namespace Frobenius

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The theorem of Frobenius for commuting fields** (graph form). -/
theorem exists_firstIntegrals_of_commute {n : ℕ∞} (hn : n ≠ 0) {Y : E → V →L[ℝ] E}
    (hY : ContDiff ℝ n Y) {x₀ : E}
    (hcomm : ∀ᶠ x in 𝓝 x₀, ∀ a b, fderiv ℝ Y x (Y x a) b = fderiv ℝ Y x (Y x b) a)
    (P : E →L[ℝ] V) (hP : ∀ a, P (Y x₀ a) = a) :
    ∃ H : E → LinearMap.ker (P : E →ₗ[ℝ] V), (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n H x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ a, fderiv ℝ H x (Y x a) = 0) ∧
      (∀ k : LinearMap.ker (P : E →ₗ[ℝ] V), fderiv ℝ H x₀ (k : E) = k) ∧
      ∀ s ∈ 𝓝 x₀, ∃ U ⊆ s, IsOpen U ∧ x₀ ∈ U ∧
        (∀ x ∈ U, x₀ + (H x : E) ∈ U ∧ H (x₀ + H x) = H x) ∧
        ∀ (G : E → F), DifferentiableOn ℝ G U → (∀ x ∈ U, ∀ a, fderiv ℝ G x (Y x a) = 0) →
          ∀ x ∈ U, G x = G (x₀ + H x) := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set K := LinearMap.ker (P : E →ₗ[ℝ] V) with hK
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker P).completeSpace_coe
  obtain ⟨Φ, hΦ0, hΦcd, hΦid, hΦd⟩ := exists_flowMap hn hY hcomm
  -- the map `(a, k) ↦ Φ (a, x₀ + k)`
  let Lj : V × K →L[ℝ] V × E :=
    (ContinuousLinearMap.fst ℝ V K).prod (K.subtypeL.comp (ContinuousLinearMap.snd ℝ V K))
  let j : V × K → V × E := fun q => ((0 : V), x₀) + Lj q
  have hj : ∀ q : V × K, j q = (q.1, x₀ + q.2) := fun q => by simp [j, Lj]
  have hjd : ∀ q, HasFDerivAt j Lj q := fun q => Lj.hasFDerivAt.const_add _
  let q₀ : V × K := (0, 0)
  have hjq₀ : j q₀ = ((0 : V), x₀) := by simp [hj, q₀]
  have hjt : Tendsto j (𝓝 q₀) (𝓝 ((0 : V), x₀)) := by
    have hjc : Continuous j := continuous_const.add Lj.continuous
    have := hjc.tendsto q₀
    rwa [hjq₀] at this
  let Ψ : V × K → E := fun q => Φ (j q)
  have hΨcd : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ n Ψ q := by
    filter_upwards [hjt.eventually hΦcd] with q hq
    exact hq.comp q ((contDiff_const.add Lj.contDiff).contDiffAt)
  have hΨ0 : Ψ q₀ = x₀ := by simp [Ψ, hjq₀, hΦ0]
  have hΨd : ∀ᶠ q in 𝓝 q₀, ∀ b, fderiv ℝ Ψ q (b, 0) = Y (Ψ q) b := by
    filter_upwards [hjt.eventually hΦd, hjt.eventually hΦcd] with q hq hqcd b
    have hd : HasFDerivAt Ψ (fderiv ℝ Φ (j q) ∘L Lj) q :=
      (hqcd.differentiableAt hn0).hasFDerivAt.comp q (hjd q)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
    have : Lj (b, 0) = (b, 0) := by simp [Lj]
    rw [this, hq]
  have hΨcd0 : ContDiffAt ℝ n Ψ q₀ := hΨcd.self_of_nhds
  -- the derivative at `q₀`
  have hΨk : ∀ k : K, fderiv ℝ Ψ q₀ (0, k) = k := by
    have h1 : HasFDerivAt (fun k : K => Ψ (0, k))
        (fderiv ℝ Ψ q₀ ∘L ContinuousLinearMap.inr ℝ V K) 0 :=
      (hΨcd0.differentiableAt hn0).hasFDerivAt.comp (0 : K)
        (ContinuousLinearMap.inr ℝ V K).hasFDerivAt
    have h2 : HasFDerivAt (fun k : K => x₀ + (k : E)) K.subtypeL 0 :=
      K.subtypeL.hasFDerivAt.const_add x₀
    have ht : Tendsto (fun k : K => x₀ + (k : E)) (𝓝 0) (𝓝 x₀) := by
      have hc : Continuous fun k : K => x₀ + (k : E) := continuous_const.add continuous_subtypeVal
      simpa using hc.tendsto 0
    have h3 : (fun k : K => Ψ (0, k)) =ᶠ[𝓝 0] fun k : K => x₀ + (k : E) := by
      filter_upwards [ht.eventually hΦid] with k hk
      simp only [Ψ, hj]
      exact hk
    have := (h1.congr_of_eventuallyEq h3.symm).unique h2
    intro k
    exact DFunLike.congr_fun this k
  -- the derivative at `q₀` is the isomorphism `(b, k) ↦ Y x₀ b + k`
  let f₁ : V × K →L[ℝ] E :=
    (Y x₀).comp (ContinuousLinearMap.fst ℝ V K) + K.subtypeL.comp (ContinuousLinearMap.snd ℝ V K)
  have hmem : ∀ w : E, (ContinuousLinearMap.id ℝ E - (Y x₀).comp P) w ∈ K := by
    intro w
    simp [hK, hP]
  let f₂ : E →L[ℝ] V × K :=
    P.prod ((ContinuousLinearMap.id ℝ E - (Y x₀).comp P).codRestrict K hmem)
  have hPk : ∀ k : K, P k = 0 := fun k => k.2
  let e : (V × K) ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap f₁ f₂
    (ContinuousLinearMap.ext fun w => by simp [f₁, f₂])
    (ContinuousLinearMap.ext fun q => by
      ext
      · simp [f₁, f₂, hP, hPk]
      · simp [f₁, f₂, hP, hPk])
  have he : fderiv ℝ Ψ q₀ = (e : V × K →L[ℝ] E) := by
    refine ContinuousLinearMap.ext fun q => ?_
    have hq : q = (q.1, 0) + (0, q.2) := by simp
    rw [hq, map_add, map_add, hΨd.self_of_nhds, hΨk, hΨ0]
    simp [e, f₁]
  have hΨhd : HasFDerivAt Ψ (e : V × K →L[ℝ] E) q₀ := by
    rw [← he]
    exact (hΨcd0.differentiableAt hn0).hasFDerivAt
  -- the local inverse
  let PH := hΨcd0.toOpenPartialHomeomorph Ψ hΨhd hn0
  have hPH : (PH : V × K → E) = Ψ := rfl
  have hsrc : q₀ ∈ PH.source := hΨcd0.mem_toOpenPartialHomeomorph_source hΨhd hn0
  have htgt : x₀ ∈ PH.target := by
    have := hΨcd0.image_mem_toOpenPartialHomeomorph_target hΨhd hn0
    rwa [hΨ0] at this
  have hsymm0 : PH.symm x₀ = q₀ := by
    rw [← hΨ0]
    exact PH.left_inv hsrc
  let H : E → K := fun x => (PH.symm x).2
  refine ⟨H, ?_⟩
  -- good parameters
  have hcont : ContinuousAt (fderiv ℝ Ψ) q₀ :=
    (hΨcd0.fderiv_right (m := 0) (by simpa using ENat.one_le_iff_ne_zero_withTop.2 hn0)).continuousAt
  have hinv : ∀ᶠ q in 𝓝 q₀, (fderiv ℝ Ψ q).IsInvertible :=
    hcont.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds (by
      rw [he]; exact ContinuousLinearMap.isInvertible_equiv))
  have hgood : ∀ᶠ q in 𝓝 q₀, q ∈ PH.source ∧ ContDiffAt ℝ n Ψ q ∧ (fderiv ℝ Ψ q).IsInvertible ∧
      ∀ b, fderiv ℝ Ψ q (b, 0) = Y (Ψ q) b :=
    (show ∀ᶠ q in 𝓝 q₀, q ∈ PH.source from PH.open_source.mem_nhds hsrc).and
      (hΨcd.and (hinv.and hΨd))
  have hsymmt : Tendsto PH.symm (𝓝 x₀) (𝓝 q₀) := by
    have := (PH.continuousAt_symm htgt).tendsto
    rwa [hsymm0] at this
  have hgoodx : ∀ᶠ x in 𝓝 x₀, x ∈ PH.target ∧ (PH.symm x ∈ PH.source ∧
      ContDiffAt ℝ n Ψ (PH.symm x) ∧ (fderiv ℝ Ψ (PH.symm x)).IsInvertible ∧
      ∀ b, fderiv ℝ Ψ (PH.symm x) (b, 0) = Y (Ψ (PH.symm x)) b) :=
    (show ∀ᶠ x in 𝓝 x₀, x ∈ PH.target from PH.open_target.mem_nhds htgt).and
      (hsymmt.eventually hgood)
  -- smoothness of `H`
  have hHcd : ∀ x, x ∈ PH.target → ContDiffAt ℝ n Ψ (PH.symm x) →
      (fderiv ℝ Ψ (PH.symm x)).IsInvertible → ContDiffAt ℝ n H x := by
    intro x hx hcd hinvx
    obtain ⟨e', he'⟩ := hinvx
    have hd : HasFDerivAt PH (e' : V × K →L[ℝ] E) (PH.symm x) := by
      rw [he']
      exact (hcd.differentiableAt hn0).hasFDerivAt
    exact (ContinuousLinearMap.snd ℝ V K).contDiff.contDiffAt.comp x
      (PH.contDiffAt_symm hx hd hcd)
  -- `H ∘ Ψ = snd` near a point of the source, hence `DH (Ψ q) ∘ DΨ q = snd`
  have hchain : ∀ q ∈ PH.source, ContDiffAt ℝ n Ψ q → DifferentiableAt ℝ H (Ψ q) →
      ∀ v, fderiv ℝ H (Ψ q) (fderiv ℝ Ψ q v) = v.2 := by
    intro q hq hcd hHd v
    have h1 : HasFDerivAt (fun q' => H (Ψ q')) (fderiv ℝ H (Ψ q) ∘L fderiv ℝ Ψ q) q :=
      hHd.hasFDerivAt.comp q (hcd.differentiableAt hn0).hasFDerivAt
    have h2 : (fun q' => H (Ψ q')) =ᶠ[𝓝 q] Prod.snd := by
      filter_upwards [PH.open_source.mem_nhds hq] with q' hq'
      simp only [H]
      rw [← hPH, PH.left_inv hq']
    have := h1.congr_of_eventuallyEq h2.symm |>.unique (hasFDerivAt_snd (p := q))
    exact DFunLike.congr_fun this v
  -- the plaques: on `U = Ψ (ball × ball)` a function killed by the fields factors through `H`
  have hloc : ∀ s ∈ 𝓝 x₀, ∃ U ⊆ s, IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, x₀ + (H x : E) ∈ U ∧ H (x₀ + H x) = H x) ∧
      ∀ (G : E → F), DifferentiableOn ℝ G U → (∀ x ∈ U, ∀ a, fderiv ℝ G x (Y x a) = 0) →
        ∀ x ∈ U, G x = G (x₀ + H x) := by
    intro s hs
    have hΨt : Tendsto Ψ (𝓝 q₀) (𝓝 x₀) := by
      have := hΨcd0.continuousAt.tendsto
      rwa [hΨ0] at this
    have hid : ∀ᶠ q in 𝓝 q₀, Φ ((0 : V), x₀ + (q.2 : E)) = x₀ + q.2 := by
      have ht : Tendsto (fun q : V × K => x₀ + (q.2 : E)) (𝓝 q₀) (𝓝 x₀) := by
        have hc : Continuous fun q : V × K => x₀ + (q.2 : E) :=
          continuous_const.add (continuous_subtypeVal.comp continuous_snd)
        simpa [q₀] using hc.tendsto q₀
      exact ht.eventually hΦid
    obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1
      ((hgood.and hid).and (hΨt.eventually hs))
    set B := Metric.ball q₀ ε with hBdef
    have hmemB : ∀ (a : V) (k : K), (a, k) ∈ B ↔ ‖a‖ < ε ∧ ‖k‖ < ε := by
      intro a k
      simp [B, q₀, Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hBsrc : B ⊆ PH.source := fun q hq => (hB q hq).1.1.1
    have hHΨ : ∀ q ∈ B, H (Ψ q) = q.2 := by
      intro q hq
      simp only [H]
      rw [← hPH, PH.left_inv (hBsrc hq)]
    have hΨ0k : ∀ q ∈ B, Ψ ((0 : V), q.2) = x₀ + q.2 := by
      intro q hq
      simp only [Ψ, hj]
      exact (hB q hq).1.2
    have h0k : ∀ q ∈ B, ((0 : V), q.2) ∈ B := by
      rintro ⟨a, k⟩ hq
      rw [hmemB] at hq ⊢
      simpa [hε] using hq.2
    have hUo : IsOpen (PH '' B) := PH.isOpen_image_of_subset_source Metric.isOpen_ball hBsrc
    refine ⟨PH '' B, ?_, hUo, ⟨q₀, Metric.mem_ball_self hε, hΨ0⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hB q hq).2
    · rintro _ ⟨q, hq, rfl⟩
      rw [hPH, hHΨ q hq, ← hΨ0k q hq]
      exact ⟨⟨_, h0k q hq, rfl⟩, hHΨ _ (h0k q hq)⟩
    · rintro G hGd hGY _ ⟨⟨a, k⟩, hq, rfl⟩
      rw [hPH, hHΨ _ hq, ← hΨ0k _ hq]
      have hk : ‖k‖ < ε := ((hmemB a k).1 hq).2
      have hin : ∀ a' ∈ Metric.ball (0 : V) ε, (a', k) ∈ B := fun a' ha' =>
        (hmemB a' k).2 ⟨by simpa using ha', hk⟩
      have hdiff : ∀ a' ∈ Metric.ball (0 : V) ε,
          HasFDerivAt (fun a' : V => G (Ψ (a', k))) (0 : V →L[ℝ] F) a' := by
        intro a' ha'
        have hq' := hin a' ha'
        obtain ⟨⟨⟨-, hcd, -, hdY⟩, -⟩, -⟩ := hB _ hq'
        have hmemU : Ψ (a', k) ∈ PH '' B := ⟨_, hq', rfl⟩
        have hGa : DifferentiableAt ℝ G (Ψ (a', k)) := hGd.differentiableAt (hUo.mem_nhds hmemU)
        have hinl : HasFDerivAt (fun a' : V => ((a', k) : V × K))
            (ContinuousLinearMap.inl ℝ V K) a' :=
          (hasFDerivAt_id a').prodMk (hasFDerivAt_const k a')
        have hc := (hGa.hasFDerivAt.comp (a', k) (hcd.differentiableAt hn0).hasFDerivAt).comp a' hinl
        refine hc.congr_fderiv ?_
        ext b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        rw [hdY b]
        exact hGY _ hmemU b
      have := (convex_ball (0 : V) ε).is_const_of_fderivWithin_eq_zero
        (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt) (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
          exact (hdiff z hz).fderiv)
        (show a ∈ Metric.ball (0 : V) ε by simpa using ((hmemB a k).1 hq).1)
        (Metric.mem_ball_self hε)
      exact this
  refine ⟨?_, ?_, ?_, hloc⟩
  · filter_upwards [hgoodx] with x ⟨hx, _, hcd, hinvx, _⟩
    exact hHcd x hx hcd hinvx
  · filter_upwards [hgoodx] with x ⟨hx, hsx, hcd, hinvx, hdx⟩ a
    have hHd : DifferentiableAt ℝ H (Ψ (PH.symm x)) := by
      rw [← hPH, PH.right_inv hx]
      exact (hHcd x hx hcd hinvx).differentiableAt hn0
    have := hchain _ hsx hcd hHd (a, 0)
    rw [hdx a, ← hPH, PH.right_inv hx] at this
    exact this
  · intro k
    have hHd : DifferentiableAt ℝ H (Ψ q₀) := by
      rw [hΨ0]
      refine (hHcd x₀ htgt ?_ ?_).differentiableAt hn0
      · rw [hsymm0]; exact hΨcd0
      · rw [hsymm0, he]; exact ContinuousLinearMap.isInvertible_equiv
    have := hchain q₀ hsrc hΨcd0 hHd (0, k)
    rwa [hΨk, hΨ0] at this

end Frobenius
