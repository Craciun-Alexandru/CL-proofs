/-
Section `an-dilation` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The remaining linear dependence": "If `R` is not a Laurent polynomial ... (3) forces
`s_i = 0` by the dilation test", with and without biases, for every real-analytic `σ` which is
not rational (no assumption on transcendence).
-/
import ConservationLaws.Algebraic.Data
import ConservationLaws.PolyExp.Unbiased

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp
  ConservationLaws.AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop} {σ : ℝ → ℝ}

/-- If the denominator of `R = N/D` (lowest terms) is not a monomial, only finitely many
dilates `R(su)` lie in a finite-dimensional space. -/
theorem finite_bad_nonLaurent {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {u : ℝ → ℝ}
    (hc : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = c) {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hD : D ≠ 0) (hnl : ∀ (κ : ℝ) (e : ℕ), D ≠ C κ * X ^ e) : (BadS V N D u).Finite := by
  by_contra hinf
  obtain ⟨κ, e, -, hDe, -⟩ := dil_structure hc hn hcop hD (Set.not_finite.mp hinf)
  exact hnl κ e hDe

/-- All weights are nonzero and (3) descends in the layers `1, …, N`. -/
def GoodS (σ : ℝ → ℝ) (N : ℕ) (θ : (layered d wb).Param) : Prop :=
  Nz θ ∧ ∀ n < N, StarP σ (pr σ θ) n (lev d (n + 1))

theorem GoodS_congr {θ θ' : (layered d wb).Param} {N : ℕ} (hw : Nz θ')
    (hpr : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v) (H : GoodS σ N θ) :
    GoodS σ N θ' :=
  ⟨hw, fun n hn => StarP_congr (fun v hv => hpr v (by omega))
    (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (H.2 n hn)⟩

theorem prS_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {θ : (layered d wb).Param} {N : ℕ}
    (hG : GoodS σ N θ) {v : LayeredVertex d} (hv1 : 0 < v.1.val) (hv : v.1.val ≤ N + 1) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
  cases n with
  | zero =>
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    rw [pr_one hd hd0 hn] at h0 h1
    have hw : Graph.weight θ (a0 hd) v ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v.1.val
      rw [hn]
      rfl)
    apply hw
    linarith
  | succ n =>
    have hS := hG.2 n (by omega)
    have key := hS (fun a => Graph.weight θ a v) (fun _ => 0) (fun _ => Submodule.zero_mem _)
      (Graph.bias θ v - c) (fun x hx => by
        have h1 := hc x hx
        rw [pr_succ hd hn] at h1
        simp only [Pi.zero_apply, mul_zero, add_zero]
        linarith)
    have hlt := v.1.isLt
    let a : LayeredVertex d := ⟨⟨n + 1, by omega⟩, ⟨0, hd _⟩⟩
    have hw : Graph.weight θ a v ≠ 0 := hG.1 _ _ (by
      show n + 1 + 1 = v.1.val
      omega)
    exact hw (key a (mem_lev.mpr rfl)).1

/-- **One row**: scaling the row of `v0` by a generic factor near `1` extends the descent of
(3) from `T` to `T ∪ {v0}`. -/
theorem scale_stepS (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hR : P1 * RN = -(P2 * RD))
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {N : ℕ} {θ : (layered d wb).Param}
    (hG : GoodS σ N θ) {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : StarP σ (pr σ θ) N T)
    (hbadR : (BadS (VS σ (pr σ θ) N) RN RD (pr σ θ v0)).Finite)
    {O : Set (layered d wb).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, GoodS σ N θ' ∧ StarP σ (pr σ θ') N (insert v0 T) := by
  have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have hgc := prS_nonconst hd hd0 hG (v := v0) (by omega) (by omega)
  have hgcont : ContinuousOn (pr σ θ v0) (Set.Icc (0 : ℝ) 1) :=
    AnalyticOnNhd.continuousOn hg
  haveI := VS_finite σ (pr σ θ) N
  have hV : VS σ (pr σ θ) N ≤ An (Set.Icc (0 : ℝ) 1) := VS_le_An hσ hPan N
  let E : Submodule ℝ (ℝ → ℝ) := VS σ (pr σ θ) N ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
    (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
      ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x))))
  haveI : Module.Finite ℝ E := by
    show Module.Finite ℝ (VS σ (pr σ θ) N ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
      (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
        ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hE : E ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hV (iSup_le fun a => sup_le ?_ ?_)
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      simpa using comp_mem_An hσ (hPan a.1) 1
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
  let D : ℕ := P0.natDegree + P1.natDegree + P2.natDegree
  have hEP : powSpace (pr σ θ v0) E D ≤ An (Set.Icc (0 : ℝ) 1) := powSpace_le_An hg hE D
  have hsep := sep_dense hσ hind hg hgc (powSpace (pr σ θ v0) E D) hEP 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  have hcont : Continuous fun s : ℝ => scaleRow θ v0 s := by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ v0 s ∈ O := by
    have h1 : scaleRow θ v0 1 ∈ O := by
      unfold scaleRow
      simpa using hθ
    exact ((hcont.tendsto 1).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hnR := eventually_notMem_of_finite hbadR 1
  obtain ⟨s, ⟨⟨⟨hs, hs0⟩, hsO⟩, hsR⟩⟩ := (((hsep.and hne0).and hO').and hnR).exists
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
  have hnz : Nz (scaleRow θ v0 s) := by
    intro a v hadj
    rw [weight_scaleRow]
    split_ifs
    · exact mul_ne_zero hs0 (hG.1 a v hadj)
    · exact hG.1 a v hadj
  have hVS : VS σ (pr σ (scaleRow θ v0 s)) N = VS σ (pr σ θ) N := VS_congr N h1
  have hS' : StarP σ (pr σ (scaleRow θ v0 s)) N T :=
    StarP_congr (fun v hv => (h1 v hv).symm) (fun a ha => (h2 a (hT a ha) (hTne a ha)).symm) hS
  have hmem : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a, δ a ∈ VS σ (pr σ θ) N) →
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)) ∈ E := by
    intro c δ hδ
    have e : (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
        = ∑ a ∈ T.attach, (c a.1 • (fun x => σ (pr σ θ a.1 x))
            + (fun x => deriv σ (pr σ θ a.1 x)) * δ a.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      exact (Finset.sum_attach T
        (fun a => c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)).symm
    rw [e]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      a ?_)
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right ⟨δ a.1, hδ a.1, rfl⟩)
  have hVE : VS σ (pr σ θ) N ≤ E := le_sup_left
  have elim : ∀ (c0 : ℝ) (δ0 : ℝ → ℝ), δ0 ∈ VS σ (pr σ θ) N → ∀ w' ∈ E,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, w' x + c0 * σ (s * pr σ θ v0 x)
        + deriv σ (s * pr σ θ v0 x) * δ0 x = 0) →
      c0 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, δ0 x = 0 := by
    intro c0 δ0 hδ0 w' hw' hrel'
    have hP2D : (scl P2 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have hP1D : (scl P1 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have hP0D : (scl P0 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have key := hs
      (fun x => (scl P2 s).eval (pr σ θ v0 x) * w' x
        - (scl P0 s).eval (pr σ θ v0 x) * δ0 x)
      (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D hw')
        (eval_mul_mem_powSpace _ hP0D (hVE hδ0)))
      (fun x => (scl P2 s).eval (pr σ θ v0 x) * (fun _ : ℝ => c0) x
        - (scl P1 s).eval (pr σ θ v0 x) * δ0 x)
      (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D (hVE (const_mem_VS σ _ N c0)))
        (eval_mul_mem_powSpace _ hP1D (hVE hδ0)))
      (fun x hx => by
        have e1 := hrel' x hx
        have e2 := hrel (s * pr σ θ v0 x)
        simp only [eval_scl]
        linear_combination P2.eval (s * pr σ θ v0 x) * e1 - δ0 x * e2)
    simp only [eval_scl] at key
    have hP1ne : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, P1.eval (s * pr σ θ v0 x) = 0 := fun h0 =>
      hP1 (poly_zero_of_vals hgcont hgc hs0 P1 h0)
    have hsg : (fun x => s * pr σ θ v0 x) ∈ An (Set.Icc (0 : ℝ) 1) :=
      (An _).smul_mem s hg
    have hP1c : ContinuousOn (fun x => P1.eval (s * pr σ θ v0 x)) (Set.Icc (0 : ℝ) 1) :=
      AnalyticOnNhd.continuousOn (eval_comp_mem_An P1 hsg)
    by_cases hc0 : c0 = 0
    · refine ⟨hc0, cancel_An (hV hδ0) hP1c (fun x hx => ?_) hP1ne⟩
      have := key x hx
      rw [hc0] at this
      linarith
    · exfalso
      apply hsR
      refine ⟨hs0, (-1 / c0) • δ0, Submodule.smul_mem _ _ hδ0, ?_⟩
      have hf : (fun x => RN.eval (s * pr σ θ v0 x)
          - RD.eval (s * pr σ θ v0 x) * ((-1 / c0) • δ0) x) ∈ An (Set.Icc (0 : ℝ) 1) :=
        Submodule.sub_mem _ (eval_comp_mem_An RN hsg)
          ((mem_An.mp (eval_comp_mem_An RD hsg)).mul
            (hV (Submodule.smul_mem _ _ hδ0)))
      have hz := cancel_An hf hP1c (fun x hx => by
        have e1 := key x hx
        have e2 := congrArg (eval (s * pr σ θ v0 x)) hR
        simp only [eval_mul, eval_neg] at e2
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination c0 * e2 - RD.eval (s * pr σ θ v0 x) * e1) hP1ne
      intro x hx
      linarith [hz x hx]
  have hrw : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (pr σ (scaleRow θ v0 s) a x)
        + deriv σ (pr σ (scaleRow θ v0 s) a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [h2 a (hT a ha) (hTne a ha)]
  refine ⟨scaleRow θ v0 s, hsO, GoodS_congr hnz (fun v hv => (h1 v hv).symm) hG, ?_⟩
  intro c δ hδ β hrel'
  rw [hVS] at hδ
  have hel := elim (c v0) (δ v0) (hδ v0)
    (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) + β)
    (Submodule.add_mem _ (hmem c δ hδ) (hVE (const_mem_VS σ _ N β)))
    (fun x hx => by
      have e1 := hrel' x hx
      rw [Finset.sum_insert hv0T, hrw, h3] at e1
      linarith)
  have hrest := hS' c δ (fun a => by rw [hVS]; exact hδ a) β (fun x hx => by
    have e1 := hrel' x hx
    rw [Finset.sum_insert hv0T, hel.1, hel.2 x hx] at e1
    linarith)
  intro a ha
  rcases mem_insert.mp ha with rfl | haT
  · exact hel
  · exact hrest a haT

theorem exists_goodS (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hR : P1 * RN = -(P2 * RD)) (hcop : IsCoprime RN RD) (hRD : RD ≠ 0)
    (hnl : ∀ (κ : ℝ) (e : ℕ), RD ≠ C κ * X ^ e)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∀ N : ℕ, N ≤ h → ∀ O : Set (layered d wb).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodS σ N θ := by
  intro N
  induction N with
  | zero =>
    intro _ O hO hne
    obtain ⟨θ, hθ, hnz⟩ := exists_nz hO hne
    exact ⟨θ, hθ, hnz, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    intro hN O hO hne
    obtain ⟨θ, hθO, hG⟩ := ih (by omega) O hO hne
    have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = N + 1) →
        ∃ θ ∈ O, GoodS σ N θ ∧ StarP σ (pr σ θ) N T := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ, hθO, hG, fun c δ _ β _ a ha => by simp at ha⟩
      | insert v0 T hv0T ihT =>
        intro hT
        obtain ⟨θ1, h1O, h1G, h1S⟩ := ihT (fun v hv => hT v (mem_insert_of_mem hv))
        have hv0 := hT v0 (mem_insert_self _ _)
        have := VS_finite σ (pr σ θ1) N
        exact scale_stepS hσ hind hrel hP1 hR hd hd0 h1G hv0 hv0T
          (fun v hv => hT v (mem_insert_of_mem hv)) h1S
          (finite_bad_nonLaurent (AnalyticOnNhd.continuousOn (pr_mem_An hσ θ1 v0 _))
            (prS_nonconst hd hd0 h1G (v := v0) (by omega) (by omega)) hcop hRD hnl) hO h1O
    obtain ⟨θ2, h2O, h2G, h2S⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    refine ⟨θ2, h2O, h2G.1, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact h2G.2 n hlt
    · obtain rfl : n = N := by omega
      exact h2S

/-- The tangent kernel is zero where (3) descends in all layers, with and without biases. -/
theorem kernel_eq_bot_of_goodS (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h) {θ : (layered d wb).Param} (hG : GoodS σ h θ) :
    ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  have hker : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv t _ =>
    hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
      ⟨v, (layered.isOutput_iff hd hh _).mpr hv⟩
  have step : ∀ (n : ℕ) (w : LayeredVertex d), w.1.val = n + 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ w t = 0) →
      (∀ a ∈ lev d (n + 1), Graph.weight ξ a w = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ a t = 0) ∧ Graph.bias ξ w = 0 := by
    intro n w hw hz
    have hlt := w.1.isLt
    have hmem := dpr_mem_VS hσ hd hd0 θ ξ n
    have hrel : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ a ∈ lev d (n + 1),
        (Graph.weight ξ a w * σ (pr σ θ a x) + deriv σ (pr σ θ a x)
          * (if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0) x)
        + Graph.bias ξ w = 0 := by
      intro x hx
      have e1 := hz x hx
      rw [dpr_succ hσ hd hw] at e1
      rw [← e1]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_lev.mp ha)]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have key := (hG.2 n (by omega)) (fun a => Graph.weight ξ a w)
      (fun a => if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0)
      (fun a => by
        split_ifs with ha
        · exact Submodule.smul_mem _ _ (hmem a ha)
        · exact Submodule.zero_mem _) (Graph.bias ξ w) hrel
    refine ⟨fun a ha => ⟨(key a ha).1, fun t ht => ?_⟩, ?_⟩
    · have e1 := (key a ha).2 t ht
      rw [if_pos (mem_lev.mp ha)] at e1
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      have hW : Graph.weight θ a w ≠ 0 := hG.1 a w (by
        show a.1.val + 1 = w.1.val
        have := mem_lev.mp ha
        omega)
      exact (mul_eq_zero.mp e1).resolve_left hW
    · have e1 := hrel 0 h0I
      rw [Finset.sum_eq_zero (fun a ha => by
        rw [(key a ha).1, (key a ha).2 0 h0I]
        ring)] at e1
      linarith
  have hall : ∀ (k : ℕ) (v : LayeredVertex d), v.1.val + k = h → 0 < v.1.val →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv _ t ht
      exact hker v (by omega) t ht
    | succ k ih =>
      intro v hv hv0
      obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      let w : LayeredVertex d := ⟨⟨n + 2, by omega⟩, ⟨0, hd _⟩⟩
      have hw : w.1.val = n + 2 := rfl
      exact ((step n w hw (ih w (by omega) (by omega))).1 v (mem_lev.mpr hn)).2
  have hz : ∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv =>
    hall (h - v.1.val) v (by have := v.1.isLt; omega) hv
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hadj : (layered d wb).adj a v
    · have hadj' : a.1.val + 1 = v.1.val := hadj
      rcases Nat.eq_zero_or_pos a.1.val with ha0 | hapos
      · have e0 := hz v (by omega) 0 h0I
        have e1 := hz v (by omega) 1 h1I
        rw [dpr_one hσ hd hd0 (by omega)] at e0 e1
        rw [eq_a0 hd hd0 a ha0]
        linarith
      · obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
        exact ((step n v (by omega) (hz v (by omega))).1 a (mem_lev.mpr hn)).1
    · exact Graph.weight_of_not_adj ξ hadj
  · rw [Graph.bias_zero]
    rcases Nat.eq_zero_or_pos v.1.val with hv0 | hvpos
    · refine Graph.bias_of_not_biased _ (fun hb => ?_)
      obtain ⟨_, a, ha⟩ := hb
      have ha' : a.1.val + 1 = v.1.val := ha
      omega
    · obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      cases n with
      | zero =>
        have e0 := hz v hvpos 0 h0I
        rw [dpr_one hσ hd hd0 hn] at e0
        linarith
      | succ n => exact (step n v hn (hz v hvpos)).2

end Alg

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation _root_.ConservationLaws.PolyExp Module Polynomial

/-- **"If `R` is not a Laurent polynomial, (3) forces `s_i = 0`"**, with and without biases:
a real-analytic `σ` which is not rational, with `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, such that
`R = -P₂/P₁` is not a Laurent polynomial, has zero tangent kernel at a dense set of parameters,
hence full Lie rank (scalar input and output, any widths). No assumption on transcendence. -/
theorem fullRankScalar_of_rel_not_laurent {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hnl : ∀ (e : ℕ) (N : ℝ[X]), X ^ e * P2 ≠ N * P1) (wb : Prop) : FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨G, RN, RD, hG, hN, hD, hcop, hRD⟩ := Alg.lowest_terms (-P2) P1 hP1
  have hR : P1 * RN = -(P2 * RD) := by
    rw [hD]
    linear_combination (-RD) * hN
  have hnl' : ∀ (κ : ℝ) (e : ℕ), RD ≠ C κ * X ^ e := by
    intro κ e hRe
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hRD (by rw [hRe]; simp)
    apply hnl e (C (-κ⁻¹) * RN)
    have h1 : C κ⁻¹ * C κ = (1 : ℝ[X]) := by rw [← C_mul, inv_mul_cancel₀ hκ, C_1]
    rw [hD, hRe, C_neg]
    linear_combination (-(X : ℝ[X]) ^ e) * hN + (X ^ e * G * RN) * h1
  obtain ⟨θ, -, hGd⟩ := Alg.exists_goodS (wb := wb) hσ (Alg.indep2_of_not_isRat hσ hnr) hrel hP1
    hR hcop hRD hnl' hd hd0 h le_rfl Set.univ isOpen_univ Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := Alg.kernel_eq_bot_of_goodS hσd hd hd0 (by omega) hGd
  have key := (layered d wb).finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

/-- What is left of `algUnbiased`: `σ` algebraic over the polynomials, without biases, with
`R = -P₂/P₁` a Laurent polynomial (Sections `an-minimal` without biases and `an-rad`).
Statement only. -/
def algLaurentUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ Transc σ →
    ∀ P : Fin 3 → ℝ[X], P 1 ≠ 0 → Rel3 σ P → (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P 2 = N * P 1) →
      FullRankScalar False σ

/-- The class statement `algUnbiased` follows from the case of a Laurent polynomial `R`. -/
theorem algUnbiased_of_laurent (h : algLaurentUnbiased) : algUnbiased := by
  rintro σ hσ hnr ⟨P, hP1, hrel⟩ halg
  by_cases hL : ∃ (e : ℕ) (N : ℝ[X]), X ^ e * P 2 = N * P 1
  · exact h σ hσ hnr halg P hP1 hrel hL
  · exact fullRankScalar_of_rel_not_laurent hσ hnr (rel3_global hσ hrel) hP1
      (fun e N he => hL ⟨e, N, he⟩) False

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the case of an algebraic `σ` with `R` a Laurent polynomial. -/
theorem withoutBiases_of_laurent (h1 : polyTwoPowers) (h2 : onePower)
    (h4 : algLaurentUnbiased) : withoutBiases :=
  withoutBiases_of_two h1 h2 (algUnbiased_of_laurent h4)

end AnalyticStatement

end ConservationLaws
