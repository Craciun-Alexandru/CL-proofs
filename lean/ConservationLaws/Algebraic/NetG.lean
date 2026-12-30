/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients": "Separate all other neurons as in (5), using (6). We get
`∑_{j≠1} c_j σ(u)^j = a σ(u) + v σ'(u)`." The descent step of `Alg.scale_stepU` for a general
family of forms of (5): `σ(u)^M · (c σ(u) + σ'(u) v) = p(σ(u))` for `(M, p)` in a set `Q`.
-/
import ConservationLaws.Algebraic.NetU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- The general form of (5) for the neuron `a₁` of `T`: for every `(M, p) ∈ Q`,
`σ(u_{a₁})^M · ∑_{a ∈ T} (c_a σ(u_a) + σ'(u_a) δ_a) ≠ p(σ(u_{a₁}))`. -/
def KG1 (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (a₁ : LayeredVertex d) (Q : Set (ℕ × ℝ[X])) : Prop :=
  ∀ q ∈ Q, ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
    (∀ a, δ a ∈ VS0 σ P n) →
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (P a₁ x) ^ q.1 * (∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x))
        = q.2.eval (σ (P a₁ x))

/-- Some neuron of `T` has the property `KG1` for `Q`. -/
def KUG (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (Q : Set (ℕ × ℝ[X])) : Prop :=
  ∃ a₁ ∈ T, KG1 σ P n T a₁ Q

/-- The general form of (5) for the one neuron `σ(s g)` has no solution in `V` at a generic
scale `s`. -/
def NoSolG (σ : ℝ → ℝ) (Q : Set (ℕ × ℝ[X])) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ q ∈ Q, ∀ c : ℝ, ∀ δ ∈ V,
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (s * g x) ^ q.1 * (c * σ (s * g x) + deriv σ (s * g x) * δ x)
        = q.2.eval (σ (s * g x))

theorem KUG_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    {Q : Set (ℕ × ℝ[X])}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a)
    (H : KUG σ P n T Q) : KUG σ P' n T Q := by
  obtain ⟨a₁, ha₁, H⟩ := H
  have hVS : VS0 σ P n = VS0 σ P' n := VS0_congr n hlow
  refine ⟨a₁, ha₁, fun q hq c δ hδ hall => ?_⟩
  refine H q hq c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => ?_)
  have h1 := hall x hx
  rw [hT a₁ ha₁]
  rw [← h1]
  congr 1
  exact sum_congr rfl fun a ha => by rw [hT a ha]

/-- **One row, without biases, general forms of (5).** As `Alg.scale_stepU`. -/
theorem scale_stepG (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ)
    {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hR : P1 * RN = -(P2 * RD)) {N : ℕ} {θ : (layered d False).Param}
    (Q : Set (ℕ × ℝ[X])) (M : ℕ) (hQM : ∀ q ∈ Q, q.1 ≤ M ∧ q.2.natDegree ≤ M)
    (hnz : Nz θ) {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v0 x = c)
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : StarU σ (pr σ θ) N T) (hK : T.Nonempty → KUG σ (pr σ θ) N T Q)
    (hbadR : (BadS (VS0 σ (pr σ θ) N) RN RD (pr σ θ v0)).Finite)
    (hbase : NoSolG σ Q (pr σ θ v0) (VS0 σ (pr σ θ) N))
    {O : Set (layered d False).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧ (∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ' v = pr σ θ v) ∧
      StarU σ (pr σ θ') N (insert v0 T) ∧ KUG σ (pr σ θ') N (insert v0 T) Q := by
  have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have := VS0_finite σ (pr σ θ) N
  have hV : VS0 σ (pr σ θ) N ≤ An (Set.Icc (0 : ℝ) 1) := VS0_le_An hσ hPan N
  have hσP : ∀ a, (fun x => σ (pr σ θ a x)) ∈ An (Set.Icc (0 : ℝ) 1) := fun a =>
    by simpa using comp_mem_An hσ (hPan a) 1
  -- the multiplier
  obtain ⟨φ, hφ, hφ0, hφK⟩ : ∃ φ : ℝ → ℝ, φ ∈ An (Set.Icc (0 : ℝ) 1) ∧
      (¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = 0) ∧
      (T.Nonempty → ∃ a₁ ∈ T, KG1 σ (pr σ θ) N T a₁ Q ∧
        φ = fun x => σ (pr σ θ a₁ x)) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · exact ⟨fun _ => 1, analyticOnNhd_const,
        fun h0 => one_ne_zero (h0 0 ⟨le_rfl, zero_le_one⟩), fun hne => absurd hTe hne.ne_empty⟩
    · obtain ⟨a₁, ha₁, hk⟩ := hK hTne
      refine ⟨_, hσP a₁, fun h0 => ?_, fun _ => ⟨a₁, ha₁, hk, rfl⟩⟩
      have := hS (fun a => if a = a₁ then 1 else 0) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb])
            (fun hn => absurd ha₁ hn)]
          simpa using h0 x hx)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (this a₁ ha₁).1)
  -- the spaces
  let ET : Submodule ℝ (ℝ → ℝ) := ⨆ a : {a : LayeredVertex d // a ∈ T},
    (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
      ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x))))
  let E0 : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔ ET
  let E : Submodule ℝ (ℝ → ℝ) :=
    ⨆ m : Fin (M + 1), E0.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ)))
  haveI : Module.Finite ℝ E0 := by
    show Module.Finite ℝ (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}
      ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
      (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
        ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  haveI : Module.Finite ℝ E := by
    show Module.Finite ℝ (⨆ m : Fin (M + 1),
      E0.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ))) : Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hET : ET ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine iSup_le fun a => sup_le ?_ ?_
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      exact hσP a.1
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
  have hE0 : E0 ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le (Submodule.span_le.mpr fun f hf => ?_) hET
    rw [Set.mem_singleton_iff.mp hf]
    exact analyticOnNhd_const
  have hφm : ∀ m : ℕ, (fun x => φ x ^ m) ∈ An (Set.Icc (0 : ℝ) 1) := fun m =>
    (mem_An.mp hφ).pow m
  have hE : E ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine iSup_le fun m => ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_An.mp (hφm m)).mul (hE0 hw)
  have hmemE : ∀ m ≤ M, ∀ f ∈ E0, (fun x => φ x ^ m * f x) ∈ E := fun m hm f hf =>
    Submodule.mem_iSup_of_mem (⟨m, by omega⟩ : Fin (M + 1)) ⟨f, hf, rfl⟩
  have hE0E : ∀ f ∈ E0, f ∈ E := fun f hf => by
    have := hmemE 0 (Nat.zero_le _) f hf
    simpa using this
  have hone : (fun _ : ℝ => (1 : ℝ)) ∈ E0 :=
    Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hmemT : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a, δ a ∈ VS0 σ (pr σ θ) N) →
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)) ∈ E0 := by
    intro c δ hδ
    have e : (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
        = ∑ a ∈ T.attach, (c a.1 • (fun x => σ (pr σ θ a.1 x))
            + (fun x => deriv σ (pr σ θ a.1 x)) * δ a.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      exact (Finset.sum_attach T
        (fun a => c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)).symm
    rw [e]
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun a _ => ?_)
    refine Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      a ?_
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right ⟨δ a.1, hδ a.1, rfl⟩)
  -- the scale
  have hel := elim_core hσ hind hrel hP1 hR hg hgc (VS0 σ (pr σ θ) N) E hV hE hφ hφ0 M
  have hb := hbase
  have hcont : Continuous fun s : ℝ => scaleRow θ v0 s := by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ v0 s ∈ O := by
    have h1 : scaleRow θ v0 1 ∈ O := by
      unfold scaleRow
      simpa using hθ
    exact ((hcont.tendsto 1).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hnR := eventually_notMem_of_finite hbadR 1
  obtain ⟨s, ⟨⟨⟨⟨hs0, hs⟩, hbs⟩, hsO⟩, hsR⟩⟩ := (((hel.and hb).and hO').and hnR).exists
  have hs := hs hsR
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
  have hnz' : Nz (scaleRow θ v0 s) := by
    intro a v hadj
    rw [weight_scaleRow]
    split_ifs
    · exact mul_ne_zero hs0 (hnz a v hadj)
    · exact hnz a v hadj
  have hVS : VS0 σ (pr σ (scaleRow θ v0 s)) N = VS0 σ (pr σ θ) N := VS0_congr N h1
  have hS' : StarU σ (pr σ (scaleRow θ v0 s)) N T :=
    StarU_congr (fun v hv => (h1 v hv).symm) (fun a ha => (h2 a (hT a ha) (hTne a ha)).symm) hS
  have hrw : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (pr σ (scaleRow θ v0 s) a x)
        + deriv σ (pr σ (scaleRow θ v0 s) a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [h2 a (hT a ha) (hTne a ha)]
  refine ⟨scaleRow θ v0 s, hsO, hnz', h1, ?_, ?_⟩
  · -- descent
    intro c δ hδ hrel'
    rw [hVS] at hδ
    have hel0 := hs 0 (Nat.zero_le _)
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
      (hE0E _ (hmemT c δ hδ)) (c v0) (δ v0) (hδ v0)
      (fun x hx => by
        have e1 := hrel' x hx
        rw [Finset.sum_insert hv0T, hrw] at e1
        simp only [h3] at e1
        rw [pow_zero, one_mul]
        linarith)
    have hrest := hS' c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => by
      have e1 := hrel' x hx
      rw [Finset.sum_insert hv0T, hel0.1, hel0.2 x hx] at e1
      linarith)
    intro a ha
    rcases mem_insert.mp ha with rfl | haT
    · exact hel0
    · exact hrest a haT
  · -- the general powers
    have hpolyE : ∀ p : ℝ[X], p.natDegree ≤ M → (fun x => p.eval (φ x)) ∈ E := by
      intro p hp
      have e : (fun x => p.eval (φ x))
          = ∑ i ∈ range (M + 1), (fun x => φ x ^ i * (fun _ : ℝ => p.coeff i) x) := by
        funext x
        rw [Finset.sum_apply, eval_eq_sum_range' (n := M + 1) (by omega)]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]
      exact Submodule.sum_mem _ fun i hi => hmemE i (by simp at hi; omega) _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨p.coeff i, by
          funext x
          simp⟩))
    rcases T.eq_empty_or_nonempty with hTe | hTne'
    · subst hTe
      refine ⟨v0, mem_insert_self _ _, fun q hq c δ hδ hall => ?_⟩
      rw [hVS] at hδ
      exact hbs q hq (c v0) (δ v0) (hδ v0) (fun x hx => by
        have e1 := hall x hx
        rw [Finset.sum_insert hv0T, Finset.sum_empty, add_zero] at e1
        simp only [h3] at e1
        exact e1)
    · obtain ⟨a₁, ha₁, hm₁, rfl⟩ := hφK hTne'
      have h2a : pr σ (scaleRow θ v0 s) a₁ = pr σ θ a₁ := h2 a₁ (hT a₁ ha₁) (hTne a₁ ha₁)
      refine ⟨a₁, mem_insert_of_mem ha₁, fun q hq c δ hδ hall => ?_⟩
      rw [hVS] at hδ
      have hel0 := hs q.1 (hQM q hq).1
        (fun x => σ (pr σ θ a₁ x) ^ q.1
          * ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)
          - q.2.eval (σ (pr σ θ a₁ x)))
        (Submodule.sub_mem _ (hmemE _ (hQM q hq).1 _ (hmemT c δ hδ))
          (hpolyE _ (hQM q hq).2))
        (c v0) (δ v0) (hδ v0)
        (fun x hx => by
          have e1 := hall x hx
          rw [Finset.sum_insert hv0T, hrw, h2a] at e1
          simp only [h3] at e1
          linear_combination e1)
      refine hm₁ q hq c δ hδ (fun x hx => ?_)
      have e1 := hall x hx
      rw [Finset.sum_insert hv0T, hrw, h2a, hel0.1, hel0.2 x hx] at e1
      rw [← e1]
      ring

end Alg

end ConservationLaws
