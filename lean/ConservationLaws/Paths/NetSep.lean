/-
**Separation of the neurons of a layer at generic parameters** (Section `an-rad`, paragraph
"Paths", the separation of the neurons in the step C2 (ii); blueprint `paths`,
Part C, item C2).

For an activation with a polynomial relation `P₂(z) σ'(z) = K(z) σ(z)` (`P₂ ≠ 0`, `1, σ`
independent over the polynomials), a relation `∑_{a ∈ T} (c_a σ(u_a) + σ'(u_a) δ_a) = 0` on
`[0, 1]` among neurons of one layer, with `δ_a` in the variation span `V_n` of the layers below,
holds **term by term** (`Paths.SepT`) after a generic rescaling of the rows of the layer
(`Paths.sep_step`, one row at a time, by Lemma `an-dil` for generic scales).

The **moving-pole property** `Paths.NoPoleAt` of a neuron `j` (no relation
`u_j^{m-1} v = q₀ + q₂ u_j^{2m}` with `v ∈ V_{n+1}` and `(q₀, q₂) ≠ 0`) is invariant under the
rescaling of the row of `j` (`Paths.noPoleAt_scale`). Given the moving-pole step as the
hypothesis `Paths.NoPoleLocal`, the parameters at which all layers separate and all neurons with
at least two predecessors have the moving-pole property are dense in the parameters with nonzero
weights and nonconstant pre-activations (`Paths.exists_goodUpTo`).
-/
import ConservationLaws.Paths.NetGeneric
import ConservationLaws.Algebraic.NetU

namespace ConservationLaws

namespace Paths

open PolyExp Mobius Finset Set Polynomial Filter Alg _root_.ConservationLaws.Dilation
open scoped Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {b c : ℝ}

/-! ### Separation of the terms of a layer -/

/-- **Separation of the terms**: a relation `∑_{a ∈ T} (c_a σ(u_a) + σ'(u_a) δ_a) = 0` on
`[0, 1]` with `δ_a ∈ V_n` holds term by term. -/
def SepT (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d)) :
    Prop :=
  ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ), (∀ a ∈ T, δ a ∈ VS0 σ P n) →
    (∀ x ∈ Icc (0 : ℝ) 1, ∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x) = 0) →
    ∀ a ∈ T, ∀ x ∈ Icc (0 : ℝ) 1, c a * σ (P a x) + deriv σ (P a x) * δ a x = 0

theorem SepT_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a) (H : SepT σ P n T) :
    SepT σ P' n T := by
  intro c δ hδ hrel a ha x hx
  have hVS : VS0 σ P n = VS0 σ P' n := VS0_congr n hlow
  have := H c δ (fun a ha => by rw [hVS]; exact hδ a ha) (fun x hx => by
    rw [← hrel x hx]
    exact sum_congr rfl fun a ha => by rw [hT a ha]) a ha x hx
  rw [← hT a ha]
  exact this

/-- At a parameter with nonconstant pre-activations they are not constant on `[0, 1]`. -/
theorem nonconst_Icc (hσ : AnalyticOnNhd ℝ σ univ) {θ : (layered d False).Param}
    (hNC : NonConst σ θ) {v : LayeredVertex d} (hv : 1 ≤ v.1.val) :
    ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨C, hC⟩
  obtain ⟨t₁, t₂, ht⟩ := hNC v hv
  have hc : ∀ z ∈ uIcc (0 : ℝ) 1, pr σ θ v z = C := fun z hz =>
    hC z (by rwa [Set.uIcc_of_le zero_le_one] at hz)
  exact ht ((eq_of_const_on_uIcc (analytic_pr hσ θ v) zero_ne_one hc t₁).trans
    (eq_of_const_on_uIcc (analytic_pr hσ θ v) zero_ne_one hc t₂).symm)

/-- **One row**: rescaling the row of `v0` by a generic factor near `1` extends the separation
of the terms from `T` to `T ∪ {v0}`. -/
theorem sep_step (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ) {P2 K : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z) (hP2 : P2 ≠ 0) {N : ℕ}
    {θ : (layered d False).Param} {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pr σ θ v0 x = c)
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : SepT σ (pr σ θ) N T) {O : Set (layered d False).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ s : ℝ, s ≠ 0 ∧ scaleRow θ v0 s ∈ O ∧ SepT σ (pr σ (scaleRow θ v0 s)) N (insert v0 T) := by
  have hPan : ∀ v, pr σ θ v ∈ An (Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have := VS0_finite σ (pr σ θ) N
  have hV : VS0 σ (pr σ θ) N ≤ An (Icc (0 : ℝ) 1) := VS0_le_An hσ hPan N
  have hσP : ∀ a, (fun x => σ (pr σ θ a x)) ∈ An (Icc (0 : ℝ) 1) := fun a =>
    by simpa using comp_mem_An hσ (hPan a) 1
  let ET : Submodule ℝ (ℝ → ℝ) := ⨆ a : {a : LayeredVertex d // a ∈ T},
    (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
      ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x))))
  let E : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔ VS0 σ (pr σ θ) N ⊔ ET
  have : Module.Finite ℝ E := by
    show Module.Finite ℝ (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔ VS0 σ (pr σ θ) N
      ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
      (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
        ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hET : ET ≤ An (Icc (0 : ℝ) 1) := by
    refine iSup_le fun a => sup_le ?_ ?_
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      exact hσP a.1
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
  have hE : E ≤ An (Icc (0 : ℝ) 1) := by
    refine sup_le (sup_le (Submodule.span_le.mpr fun f hf => ?_) hV) hET
    rw [Set.mem_singleton_iff.mp hf]
    exact analyticOnNhd_const
  have hconst : ∀ r : ℝ, (fun _ : ℝ => r) ∈ E := fun r => by
    have e : (fun _ : ℝ => r) = r • (fun _ : ℝ => (1 : ℝ)) := by
      funext x
      simp
    rw [e]
    exact Submodule.smul_mem _ _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span rfl)))
  have hVE : VS0 σ (pr σ θ) N ≤ E := le_sup_right.trans le_sup_left
  have hmemT : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a ∈ T, δ a ∈ VS0 σ (pr σ θ) N) →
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
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun a _ => ?_)
    refine Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      a ?_
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right ⟨δ a.1, hδ a.1 a.2, rfl⟩)
  -- the scale
  let D : ℕ := P2.natDegree + K.natDegree
  have hsep := sep_dense hσ hind hg hgc (powSpace (pr σ θ v0) E D) (powSpace_le_An hg hE D) 1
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
  obtain ⟨s, ⟨hs, hs0⟩, hsO⟩ := ((hsep.and hne0).and hO').exists
  refine ⟨s, hs0, hsO, ?_⟩
  have hgcont : ContinuousOn (pr σ θ v0) (Icc (0 : ℝ) 1) := AnalyticOnNhd.continuousOn hg
  -- elimination of the term of the new neuron
  have elim : ∀ (c0 : ℝ) (δ0 : ℝ → ℝ), δ0 ∈ VS0 σ (pr σ θ) N → ∀ A ∈ E,
      (∀ x ∈ Icc (0 : ℝ) 1, A x + (c0 * σ (s * pr σ θ v0 x)
        + deriv σ (s * pr σ θ v0 x) * δ0 x) = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, c0 * σ (s * pr σ θ v0 x) + deriv σ (s * pr σ θ v0 x) * δ0 x = 0 := by
    intro c0 δ0 hδ0 A hA hrel'
    have hP2D : (scl P2 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have hKD : (scl K s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have key := hs
      (fun x => (scl P2 s).eval (pr σ θ v0 x) * A x) (eval_mul_mem_powSpace _ hP2D hA)
      (fun x => (scl P2 s).eval (pr σ θ v0 x) * (fun _ : ℝ => c0) x
        + (scl K s).eval (pr σ θ v0 x) * δ0 x)
      (Submodule.add_mem _ (eval_mul_mem_powSpace _ hP2D (hconst c0))
        (eval_mul_mem_powSpace _ hKD (hVE hδ0)))
      (fun x hx => by
        have e1 := hrel' x hx
        have e2 := hrel (s * pr σ θ v0 x)
        simp only [eval_scl]
        linear_combination P2.eval (s * pr σ θ v0 x) * e1 - δ0 x * e2)
    simp only [eval_scl] at key
    have hsg : (fun x => s * pr σ θ v0 x) ∈ An (Icc (0 : ℝ) 1) := (An _).smul_mem s hg
    have hP2ne : ¬ ∀ x ∈ Icc (0 : ℝ) 1, P2.eval (s * pr σ θ v0 x) = 0 := fun h0 =>
      hP2 (poly_zero_of_vals hgcont hgc hs0 P2 h0)
    have hP2c : ContinuousOn (fun x => P2.eval (s * pr σ θ v0 x)) (Icc (0 : ℝ) 1) :=
      AnalyticOnNhd.continuousOn (eval_comp_mem_An P2 hsg)
    have hf : (fun x => c0 * σ (s * pr σ θ v0 x) + deriv σ (s * pr σ θ v0 x) * δ0 x)
        ∈ An (Icc (0 : ℝ) 1) := fun x hx =>
      (analyticAt_const.mul (comp_mem_An hσ hg s x hx)).add
        ((deriv_comp_mem_An hσ hg s x hx).mul (hV hδ0 x hx))
    refine cancel_An hf hP2c (fun x hx => ?_) hP2ne
    have e1 := key x hx
    have e2 := hrel (s * pr σ θ v0 x)
    linear_combination σ (s * pr σ θ v0 x) * e1 + δ0 x * e2
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
  have hVS : VS0 σ (pr σ (scaleRow θ v0 s)) N = VS0 σ (pr σ θ) N := VS0_congr N h1
  have hrw : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (pr σ (scaleRow θ v0 s) a x)
        + deriv σ (pr σ (scaleRow θ v0 s) a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [h2 a (hT a ha) (hTne a ha)]
  intro c δ hδ hrel'
  have hδ' : ∀ a ∈ insert v0 T, δ a ∈ VS0 σ (pr σ θ) N := fun a ha => by
    rw [← hVS]; exact hδ a ha
  have hel := elim (c v0) (δ v0) (hδ' v0 (mem_insert_self _ _))
    (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
    (hmemT c δ fun a ha => hδ' a (mem_insert_of_mem ha))
    (fun x hx => by
      have e1 := hrel' x hx
      rw [Finset.sum_insert hv0T, hrw, h3] at e1
      beta_reduce at e1
      linarith)
  have hrest := hS c δ (fun a ha => hδ' a (mem_insert_of_mem ha)) (fun x hx => by
    have e1 := hrel' x hx
    rw [Finset.sum_insert hv0T, hrw, h3] at e1
    beta_reduce at e1
    linarith [hel x hx])
  intro a ha x hx
  rcases mem_insert.mp ha with rfl | haT
  · rw [h3]
    exact hel x hx
  · rw [h2 a (hT a haT) (hTne a haT)]
    exact hrest a haT x hx

/-! ### The moving-pole property -/

/-- **The moving-pole property of the neuron `j`** of the layer `n + 2`: there is no relation
`u_j^{m-1} v = q₀ + q₂ (u_j^m)²` on `[0, 1]` with `v ∈ V_{n+1}` and `(q₀, q₂) ≠ 0` respecting
the invariant of `𝒫` (`q₂ = 0` if `c = 0`, `q₀ = 0` if `b = 0`). -/
def NoPoleAt (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (θ : (layered d False).Param) (j : LayeredVertex d)
    (n : ℕ) : Prop :=
  ∀ q0 q2 : ℝ, (c = 0 → q2 = 0) → (b = 0 → q0 = 0) → ∀ v ∈ VS0 σ (pr σ θ) (n + 1),
    (∀ x ∈ Icc (0 : ℝ) 1, pr σ θ j x ^ (m - 1) * v x = q0 + q2 * (pr σ θ j x ^ m) ^ 2) →
      q0 = 0 ∧ q2 = 0

theorem noPoleAt_congr {θ θ' : (layered d False).Param} {j : LayeredVertex d} {n : ℕ}
    (hVS : VS0 σ (pr σ θ) (n + 1) = VS0 σ (pr σ θ') (n + 1)) (hj : pr σ θ j = pr σ θ' j)
    (H : NoPoleAt σ m b c θ j n) : NoPoleAt σ m b c θ' j n := by
  intro q0 q2 hc hb v hv hrel
  rw [← hVS] at hv
  exact H q0 q2 hc hb v hv (fun x hx => by rw [hj]; exact hrel x hx)

/-- The moving-pole property is invariant under the rescaling of `u_j`. -/
theorem noPoleAt_scale {θ θ' : (layered d False).Param} {j : LayeredVertex d} {n : ℕ} {s : ℝ}
    (hs0 : s ≠ 0) (hVS : VS0 σ (pr σ θ) (n + 1) = VS0 σ (pr σ θ') (n + 1))
    (hj : ∀ t, pr σ θ' j t = s * pr σ θ j t) (H : NoPoleAt σ m b c θ j n) :
    NoPoleAt σ m b c θ' j n := by
  intro q0 q2 hc hb v hv hrel
  rw [← hVS] at hv
  have := H q0 (q2 * (s ^ m) ^ 2) (fun hc0 => by rw [hc hc0, zero_mul]) hb (s ^ (m - 1) • v)
    (Submodule.smul_mem _ _ hv) (fun x hx => by
      have e1 := hrel x hx
      rw [hj, mul_pow, mul_pow] at e1
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination e1)
  exact ⟨this.1, (mul_eq_zero.mp this.2).resolve_right (pow_ne_zero _ (pow_ne_zero _ hs0))⟩

/-! ### Good parameters -/

/-- **Good up to the layer `N`**: the layers `1, …, N` separate their terms, and the neurons of
the layers `2, …, N` with at least two predecessors have the moving-pole property. -/
def GoodUpTo (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (N : ℕ) (θ : (layered d False).Param) : Prop :=
  (∀ n, n < N → SepT σ (pr σ θ) n (lev d (n + 1))) ∧
    ∀ (j : LayeredVertex d) (n : ℕ), j.1.val = n + 2 → n + 2 ≤ N → 2 ≤ (lev d (n + 1)).card →
      NoPoleAt σ m b c θ j n

theorem goodUpTo_congr {θ θ' : (layered d False).Param} {N : ℕ}
    (hlow : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v)
    (H : GoodUpTo σ m b c N θ) : GoodUpTo σ m b c N θ' :=
  ⟨fun n hn => SepT_congr (fun v hv => hlow v (by omega))
      (fun a ha => hlow a (by rw [mem_lev.mp ha]; omega)) (H.1 n hn),
    fun j n hj hn hcard => noPoleAt_congr (VS0_congr (n + 1) fun v hv => hlow v (by omega))
      (hlow j (by omega)) (H.2 j n hj hn hcard)⟩

/-- **The moving-pole step, for one architecture** (named hypothesis; Section `an-rad`,
paragraph "Paths", the "two-predecessor moving-pole argument"). At a parameter with nonzero
weights and nonconstant pre-activations which is good up to the layer `n + 1`, if the layer
`n + 1` has at least two neurons, then arbitrarily close by there is a parameter, still good up
to the layer `n + 1`, at which every neuron of the layer `n + 2` has the moving-pole
property. -/
def NoPoleLocal (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (d : Fin (h + 1) → ℕ) : Prop :=
  ∀ (n : ℕ) (θ : (layered d False).Param), n + 2 ≤ h → Nz θ → NonConst σ θ →
    GoodUpTo σ m b c (n + 1) θ → 2 ≤ (lev d (n + 1)).card →
    ∀ O : Set (layered d False).Param, IsOpen O → θ ∈ O →
      ∃ θ' ∈ O, GoodUpTo σ m b c (n + 1) θ' ∧
        ∀ j : LayeredVertex d, j.1.val = n + 2 → NoPoleAt σ m b c θ' j n

/-- The moving-pole property for the neurons of the layer `L` with at least two predecessors. -/
def NoPoleLayer (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (L : ℕ) (θ : (layered d False).Param) : Prop :=
  ∀ (j : LayeredVertex d) (n : ℕ), j.1.val = n + 2 → n + 2 = L → 2 ≤ (lev d (n + 1)).card →
    NoPoleAt σ m b c θ j n

/-- **Good parameters are dense** in a set of parameters with nonzero weights and nonconstant
pre-activations, given the moving-pole step: layer by layer, first the moving-pole step, then
the rows of the layer one at a time (`sep_step`). -/
theorem exists_goodUpTo (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ) {P2 K : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z) (hP2 : P2 ≠ 0)
    {G0 : Set (layered d False).Param} (hG0 : ∀ θ ∈ G0, Nz θ ∧ NonConst σ θ)
    (hNP : NoPoleLocal σ m b c d) :
    ∀ N : ℕ, N ≤ h → ∀ O : Set (layered d False).Param, IsOpen O → O ⊆ G0 → O.Nonempty →
      ∃ θ ∈ O, GoodUpTo σ m b c N θ := by
  intro N
  induction N with
  | zero =>
    intro _ O _ _ hne
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨θ, hθ, fun n hn => absurd hn (Nat.not_lt_zero n), fun j n _ hn => by omega⟩
  | succ N ih =>
    intro hN O hO hOG hne
    obtain ⟨θ1, h1O, h1G⟩ := ih (by omega) O hO hOG hne
    -- the moving-pole step for the layer `N + 1`
    obtain ⟨θ2, h2O, h2G, h2P⟩ : ∃ θ2 ∈ O, GoodUpTo σ m b c N θ2 ∧
        NoPoleLayer σ m b c (N + 1) θ2 := by
      by_cases hc : ∃ n, N = n + 1 ∧ 2 ≤ (lev d (n + 1)).card
      · obtain ⟨n, rfl, hcard⟩ := hc
        obtain ⟨θ2, h2O, h2G, h2P⟩ := hNP n θ1 (by omega) (hG0 θ1 (hOG h1O)).1
          (hG0 θ1 (hOG h1O)).2 h1G hcard O hO h1O
        refine ⟨θ2, h2O, h2G,
          fun j n' hj hn' _ => ?_⟩
        obtain rfl : n' = n := by omega
        exact h2P j hj
      · exact ⟨θ1, h1O, h1G, fun j n' hj hn' hcard => absurd ⟨n', by omega, hcard⟩ hc⟩
    -- the rows of the layer `N + 1`
    have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = N + 1) →
        ∃ θ ∈ O, GoodUpTo σ m b c N θ ∧ NoPoleLayer σ m b c (N + 1) θ ∧
          SepT σ (pr σ θ) N T := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ2, h2O, h2G, h2P, fun c δ _ _ a ha => by simp at ha⟩
      | insert v0 T hv0T ihT =>
        intro hT
        have hT' : ∀ v ∈ T, v.1.val = N + 1 := fun v hv => hT v (mem_insert_of_mem hv)
        obtain ⟨θ3, h3O, h3G, h3P, h3S⟩ := ihT hT'
        have hv0 := hT v0 (mem_insert_self _ _)
        obtain ⟨s, hs0, hsO, hsS⟩ := sep_step hσ hind hrel hP2
          (nonconst_Icc hσ (hG0 θ3 (hOG h3O)).2 (v := v0) (by omega)) hv0 hv0T hT' h3S hO h3O
        have hlow : ∀ v : LayeredVertex d, v.1.val ≤ N →
            pr σ θ3 v = pr σ (scaleRow θ3 v0 s) v :=
          fun v hv => (pr_scaleRow_lt θ3 v0 s (by omega)).symm
        refine ⟨scaleRow θ3 v0 s, hsO, goodUpTo_congr hlow h3G, fun j n hj hn hcard => ?_, hsS⟩
        have hVS : VS0 σ (pr σ θ3) (n + 1) = VS0 σ (pr σ (scaleRow θ3 v0 s)) (n + 1) :=
          VS0_congr (n + 1) fun v hv => hlow v (by omega)
        by_cases hjv : j = v0
        · rw [hjv] at hj ⊢
          exact noPoleAt_scale hs0 hVS (fun t => by rw [pr_scaleRow_self])
            (h3P v0 n hj hn hcard)
        · exact noPoleAt_congr hVS (pr_scaleRow_ne θ3 v0 s (by omega) hjv).symm
            (h3P j n hj hn hcard)
    obtain ⟨θ4, h4O, h4G, h4P, h4S⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    refine ⟨θ4, h4O, fun n hn => ?_, fun j n hj hn hcard => ?_⟩
    · rcases Nat.lt_or_ge n N with hlt | hge
      · exact h4G.1 n hlt
      · obtain rfl : n = N := by omega
        exact h4S
    · rcases Nat.lt_or_ge (n + 2) (N + 1) with hlt | hge
      · exact h4G.2 j n hj (by omega) hcard
      · exact h4P j n hj (by omega) hcard

end Paths

end ConservationLaws
