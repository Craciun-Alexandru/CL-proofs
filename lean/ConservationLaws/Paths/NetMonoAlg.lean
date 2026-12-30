/-
**Tools for the genericity of the mixed monomial** (Section `an-rad`, paragraph "Paths", the
"two-predecessor moving-pole argument", case `c ≠ 0`; blueprint `paths`,
Part C, item C2 (ii)).

* `Paths.coeff_mem_of_poly`: interpolation of the coefficients of a polynomial in a parameter.
* `Paths.dilates_indep`: the dilates `σ(s z)^m = (a s^m z^m + b)/(c s^m z^m + d)` (`c ≠ 0`) for
  distinct `s > 0` are linearly independent on the values of a nonconstant function (distinct
  poles `z^m = -d/(c s^m)`).
* `Paths.SepT_mono`, `Paths.elim_ev`, `Paths.sep_step_ev`: the separation of the terms of a
  layer, with coefficient functions, for all scales of a punctured neighbourhood of `1`.
* `Paths.goodUpTo_scale`, `Paths.exists_open_good`.
-/
import ConservationLaws.Paths.NetMix

namespace ConservationLaws

namespace Paths

open PolyExp Finset Set Alg Polynomial Filter _root_.ConservationLaws.Dilation
open scoped Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {b c : ℝ}

/-! ### Interpolation -/

/-- If `∑_{k ≤ N} t^k f_k ∈ W` for `N + 1` distinct `t`, then every `f_K ∈ W`. -/
theorem coeff_mem_of_poly {W : Submodule ℝ (ℝ → ℝ)} {N : ℕ} {f : ℕ → ℝ → ℝ} {S : Finset ℝ}
    (hS : S.card = N + 1)
    (hmem : ∀ t ∈ S, (fun x => ∑ k ∈ Finset.range (N + 1), t ^ k * f k x) ∈ W) {K : ℕ}
    (hK : K ≤ N) : f K ∈ W := by
  have e : f K = ∑ r ∈ S, ((Lagrange.basis S id r).coeff K) •
      (fun x => ∑ k ∈ Finset.range (N + 1), r ^ k * f k x) := by
    funext x
    set p : ℝ[X] := ∑ k ∈ Finset.range (N + 1), C (f k x) * X ^ k
    have hdeg : p.degree < S.card := by
      rw [hS]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk => ?_
      refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (Finset.mem_range.mp hk)
    have hint := Lagrange.eq_interpolate (s := S) (v := id) (Set.injOn_id _) hdeg
    have hc := congrArg (fun q : ℝ[X] => q.coeff K) hint
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id] at hc
    have hpK : p.coeff K = f K x := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    rw [hpK] at hc
    rw [hc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [p, Pi.smul_apply, smul_eq_mul, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (hmem r hr)

/-! ### Independence of the dilates -/

/-- A nonconstant continuous function on `[0, 1]` takes infinitely many values. -/
theorem infinite_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = C) : (g '' Icc (0 : ℝ) 1).Infinite := by
  push Not at hgc
  obtain ⟨x1, hx1, hne⟩ := hgc (g 0)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : uIcc 0 x1 ⊆ Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc h0 hx1
  have hivt := intermediate_value_uIcc (hg.mono hsub)
  refine Set.Infinite.mono (fun y hy => ?_) (show (uIcc (g 0) (g x1)).Infinite by
    rw [Set.uIcc]
    exact Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne)))
  obtain ⟨z, hz, rfl⟩ := hivt hy
  exact ⟨z, hsub hz, rfl⟩

/-- **The dilates of `σ^m` are independent** (`c ≠ 0`): `∑_{s ∈ S} λ_s σ(s g)^m = 0` on
`[0, 1]` with distinct `s > 0` and `g` nonconstant forces `λ = 0`. -/
theorem dilates_indep {a δ : ℝ} (hM : MobiusNormal σ m a b c δ) (hc : c ≠ 0) {S : Finset ℝ}
    (hpos : ∀ s ∈ S, 0 < s) {Λ : ℝ → ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = C)
    (hrel : ∀ x ∈ Icc (0 : ℝ) 1, ∑ s ∈ S, Λ s * σ (s * g x) ^ m = 0) : ∀ s ∈ S, Λ s = 0 := by
  have hm0 : m ≠ 0 := by have := hM.one_le; omega
  set F : ℝ[X] := ∑ s ∈ S, C (Λ s) * (C (a * s ^ m) * X + C b)
    * ∏ l ∈ S.erase s, (C (c * l ^ m) * X + C δ)
  -- `F(g^m) = 0` on `[0, 1]`
  have hF : ∀ x ∈ Icc (0 : ℝ) 1, F.eval (g x ^ m) = 0 := by
    intro x hx
    have hD : ∀ l, c * (l * g x) ^ m + δ ≠ 0 := fun l => hM.denom_ne _
    have e1 : ∀ s, σ (s * g x) ^ m
        = (a * (s * g x) ^ m + b) / (c * (s * g x) ^ m + δ) := fun s => hM.pow_eq _
    have h1 := hrel x hx
    simp only [e1] at h1
    have h2 : ∑ s ∈ S, Λ s * (a * (s * g x) ^ m + b)
        * ∏ l ∈ S.erase s, (c * (l * g x) ^ m + δ) = 0 := by
      have := congrArg (fun y => y * ∏ l ∈ S, (c * (l * g x) ^ m + δ)) h1
      simp only [zero_mul, Finset.sum_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_prod_erase S (fun l => c * (l * g x) ^ m + δ) hs]
      have hDs := hD s
      field_simp
      have : (s * g x) ^ m * c + δ ≠ 0 := by rw [mul_comm]; exact hDs
      rw [mul_div_assoc, div_self this, mul_one]
    rw [← h2]
    simp only [F, eval_finsetSum, eval_mul, eval_C, eval_add, eval_X, eval_prod, mul_pow]
    exact Finset.sum_congr rfl fun s _ => by ring_nf
  -- `F = 0`
  have hG : F.comp (X ^ m) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((infinite_image_Icc hg hgc).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_setOf_eq, IsRoot, eval_comp, eval_pow, eval_X]
    exact hF x hx
  have hF0 : F = 0 := by
    rcases Polynomial.comp_eq_zero_iff.mp hG with h0 | ⟨_, h0⟩
    · exact h0
    · exfalso
      have := congrArg natDegree h0
      rw [natDegree_X_pow, natDegree_C] at this
      exact hm0 this
  -- evaluation at the poles
  intro s hs
  have hs0 := (hpos s hs).ne'
  have e := congrArg (eval (-δ / (c * s ^ m))) hF0
  simp only [F, eval_finsetSum, eval_mul, eval_C, eval_add, eval_X, eval_prod, eval_zero] at e
  rw [Finset.sum_eq_single s] at e
  · have hδ : δ ≠ 0 := by
      have := hM.denom_ne 0
      rwa [zero_pow hm0, mul_zero, zero_add] at this
    refine (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ?_)).resolve_right ?_
    · refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
      have hls : l ^ m ≠ s ^ m := fun h => Finset.ne_of_mem_erase hl
        ((pow_left_inj₀ (hpos l (Finset.mem_of_mem_erase hl)).le (hpos s hs).le hm0).mp h)
      intro h0
      apply hls
      field_simp at h0
      have : δ * (l ^ m - s ^ m) = 0 := by linear_combination -h0
      have := (mul_eq_zero.mp this).resolve_left hδ
      linarith
    · intro h0
      apply hM.det_ne
      field_simp at h0
      linear_combination -h0
  · intro t ht hts
    rw [Finset.prod_eq_zero (i := s) (Finset.mem_erase.mpr ⟨fun h => hts h.symm, hs⟩)
      (by field_simp; ring), mul_zero]
  · intro h
    exact absurd hs h

/-! ### Separation with coefficient functions, for all generic scales -/

/-- `SepT` passes to subsets. -/
theorem SepT_mono {P : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T T' : Finset (LayeredVertex d)}
    (hT : T' ⊆ T) (H : SepT σ P n T) : SepT σ P n T' := by
  intro c δ hδ hrel a ha x hx
  have key := H (fun a => if a ∈ T' then c a else 0) (fun a => if a ∈ T' then δ a else 0)
    (fun a _ => by split_ifs with h; exacts [hδ a h, Submodule.zero_mem _]) (fun x hx => by
      rw [← Finset.sum_subset hT (fun a _ ha => by simp [ha])]
      rw [← hrel x hx]
      exact Finset.sum_congr rfl fun a ha => by simp [ha]) a (hT ha) x hx
  simpa [ha] using key

/-- **Elimination of one neuron with coefficient functions**: for all scales `s` of a
punctured neighbourhood of `1`, a relation `A + φ σ(s g) + σ'(s g) δ₀ = 0` on `[0, 1]` with
`A, φ, δ₀ ∈ E` gives `P₂(s g) φ + K(s g) δ₀ = 0` on `[0, 1]`. -/
theorem elim_ev (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ) {P2 K : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z) {g : ℝ → ℝ}
    (hg : g ∈ An (Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Icc (0 : ℝ) 1)) :
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ A ∈ E, ∀ φ ∈ E, ∀ δ0 ∈ E,
      (∀ x ∈ Icc (0 : ℝ) 1, A x + (φ x * σ (s * g x) + deriv σ (s * g x) * δ0 x) = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, P2.eval (s * g x) * φ x + K.eval (s * g x) * δ0 x = 0 := by
  let D : ℕ := P2.natDegree + K.natDegree
  filter_upwards [sep_dense hσ hind hg hgc (powSpace g E D) (powSpace_le_An hg hE D) 1]
    with s hs
  intro A hA φ hφ δ0 hδ0 hrel'
  have hP2D : (scl P2 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
  have hKD : (scl K s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
  have key := hs (fun x => (scl P2 s).eval (g x) * A x) (eval_mul_mem_powSpace _ hP2D hA)
    (fun x => (scl P2 s).eval (g x) * φ x + (scl K s).eval (g x) * δ0 x)
    (Submodule.add_mem _ (eval_mul_mem_powSpace _ hP2D hφ) (eval_mul_mem_powSpace _ hKD hδ0))
    (fun x hx => by
      have e1 := hrel' x hx
      have e2 := hrel (s * g x)
      simp only [eval_scl]
      linear_combination P2.eval (s * g x) * e1 - δ0 x * e2)
  intro x hx
  have := key x hx
  simp only [eval_scl] at this
  exact this

/-- The term of the eliminated neuron vanishes. -/
theorem term_zero_of_elim (hσ : AnalyticOnNhd ℝ σ univ) {P2 K : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z) (hP2 : P2 ≠ 0) {g : ℝ → ℝ}
    (hg : g ∈ An (Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c) {s : ℝ}
    (hs0 : s ≠ 0) {φ δ0 : ℝ → ℝ} (hφ : φ ∈ An (Icc (0 : ℝ) 1)) (hδ0 : δ0 ∈ An (Icc (0 : ℝ) 1))
    (h : ∀ x ∈ Icc (0 : ℝ) 1, P2.eval (s * g x) * φ x + K.eval (s * g x) * δ0 x = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, φ x * σ (s * g x) + deriv σ (s * g x) * δ0 x = 0 := by
  have hsg : (fun x => s * g x) ∈ An (Icc (0 : ℝ) 1) := (An _).smul_mem s hg
  have hP2ne : ¬ ∀ x ∈ Icc (0 : ℝ) 1, P2.eval (s * g x) = 0 := fun h0 =>
    hP2 (poly_zero_of_vals (AnalyticOnNhd.continuousOn hg) hgc hs0 P2 h0)
  have hf : (fun x => φ x * σ (s * g x) + deriv σ (s * g x) * δ0 x) ∈ An (Icc (0 : ℝ) 1) :=
    fun x hx => ((hφ x hx).mul (comp_mem_An hσ hg s x hx)).add
      ((deriv_comp_mem_An hσ hg s x hx).mul (hδ0 x hx))
  refine cancel_An hf (AnalyticOnNhd.continuousOn (eval_comp_mem_An P2 hsg))
    (fun x hx => ?_) hP2ne
  have e1 := h x hx
  have e2 := hrel (s * g x)
  linear_combination σ (s * g x) * e1 + δ0 x * e2

/-- **One row, for all generic scales**: `sep_step` for all scales of a punctured
neighbourhood of `1`. -/
theorem sep_step_ev (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ) {P2 K : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z) (hP2 : P2 ≠ 0) {N : ℕ}
    {θ : (layered d False).Param} {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, pr σ θ v0 x = c)
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : SepT σ (pr σ θ) N T) :
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), SepT σ (pr σ (scaleRow θ v0 s)) N (insert v0 T) := by
  have hPan : ∀ v, pr σ θ v ∈ An (Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have := VS0_finite σ (pr σ θ) N
  have hV : VS0 σ (pr σ θ) N ≤ An (Icc (0 : ℝ) 1) := VS0_le_An hσ hPan N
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
  have hE : E ≤ An (Icc (0 : ℝ) 1) := by
    refine sup_le (sup_le (Submodule.span_le.mpr fun f hf => ?_) hV) (iSup_le fun a => ?_)
    · rw [Set.mem_singleton_iff.mp hf]
      exact analyticOnNhd_const
    · refine sup_le (Submodule.span_le.mpr fun f hf => ?_) ?_
      · rw [Set.mem_singleton_iff.mp hf]
        simpa using comp_mem_An hσ (hPan a.1) 1
      · rintro _ ⟨w, hw, rfl⟩
        exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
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
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [elim_ev hσ hind hrel hg hgc E hE, hne0] with s hs hs0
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
  have hel0 := hs _ (hmemT c δ fun a ha => hδ' a (mem_insert_of_mem ha)) _ (hconst (c v0))
    (δ v0) (hVE (hδ' v0 (mem_insert_self _ _))) (fun x hx => by
      have e1 := hrel' x hx
      rw [Finset.sum_insert hv0T, hrw, h3] at e1
      beta_reduce at e1
      linarith)
  have hel := term_zero_of_elim hσ hrel hP2 hg hgc hs0 (analyticOnNhd_const)
    (hV (hδ' v0 (mem_insert_self _ _))) hel0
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

/-! ### Preservation and openness -/

/-- Rescaling a row of the layer `n + 1` keeps the goodness up to the layer `n + 1`, given the
separation of the layer `n + 1` at the new parameter. -/
theorem goodUpTo_scale {θ : (layered d False).Param} {n : ℕ} {v0 : LayeredVertex d} {s : ℝ}
    (hs0 : s ≠ 0) (hv0 : v0.1.val = n + 1) (H : GoodUpTo σ m b c (n + 1) θ)
    (hS : SepT σ (pr σ (scaleRow θ v0 s)) n (lev d (n + 1))) :
    GoodUpTo σ m b c (n + 1) (scaleRow θ v0 s) := by
  have hlow : ∀ v : LayeredVertex d, v.1.val ≤ n → pr σ θ v = pr σ (scaleRow θ v0 s) v :=
    fun v hv => (pr_scaleRow_lt θ v0 s (by omega)).symm
  refine ⟨fun n' hn' => ?_, fun j n' hj hn' hcard => ?_⟩
  · rcases Nat.lt_or_ge n' n with hlt | hge
    · exact SepT_congr (fun v hv => hlow v (by omega))
        (fun a ha => hlow a (by rw [mem_lev.mp ha]; omega)) (H.1 n' (by omega))
    · obtain rfl : n' = n := by omega
      exact hS
  · have hVS : VS0 σ (pr σ θ) (n' + 1) = VS0 σ (pr σ (scaleRow θ v0 s)) (n' + 1) :=
      VS0_congr (n' + 1) fun v hv => hlow v (by omega)
    by_cases hjv : j = v0
    · rw [hjv] at hj ⊢
      exact noPoleAt_scale hs0 hVS (fun t => by rw [pr_scaleRow_self]) (H.2 v0 n' hj hn' hcard)
    · have hj' : pr σ θ j = pr σ (scaleRow θ v0 s) j := by
        rcases Nat.lt_or_ge j.1.val v0.1.val with hlt | hge
        · exact (pr_scaleRow_lt θ v0 s hlt).symm
        · exact (pr_scaleRow_ne θ v0 s (by omega) hjv).symm
      exact noPoleAt_congr hVS hj' (H.2 j n' hj hn' hcard)

/-- Nonzero weights and nonconstant pre-activations hold on a neighbourhood. -/
theorem exists_open_good (hσ : AnalyticOnNhd ℝ σ univ) {θ : (layered d False).Param}
    (hnz : Nz θ) (hNC : NonConst σ θ) :
    ∃ U : Set (layered d False).Param, IsOpen U ∧ θ ∈ U ∧ ∀ θ' ∈ U, Nz θ' ∧ NonConst σ θ' := by
  choose t₁ t₂ ht using fun v : {v : LayeredVertex d // 1 ≤ v.1.val} => hNC v.1 v.2
  let F : (layered d False).Param → ℝ := fun θ' =>
    (∏ a : LayeredVertex d, ∏ v : LayeredVertex d,
        if (layered d False).adj a v then Graph.weight θ' a v else 1)
      * ∏ v : {v : LayeredVertex d // 1 ≤ v.1.val},
        (pr σ θ' v.1 (t₁ v) - pr σ θ' v.1 (t₂ v))
  have hwan : ∀ a v : LayeredVertex d,
      AnalyticOnNhd ℝ (fun θ : (layered d False).Param => Graph.weight θ a v) univ := by
    intro a v θ _
    rw [show (fun θ : (layered d False).Param => Graph.weight θ a v) = ⇑(Graph.weightL a v)
      from funext fun θ => (Graph.weightL_apply a v θ).symm]
    exact (Graph.weightL a v).analyticAt θ
  have hFan : AnalyticOnNhd ℝ F univ := by
    intro θ _
    refine AnalyticAt.mul ?_ ?_
    · refine Finset.analyticAt_fun_prod _ fun a _ => Finset.analyticAt_fun_prod _ fun v _ => ?_
      by_cases hav : (layered d False).adj a v
      · simp only [hav, if_true]; exact hwan a v θ (mem_univ _)
      · simp only [hav, if_false]; exact analyticAt_const
    · refine Finset.analyticAt_fun_prod _ fun v _ => ?_
      exact (Graph.analyticAt_pre hσ _ v.1 θ).sub (Graph.analyticAt_pre hσ _ v.1 θ)
  have hFθ : F θ ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun v _ => ?_) (Finset.prod_ne_zero_iff.mpr fun v _ =>
        sub_ne_zero.mpr (ht v))
    by_cases hav : (layered d False).adj a v
    · rw [if_pos hav]; exact hnz a v hav
    · rw [if_neg hav]; exact one_ne_zero
  refine ⟨{θ' | F θ' ≠ 0}, isOpen_ne_fun (continuousOn_univ.mp hFan.continuousOn)
    continuous_const, hFθ, fun θ' hθ' => ⟨?_, ?_⟩⟩
  · intro a v hav
    have h1 := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hθ')) a (mem_univ _)
    have h2 := (Finset.prod_ne_zero_iff.mp h1) v (mem_univ _)
    rwa [if_pos hav] at h2
  · intro v hv
    exact ⟨t₁ ⟨v, hv⟩, t₂ ⟨v, hv⟩, sub_ne_zero.mp
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ')) ⟨v, hv⟩ (mem_univ _))⟩

end Paths

end ConservationLaws
