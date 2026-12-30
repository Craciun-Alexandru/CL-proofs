/-
The remark at the beginning of the subsection on the laws of nonpolynomial activations
(`app-sec:laws`, `appendix/c-no-laws.tex`), for meromorphic `f`.

Let `g` be continuous and not constant on a preconnected set `B`, let `V` be a
finite-dimensional space of functions, and let `f` be meromorphic on `ℝ` with `f(s g) ∈ V` for
all `s` in a nonempty open set `I` (on the points `x ∈ B` where `f` is analytic at `s g(x)`).
Then `f` is a Laurent polynomial, `f(z) = P(z) / z^N`, and `g^e ∈ V` on the points with
`g ≠ 0` for every exponent `e = k - N` of `f`.

* `eventually_eq_poly`: an analytic germ at `0` with finitely many nonzero derivatives at `0` is
  a polynomial near `0`.
* `laurent_of_scale`: the remark.
-/
import ConservationLaws.Appendix.DilMero

namespace ConservationLaws

namespace Appendix

namespace DilRemark

open scoped Topology Nat
open Set Filter Module Polynomial DilMero

/-- An analytic germ at `0` whose derivatives at `0` vanish for all `n ∉ s`, `s` finite, is a
polynomial near `0`. -/
theorem eventually_eq_poly {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0) (s : Finset ℕ)
    (hs : ∀ n ∉ s, iteratedDeriv n h 0 = 0) :
    ∀ᶠ z in 𝓝 (0 : ℝ), h z = (∑ n ∈ s, C (iteratedDeriv n h 0 / n !) * X ^ n).eval z := by
  classical
  set P : ℝ[X] := ∑ n ∈ s, C (iteratedDeriv n h 0 / n !) * X ^ n with hPdef
  have hcoeff : ∀ n, P.coeff n = if n ∈ s then iteratedDeriv n h 0 / n ! else 0 := by
    intro n
    rw [hPdef, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hPd : ∀ n, iteratedDeriv n (fun z => P.eval z) 0 = iteratedDeriv n h 0 := by
    intro n
    rw [NonPoly.iteratedDeriv_eval]
    show eval 0 _ = _
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, hcoeff]
    split_ifs with hn
    · rw [nsmul_eq_mul]
      field_simp
    · rw [hs n hn, smul_zero]
  have hP : AnalyticAt ℝ (fun z => P.eval z) 0 := AnalyticOnNhd.eval_polynomial P 0 (mem_univ _)
  have hg : AnalyticAt ℝ (fun z => h z - P.eval z) 0 := hh.sub hP
  have hgd : ∀ n, iteratedDeriv n (fun z => h z - P.eval z) 0 = 0 := by
    intro n
    rw [iteratedDeriv_fun_sub hh.contDiffAt hP.contDiffAt, hPd, sub_self]
  have htop : analyticOrderAt (fun z => h z - P.eval z) 0 = ⊤ := by
    refine ENat.eq_of_forall_natCast_le_iff fun n => ⟨fun _ => le_top, fun _ => ?_⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr fun i _ => hgd i
  exact (analyticOrderAt_eq_top.mp htop).mono fun z hz => sub_eq_zero.mp hz

/-- A continuous function on a preconnected set that is not constant takes infinitely many
nonzero values. -/
theorem infinite_image_ne_zero {E : Type*} [TopologicalSpace E] {B : Set E} {g : E → ℝ}
    (hBc : IsPreconnected B) (hg : ContinuousOn g B) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) :
    (g '' {x | x ∈ B ∧ g x ≠ 0}).Infinite := by
  have hB : B.Nonempty := by
    by_contra hB
    exact hgc ⟨0, fun x hx => absurd ⟨x, hx⟩ hB⟩
  obtain ⟨x₀, hx₀⟩ := hB
  obtain ⟨x₁, hx₁, hne⟩ : ∃ x₁ ∈ B, g x₁ ≠ g x₀ := by
    by_contra h'
    push Not at h'
    exact hgc ⟨g x₀, h'⟩
  have himg : IsPreconnected (g '' B) := hBc.image g hg
  have hinf : (g '' B).Infinite := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Set.Icc_infinite hlt).mono
        (himg.Icc_subset ⟨x₁, hx₁, rfl⟩ ⟨x₀, hx₀, rfl⟩)
    · exact (Set.Icc_infinite hgt).mono
        (himg.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x₁, hx₁, rfl⟩)
  refine (hinf.sdiff (finite_singleton (0 : ℝ))).mono ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hx0⟩
  exact ⟨x, ⟨hx, hx0⟩, rfl⟩

/-- **The remark of `app-sec:laws`.** Let `g` be continuous and not constant on a preconnected
set `B`, let `V` be finite-dimensional, and let `f` be meromorphic on `ℝ` with `f(s g) ∈ V` for
all `s` in a nonempty open set `I`. Then `f` is a Laurent polynomial `P(z) / z^N`, and for every
exponent `e = k - N` of `f` (that is, `P_k ≠ 0`) the function `g^e` lies in `V` on the points of
`B` where `g ≠ 0`. -/
theorem laurent_of_scale {E : Type*} [TopologicalSpace E] {B : Set E} {g : E → ℝ}
    {V : Submodule ℝ (E → ℝ)} [Module.Finite ℝ V]
    (hBc : IsPreconnected B) (hg : ContinuousOn g B) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c)
    {f : ℝ → ℝ} (hf : MeromorphicOn f univ) {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hmem : ∀ s ∈ I, ∃ v ∈ V, ∀ x ∈ B, AnalyticAt ℝ f (s * g x) → f (s * g x) = v x) :
    ∃ (N : ℕ) (P : ℝ[X]), (∀ z, z ≠ 0 → AnalyticAt ℝ f z → f z = P.eval z / z ^ N) ∧
      ∀ k, P.coeff k ≠ 0 → ∃ v ∈ V, ∀ x ∈ B, g x ≠ 0 → v x = g x ^ ((k : ℤ) - N) := by
  classical
  obtain ⟨N, hN⟩ := hf 0 (mem_univ _)
  have hN' : AnalyticAt ℝ (fun z => z ^ N * f z) 0 := by simpa [smul_eq_mul] using hN
  set h : ℝ → ℝ := fun z => z ^ N * f z with hh
  set S' : Set E := {x | x ∈ B ∧ g x ≠ 0} with hS'
  -- the scaling lemma: `h^{(k)}(0) g^{k-N} ∈ V` on `S'`
  have hcore : ∀ k : ℕ, ∃ w ∈ V, ∀ x ∈ S',
      iteratedDeriv k h 0 * g x ^ ((k : ℤ) - N) = w x := by
    intro k
    obtain ⟨w, hw, hwx⟩ := coeff_mem_core (S := S') (u := g) (W := V) (r := 1)
      (f := fun _ => f) (fun x hx => hx.2) (fun _ => hf) (fun _ _ => 1) N (q := fun _ => h)
      (fun _ => hN') (fun _ => Eventually.of_forall fun z => rfl) hI hIne
      (fun s hs => by
        obtain ⟨v, hv, hvx⟩ := hmem s hs
        exact ⟨v, hv, fun x hx han => by simpa using hvx x hx.1 (han 0)⟩) k
    exact ⟨w, hw, fun x hx => by rw [← hwx x hx]; simp⟩
  have hdiv : ∀ k, iteratedDeriv k h 0 ≠ 0 →
      ∃ v ∈ V, ∀ x ∈ S', v x = g x ^ ((k : ℤ) - N) := by
    intro k hk
    obtain ⟨w, hw, hwx⟩ := hcore k
    refine ⟨(iteratedDeriv k h 0)⁻¹ • w, Submodule.smul_mem _ _ hw, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hwx x hx]
    field_simp
  have hinf := infinite_image_ne_zero hBc hg hgc
  -- only finitely many derivatives of `h` at `0` are nonzero
  have hfin : {k | iteratedDeriv k h 0 ≠ 0}.Finite := by
    by_contra hinfk
    let ρ : V →ₗ[ℝ] (S' → ℝ) :=
      { toFun := fun v x => (v : E → ℝ) x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    set D := finrank ℝ (LinearMap.range ρ)
    obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hinfk (D + 1)
    have hgn : ∀ k ∈ t, ∃ v ∈ V, ∀ x ∈ S', v x = g x ^ ((k : ℤ) - N) :=
      fun k hk => hdiv k (htsub hk)
    choose! w hw hwx using hgn
    let vec : t → LinearMap.range ρ := fun k =>
      ⟨ρ ⟨w k, hw k k.2⟩, LinearMap.mem_range_self _ _⟩
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      set Q : ℝ[X] := ∑ j : t, C (c j) * X ^ (j : ℕ)
      have hQ : ∀ x ∈ S', Q.eval (g x) = 0 := by
        intro x hx
        have h1 := congrArg (fun u : LinearMap.range ρ => (u : S' → ℝ) ⟨x, hx⟩) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, vec] at h1
        have h2 : (∑ j : t, c j * g x ^ (((j : ℕ) : ℤ) - N)) = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          show _ = c j * w j x
          rw [hwx j j.2 x hx]
        have hx0 : g x ≠ 0 := hx.2
        have h3 : Q.eval (g x) = (∑ j : t, c j * g x ^ (((j : ℕ) : ℤ) - N)) * g x ^ N := by
          simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, zpow_sub₀ hx0, zpow_natCast, zpow_natCast,
            div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
        rw [h3, h2, zero_mul]
      have hQ0 : Q = 0 := by
        by_contra hQne
        apply hinf
        refine (Q.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        simp [Multiset.mem_toFinset, mem_roots hQne, IsRoot, hQ x hx]
      have hc' := congrArg (fun P : ℝ[X] => P.coeff (k : ℕ)) hQ0
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc'
      rw [Finset.sum_eq_single k] at hc'
      · simpa using hc'
      · intro j _ hj
        have : (k : ℕ) ≠ j := fun h' => hj (Subtype.ext h'.symm)
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, htcard] at hcard
    omega
  set s := hfin.toFinset
  have hs : ∀ k ∉ s, iteratedDeriv k h 0 = 0 := by
    intro k hk
    by_contra h'
    exact hk (hfin.mem_toFinset.mpr h')
  set P : ℝ[X] := ∑ k ∈ s, C (iteratedDeriv k h 0 / k !) * X ^ k with hPdef
  have hP0 := eventually_eq_poly hN' s hs
  refine ⟨N, P, ?_, fun k hk => ?_⟩
  · -- `f = P / z^N` near `0`, then everywhere by the identity theorem
    set F : ℝ → ℝ := fun z => f z - P.eval z / z ^ N with hF
    have hFm : MeromorphicOn F univ := fun z _ => by
      have h1 : MeromorphicAt (fun z => P.eval z / z ^ N) z :=
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P z (mem_univ _)).meromorphicAt).div
          ((MeromorphicAt.id z).pow N)
      exact (hf z (mem_univ _)).sub h1
    have hF0 : ∀ᶠ z in 𝓝[≠] (0 : ℝ), F z = 0 := by
      filter_upwards [nhdsWithin_le_nhds hP0, self_mem_nhdsWithin] with z hz hz0
      have hz0' : z ^ N ≠ 0 := pow_ne_zero _ hz0
      rw [hF]
      simp only
      rw [← hz, hh]
      field_simp
      ring
    have htop : meromorphicOrderAt F 0 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr hF0
    intro z hz hfz
    have htopz := hFm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ _) (mem_univ z) htop
    have hev := meromorphicOrderAt_eq_top_iff.mp htopz
    have hcont : ContinuousAt F z :=
      hfz.continuousAt.sub ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P z (mem_univ _)).continuousAt.div
        (continuousAt_id.pow N) (pow_ne_zero _ hz))
    have hlim : Tendsto F (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h' => h'.symm)
    have hFz : F z = 0 :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
    exact sub_eq_zero.mp hFz
  · have hks : k ∈ s := by
      by_contra h'
      apply hk
      simp only [hPdef, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_zero]
      intro j hj
      split_ifs with hkj
      · subst hkj; exact absurd hj h'
      · rfl
    obtain ⟨v, hv, hvx⟩ := hdiv k (hfin.mem_toFinset.mp hks)
    exact ⟨v, hv, fun x hx hx0 => hvx x ⟨hx, hx0⟩⟩

end DilRemark

end Appendix

end ConservationLaws
