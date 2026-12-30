/-
**The genericity of one mixed monomial** (Section `an-rad`, paragraph "Paths", the
"two-predecessor moving-pole argument", case `c ≠ 0`; blueprint `paths`,
Part C, item C2 (ii)).

Two neurons `i₁ ≠ i₂` of the layer `n + 1`; their rows are rescaled by `s₁`, then `s₂`, near `1`.
If `σ(s₁u₁)^m σ(s₂u₂) ∈ V_{n+1}`, the separation in the scale `s₂` (Lemma `an-dil` for generic
scales, with coefficient functions) gives `σ(s₁u₁)^m P₂(s₂u₂) ∈ ℝ P₂(s₂u₂) + K(s₂u₂) V_n`.
For three values of `s₂` the interpolation in `s₂^m` gives `σ(s₁u₁)^m Y ∈ W` with a fixed
finite-dimensional `W` and `Y = u₂^{2m}` (`a ≠ 0`) or `Y = 1` (`a = 0`); this happens for finitely
many `s₁ > 0` only (`Paths.dilates_indep`, distinct poles). So `s₁` is chosen off finitely many
values, then `s₂` off finitely many values (`Paths.monoLocal_of_mobius`), while the separation
of the layer is kept (`Paths.sep_step_ev`).
-/
import ConservationLaws.Paths.NetMono

namespace ConservationLaws

namespace Paths

open PolyExp Finset Set Alg Polynomial Filter _root_.ConservationLaws.Dilation
open scoped Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

/-- Two rescaled rows of the layer `n + 1` keep the goodness up to the layer `n + 1`, given the
separation of the layer `n + 1` at the new parameter. -/
theorem goodUpTo_scale2 {θ : (layered d False).Param} {n : ℕ} {i1 i2 : LayeredVertex d}
    {s1 s2 : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (hi1 : i1.1.val = n + 1) (hi2 : i2.1.val = n + 1)
    (hne : i1 ≠ i2) (H : GoodUpTo σ m b c (n + 1) θ)
    (hS : SepT σ (pr σ (scaleRow (scaleRow θ i1 s1) i2 s2)) n (lev d (n + 1))) :
    GoodUpTo σ m b c (n + 1) (scaleRow (scaleRow θ i1 s1) i2 s2) := by
  set θ' := scaleRow (scaleRow θ i1 s1) i2 s2
  have hlow : ∀ v : LayeredVertex d, v.1.val ≤ n → pr σ θ v = pr σ θ' v := fun v hv => by
    rw [pr_scaleRow_lt _ i2 s2 (by omega), pr_scaleRow_lt θ i1 s1 (by omega)]
  refine ⟨fun n' hn' => ?_, fun j n' hj hn' hcard => ?_⟩
  · rcases Nat.lt_or_ge n' n with hlt | hge
    · exact SepT_congr (fun v hv => hlow v (by omega))
        (fun a ha => hlow a (by rw [mem_lev.mp ha]; omega)) (H.1 n' (by omega))
    · obtain rfl : n' = n := by omega
      exact hS
  · have hVS : VS0 σ (pr σ θ) (n' + 1) = VS0 σ (pr σ θ') (n' + 1) :=
      VS0_congr (n' + 1) fun v hv => hlow v (by omega)
    have H0 := H.2 j n' hj hn' hcard
    by_cases hj1 : j = i1
    · rw [hj1] at H0 ⊢
      refine noPoleAt_scale hs1 hVS (fun t => ?_) H0
      rw [pr_scaleRow_ne _ i2 s2 (by omega) (by rw [← hj1]; exact fun h => hne (hj1 ▸ h)),
        pr_scaleRow_self]
    · by_cases hj2 : j = i2
      · rw [hj2] at H0 ⊢
        refine noPoleAt_scale hs2 hVS (fun t => ?_) H0
        rw [pr_scaleRow_self, pr_scaleRow_ne θ i1 s1 (by omega) (Ne.symm hne)]
      · have hj' : pr σ θ j = pr σ θ' j := by
          rcases Nat.lt_or_ge j.1.val (n + 1) with hlt | hge
          · exact hlow j (by omega)
          · rw [pr_scaleRow_ne _ i2 s2 (by omega) hj2, pr_scaleRow_ne θ i1 s1 (by omega) hj1]
        exact noPoleAt_congr hVS hj' H0

/-- **The genericity of one mixed monomial for `σ` in the Möbius normal form with `c ≠ 0`.** -/
theorem monoLocal_of_mobius (hM : MobiusNormal σ m a b c δ) (hc : c ≠ 0)
    (hσ : AnalyticOnNhd ℝ σ univ) (hind : Indep2 σ) :
    MonoLocal σ m b c d := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hm0 : m ≠ 0 := by have := hM.one_le; omega
  have hδ : δ ≠ 0 := by
    have := hM.denom_ne 0
    rwa [zero_pow hm0, mul_zero, zero_add] at this
  set P2 : ℝ[X] := (C a * X ^ m + C b) * (C c * X ^ m + C δ)
  set K : ℝ[X] := C (a * δ - b * c) * X ^ (m - 1)
  have hrel : ∀ z, P2.eval z * deriv σ z = K.eval z * σ z := mobius_poly_rel hM hσd
  have hP2 : P2 ≠ 0 := mobius_P2_ne hM
  have hP2e : ∀ z, P2.eval z = (a * z ^ m + b) * (c * z ^ m + δ) := fun z => by
    simp [P2]
  have hKe : ∀ z, K.eval z = (a * δ - b * c) * z ^ (m - 1) := fun z => by simp [K]
  intro n θ hnh hnz hNC hG hcard O hO hθ
  obtain ⟨U, hU, hθU, hUgood⟩ := exists_open_good hσ hnz hNC
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hcard
  have hi1' := mem_lev.mp hi1
  have hi2' := mem_lev.mp hi2
  set u1 := pr σ θ i1
  set u2 := pr σ θ i2
  have hPan : ∀ v, pr σ θ v ∈ An (Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hu1c := nonconst_Icc hσ hNC (v := i1) (by omega)
  have hu2c := nonconst_Icc hσ hNC (v := i2) (by omega)
  set V' := VS0 σ (pr σ θ) n
  have := VS0_finite σ (pr σ θ) n
  have hV' : V' ≤ An (Icc (0 : ℝ) 1) := VS0_le_An hσ hPan n
  -- the fixed space `W`
  let U2 : ℝ → ℝ := fun x => u2 x ^ (m * 2)
  let U1 : ℝ → ℝ := fun x => u2 x ^ (m * 1)
  let one : ℝ → ℝ := fun _ => 1
  let W : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {U2, U1, one}
    ⊔ V'.map (LinearMap.mulLeft ℝ (fun x => u2 x ^ (m - 1)))
  have : Module.Finite ℝ W := by
    show Module.Finite ℝ (Submodule.span ℝ {U2, U1, one}
      ⊔ V'.map (LinearMap.mulLeft ℝ (fun x => u2 x ^ (m - 1))) : Submodule ℝ (ℝ → ℝ))
    have : Module.Finite ℝ (Submodule.span ℝ ({U2, U1, one} : Set (ℝ → ℝ))) :=
      FiniteDimensional.span_of_finite ℝ (by simp)
    infer_instance
  let Y : ℝ → ℝ := if a ≠ 0 then U2 else one
  have hY : ContinuousOn Y (Icc (0 : ℝ) 1) := by
    have hu2 : Continuous u2 := continuousOn_univ.mp (analytic_pr hσ θ i2).continuousOn
    by_cases ha : a ≠ 0
    · simp only [Y, if_pos ha]; exact (hu2.pow _).continuousOn
    · simp only [Y, if_neg ha]; exact continuousOn_const
  have hY0 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, Y x = 0 := by
    by_cases ha : a ≠ 0
    · simp only [Y, if_pos ha]
      intro h0
      exact hu2c ⟨0, fun x hx => eq_zero_of_pow_eq_zero (h0 x hx)⟩
    · simp only [Y, if_neg ha]
      intro h0
      exact one_ne_zero (h0 0 ⟨le_rfl, zero_le_one⟩)
  -- the bad scales of the first row
  set Z := {s1 : ℝ | 0 < s1 ∧ ∃ w ∈ W, ∀ x ∈ Icc (0 : ℝ) 1, σ (s1 * u1 x) ^ m * Y x = w x}
  have hZ : Z.Finite := by
    by_contra hinf
    obtain ⟨S, hSZ, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℝ W + 1)
    have hmem : ∀ s ∈ S, ∃ w ∈ W, ∀ x ∈ Icc (0 : ℝ) 1, σ (s * u1 x) ^ m * Y x = w x :=
      fun s hs => (hSZ hs).2
    choose! w hwW hw using hmem
    have hnli : ¬ LinearIndependent ℝ (fun t : S => (⟨w t.1, hwW t.1 t.2⟩ : W)) := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, hScard] at this
      omega
    obtain ⟨lam, hlam, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
    let Λ : ℝ → ℝ := fun τ => if h : τ ∈ S then lam ⟨τ, h⟩ else 0
    have hsum : ∀ x ∈ Icc (0 : ℝ) 1, (∑ s ∈ S, Λ s * σ (s * u1 x) ^ m) * Y x = 0 := by
      intro x hx
      have h1 := congrArg (fun v : W => (v : ℝ → ℝ) x) hlam
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1
      rw [← h1, Finset.sum_mul, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hw t.1 t.2 x hx]
      simp [Λ, t.2, mul_assoc]
    have hf : (fun x => ∑ s ∈ S, Λ s * σ (s * u1 x) ^ m) ∈ An (Icc (0 : ℝ) 1) := fun x hx =>
      Finset.analyticAt_fun_sum _ fun s _ =>
        analyticAt_const.mul ((comp_mem_An hσ (hPan i1) s x hx).pow m)
    have hz := cancel_An hf hY (fun x hx => by rw [mul_comm]; exact hsum x hx) hY0
    have h0 := dilates_indep hM hc (fun s hs => (hSZ hs).1) (AnalyticOnNhd.continuousOn (hPan i1))
      hu1c hz i.1 i.2
    exact hi (by simpa [Λ, i.2] using h0)
  -- the choice of `s₁`
  set T1 := ((lev d (n + 1)).erase i2).erase i1
  have hT1 : ∀ v ∈ T1, v.1.val = n + 1 := fun v hv =>
    mem_lev.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
  have hS1 : SepT σ (pr σ θ) n T1 := SepT_mono (fun v hv =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) (hG.1 n (by omega))
  have hcont : ∀ (θ0 : (layered d False).Param) (v0 : LayeredVertex d),
      Continuous fun s : ℝ => scaleRow θ0 v0 s := fun θ0 v0 => by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hOU : IsOpen (O ∩ U) := hO.inter hU
  have hin : ∀ (θ0 : (layered d False).Param) (v0 : LayeredVertex d), θ0 ∈ O ∩ U →
      ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ0 v0 s ∈ O ∩ U := fun θ0 v0 h0 => by
    have h1 : scaleRow θ0 v0 1 ∈ O ∩ U := by unfold scaleRow; simpa using h0
    exact (((hcont θ0 v0).tendsto 1).eventually (hOU.mem_nhds h1)).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[≠] (1 : ℝ), 0 < s :=
    (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨s1, ⟨⟨⟨hs1Z, hs1p⟩, hs1S⟩, hs1O⟩⟩ := ((((eventually_notMem_of_finite hZ 1).and hpos).and
    (sep_step_ev hσ hind hrel hP2 hu1c hi1' (by simp [T1]) hT1 hS1)).and
      (hin θ i1 ⟨hθ, hθU⟩)).exists
  set θ1 := scaleRow θ i1 s1
  have h1low : ∀ v : LayeredVertex d, v.1.val ≤ n → pr σ θ1 v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ i1 s1 (by omega)
  have h1i2 : pr σ θ1 i2 = u2 := pr_scaleRow_ne θ i1 s1 (by omega) (Ne.symm hne)
  have h1i1 : ∀ x, pr σ θ1 i1 x = s1 * u1 x := fun x => by rw [pr_scaleRow_self]
  have hins1 : insert i1 T1 = (lev d (n + 1)).erase i2 :=
    Finset.insert_erase (Finset.mem_erase.mpr ⟨hne, hi1⟩)
  rw [hins1] at hs1S
  have hV1 : VS0 σ (pr σ θ1) n = V' := VS0_congr n h1low
  -- the space of the separation in `s₂`
  let S1f : ℝ → ℝ := fun x => σ (s1 * u1 x) ^ m
  let ET : Submodule ℝ (ℝ → ℝ) := ⨆ a : {a : LayeredVertex d // a ∈ (lev d (n + 1)).erase i2},
    (Submodule.span ℝ {fun x => σ (pr σ θ1 a.1 x)}
      ⊔ V'.map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ1 a.1 x))))
  let E : Submodule ℝ (ℝ → ℝ) :=
    Submodule.span ℝ {one, S1f} ⊔ V' ⊔ ET
  have : Module.Finite ℝ E := by
    have : Module.Finite ℝ (Submodule.span ℝ ({one, S1f} : Set (ℝ → ℝ))) :=
      FiniteDimensional.span_of_finite ℝ (by simp)
    show Module.Finite ℝ (Submodule.span ℝ {one, S1f} ⊔ V'
      ⊔ ⨆ a : {a : LayeredVertex d // a ∈ (lev d (n + 1)).erase i2},
      (Submodule.span ℝ {fun x => σ (pr σ θ1 a.1 x)}
        ⊔ V'.map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ1 a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hP1an : ∀ v, pr σ θ1 v ∈ An (Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ1 v _
  have hE : E ≤ An (Icc (0 : ℝ) 1) := by
    refine sup_le (sup_le (Submodule.span_le.mpr fun f hf => ?_) hV') (iSup_le fun a => ?_)
    · rcases hf with rfl | hf
      · exact analyticOnNhd_const
      · rw [Set.mem_singleton_iff.mp hf]
        exact fun x hx => (comp_mem_An hσ (hPan i1) s1 x hx).pow m
    · refine sup_le (Submodule.span_le.mpr fun f hf => ?_) ?_
      · rw [Set.mem_singleton_iff.mp hf]
        simpa using comp_mem_An hσ (hP1an a.1) 1
      · rintro _ ⟨w, hw, rfl⟩
        exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hP1an a.1) 1)).mul (hV' hw)
  -- the bad scales of the second row
  set B := {s2 : ℝ | 0 < s2 ∧ ∃ c2 : ℝ, ∃ δ2 ∈ V', ∀ x ∈ Icc (0 : ℝ) 1,
    S1f x * P2.eval (s2 * u2 x) = c2 * P2.eval (s2 * u2 x) + K.eval (s2 * u2 x) * δ2 x}
  have hB : B.Finite := by
    by_contra hinf
    obtain ⟨S, hSB, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    let q : ℕ → ℝ := fun k => if k = 0 then b * δ else if k = 1 then a * δ + b * c else a * c
    let f : ℕ → ℝ → ℝ := fun k x => S1f x * q k * u2 x ^ (m * k)
    have hinj : Set.InjOn (fun s : ℝ => s ^ m) S := fun s hs s' hs' h =>
      (pow_left_inj₀ (hSB hs).1.le (hSB hs').1.le hm0).mp h
    have hTcard : (S.image fun s => s ^ m).card = 2 + 1 := by
      rw [Finset.card_image_of_injOn hinj, hScard]
    have hmemT : ∀ t ∈ S.image (fun s => s ^ m),
        (fun x => ∑ k ∈ Finset.range (2 + 1), t ^ k * f k x) ∈ W ⊔ zeroOn (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨_, c2, δ2, hδ2, hrel2⟩ := hSB hs
      rw [mem_sup_zeroOn]
      refine ⟨(c2 * (b * δ)) • one + (c2 * (a * δ + b * c) * s ^ m) • U1
        + (c2 * (a * c) * (s ^ m) ^ 2) • U2
        + ((a * δ - b * c) * s ^ (m - 1)) • (fun x => u2 x ^ (m - 1) * δ2 x), ?_, ?_⟩
      · refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
          (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨δ2, hδ2, rfl⟩))
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · intro x hx
        have e1 := hrel2 x hx
        rw [hP2e, hKe] at e1
        simp only [f, q, Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, U1, U2, one]
        simp only [if_pos rfl, if_neg one_ne_zero, if_neg two_ne_zero,
          show (1 : ℕ) ≠ 0 from one_ne_zero, show (2 : ℕ) ≠ 1 by norm_num, if_false, if_true]
        rw [mul_pow, mul_pow] at e1
        linear_combination e1
    have h2 := coeff_mem_of_poly hTcard hmemT (K := 2) le_rfl
    have h0 := coeff_mem_of_poly hTcard hmemT (K := 0) (by norm_num)
    apply hs1Z
    refine ⟨hs1p, ?_⟩
    by_cases ha : a ≠ 0
    · obtain ⟨w, hw, hwe⟩ := mem_sup_zeroOn.mp (Submodule.smul_mem _ (1 / (a * c)) h2)
      refine ⟨w, hw, fun x hx => ?_⟩
      rw [← hwe x hx]
      simp only [Y, if_pos ha, U2, f, q, Pi.smul_apply, smul_eq_mul, S1f,
        show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, if_false]
      field_simp
    · obtain ⟨w, hw, hwe⟩ := mem_sup_zeroOn.mp (Submodule.smul_mem _ (1 / (b * δ)) h0)
      have ha0 : a = 0 := not_not.mp ha
      have hb : b ≠ 0 := by
        intro hb0
        apply hM.det_ne
        rw [ha0, hb0]
        ring
      refine ⟨w, hw, fun x hx => ?_⟩
      rw [← hwe x hx]
      simp only [Y, if_neg ha, one, f, q, Pi.smul_apply, smul_eq_mul, S1f, if_true,
        mul_zero, pow_zero]
      field_simp
  -- the choice of `s₂`
  have hu2an : u2 ∈ An (Icc (0 : ℝ) 1) := hPan i2
  obtain ⟨s2, ⟨⟨⟨⟨hs2B, hs2p⟩, hs2S⟩, hs2E⟩, hs2O⟩⟩ := (((((eventually_notMem_of_finite hB 1).and
    hpos).and (sep_step_ev (θ := θ1) hσ hind hrel hP2 (by rw [h1i2]; exact hu2c) hi2'
      (by simp) (fun v hv => mem_lev.mp (Finset.mem_of_mem_erase hv)) hs1S)).and
      (elim_ev hσ hind hrel hu2an hu2c E hE)).and (hin θ1 i2 hs1O)).exists
  set θ12 := scaleRow θ1 i2 s2
  rw [Finset.insert_erase hi2] at hs2S
  have h12i2 : ∀ x, pr σ θ12 i2 x = s2 * u2 x := fun x => by
    rw [pr_scaleRow_self, h1i2]
  have h12ne : ∀ v : LayeredVertex d, v.1.val = n + 1 → v ≠ i2 → pr σ θ12 v = pr σ θ1 v :=
    fun v hv hv2 => pr_scaleRow_ne θ1 i2 s2 (by omega) hv2
  have h12low : ∀ v : LayeredVertex d, v.1.val ≤ n → pr σ θ12 v = pr σ θ1 v :=
    fun v hv => pr_scaleRow_lt θ1 i2 s2 (by omega)
  have hV12 : VS0 σ (pr σ θ12) n = V' := (VS0_congr n h12low).trans hV1
  refine ⟨θ12, hs2O.1, (hUgood θ12 hs2O.2).1, (hUgood θ12 hs2O.2).2,
    goodUpTo_scale2 hs1p.ne' hs2p.ne' hi1' hi2' hne hG hs2S, i1, hi1, i2, hi2, hne, ?_⟩
  rintro ⟨v, hv, hrel⟩
  obtain ⟨cc, δδ, hδδ, hrep⟩ := VS0_rep σ (pr σ θ12) n hv
  rw [hV12] at hδδ
  apply hs2B
  refine ⟨hs2p, cc i2, δδ i2, hδδ i2, fun x hx => ?_⟩
  have hA : (fun x => ∑ a ∈ (lev d (n + 1)).erase i2,
      (cc a * σ (pr σ θ1 a x) + deriv σ (pr σ θ1 a x) * δδ a x)) ∈ E := by
    have e : (fun x => ∑ a ∈ (lev d (n + 1)).erase i2,
        (cc a * σ (pr σ θ1 a x) + deriv σ (pr σ θ1 a x) * δδ a x))
        = ∑ a ∈ ((lev d (n + 1)).erase i2).attach, (cc a.1 • (fun x => σ (pr σ θ1 a.1 x))
            + (fun x => deriv σ (pr σ θ1 a.1 x)) * δδ a.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      exact (Finset.sum_attach ((lev d (n + 1)).erase i2)
        (fun a => cc a * σ (pr σ θ1 a x) + deriv σ (pr σ θ1 a x) * δδ a x)).symm
    rw [e]
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun a _ => ?_)
    refine Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ (lev d (n + 1)).erase i2} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ1 a.1 x)}
          ⊔ V'.map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ1 a.1 x))))) a ?_
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right ⟨δδ a.1, hδδ a.1, rfl⟩)
  have hφ : (fun x => cc i2 - S1f x) ∈ E := by
    have e : (fun x => cc i2 - S1f x) = cc i2 • one - S1f := by
      funext x
      simp [one]
    rw [e]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))))
  have hkey := hs2E _ hA _ hφ (δδ i2) (Submodule.mem_sup_left (Submodule.mem_sup_right
    (hδδ i2))) (fun y hy => by
      have e1 := hrel y hy
      rw [hrep y, ← Finset.add_sum_erase _ _ hi2, h12i2,
        Finset.sum_congr rfl fun a ha => by
          rw [h12ne a (mem_lev.mp (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha)],
        h12ne i1 hi1' hne, h1i1] at e1
      simp only [S1f]
      linarith) x hx
  linear_combination -hkey

end Paths

end ConservationLaws
