/-
**Lemma `app-lem:goodstep` (The step on a good line)** (sections/appendix/g-other.tex).

Let `(θ, x₀, e, ω)` be good, `1 ≤ m ≤ h - 1`, and let `ξ` be a variation with
`\dot u^{m+1} ≡ 0` on `(α_m, ω)`. Then `\dot b_{m+1} = 0` and
`v^m_k Φ^m_{j,k} = Ẇ_{m+1}[j,k] v^m_k + r W_{m+1}[j,k] \dot u^m_k ≡ 0` on `(α_{m-1}, ω)`.

Formalization. The paper's `Φ^m_{j,k}` is meromorphic; we work with the
cleared function `Ψ_k = v_k Φ_k`, which is analytic on `I_m = (α_{m-1}, ω)`. On the active
side `s v > 0` the term of the neuron `k` in `\dot u^{m+1}_j` is
`c_s s (s v_k)^{r-1} Ψ_k` (`term_eq`), and the branch lemma is applied with the exponent
`r - 1` (`eqOn_zero_of_rpow_branch`). The induction runs over the neurons of the layer `m` in
the order of decreasing `τ^m_k`, as in the paper:
* the identity `∑_k T_k + \dot b_{m+1,j} = 0` holds on `I_{m+1} = (α_m, ω)`;
* when all `Ψ_{k'}` with `τ_{k'} > τ_k` vanish on `I_m`, the remaining sum is analytic on
  `(τ_k, ω)` (all remaining neurons are active there), so it vanishes on all of `(τ_k, ω)` by
  the identity theorem (`(α_m, ω)` is a nonempty open subset);
* near `τ_k` from the right this is `c (s v_k)^{r-1} Ψ_k = G` with `G` analytic at `τ_k`
  (the neurons `k'` with `τ_{k'} < τ_k` are active at `τ_k`), so `Ψ_k = 0` near `τ_k`, hence
  on the interval `I_m`, which contains `τ_k`.
-/
import ConservationLaws.Power.Good

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The term of a neuron in the recursion `app-eq:var`, on the active side `s (u - z₀) > 0`:
`A σ(u) + B σ'(u) D = c_s s (s (u - z₀))^{r-1} (A (u - z₀) + r B D)`. -/
theorem term_eq {σ : ℝ → ℝ} {z0 s cs r : ℝ}
    (hside : ∀ z, 0 < s * (z - z0) → σ =ᶠ[𝓝 z] fun y => cs * (s * (y - z0)) ^ r)
    {u : ℝ} (hu : 0 < s * (u - z0)) (A B D : ℝ) :
    A * σ u + B * (deriv σ u * D)
      = cs * s * (s * (u - z0)) ^ (r - 1) * (A * (u - z0) + r * B * D) := by
  have hev := hside u hu
  have hσu : σ u = cs * (s * (u - z0)) ^ r := hev.eq_of_nhds
  have hd : HasDerivAt (fun y => cs * (s * (y - z0)) ^ r)
      (cs * (s * 1 * r * (s * (u - z0)) ^ (r - 1))) u :=
    ((((hasDerivAt_id u).sub_const z0).const_mul s).rpow_const (Or.inl hu.ne')).const_mul cs
  have hσ' : deriv σ u = cs * (s * 1 * r * (s * (u - z0)) ^ (r - 1)) := by
    rw [hev.deriv_eq]; exact hd.deriv
  have hX : (s * (u - z0)) ^ r = (s * (u - z0)) ^ (r - 1) * (s * (u - z0)) := by
    rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne']
  rw [hσu, hσ', hX]
  ring

/-- **Lemma `app-lem:goodstep`.** Let `σ` be analytic off `z₀` and equal to `c_s (s (z - z₀))^r`
on the active side `s (z - z₀) > 0` (`s² = 1`, `c_s ≠ 0`, `r` not an integer). Let
`(θ, x₀, e, ω)` be good (with zeros `τ`), `1 ≤ m < h`, and let `ξ` be a variation with
`\dot u^{m+1} ≡ 0` on `I_{m+1} = (α_m, ω)`. Then `\dot b_{m+1} = 0`, and
`Ẇ_{m+1}[j,k] (u^m_k - z₀) + r W_{m+1}[j,k] \dot u^m_k ≡ 0` on `I_m = (α_{m-1}, ω)`. -/
theorem goodstep (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {z0 s cs r : ℝ} (hss : s * s = 1)
    (hcs : cs ≠ 0) (hr : ∀ n : ℤ, r ≠ n)
    (hside : ∀ z, 0 < s * (z - z0) → σ =ᶠ[𝓝 z] fun y => cs * (s * (y - z0)) ^ r)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z)
    {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ} {ω : ℝ}
    {τ : LayeredVertex d → ℝ} (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ} (hm1 : 0 < m)
    (hmh : m < h) (ξ : (layered d wb).Param)
    (hξ : ∀ t ∈ Ival τ ω (m + 1), ∀ w : LayeredVertex d, w.1.val = m + 1 →
      (layered d wb).dpre σ θ (x0 + t • e) ξ w = 0) :
    (∀ w : LayeredVertex d, w.1.val = m + 1 → Graph.bias ξ w = 0) ∧
    ∀ t ∈ Ival τ ω m, ∀ a w : LayeredVertex d, a.1.val = m → w.1.val = m + 1 →
      Graph.weight ξ a w * (1 * (layered d wb).pre σ θ (x0 + t • e) a + -z0)
        + r * Graph.weight θ a w * (layered d wb).dpre σ θ (x0 + t • e) ξ a = 0 := by
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z hz => (han z hz).differentiableAt
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hss; exact zero_ne_one hss
  have hr1 : ∀ n : ℤ, r - 1 ≠ n := fun n h1 => hr (n + 1) (by push_cast; linarith)
  let mf : Fin (h + 1) := ⟨m, by omega⟩
  set P : LayeredVertex d → ℝ → ℝ := fun v t => (layered d wb).pre σ θ (x0 + t • e) v with hP
  set D : LayeredVertex d → ℝ → ℝ := fun v t => (layered d wb).dpre σ θ (x0 + t • e) ξ v
    with hD
  -- the cleared functions `Ψ_k = v_k Φ_k` and the terms `T_k` for the output neuron `w`
  set Ψ : LayeredVertex d → Fin (d mf) → ℝ → ℝ := fun w k t =>
    Graph.weight ξ ⟨mf, k⟩ w * (P ⟨mf, k⟩ t - z0) + r * Graph.weight θ ⟨mf, k⟩ w * D ⟨mf, k⟩ t
    with hΨ
  set T : LayeredVertex d → Fin (d mf) → ℝ → ℝ := fun w k t =>
    cs * s * (s * (P ⟨mf, k⟩ t - z0)) ^ (r - 1) * Ψ w k t with hT
  have hhid : ∀ k : Fin (d mf), 0 < (⟨mf, k⟩ : LayeredVertex d).1.val ∧
      (⟨mf, k⟩ : LayeredVertex d).1.val < h := fun k => ⟨hm1, hmh⟩
  have hsub := hG.Ival_succ_subset hd hmh
  -- analyticity
  have hΨan : ∀ w k, AnalyticOnNhd ℝ (Ψ w k) (Ival τ ω m) := by
    intro w k t ht
    have h1 := hG.analyticAt_pre hd han hmh.le ht ⟨mf, k⟩ le_rfl
    have h2 := hG.analyticAt_dpre hd han hmh.le ht ξ ⟨mf, k⟩ le_rfl
    exact (analyticAt_const.mul (h1.sub analyticAt_const)).add (analyticAt_const.mul h2)
  have hWan : ∀ k, ∀ t ∈ Ival τ ω m, AnalyticAt ℝ (fun t => s * (P ⟨mf, k⟩ t - z0)) t :=
    fun k t ht => analyticAt_const.mul
      ((hG.analyticAt_pre hd han hmh.le ht ⟨mf, k⟩ le_rfl).sub analyticAt_const)
  have hTan : ∀ w k, ∀ t ∈ Ival τ ω m, 0 < s * (P ⟨mf, k⟩ t - z0) → AnalyticAt ℝ (T w k) t :=
    fun w k t ht hpos => (analyticAt_const.mul
      (AnalyticAt.rpow_const_of_pos (hWan k t ht) hpos)).mul (hΨan w k t ht)
  -- the identity on `I_{m+1}`
  have hE : ∀ w : LayeredVertex d, w.1.val = m + 1 → ∀ t ∈ Ival τ ω (m + 1),
      ∑ k, T w k t + Graph.bias ξ w = 0 := by
    intro w hw t ht
    have h0 := hξ t ht w hw
    rw [Graph.dpre_eq_of_below hK (fun a : LayeredVertex d => a.1.val < m + 1)
      (fun a b hab hb => by have := (layered.adj_iff (withBias := wb)).mp hab; omega)
      (fun a ha hQ => hG.kink_of_mem_Ival hd (by omega) ht a ha hQ) w
      (fun a haw => by have := (layered.adj_iff (withBias := wb)).mp haw; omega),
      sum_adj_layer w mf (by simp [mf]; omega)] at h0
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnin : ¬ (layered d wb).IsInput ⟨mf, k⟩ := fun hin => by
      have := (layered.isInput_iff hd _).mp hin; simp [mf] at this; omega
    have hpos : 0 < s * (P ⟨mf, k⟩ t - z0) :=
      hG.pos_of_mem_Ival hd (by omega) ht ⟨mf, k⟩ hm1 (by simp [mf])
    rw [if_neg hnin, Graph.act_of_not_isInput σ θ _ hnin,
      term_eq hside hpos]
  -- the induction over the neurons of the layer `m`, by decreasing `τ`
  have hwf : WellFounded (fun k' k : Fin (d mf) => τ ⟨mf, k⟩ < τ ⟨mf, k'⟩) := by
    have : IsTrans (Fin (d mf)) (fun k' k => τ ⟨mf, k⟩ < τ ⟨mf, k'⟩) :=
      ⟨fun _ _ _ h1 h2 => lt_trans h2 h1⟩
    have : Std.Irrefl (fun k' k : Fin (d mf) => τ ⟨mf, k⟩ < τ ⟨mf, k'⟩) :=
      ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨t1, ht1⟩ := hG.exists_mem_Ival hd (m := m + 1) (by omega) (by omega)
  have hmain : ∀ w : LayeredVertex d, w.1.val = m + 1 → ∀ k, EqOn (Ψ w k) 0 (Ival τ ω m) := by
    intro w hw k
    induction k using hwf.induction with
    | _ k ih =>
    set τk := τ ⟨mf, k⟩ with hτk
    have hkI : τk ∈ Ival τ ω m := hG.tau_mem_Ival ⟨mf, k⟩ hmh le_rfl (hG.lt_omega _ hm1 hmh)
    set F := (Finset.univ : Finset (Fin (d mf))).filter fun k' => τ ⟨mf, k'⟩ < τk with hF
    set R : ℝ → ℝ := fun t => ∑ k' ∈ F, T w k' t + Graph.bias ξ w with hR
    -- the terms of the neurons switching on after `τ_k` vanish
    have hsplit : ∀ t ∈ Ival τ ω m, ∑ k', T w k' t = T w k t + ∑ k' ∈ F, T w k' t := by
      intro t ht
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k' => τ ⟨mf, k'⟩ < τk), add_comm]
      congr 1
      refine Finset.sum_eq_single_of_mem k (by simp [hτk]) fun k' hk' hne => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk'
      have hlt : τk < τ ⟨mf, k'⟩ := lt_of_le_of_ne hk' fun heq =>
        hG.inj ⟨mf, k'⟩ ⟨mf, k⟩ rfl hm1 hmh (fun h' => hne (by cases h'; rfl)) heq.symm
      simp only [hT, ih k' hlt ht, Pi.zero_apply, mul_zero]
    -- the remaining sum vanishes on `(τ_k, ω)`
    have hJsub : Ioo τk ω ⊆ Ival τ ω m := fun t ht =>
      hG.tau_mem_Ival ⟨mf, k⟩ hmh ht.1.le ht.2
    have hposJ : ∀ k', τ ⟨mf, k'⟩ ≤ τk → ∀ t, τk < t → t ≤ ω →
        0 < s * (P ⟨mf, k'⟩ t - z0) := fun k' hk' t ht htω =>
      hG.pos ⟨mf, k'⟩ hm1 hmh t (lt_of_le_of_lt hk' ht) htω
    have hgan : AnalyticOnNhd ℝ (fun t => T w k t + R t) (Ioo τk ω) := by
      intro t ht
      refine (hTan w k t (hJsub ht) (hposJ k le_rfl t ht.1 ht.2.le)).add ?_
      refine (Finset.analyticAt_fun_sum _ fun k' hk' => ?_).add analyticAt_const
      have hk'F : τ ⟨mf, k'⟩ < τk := by simpa [hF] using hk'
      exact hTan w k' t (hJsub ht) (hposJ k' hk'F.le t ht.1 ht.2.le)
    have ht1J : t1 ∈ Ioo τk ω := ⟨ht1.2 ⟨mf, k⟩ hm1 rfl, ht1.1⟩
    have hg0 : EqOn (fun t => T w k t + R t) 0 (Ioo τk ω) := by
      refine hgan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht1J ?_
      filter_upwards [(isOpen_Ival (m + 1)).mem_nhds ht1] with t ht
      have := hE w hw t ht
      rw [hsplit t (hsub ht)] at this
      simp only [Pi.zero_apply, hR]
      linarith
    -- the branch lemma at `τ_k`
    refine eqOn_zero_of_rpow_branch (isPreconnected_Ival m) hkI (hΨan w k) (hWan k τk hkI)
      (W := fun t => s * (P ⟨mf, k⟩ t - z0)) (G := fun t => -R t) (c := cs * s) (ρ := r - 1)
      ?_ ?_ ?_ (mul_ne_zero hcs hs0) hr1 ?_
    · have hz : P ⟨mf, k⟩ τk = z0 := hG.zero ⟨mf, k⟩ hm1 hmh
      show s * (P ⟨mf, k⟩ τk - z0) = 0
      rw [hz, sub_self, mul_zero]
    · have hdiff := (hG.analyticAt_pre hd han hmh.le hkI ⟨mf, k⟩ le_rfl).differentiableAt
      rw [deriv_const_mul _ (hdiff.sub_const z0), deriv_sub_const]
      exact hG.deriv_pos ⟨mf, k⟩ hm1 hmh
    · refine (Finset.analyticAt_fun_sum _ fun k' hk' => ?_).add analyticAt_const |>.neg
      have hk'F : τ ⟨mf, k'⟩ < τk := by simpa [hF] using hk'
      exact hTan w k' τk hkI (hG.pos ⟨mf, k'⟩ hm1 hmh τk hk'F (hG.lt_omega _ hm1 hmh).le)
    · filter_upwards [Ioo_mem_nhdsGT (hG.lt_omega ⟨mf, k⟩ hm1 hmh)] with t ht
      have := hg0 ht
      simp only [Pi.zero_apply, hT] at this
      linarith
  refine ⟨fun w hw => ?_, fun t ht a w ha hw => ?_⟩
  · have := hE w hw t1 ht1
    have hz : ∀ k, T w k t1 = 0 := fun k => by
      simp only [hT, hmain w hw k (hsub ht1), Pi.zero_apply, mul_zero]
    simpa [hz] using this
  · obtain ⟨ℓ, k⟩ := a
    have hℓ : ℓ = mf := Fin.ext ha
    subst hℓ
    have := hmain w hw k ht
    simp only [hΨ, Pi.zero_apply] at this
    rw [← this]
    ring
