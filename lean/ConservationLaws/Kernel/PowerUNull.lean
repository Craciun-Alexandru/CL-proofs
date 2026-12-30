/-
The complement of the set `U` of Theorem `app-thm:kernel`(c) (sections/appendix/c-no-laws.tex,
Section `app-sec:kernel`, paragraph "The set `U`" of the proof) is a null set if `c₊ c₋ ≠ 0`.

* `Graph.volume_setOf_exists_pre_eq`: for almost every `θ`, no hidden pre-activation at the
  input `(1, …, 1)` equals `z₀`. Following the topological order, the parameters at which the
  vertices treated before avoid `z₀` at this input form an open set, on which `θ ↦ u_v(θ, 1)` is
  real analytic; it is not constant along the weight of an incoming edge `a → v`, because
  `a_a(θ, 1) ≠ 0`. Its zero set there is a null set.
* `Graph.volume_compl_powerU`: `vol(Uᶜ) = 0` if `c₊ ≠ 0` and `c₋ ≠ 0`. No hypothesis on `r`, on
  the biases or on `z₀` is needed.
* `Graph.ae_kernel_eq_span_zeta_power_of_ne_zero`: under the hypotheses of Theorem
  `app-thm:kernel`(c) and `c₊ c₋ ≠ 0`, `N(θ) = span{ζ_v(θ) : v hidden}` for almost every `θ` in
  the whole parameter space.
-/
import ConservationLaws.Kernel.PowerU
import ConservationLaws.Kernel.PowerNull

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open MeasureTheory Filter Finset
open scoped Topology Classical

variable {V : Type*} [Fintype V] {G : Graph V}

/-- Changing the weight of one incoming edge `a → v` by `c` changes `u_v` by `c a_a`, if the
antecedents of `v` lie in a set `S` closed under antecedents which does not contain `v`. -/
theorem pre_add_single_of_downset (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) {S : Set V}
    (hS : ∀ a w, G.adj a w → w ∈ S → a ∈ S) {v : V} (hvS : v ∉ S)
    (hant : ∀ b, G.adj b v → b ∈ S) {a : V} (ha : G.adj a v) (c : ℝ) :
    G.pre σ (θ + EuclideanSpace.single (Sum.inl ⟨(a, v), ha⟩ : G.Index) c) x v
      = G.pre σ θ x v + c * G.act σ θ x a := by
  set θ'' : G.Param := θ + EuclideanSpace.single (Sum.inl ⟨(a, v), ha⟩ : G.Index) c
  have hrow : ∀ w ∈ S, (∀ b, weight θ'' b w = weight θ b w) ∧ bias θ'' w = bias θ w := by
    intro w hw
    have hwv : w ≠ v := fun h => hvS (h ▸ hw)
    refine ⟨fun b => ?_, ?_⟩
    · rw [weight_add, weight_single_inl, ite_eq_right (fun h => hwv h.2), add_zero]
    · rw [bias_add, bias_single_inl, add_zero]
  have hcongr := pre_congr_of_downset σ x hS hrow
  have hact : ∀ b, G.adj b v → G.act σ θ'' x b = G.act σ θ x b := by
    intro b hb
    by_cases hbi : G.IsInput b
    · rw [act_of_isInput _ _ _ hbi, act_of_isInput _ _ _ hbi]
    · rw [act_of_not_isInput _ _ _ hbi, act_of_not_isInput _ _ _ hbi, hcongr b (hant b hb)]
  rw [pre_eq, pre_eq, bias_add, bias_single_inl, add_zero]
  have hterm : ∀ b, weight θ'' b v * G.act σ θ'' x b
      = weight θ b v * G.act σ θ x b + if b = a then c * G.act σ θ x a else 0 := by
    intro b
    by_cases hb : G.adj b v
    · rw [hact b hb, weight_add, weight_single_inl]
      by_cases hba : b = a
      · subst hba
        simp only [and_self, ↓reduceIte]
        ring
      · simp only [hba, false_and, ↓reduceIte, add_zero]
    · have hba : b ≠ a := fun h => hb (h ▸ ha)
      rw [weight_of_not_adj θ'' hb, weight_of_not_adj θ hb, ite_eq_right hba]
      ring
  rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_add_distrib,
    Finset.sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
  ring

/-- One step of the topological order: if the antecedents of the hidden neuron `v` lie in a set
`S` closed under antecedents and not containing `v`, then the parameters at which the hidden
vertices of `S` avoid `z₀` at the input `(1, …, 1)` but `u_v(θ, 1) = z₀` form a null set. -/
theorem volume_step_pre_eq {cp cm z0 r : ℝ} (hcp : cp ≠ 0) (hcm : cm ≠ 0) {S : Finset V}
    (hS : ∀ a w, G.adj a w → w ∈ S → a ∈ S) {v : V} (hvS : v ∉ S) (hv : G.IsHidden v)
    (hant : ∀ b, G.adj b v → b ∈ S) :
    volume {θ : G.Param | (∀ w ∈ S, G.IsHidden w →
        G.pre (powerAbout cp cm z0 r) θ (fun _ => 1) w ≠ z0) ∧
      G.pre (powerAbout cp cm z0 r) θ (fun _ => 1) v = z0} = 0 := by
  set σ := powerAbout cp cm z0 r with hσ
  set x : G.Input → ℝ := fun _ => 1 with hx
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z := fun z hz =>
    analyticAt_powerAbout (Set.mem_singleton_iff.not.mp hz)
  have hQ : ∀ a t, G.adj a t → (fun w => w ∈ S) t → (fun w => w ∈ S) a :=
    fun a t h ht => hS a t h ht
  -- `θ ↦ u_w(θ, 1)` is analytic at every `θ` at which the hidden vertices of `S` avoid `z₀`
  have hana : ∀ θ : G.Param, (∀ w ∈ S, G.IsHidden w → G.pre σ θ x w ≠ z0) →
      ∀ w, (∀ b, G.adj b w → b ∈ S) → AnalyticAt ℝ (fun θ' => G.pre σ θ' x w) θ := by
    intro θ hθ w hw
    exact analyticAt_pre_of_below (X := fun _ : G.Param => x) hK analyticAt_id analyticAt_const
      (fun w => w ∈ S) hQ rfl rfl
      (fun a ha haS => Set.mem_singleton_iff.not.mpr (hθ a haS ha)) w hw
  refine measure_null_of_locally_null _ fun θ₀ hθ₀ => ?_
  have hev : ∀ w ∈ S, ∀ᶠ θ in 𝓝 θ₀, G.IsHidden w → G.pre σ θ x w ≠ z0 := by
    intro w hw
    by_cases hwh : G.IsHidden w
    · have hc := (hana θ₀ hθ₀.1 w fun b hb => hS b w hb hw).continuousAt
      filter_upwards [hc.eventually_ne (hθ₀.1 w hw hwh)] with θ h _ using h
    · exact Eventually.of_forall fun _ h => absurd h hwh
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_all_finset S).mpr hev)
  set Ω := Metric.ball θ₀ ε
  refine ⟨Ω ∩ {θ : G.Param | (∀ w ∈ S, G.IsHidden w → G.pre σ θ x w ≠ z0) ∧
      G.pre σ θ x v = z0},
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Ω, Metric.ball_mem_nhds θ₀ hε, fun θ h => h⟩,
    ?_⟩
  have hf : AnalyticOnNhd ℝ (fun θ => G.pre σ θ x v - z0) Ω := fun θ hθ =>
    (hana θ (hball θ hθ) v hant).sub analyticAt_const
  obtain ⟨a, ha⟩ := hv.1
  have hacta : G.act σ θ₀ x a ≠ 0 := by
    by_cases hai : G.IsInput a
    · rw [act_of_isInput _ _ _ hai]
      exact one_ne_zero
    · rw [act_of_not_isInput _ _ _ hai]
      exact powerAbout_ne_zero hcp hcm
        (hθ₀.1 a (hant a ha) (G.isHidden_of_adj_of_not_isInput ha hai))
  have hne : ∃ θ ∈ Ω, G.pre σ θ x v - z0 ≠ 0 := by
    refine ⟨θ₀ + EuclideanSpace.single (Sum.inl ⟨(a, v), ha⟩ : G.Index) (ε / 2), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [pre_add_single_of_downset σ θ₀ x (S := (S : Set V)) (fun a w h hw => hS a w h hw)
        (by simpa using hvS) (fun b hb => by simpa using hant b hb) ha, hθ₀.2]
      intro h
      have : ε / 2 * G.act σ θ₀ x a = 0 := by linarith
      exact hacta ((mul_eq_zero.mp this).resolve_left (by positivity))
  refine measure_mono_null ?_
    (hf.addHaar_setOf_eq_zero volume Metric.isOpen_ball (convex_ball θ₀ ε).isPreconnected hne)
  intro θ hθ
  exact ⟨hθ.1, by simp only [hθ.2.2, sub_self]⟩

/-- **For almost every `θ`, no hidden pre-activation at the input `(1, …, 1)` equals `z₀`**,
if `c₊ ≠ 0` and `c₋ ≠ 0`. -/
theorem volume_setOf_exists_pre_eq {cp cm z0 r : ℝ} (hcp : cp ≠ 0) (hcm : cm ≠ 0) :
    volume {θ : G.Param | ∃ v, G.IsHidden v ∧
      G.pre (powerAbout cp cm z0 r) θ (fun _ => 1) v = z0} = 0 := by
  set σ := powerAbout cp cm z0 r with hσ
  set x : G.Input → ℝ := fun _ => 1 with hx
  let Z : Finset V → Set G.Param := fun S =>
    {θ | ∃ v ∈ S, G.IsHidden v ∧ G.pre σ θ x v = z0}
  have key : ∀ n : ℕ, ∃ S : Finset V, (n ≤ S.card ∨ S = univ) ∧
      (∀ a v, G.adj a v → v ∈ S → a ∈ S) ∧ volume (Z S) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, Or.inl (Nat.zero_le _), fun a v _ hv => absurd hv (Finset.notMem_empty v), ?_⟩
      refine measure_mono_null (fun θ hθ => ?_) measure_empty
      obtain ⟨v, hv, -⟩ := hθ
      exact absurd hv (Finset.notMem_empty v)
    | succ n ih =>
      obtain ⟨S, hcard, hS, hnull⟩ := ih
      by_cases hSu : S = univ
      · exact ⟨S, Or.inr hSu, hS, hnull⟩
      have hne : ((univ \ S : Finset V) : Set V).Nonempty := by
        have h1 : ¬ ∀ v, v ∈ S := fun h => hSu (Finset.eq_univ_iff_forall.mpr h)
        push Not at h1
        obtain ⟨v, hv⟩ := h1
        exact ⟨v, by simp [hv]⟩
      obtain ⟨v, hvS, hmin⟩ := G.acyclic.has_min _ hne
      have hvS' : v ∉ S := by simpa using hvS
      have hant : ∀ a, G.adj a v → a ∈ S := by
        intro a ha
        by_contra haS
        exact hmin a (by simp [haS]) ha
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · rcases hcard with h | h
        · left
          rw [Finset.card_insert_of_notMem hvS']
          omega
        · exact absurd h hSu
      · intro a w haw hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_insert_of_mem (hant a haw)
        · exact Finset.mem_insert_of_mem (hS a w haw hw)
      · by_cases hvh : G.IsHidden v
        · refine measure_mono_null (fun θ hθ => ?_)
            (measure_union_null hnull (volume_step_pre_eq (z0 := z0) (r := r) hcp hcm hS hvS' hvh hant))
          obtain ⟨w, hw, hwh, hwz⟩ := hθ
          by_cases hold : θ ∈ Z S
          · exact Or.inl hold
          · right
            refine ⟨fun w' hw' hw'h hz => hold ⟨w', hw', hw'h, hz⟩, ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hwz
            · exact absurd ⟨w, hw, hwh, hwz⟩ hold
        · refine measure_mono_null (fun θ hθ => ?_) hnull
          obtain ⟨w, hw, hwh, hwz⟩ := hθ
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact absurd hwh hvh
          · exact ⟨w, hw, hwh, hwz⟩
  obtain ⟨S, hcard, -, hnull⟩ := key (Fintype.card V)
  have hSu : S = univ := by
    rcases hcard with h | h
    · exact Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) h)
    · exact h
  subst hSu
  refine measure_mono_null (fun θ hθ => ?_) hnull
  obtain ⟨v, hv, hz⟩ := hθ
  exact ⟨v, mem_univ v, hv, hz⟩

/-- **The complement of `U` is a null set if `c₊ c₋ ≠ 0`** (Theorem `app-thm:kernel`(c)). For
almost every `θ` the input `(1, …, 1)` itself puts every hidden pre-activation off `z₀`. -/
theorem volume_compl_powerU {cp cm z0 : ℝ} (r : ℝ) (hcp : cp ≠ 0) (hcm : cm ≠ 0) :
    volume (G.powerU cp cm z0 r)ᶜ = 0 := by
  refine measure_mono_null (fun θ hθ => ?_) (volume_setOf_exists_pre_eq (G := G) (r := r)
    (z0 := z0) hcp hcm)
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at h
  refine hθ ⟨fun _ => 1, fun v hv => ?_⟩
  rcases lt_or_gt_of_ne (h v hv) with h' | h'
  · exact Or.inr ⟨h', hcm⟩
  · exact Or.inl ⟨h', hcp⟩

/-- **Theorem `app-thm:kernel`(c) for almost every `θ` if `c₊ c₋ ≠ 0`.** Let
`σ = c_± |z - z₀|^r` with `r > 0` not an integer and `c₊ c₋ ≠ 0`, and let the network have
biases, or `z₀ = 0` and every hidden neuron have at least two antecedents. Then
`N(θ) = span{ζ_v(θ) : v hidden}` for almost every `θ` of the parameter space. -/
theorem ae_kernel_eq_span_zeta_power_of_ne_zero {cp cm z0 r : ℝ} (hr0 : 0 < r)
    (hr : ∀ n : ℤ, r ≠ n) (hcp : cp ≠ 0) (hcm : cm ≠ 0)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    ∀ᵐ θ : G.Param, (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
      = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  filter_upwards [(ae_kernel_eq_span_zeta_power_of_case (cp := cp) (cm := cm) hr0 hr hG).2,
    measure_eq_zero_iff_ae_notMem.mp (volume_compl_powerU (G := G) (z0 := z0) r hcp hcm)]
    with θ h hU
  exact h (by simpa using hU)

end Graph

end ConservationLaws
