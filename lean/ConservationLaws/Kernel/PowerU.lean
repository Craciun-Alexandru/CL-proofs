/-
The set `U` of Theorem `app-thm:kernel`(c) (sections/appendix/c-no-laws.tex, Section
`app-sec:kernel`), for a network on a directed acyclic graph and the activation
`σ = c_± |z - z₀|^r` of class (P) (`powerAbout cp cm z₀ r`).

`U` is the set of all `θ` for which there is an input `x` such that for every hidden neuron `v`
we have `u_v(x) > z₀` and `c₊ ≠ 0`, or `u_v(x) < z₀` and `c₋ ≠ 0`.

* `Graph.isOpen_powerU`: `U` is open.
* `Graph.powerU_nonempty`, `Graph.powerU_nonempty_of_withBiases`: `U` is not empty if
  `(c₊, c₋) ≠ 0` and the network has biases or `z₀ = 0` (paragraph "The set `U`" of the proof).
* `Graph.dense_powerU`: if `c₊ c₋ ≠ 0`, then `U` is dense. (The paper states that the complement
  of `U` is a null set; this is not proved here.)
-/
import ConservationLaws.SubNetwork
import ConservationLaws.Power.LineAnalytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The set `U` of Theorem `app-thm:kernel`(c): the parameters for which some input puts every
hidden pre-activation strictly on a side of `z₀` on which `σ = c_± |z - z₀|^r` does not vanish
identically. -/
def powerU (cp cm z0 r : ℝ) : Set G.Param :=
  {θ | ∃ x : G.Input → ℝ, ∀ v, G.IsHidden v →
    (z0 < G.pre (powerAbout cp cm z0 r) θ x v ∧ cp ≠ 0) ∨
      (G.pre (powerAbout cp cm z0 r) θ x v < z0 ∧ cm ≠ 0)}

/-- **The set `U` is open.** -/
theorem isOpen_powerU (cp cm z0 r : ℝ) : IsOpen (G.powerU cp cm z0 r) := by
  rw [isOpen_iff_mem_nhds]
  rintro θ ⟨x, hx⟩
  set σ := powerAbout cp cm z0 r with hσ
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z := fun z hz =>
    (analyticAt_powerAbout (Set.mem_singleton_iff.not.mp hz)).differentiableAt
  have hadm : x ∈ G.admissible σ {z0} θ := fun v hv => by
    rw [Set.mem_singleton_iff]
    rcases hx v hv with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  have hev : ∀ v, ∀ᶠ θ' in 𝓝 θ, G.IsHidden v →
      (z0 < G.pre σ θ' x v ∧ cp ≠ 0) ∨ (G.pre σ θ' x v < z0 ∧ cm ≠ 0) := by
    intro v
    by_cases hv : G.IsHidden v
    · have hc : ContinuousAt (fun θ' => G.pre σ θ' x v) θ :=
        (differentiableAt_pre hK hadm v).continuousAt
      rcases hx v hv with ⟨h, hc'⟩ | ⟨h, hc'⟩
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with θ' h' _ using Or.inl ⟨h', hc'⟩
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with θ' h' _ using Or.inr ⟨h', hc'⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hv
  filter_upwards [Filter.eventually_all.mpr hev] with θ' h'
  exact ⟨x, h'⟩

/-! ### Nonemptiness -/

/-- On the active side `s (z - z₀) > 0` (`s = 1` with `c_s = c₊`, or `s = -1` with
`c_s = c₋`), `c_s σ(z) > 0`. -/
theorem mul_powerAbout_pos {cp cm z0 r s cs : ℝ}
    (hside : (s = 1 ∧ cs = cp) ∨ (s = -1 ∧ cs = cm)) (hcs : cs ≠ 0) {z : ℝ}
    (hz : 0 < s * (z - z0)) : 0 < cs * powerAbout cp cm z0 r z := by
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hz' : z0 < z := by linarith
    rw [powerAbout_of_le hz'.le, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hcs) (Real.rpow_pos_of_pos (by linarith) r)
  · have hz' : z < z0 := by linarith
    rw [powerAbout_of_lt hz', ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hcs) (Real.rpow_pos_of_pos (by linarith) r)

/-- The parameter of the paper's proof of nonemptiness, on the side `s`: weights `s` from the
inputs, `s c_s` from hidden neurons, biases `s (|z₀| + 1)`. At the input `(1, …, 1)` every
hidden pre-activation lies strictly on the side `s` of `z₀`. -/
theorem side_pre_pos {cp cm z0 r s cs : ℝ}
    (hside : (s = 1 ∧ cs = cp) ∨ (s = -1 ∧ cs = cm)) (hcs : cs ≠ 0)
    (hcase : (∀ v, G.IsHidden v → G.biased v) ∨ z0 = 0) (v : V) (hv : G.IsHidden v) :
    0 < s * (G.pre (powerAbout cp cm z0 r)
      (paramOf (G := G) (fun a _ => if G.IsInput a then s else s * cs) (fun _ => s * (|z0| + 1)))
      (fun _ => 1) v - z0) := by
  set θ : G.Param :=
    paramOf (G := G) (fun a _ => if G.IsInput a then s else s * cs) (fun _ => s * (|z0| + 1))
  have hss : s * s = 1 := by rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [pre_eq]
    -- the terms of the sum, multiplied by `s`, are nonnegative, and positive for an edge
    have hterm : ∀ b, G.adj b v →
        0 < s * (weight θ b v * G.act (powerAbout cp cm z0 r) θ (fun _ => 1) b) := by
      intro b hb
      rw [weight_paramOf, ite_eq_left hb]
      by_cases hbi : G.IsInput b
      · rw [ite_eq_left hbi, act_of_isInput _ _ _ hbi, mul_one, hss]
        exact one_pos
      · rw [ite_eq_right hbi, act_of_not_isInput _ _ _ hbi]
        have h := mul_powerAbout_pos (r := r) hside hcs
          (ih b hb (G.isHidden_of_adj_of_not_isInput hb hbi))
        calc 0 < cs * powerAbout cp cm z0 r (G.pre (powerAbout cp cm z0 r) θ (fun _ => 1) b) :=
              h
          _ = s * (s * cs * powerAbout cp cm z0 r
                (G.pre (powerAbout cp cm z0 r) θ (fun _ => 1) b)) := by
              rw [← mul_assoc, ← mul_assoc, hss, one_mul]
    have hsum : 0 < s * ∑ b, weight θ b v * G.act (powerAbout cp cm z0 r) θ (fun _ => 1) b := by
      rw [Finset.mul_sum]
      obtain ⟨a, ha⟩ := hv.1
      refine Finset.sum_pos' (fun b _ => ?_) ⟨a, mem_univ _, hterm a ha⟩
      by_cases hb : G.adj b v
      · exact (hterm b hb).le
      · rw [weight_of_not_adj θ hb, zero_mul, mul_zero]
    have hbias : s * bias θ v = if G.biased v then |z0| + 1 else 0 := by
      rw [bias_paramOf]
      split_ifs
      · rw [← mul_assoc, hss, one_mul]
      · rw [mul_zero]
    have hsz : s * z0 ≤ |z0| := by
      rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simpa using le_abs_self z0
      · simpa using neg_le_abs z0
    rw [mul_sub, mul_add, hbias]
    rcases hcase with hb | rfl
    · rw [ite_eq_left (hb v hv)]
      linarith
    · split_ifs <;> simp only [mul_zero, sub_zero, add_zero] <;> linarith [abs_nonneg (0 : ℝ)]

/-- **The set `U` is not empty** if `(c₊, c₋) ≠ 0` and every hidden neuron has a bias, or
`z₀ = 0`. -/
theorem powerU_nonempty {cp cm z0 : ℝ} (r : ℝ) (hc : cp ≠ 0 ∨ cm ≠ 0)
    (hcase : (∀ v, G.IsHidden v → G.biased v) ∨ z0 = 0) : (G.powerU cp cm z0 r).Nonempty := by
  rcases hc with hcp | hcm
  · refine ⟨paramOf (G := G) (fun a _ => if G.IsInput a then 1 else 1 * cp)
      (fun _ => 1 * (|z0| + 1)), fun _ => 1, fun v hv => Or.inl ⟨?_, hcp⟩⟩
    have h := side_pre_pos (G := G) (cm := cm) (r := r) (Or.inl ⟨rfl, rfl⟩) hcp hcase v hv
    linarith
  · refine ⟨paramOf (G := G) (fun a _ => if G.IsInput a then -1 else -1 * cm)
      (fun _ => -1 * (|z0| + 1)), fun _ => 1, fun v hv => Or.inr ⟨?_, hcm⟩⟩
    have h := side_pre_pos (G := G) (cp := cp) (r := r) (Or.inr ⟨rfl, rfl⟩) hcm hcase v hv
    linarith

/-- With biases (`WithBiases`), every hidden neuron has a bias. -/
theorem biased_of_withBiases (hG : G.WithBiases) {v : V} (hv : G.IsHidden v) : G.biased v :=
  (hG v).mpr hv.1

/-- **The set `U` is not empty**, under the hypothesis of Theorem `app-thm:kernel`(c): the
network has biases, or `z₀ = 0`. -/
theorem powerU_nonempty_of_withBiases {cp cm z0 : ℝ} (r : ℝ) (hc : cp ≠ 0 ∨ cm ≠ 0)
    (hcase : G.WithBiases ∨ z0 = 0) : (G.powerU cp cm z0 r).Nonempty :=
  powerU_nonempty r hc (hcase.imp (fun hG _ hv => biased_of_withBiases hG hv) id)

/-! ### Density for `c₊ c₋ ≠ 0` -/

/-- The pre-activations of the vertices of a set `S` which is closed under antecedents depend
only on the rows of the vertices of `S`. -/
theorem pre_congr_of_downset (σ : ℝ → ℝ) {θ θ' : G.Param} (x : G.Input → ℝ) {S : Set V}
    (hS : ∀ a v, G.adj a v → v ∈ S → a ∈ S)
    (hrow : ∀ v ∈ S, (∀ a, weight θ a v = weight θ' a v) ∧ bias θ v = bias θ' v) :
    ∀ v ∈ S, G.pre σ θ x v = G.pre σ θ' x v := by
  intro v
  induction v using G.acyclic.induction with
  | _ v ih =>
    intro hv
    rw [pre_eq, pre_eq, (hrow v hv).2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hrow v hv).1 a]
    by_cases ha : G.adj a v
    · by_cases hai : G.IsInput a
      · rw [act_of_isInput _ _ _ hai, act_of_isInput _ _ _ hai]
      · rw [act_of_not_isInput _ _ _ hai, act_of_not_isInput _ _ _ hai,
          ih a ha (hS a v ha hv)]
    · rw [weight_of_not_adj θ' ha, zero_mul, zero_mul]

theorem weight_single_inl {a v : V} (h : G.adj a v) (c : ℝ) (b w : V) :
    weight (EuclideanSpace.single (Sum.inl ⟨(a, v), h⟩ : G.Index) c) b w
      = if b = a ∧ w = v then c else 0 := by
  unfold weight
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h2
    simp
  · rw [PiLp.single_apply, ite_eq_right]
    intro he
    apply h2
    have := congrArg (fun e : G.Index => match e with
      | Sum.inl e => e.1
      | Sum.inr _ => (b, b)) he
    simp only at this
    exact ⟨(Prod.ext_iff.mp this).1, (Prod.ext_iff.mp this).2⟩
  · exact absurd (h2.1 ▸ h2.2 ▸ h) h1
  · rfl

theorem bias_single_inl {a v : V} (h : G.adj a v) (c : ℝ) (w : V) :
    bias (EuclideanSpace.single (Sum.inl ⟨(a, v), h⟩ : G.Index) c) w = 0 := by
  unfold bias
  split_ifs
  · rw [PiLp.single_apply, ite_eq_right Sum.inr_ne_inl]
  · rfl

theorem powerAbout_ne_zero {cp cm z0 r z : ℝ} (hcp : cp ≠ 0) (hcm : cm ≠ 0) (hz : z ≠ z0) :
    powerAbout cp cm z0 r z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [powerAbout_of_lt h]
    exact mul_ne_zero hcm (Real.rpow_pos_of_pos (by linarith) r).ne'
  · rw [powerAbout_of_le h.le]
    exact mul_ne_zero hcp (Real.rpow_pos_of_pos (by linarith) r).ne'

/-- **The set `U` is dense if `c₊ c₋ ≠ 0`.** Following the topological order, the row of each
hidden neuron `v` is perturbed in the weight of one incoming edge `a → v` such that
`u_v(1, …, 1) ≠ z₀`; this does not change the pre-activations of the vertices treated before,
and the activation `a_a(1, …, 1)` does not vanish. -/
theorem dense_powerU {cp cm z0 : ℝ} (r : ℝ) (hcp : cp ≠ 0) (hcm : cm ≠ 0) :
    Dense (G.powerU cp cm z0 r) := by
  set σ := powerAbout cp cm z0 r with hσ
  set x : G.Input → ℝ := fun _ => 1 with hx
  -- `Good S`: the hidden pre-activations of `S` at `x` avoid `z₀` after small perturbations
  let Good : Finset V → Prop := fun S => ∀ θ : G.Param, ∀ ε > 0, ∃ θ' : G.Param,
    dist θ' θ < ε ∧ ∀ v ∈ S, G.IsHidden v → G.pre σ θ' x v ≠ z0
  have key : ∀ n : ℕ, ∃ S : Finset V, (n ≤ S.card ∨ S = univ) ∧
      (∀ a v, G.adj a v → v ∈ S → a ∈ S) ∧ Good S := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, Or.inl (Nat.zero_le _), fun a v _ hv => absurd hv (Finset.notMem_empty v),
        fun θ ε hε => ⟨θ, by simpa using hε, fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
    | succ n ih =>
      obtain ⟨S, hcard, hS, hgood⟩ := ih
      by_cases hSu : S = univ
      · exact ⟨S, Or.inr hSu, hS, hgood⟩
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
      · intro θ ε hε
        obtain ⟨θ', hθ', hgood'⟩ := hgood θ (ε / 2) (by linarith)
        by_cases hfine : ¬ G.IsHidden v ∨ G.pre σ θ' x v ≠ z0
        · refine ⟨θ', by linarith, fun w hw hwh => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfine with h | h
            · exact absurd hwh h
            · exact h
          · exact hgood' w hw hwh
        push Not at hfine
        obtain ⟨hvh, hvz⟩ := hfine
        obtain ⟨a, ha⟩ := hvh.1
        set ξ : G.Param := EuclideanSpace.single (Sum.inl ⟨(a, v), ha⟩ : G.Index) (ε / 2)
        set θ'' : G.Param := θ' + ξ
        have hrow : ∀ w ∈ (S : Set V), (∀ b, weight θ'' b w = weight θ' b w) ∧
            bias θ'' w = bias θ' w := by
          intro w hw
          have hwv : w ≠ v := fun h => hvS' (h ▸ hw)
          refine ⟨fun b => ?_, ?_⟩
          · rw [weight_add, weight_single_inl, ite_eq_right (fun h => hwv h.2), add_zero]
          · rw [bias_add, bias_single_inl, add_zero]
        have hcongr := pre_congr_of_downset σ x (S := (S : Set V)) (fun a w h hw => hS a w h hw)
          hrow
        have hact : ∀ b, G.adj b v → G.act σ θ'' x b = G.act σ θ' x b := by
          intro b hb
          by_cases hbi : G.IsInput b
          · rw [act_of_isInput _ _ _ hbi, act_of_isInput _ _ _ hbi]
          · rw [act_of_not_isInput _ _ _ hbi, act_of_not_isInput _ _ _ hbi,
              hcongr b (hant b hb)]
        have hpre : G.pre σ θ'' x v = G.pre σ θ' x v + ε / 2 * G.act σ θ' x a := by
          rw [pre_eq, pre_eq, bias_add, bias_single_inl, add_zero]
          have hterm : ∀ b, weight θ'' b v * G.act σ θ'' x b
              = weight θ' b v * G.act σ θ' x b + if b = a then ε / 2 * G.act σ θ' x a else 0 := by
            intro b
            by_cases hb : G.adj b v
            · rw [hact b hb, weight_add, weight_single_inl]
              by_cases hba : b = a
              · subst hba
                simp only [and_self, ↓reduceIte]
                ring
              · simp only [hba, false_and, ↓reduceIte, add_zero]
            · have hba : b ≠ a := fun h => hb (h ▸ ha)
              rw [weight_of_not_adj θ'' hb, weight_of_not_adj θ' hb, ite_eq_right hba]
              ring
          rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_add_distrib,
            Finset.sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
          ring
        have hacta : G.act σ θ' x a ≠ 0 := by
          by_cases hai : G.IsInput a
          · rw [act_of_isInput _ _ _ hai]
            exact one_ne_zero
          · rw [act_of_not_isInput _ _ _ hai]
            exact powerAbout_ne_zero hcp hcm
              (hgood' a (hant a ha) (G.isHidden_of_adj_of_not_isInput ha hai))
        refine ⟨θ'', ?_, fun w hw hwh => ?_⟩
        · have hξ : dist θ'' θ' = ε / 2 := by
            rw [dist_eq_norm]
            simp only [θ'', add_sub_cancel_left, ξ, EuclideanSpace.single, PiLp.norm_single,
              Real.norm_eq_abs]
            exact abs_of_pos (by linarith)
          linarith [dist_triangle θ'' θ' θ]
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · rw [hpre, hvz]
            intro h
            have : ε / 2 * G.act σ θ' x a = 0 := by linarith
            exact hacta ((mul_eq_zero.mp this).resolve_left (by positivity))
          · rw [hcongr w hw]
            exact hgood' w hw hwh
  obtain ⟨S, hcard, -, hgood⟩ := key (Fintype.card V)
  have hSu : S = univ := by
    rcases hcard with h | h
    · exact Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) h)
    · exact h
  rw [Metric.dense_iff]
  intro θ ε hε
  obtain ⟨θ', hθ', hne⟩ := hgood θ ε hε
  refine ⟨θ', Metric.mem_ball.mpr hθ', x, fun v hv => ?_⟩
  rcases lt_or_gt_of_ne (hne v (hSu ▸ mem_univ v) hv) with h | h
  · exact Or.inr ⟨h, hcm⟩
  · exact Or.inl ⟨h, hcp⟩

end Graph

end ConservationLaws
