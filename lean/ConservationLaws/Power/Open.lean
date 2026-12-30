/-
**Lemma `app-lem:goodopen`, openness** (sections/appendix/g-other.tex): good tuples stay good
under small perturbations.

Formalization. The direction `e` and the end point `ω` are kept fixed; the
parameter `θ` and the base point `x₀` of the line are perturbed jointly. This is all that the
proof of Theorem `app-thm:power` uses (openness of the set of parameters in `θ`, and many good
lines for a fixed `θ`). The paper's induction over the levels is replaced by one choice of `ε`
smaller than half of all gaps between the zeros `τ` (and than `ω - τ`): every neuron is
perturbed by `eventually_exists_simple_last_zero` (whose hypotheses follow from the joint
analyticity `Graph.analyticAt_lineF`), and the perturbed zeros stay `ε`-close, hence keep their
order between consecutive layers and stay distinct within a layer.
-/
import ConservationLaws.Power.Good
import ConservationLaws.ForMathlib.SimpleLastZero

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}
variable {σ : ℝ → ℝ} {z0 s : ℝ} {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ}
  {ω : ℝ} {τ : LayeredVertex d → ℝ}

/-- The zeros increase from layer to layer. -/
theorem IsGood.tau_lt (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ)
    (a v : LayeredVertex d) (ha : 0 < a.1.val) (hav : a.1.val < v.1.val) (hv : v.1.val < h) :
    τ a < τ v :=
  hG.lt_of_mem_Ival hd hv.le (hG.tau_mem_Ival v hv le_rfl (hG.lt_omega v (by omega) hv)) a ha
    hav

/-- The function `F((θ', x₀'), t) = s (u_v(θ', x₀' + t e) - z₀)` of one neuron. -/
noncomputable def neuronF (σ : ℝ → ℝ) (z0 s : ℝ) (e : (layered d wb).Input → ℝ)
    (v : LayeredVertex d) : ((layered d wb).Param × ((layered d wb).Input → ℝ)) × ℝ → ℝ :=
  fun q => s * ((layered d wb).pre σ q.1.1 (q.1.2 + q.2 • e) v - z0)

/-- **Openness for one neuron.** -/
theorem IsGood.eventually_neuron (hd : ∀ ℓ, 0 < d ℓ)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z) (hG : IsGood σ z0 s θ x0 e ω τ)
    (v : LayeredVertex d) (h1 : 0 < v.1.val) (h2 : v.1.val < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (θ, x0), ∃ τ' ∈ Ioo (τ v - ε) (τ v + ε), neuronF σ z0 s e v (p, τ') = 0 ∧
      0 < deriv (fun t => neuronF σ z0 s e v (p, t)) τ' ∧
      ∀ t ∈ Ioc τ' ω, 0 < neuronF σ z0 s e v (p, t) := by
  have hvω := hG.lt_omega v h1 h2
  refine eventually_exists_simple_last_zero hvω (fun t ht => ?_) ?_ ?_ ?_ hε
  · have hA := Graph.analyticAt_lineF han e (θ := θ) (x₀ := x0) (t := t)
      (fun a : LayeredVertex d => a.1.val < v.1.val)
      (fun a b hab hb => by have := (layered.adj_iff (withBias := wb)).mp hab; omega)
      (fun a ha hQ hz => by
        have h0 := ((layered.isHidden_iff hd a).mp ha).1
        have := hG.pos a h0 (by omega) t (lt_of_lt_of_le (hG.tau_lt hd a v h0 hQ h2) ht.1) ht.2
        rw [Set.mem_singleton_iff.mp hz, sub_self, mul_zero] at this
        exact lt_irrefl _ this) v
      (fun a hav => by have := (layered.adj_iff (withBias := wb)).mp hav; omega)
    exact (analyticAt_const.mul (hA.sub analyticAt_const)).contDiffAt
  · simp only [neuronF, hG.zero v h1 h2, sub_self, mul_zero]
  · have hf : (fun t => neuronF σ z0 s e v ((θ, x0), t))
        = fun t => s * ((layered d wb).pre σ θ (x0 + t • e) v - z0) := rfl
    rw [hf, deriv_const_mul_field, deriv_sub_const]
    exact hG.deriv_pos v h1 h2
  · intro t ht
    exact hG.pos v h1 h2 t ht.1 ht.2

/-- **Lemma `app-lem:goodopen`, openness** (for fixed direction `e` and end point `ω`): if
`(θ, x₀, e, ω)` is good on the side `s ≠ 0`, then so is `(θ', x₀', e, ω)` for all `(θ', x₀')`
near `(θ, x₀)`. -/
theorem IsGood.eventually (hd : ∀ ℓ, 0 < d ℓ)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z) (hs : s ≠ 0)
    (hG : IsGood σ z0 s θ x0 e ω τ) :
    ∀ᶠ p in 𝓝 (θ, x0), ∃ τ', IsGood σ z0 s p.1 p.2 e ω τ' := by
  -- the choice of `ε`
  have hεev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a v : LayeredVertex d,
      ((0 < v.1.val ∧ v.1.val < h) → ε < ω - τ v) ∧
      ((0 < a.1.val ∧ a.1.val < v.1.val ∧ v.1.val < h) → 2 * ε < τ v - τ a) ∧
      ((a.1 = v.1 ∧ 0 < a.1.val ∧ a.1.val < h ∧ a ≠ v) → 2 * ε < |τ a - τ v|) := by
    refine Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun v => ?_
    have hc : ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε < c := fun c hc =>
      nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto 0).eventually
        (gt_mem_nhds (by simpa using hc)))
    refine ((?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _).and ((?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _).and ?_))
    · by_cases hv : 0 < v.1.val ∧ v.1.val < h
      · have := sub_pos.mpr (hG.lt_omega v hv.1 hv.2)
        filter_upwards [hc _ this, self_mem_nhdsWithin] with ε hε hε0 _
        have : (0 : ℝ) < ε := hε0
        linarith
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hv
    · by_cases hav : 0 < a.1.val ∧ a.1.val < v.1.val ∧ v.1.val < h
      · filter_upwards [hc _ (sub_pos.mpr (hG.tau_lt hd a v hav.1 hav.2.1 hav.2.2))]
          with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hav
    · by_cases hav : a.1 = v.1 ∧ 0 < a.1.val ∧ a.1.val < h ∧ a ≠ v
      · have := abs_pos.mpr (sub_ne_zero.mpr (hG.inj a v hav.1 hav.2.1 hav.2.2.1 hav.2.2.2))
        filter_upwards [hc _ this] with ε hε _ using hε
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hav
  obtain ⟨ε, hε, hε0⟩ := (hεev.and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε0
  -- all neurons at once
  have hall : ∀ᶠ p in 𝓝 (θ, x0), ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      ∃ τ' ∈ Ioo (τ v - ε) (τ v + ε), neuronF σ z0 s e v (p, τ') = 0 ∧
        0 < deriv (fun t => neuronF σ z0 s e v (p, t)) τ' ∧
        ∀ t ∈ Ioc τ' ω, 0 < neuronF σ z0 s e v (p, t) := by
    refine Filter.eventually_all.mpr fun v => ?_
    by_cases hv : 0 < v.1.val ∧ v.1.val < h
    · filter_upwards [hG.eventually_neuron hd han v hv.1 hv.2 hε0] with p hp _ _ using hp
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hv
  filter_upwards [hall] with p hp
  let τ' : LayeredVertex d → ℝ := fun v =>
    if hv : 0 < v.1.val ∧ v.1.val < h then (hp v hv.1 hv.2).choose else 0
  have hτ' : ∀ v (h1 : 0 < v.1.val) (h2 : v.1.val < h),
      τ' v ∈ Ioo (τ v - ε) (τ v + ε) ∧ neuronF σ z0 s e v (p, τ' v) = 0 ∧
        0 < deriv (fun t => neuronF σ z0 s e v (p, t)) (τ' v) ∧
        ∀ t ∈ Ioc (τ' v) ω, 0 < neuronF σ z0 s e v (p, t) := by
    intro v h1 h2
    have := (hp v h1 h2).choose_spec
    simp only [τ', dif_pos (And.intro h1 h2)]
    exact ⟨this.1, this.2⟩
  have hF : ∀ v t, neuronF σ z0 s e v (p, t)
      = s * ((layered d wb).pre σ p.1 (p.2 + t • e) v - z0) := fun _ _ => rfl
  refine ⟨τ', ⟨fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun v h1 h2 t ht htω => ?_,
    fun a v ha hav hv => ?_, fun a v hav ha1 ha2 hne => ?_⟩⟩
  · linarith [(hτ' v h1 h2).1.2, (hε v v).1 ⟨h1, h2⟩]
  · have := (hτ' v h1 h2).2.1
    rw [hF] at this
    have := (mul_eq_zero.mp this).resolve_left hs
    linarith
  · have := (hτ' v h1 h2).2.2.1
    have hf : (fun t => neuronF σ z0 s e v (p, t))
        = fun t => s * ((layered d wb).pre σ p.1 (p.2 + t • e) v - z0) := rfl
    rwa [hf, deriv_const_mul_field, deriv_sub_const] at this
  · have := (hτ' v h1 h2).2.2.2 t ⟨ht, htω⟩
    rwa [hF] at this
  · have h1 := (hτ' a ha (by omega)).1
    have h2 := (hτ' v (by omega) hv).1
    have := (hε a v).2.1 ⟨ha, by omega, hv⟩
    linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := (hτ' a ha1 ha2).1
    have h2 := (hτ' v (by rw [← hav]; exact ha1) (by rw [← hav]; exact ha2)).1
    have := (hε a v).2.2 ⟨hav, ha1, ha2, hne⟩
    intro heq
    rw [heq] at h1
    have hlt : |τ a - τ v| < 2 * ε := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    linarith

end Power

end ConservationLaws
