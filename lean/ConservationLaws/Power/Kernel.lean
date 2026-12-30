/-
**Theorem `app-thm:power`, kernel part** (sections/appendix/g-other.tex): at every parameter `θ`
whose columns of `W_2, …, W_h` are nonzero and which admits a good line,
`N(θ) = span {ζ_{ℓ,k}(θ)}`; the set `goodSet` of these parameters is open, and it is not empty
as soon as one good tuple exists.

The proof is the paper's: the hypotheses of Lemma `app-lem:peel` (`layered.PeelHyp`) are
checked on the set of all good lines of `θ` (with `I_ℓ = (α_{ℓ-1}, ω)`): (i) because the
neurons switch on at their zeros; (ii) is Lemma `app-lem:goodstep` (`goodstep`); (iii)
because all lines `x₀' + t e` with `x₀'` near `x₀` are good (`IsGood.eventually`), so the
points `x₀' + t₀ e` fill an open set.

The activation is `σ = c_± |z - z₀|^r` (`powerAbout cp cm z₀ r`); the side `s = ±1` with
coefficient `c_s ≠ 0` replaces the paper's reduction to `c₊ ≠ 0`.
-/
import ConservationLaws.Power.GoodStep
import ConservationLaws.Power.Open

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The active side of `c_± |z - z₀|^r`: `s = 1` with `c_s = c₊`, or `s = -1` with `c_s = c₋`. -/
def Side (cp cm s cs : ℝ) : Prop := (s = 1 ∧ cs = cp) ∨ (s = -1 ∧ cs = cm)

theorem Side.sq {cp cm s cs : ℝ} (h : Side cp cm s cs) : s * s = 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem Side.ne_zero {cp cm s cs : ℝ} (h : Side cp cm s cs) : s ≠ 0 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

/-- On the active side, `c_± |z - z₀|^r` is `c_s (s (z - z₀))^r` near every point. -/
theorem powerAbout_eventually_side {cp cm z0 r s cs : ℝ} (hsc : Side cp cm s cs) (z : ℝ)
    (hz : 0 < s * (z - z0)) :
    powerAbout cp cm z0 r =ᶠ[𝓝 z] fun y => cs * (s * (y - z0)) ^ r := by
  rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hz' : z0 < z := by linarith
    filter_upwards [Ioi_mem_nhds hz'] with y hy
    rw [powerAbout_of_le (le_of_lt hy), one_mul]
  · have hz' : z < z0 := by linarith
    filter_upwards [Iio_mem_nhds hz'] with y hy
    rw [powerAbout_of_lt hy]
    congr 2
    ring

theorem analyticAt_powerAbout' {cp cm z0 r : ℝ} :
    ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ (powerAbout cp cm z0 r) z :=
  fun _ hz => analyticAt_powerAbout hz

/-- All columns of `W_2, …, W_h` are nonzero. -/
def ColNonzero (θ : (layered d wb).Param) : Prop :=
  ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
    ∃ t, (layered d wb).adj v t ∧ Graph.weight θ v t ≠ 0

/-- **The set `U` of Theorem `app-thm:power`**: the parameters with nonzero columns of
`W_2, …, W_h` which admit a good line (on the side `s`). -/
def goodSet (cp cm z0 r s : ℝ) : Set (layered d wb).Param :=
  {θ | ColNonzero θ ∧ ∃ x0 e : (layered d wb).Input → ℝ, ∃ ω : ℝ, ∃ τ : LayeredVertex d → ℝ,
    IsGood (powerAbout cp cm z0 r) z0 s θ x0 e ω τ}

/-- The good lines of `θ` with their data `(x₀, e, ω, τ)`. -/
def GoodLine (cp cm z0 r s : ℝ) (θ : (layered d wb).Param) : Type :=
  {l : ((layered d wb).Input → ℝ) × ((layered d wb).Input → ℝ) × ℝ × (LayeredVertex d → ℝ) //
    IsGood (powerAbout cp cm z0 r) z0 s θ l.1 l.2.1 l.2.2.1 l.2.2.2}

/-- The input sets `S l ℓ = {x₀ + t e : t ∈ I_ℓ}` (empty for `ℓ > h`). -/
def lineSets (cp cm z0 r s : ℝ) (θ : (layered d wb).Param) :
    GoodLine (d := d) (wb := wb) cp cm z0 r s θ → ℕ → Set ((layered d wb).Input → ℝ) :=
  fun l ℓ => if ℓ ≤ h then
    (fun t => l.1.1 + t • l.1.2.1) '' Ival l.1.2.2.2 l.1.2.2.1 ℓ else ∅

/-- **Theorem `app-thm:power`, kernel part.** Let `σ = c_± |z - z₀|^r` with `r > 0` not an
integer, `s` an active side with `c_s ≠ 0`, and with biases (`wb`) or `z₀ = 0`. For every
`θ ∈ goodSet`, `N(θ) = span {ζ_{ℓ,k}(θ)}` (with `(p, q, r) = (1, -z₀, r)`). -/
theorem kernel_eq_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {cp cm z0 r s cs : ℝ}
    (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n) (hsc : Side cp cm s cs) (hcs : cs ≠ 0)
    (hbias : wb ∨ z0 = 0) {θ : (layered d wb).Param} (hθ : θ ∈ goodSet cp cm z0 r s) :
    ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ
      = layered.zetaSpan 1 (-z0) r θ := by
  obtain ⟨hcol, x0, e, ω, τ, hG⟩ := hθ
  set σ := powerAbout cp cm z0 r with hσdef
  have han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z := analyticAt_powerAbout'
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz
  have hs0 := hsc.ne_zero
  let l0 : GoodLine (d := d) (wb := wb) cp cm z0 r s θ := ⟨(x0, e, ω, τ), hG⟩
  refine layered.kernel_eq_span_zeta hd hh (propertyH_powerAbout cp cm z0 hr0) hK
    (hbias.imp id (fun hz => by simp [hz])) (S := lineSets cp cm z0 r s θ) ⟨hcol, ?_, ?_, ?_, ?_⟩
  · -- kinks
    intro l ℓ x hx a ha1 ha2
    simp only [lineSets] at hx
    split_ifs at hx with hℓ
    · obtain ⟨t, ht, rfl⟩ := hx
      exact l.2.kink_of_mem_Ival hd hℓ ht a
        ((layered.isHidden_iff hd a).mpr ⟨ha1, by omega⟩) ha2
    · exact absurd hx (Set.notMem_empty _)
  · -- (i)
    intro v h1 h2
    refine ⟨l0, x0 + ((τ v + ω) / 2) • e, ?_, ?_⟩
    · simp only [lineSets, if_pos h2.le]
      have hvω := hG.lt_omega v h1 h2
      exact ⟨_, hG.tau_mem_Ival v h2 (by linarith) (by linarith), rfl⟩
    · have hvω := hG.lt_omega v h1 h2
      have := hG.pos v h1 h2 ((τ v + ω) / 2) (by linarith) (by linarith)
      intro h0
      rw [show (layered d wb).pre σ θ (x0 + ((τ v + ω) / 2) • e) v - z0 = 0 by linarith,
        mul_zero] at this
      exact lt_irrefl _ this
  · -- (ii) Step `ℓ`
    intro ℓ hℓ1 hℓh ξ l hξ
    have hS : ∀ n, n ≤ h → ∀ t ∈ Ival l.1.2.2.2 l.1.2.2.1 n,
        l.1.1 + t • l.1.2.1 ∈ lineSets cp cm z0 r s θ l n := fun n hn t ht => by
      simp only [lineSets, if_pos hn]; exact ⟨t, ht, rfl⟩
    obtain ⟨hb, hw⟩ := goodstep hd hsc.sq hcs hr (powerAbout_eventually_side hsc) han l.2
      hℓ1 hℓh ξ (fun t ht w hw => hξ _ (hS (ℓ + 1) (by omega) t ht) w hw)
    refine ⟨hb, fun x hx a t ha ht => ?_⟩
    simp only [lineSets, if_pos (show ℓ ≤ h by omega)] at hx
    obtain ⟨t', ht', rfl⟩ := hx
    exact hw t' ht' a t ha ht
  · -- (iii)
    intro c c0 _ hc
    have hev := hG.eventually hd han hs0
    have hev' : ∀ᶠ x0' in 𝓝 x0, ∃ τ', IsGood σ z0 s θ x0' e ω τ' :=
      ((continuous_const.prodMk continuous_id).tendsto x0).eventually hev
    -- the affine function vanishes at `x₀' + (ω - 1) e` for `x₀'` near `x₀`
    have hA : ∀ᶠ x0' in 𝓝 x0, ∑ i, c i * (x0' + (ω - 1) • e) i + c0 = 0 := by
      filter_upwards [hev'] with x0' ⟨τ', hG'⟩
      let l' : GoodLine (d := d) (wb := wb) cp cm z0 r s θ := ⟨(x0', e, ω, τ'), hG'⟩
      refine hc l' _ ?_
      simp only [lineSets, if_pos (show 1 ≤ h by omega)]
      exact ⟨ω - 1, ⟨by linarith, fun a h1 h2 => by omega⟩, rfl⟩
    have hci : ∀ i, c i = 0 := by
      intro i
      have hcont : Tendsto (fun δ : ℝ => x0 + δ • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 x0) := by
        have : Continuous (fun δ : ℝ => x0 + δ • Pi.single i (1 : ℝ)) := by fun_prop
        simpa using this.tendsto 0
      have hδ := Filter.Eventually.and (show ∀ᶠ δ in 𝓝[≠] (0 : ℝ), _ from
        nhdsWithin_le_nhds (hcont.eventually hA)) self_mem_nhdsWithin
      obtain ⟨δ, hδA, hδ0⟩ := hδ.exists
      have h0 := hA.self_of_nhds
      have hsplit : ∑ j, c j * (((x0 + δ • Pi.single i (1 : ℝ)) + (ω - 1) • e :
          (layered d wb).Input → ℝ) j)
          = ∑ j, c j * (x0 + (ω - 1) • e) j + δ * c i := by
        have : ∀ j, c j * (((x0 + δ • Pi.single i (1 : ℝ)) + (ω - 1) • e :
            (layered d wb).Input → ℝ) j)
            = c j * (x0 + (ω - 1) • e) j + δ * (if j = i then c j else 0) := by
          intro j
          by_cases hj : j = i
          · subst hj; simp; ring
          · simp [hj]
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
      rw [hsplit] at hδA
      have : δ * c i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hδ0
    refine ⟨hci, ?_⟩
    have h0 := hA.self_of_nhds
    simpa [hci] using h0

/-- **The set `U` is open.** -/
theorem isOpen_goodSet (hd : ∀ ℓ, 0 < d ℓ) {cp cm z0 r s : ℝ} (hs : s ≠ 0) :
    IsOpen (goodSet (d := d) (wb := wb) cp cm z0 r s) := by
  rw [isOpen_iff_mem_nhds]
  rintro θ ⟨hcol, x0, e, ω, τ, hG⟩
  have h1 : ∀ᶠ θ' in 𝓝 θ, ColNonzero (d := d) (wb := wb) θ' := by
    refine Filter.eventually_all.mpr fun v => ?_
    by_cases hv : 0 < v.1.val ∧ v.1.val < h
    · obtain ⟨t, hadj, hw⟩ := hcol v hv.1 hv.2
      have hc : Continuous fun θ' : (layered d wb).Param => Graph.weight θ' v t :=
        (Graph.weightL v t).continuous.congr fun θ' => Graph.weightL_apply _ _ _
      filter_upwards [hc.continuousAt.eventually_ne hw] with θ' h' _ _ using ⟨t, hadj, h'⟩
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hv
  have h2 := ((continuous_id.prodMk continuous_const).tendsto θ).eventually
    (hG.eventually hd analyticAt_powerAbout' hs (x0 := x0))
  filter_upwards [h1, h2] with θ' h1 ⟨τ', hG'⟩ using ⟨h1, x0, e, ω, τ', hG'⟩

/-- **The set `U` is not empty** if one good tuple exists: perturb all weights by a small
`δ` so that all columns become nonzero (the paper: "the parameter constructed in that lemma can
be perturbed such that all columns become nonzero"). -/
theorem goodSet_nonempty (hd : ∀ ℓ, 0 < d ℓ) {cp cm z0 r s : ℝ} (hs : s ≠ 0)
    (hex : ∃ θ : (layered d wb).Param, ∃ x0 e : (layered d wb).Input → ℝ, ∃ ω : ℝ,
      ∃ τ : LayeredVertex d → ℝ, IsGood (powerAbout cp cm z0 r) z0 s θ x0 e ω τ) :
    (goodSet (d := d) (wb := wb) cp cm z0 r s).Nonempty := by
  obtain ⟨θ, x0, e, ω, τ, hG⟩ := hex
  set one : (layered d wb).Param := Graph.ofWeights fun _ _ => 1 with hone
  have hev := ((continuous_id.prodMk continuous_const).tendsto θ).eventually
    (hG.eventually hd analyticAt_powerAbout' hs (x0 := x0))
  have hpath : Tendsto (fun δ : ℝ => θ + δ • one) (𝓝 0) (𝓝 θ) := by
    have : Continuous (fun δ : ℝ => θ + δ • one) := by fun_prop
    simpa using this.tendsto 0
  -- the successor vertex of a hidden vertex
  let nxt : LayeredVertex d → LayeredVertex d := fun v =>
    if hv : v.1.val < h then ⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩ else v
  have hcolδ : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      Graph.weight θ v (nxt v) + δ ≠ 0 := by
    refine Filter.eventually_all.mpr fun v => ?_
    by_cases hw : Graph.weight θ v (nxt v) = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ _ _
      rw [hw, zero_add]; exact hδ
    · refine nhdsWithin_le_nhds ?_
      have hc : Continuous fun δ : ℝ => Graph.weight θ v (nxt v) + δ := by fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (by simpa using hw)] with δ hδ _ _ using hδ
  obtain ⟨δ, ⟨τ', hG'⟩, hδ⟩ := (Filter.Eventually.and (show ∀ᶠ δ in 𝓝[≠] (0 : ℝ), _ from
    nhdsWithin_le_nhds (hpath.eventually hev)) hcolδ).exists
  refine ⟨θ + δ • one, fun v h1 h2 => ⟨nxt v, ?_, ?_⟩, x0, e, ω, τ', hG'⟩
  · simp only [nxt, dif_pos h2]; rfl
  · have hadj : (layered d wb).adj v (nxt v) := by simp only [nxt, dif_pos h2]; rfl
    rw [Graph.weight_add, Graph.weight_smul, hone, Graph.weight_ofWeights, if_pos hadj, mul_one]
    exact hδ v h1 h2

end Power

end ConservationLaws
