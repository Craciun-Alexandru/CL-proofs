/-
Classification of the activations with property (H).
Paper: Proposition `prop:classH` (sections/results.tex) = Proposition `app-prop:classH`
(sections/appendix/b-property-h.tex), and Definition `app-def:H`.

The paper works with activations which are continuous and `C¹` outside of a finite set of
*kinks*, and asks for the equation `(p z + q) σ'(z) = r σ(z)` at all `z` which are not kinks.
This file makes that convention precise (`IsActivation`, `PropertyHOff`), proves the
classification for it, and proves that it is equivalent to the kink-free definition
`PropertyH` of `PropertyH.lean` (`propertyHOff_iff_propertyH`).
-/
import ConservationLaws.PropertyH
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace ConservationLaws

open Set Filter Topology

/-- The standing assumption of the paper on an activation (`subsec:setting`, `app-def:H`):
`σ` is continuous, and `C¹` outside of the finite set `K` of its *kinks*. The set `K` is part
of the data; it may contain points at which `σ` is in fact differentiable. -/
structure IsActivation (σ : ℝ → ℝ) (K : Set ℝ) : Prop where
  finite : K.Finite
  continuous : Continuous σ
  contDiffOn : ContDiffOn ℝ 1 σ Kᶜ

theorem IsActivation.differentiableAt {σ : ℝ → ℝ} {K : Set ℝ} (h : IsActivation σ K) {z : ℝ}
    (hz : z ∉ K) : DifferentiableAt ℝ σ z :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    (h.finite.isClosed.isOpen_compl.mem_nhds hz)

/-- **Property (H), literally as in the paper** (Definition `def:H` / `app-def:H`): the
equation `(p z + q) σ'(z) = r σ(z)` holds for all `z` which are not in the set `K` of kinks. -/
structure PropertyHOff (K : Set ℝ) (σ : ℝ → ℝ) (p q r : ℝ) : Prop where
  pq_ne : p ≠ 0 ∨ q ≠ 0
  r_ne : r ≠ 0
  eqn : ∀ z : ℝ, z ∉ K → (p * z + q) * deriv σ z = r * σ z

theorem PropertyH.off {σ : ℝ → ℝ} {p q r : ℝ} (h : PropertyH σ p q r) {K : Set ℝ}
    (hσ : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) : PropertyHOff K σ p q r :=
  ⟨h.pq_ne, h.r_ne, fun z hz => h.eqn z (hσ z hz)⟩

/-- The triple `(p, q, r)` is only defined up to a common factor. -/
theorem PropertyH.smul {σ : ℝ → ℝ} {p q r : ℝ} (h : PropertyH σ p q r) {k : ℝ} (hk : k ≠ 0) :
    PropertyH σ (k * p) (k * q) (k * r) where
  pq_ne := h.pq_ne.imp (mul_ne_zero hk) (mul_ne_zero hk)
  r_ne := mul_ne_zero hk h.r_ne
  eqn := fun z hz => by linear_combination k * h.eqn z hz

/-- The zero function satisfies the equation of property (H) for every triple. -/
theorem propertyH_zero {p q r : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) (hr : r ≠ 0) :
    PropertyH (fun _ : ℝ => (0 : ℝ)) p q r :=
  ⟨hpq, hr, fun z _ => by simp⟩

/-! ### The class (P): powers about a point -/

/-- A **power about a point** (class (P) of Proposition `app-prop:classH`):
`c₊ (z - z₀)^r` for `z ≥ z₀` and `c₋ (z₀ - z)^r` for `z ≤ z₀`. The exponent `r` is real. -/
noncomputable def powerAbout (cp cm z₀ r : ℝ) : ℝ → ℝ := fun z =>
  if z₀ ≤ z then cp * (z - z₀) ^ r else cm * (z₀ - z) ^ r

theorem powerAbout_of_le {cp cm z₀ r z : ℝ} (h : z₀ ≤ z) :
    powerAbout cp cm z₀ r z = cp * (z - z₀) ^ r := by
  simp [powerAbout, h]

theorem powerAbout_of_lt {cp cm z₀ r z : ℝ} (h : z < z₀) :
    powerAbout cp cm z₀ r z = cm * (z₀ - z) ^ r := by
  simp [powerAbout, not_le.mpr h]

theorem powerAbout_self {cp cm z₀ r : ℝ} (hr : 0 < r) : powerAbout cp cm z₀ r z₀ = 0 := by
  rw [powerAbout_of_le le_rfl, sub_self, Real.zero_rpow hr.ne', mul_zero]

/-- The formula `c₋ (z₀ - z)^r` also holds at `z = z₀` when `r > 0`. -/
theorem powerAbout_of_le' {cp cm z₀ r z : ℝ} (hr : 0 < r) (h : z ≤ z₀) :
    powerAbout cp cm z₀ r z = cm * (z₀ - z) ^ r := by
  rcases h.lt_or_eq with h | rfl
  · exact powerAbout_of_lt h
  · rw [powerAbout_self hr, sub_self, Real.zero_rpow hr.ne', mul_zero]

theorem continuous_powerAbout (cp cm z₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (powerAbout cp cm z₀ r) := by
  unfold powerAbout
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ => Or.inr hr.le)
  · exact continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ => Or.inr hr.le)
  · intro z hz
    have hz' : z₀ = z := hz
    subst hz'
    simp [Real.zero_rpow hr.ne']

/-- A power about a point has property (H) with `(p, q, r) = (1, -z₀, r)`
(Proposition `app-prop:classH`, class (P), first direction). -/
theorem propertyH_powerAbout (cp cm z₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    PropertyH (powerAbout cp cm z₀ r) 1 (-z₀) r where
  pq_ne := Or.inl one_ne_zero
  r_ne := hr.ne'
  eqn := by
    intro z _
    rcases lt_trichotomy z z₀ with h | rfl | h
    · have hev : powerAbout cp cm z₀ r =ᶠ[𝓝 z] fun y => cm * (z₀ - y) ^ r := by
        filter_upwards [Iio_mem_nhds h] with y hy using powerAbout_of_lt hy
      have hd : HasDerivAt (fun y => cm * (z₀ - y) ^ r)
          (cm * (-1 * r * (z₀ - z) ^ (r - 1))) z :=
        ((((hasDerivAt_id z).const_sub z₀).rpow_const
          (Or.inl (sub_pos.mpr h).ne')).const_mul cm)
      rw [hev.deriv_eq, hd.deriv, powerAbout_of_lt h, Real.rpow_sub_one (sub_pos.mpr h).ne']
      field_simp [(sub_pos.mpr h).ne']
      ring
    · rw [powerAbout_self hr]
      ring
    · have hev : powerAbout cp cm z₀ r =ᶠ[𝓝 z] fun y => cp * (y - z₀) ^ r := by
        filter_upwards [Ioi_mem_nhds h] with y hy using powerAbout_of_le (le_of_lt hy)
      have hd : HasDerivAt (fun y => cp * (y - z₀) ^ r)
          (cp * (1 * r * (z - z₀) ^ (r - 1))) z :=
        ((((hasDerivAt_id z).sub_const z₀).rpow_const
          (Or.inl (sub_pos.mpr h).ne')).const_mul cp)
      rw [hev.deriv_eq, hd.deriv, powerAbout_of_le h.le, Real.rpow_sub_one (sub_pos.mpr h).ne']
      field_simp [(sub_pos.mpr h).ne']
      ring

/-! ### Functions with zero derivative outside of a countable set -/

/-- A continuous function on `[a, b]` whose derivative vanishes outside of a countable set
takes the same value at `a` and `b`. -/
theorem eq_of_hasDerivAt_zero_off_countable {f : ℝ → ℝ} {a b : ℝ} {s : Set ℝ}
    (hs : s.Countable) (hc : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIcc a b \ s, HasDerivAt f 0 x) : f a = f b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) (le_of_not_ge hab)).symm
  rw [uIcc_of_le hab] at hc hd
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => (0 : ℝ))
    hab hs hc (fun x hx => hd x ⟨Ioo_subset_Icc_self hx.1, hx.2⟩) (by simp)
  simp only [intervalIntegral.integral_zero] at h
  linarith

/-! ### The differential equation between the kinks -/

/-- If `q σ' = r σ` outside of a countable set and `σ` is continuous, then `σ` is an
exponential. -/
theorem eq_exp_of_eqn {σ : ℝ → ℝ} {K : Set ℝ} {γ : ℝ} (hK : K.Countable)
    (hc : Continuous σ) (hd : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    (h : ∀ z, z ∉ K → deriv σ z = γ * σ z) (z : ℝ) : σ z = σ 0 * Real.exp (γ * z) := by
  set g : ℝ → ℝ := fun y => σ y * Real.exp (-(γ * y)) with hg
  have hgc : Continuous g :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
  have hgd : ∀ x ∈ uIcc 0 z \ K, HasDerivAt g 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (-(γ * y)))
        (Real.exp (-(γ * x)) * -(γ * 1)) x :=
      (((hasDerivAt_id x).const_mul γ).neg).exp
    have h2 := (hd x hx.2).hasDerivAt.mul h1
    refine h2.congr_deriv ?_
    rw [h x hx.2]
    ring
  have h0 := eq_of_hasDerivAt_zero_off_countable hK hgc.continuousOn hgd
  simp only [hg, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  rw [h0, mul_assoc, ← Real.exp_add]
  simp

/-- If `(z - z₀) σ' = ρ σ` outside of a countable set and `σ` is continuous, then
`σ(z) = σ(z₀ + 1) (z - z₀)^ρ` to the right of `z₀`. -/
theorem eq_rpow_of_eqn_right {σ : ℝ → ℝ} {K : Set ℝ} {z₀ ρ : ℝ} (hK : K.Countable)
    (hc : Continuous σ) (hd : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    (h : ∀ z, z ∉ K → (z - z₀) * deriv σ z = ρ * σ z) {z : ℝ} (hz : z₀ < z) :
    σ z = σ (z₀ + 1) * (z - z₀) ^ ρ := by
  set g : ℝ → ℝ := fun y => σ y * (y - z₀) ^ (-ρ) with hg
  have hpos : ∀ x ∈ uIcc z (z₀ + 1), 0 < x - z₀ := by
    intro x hx
    have := (le_min hz.le (by linarith : z₀ ≤ z₀ + 1)).trans hx.1
    rcases lt_or_ge z (z₀ + 1) with h' | h'
    · rw [uIcc_of_le h'.le] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h'] at hx; linarith [hx.1]
  have hgc : ContinuousOn g (uIcc z (z₀ + 1)) := by
    refine hc.continuousOn.mul ?_
    exact (continuous_id.sub continuous_const).continuousOn.rpow_const
      fun x hx => Or.inl (hpos x hx).ne'
  have hgd : ∀ x ∈ uIcc z (z₀ + 1) \ K, HasDerivAt g 0 x := by
    intro x hx
    have hx0 : x - z₀ ≠ 0 := (hpos x hx.1).ne'
    have h1 : HasDerivAt (fun y : ℝ => (y - z₀) ^ (-ρ)) (1 * -ρ * (x - z₀) ^ (-ρ - 1)) x :=
      ((hasDerivAt_id x).sub_const z₀).rpow_const (Or.inl hx0)
    have h2 := (hd x hx.2).hasDerivAt.mul h1
    refine h2.congr_deriv ?_
    have e := h x hx.2
    rw [Real.rpow_sub_one hx0]
    generalize (x - z₀) ^ (-ρ) = A
    have : deriv σ x * A + σ x * (1 * -ρ * (A / (x - z₀)))
        = A / (x - z₀) * ((x - z₀) * deriv σ x - ρ * σ x) := by
      field_simp
      ring
    rw [this, e, sub_self, mul_zero]
  have h0 := eq_of_hasDerivAt_zero_off_countable hK hgc hgd
  simp only [hg, add_sub_cancel_left, Real.one_rpow, mul_one] at h0
  rw [← h0, mul_assoc, ← Real.rpow_add (sub_pos.mpr hz)]
  simp

/-- The mirror image of `eq_rpow_of_eqn_right`: `σ(z) = σ(z₀ - 1) (z₀ - z)^ρ` to the left of
`z₀`. -/
theorem eq_rpow_of_eqn_left {σ : ℝ → ℝ} {K : Set ℝ} {z₀ ρ : ℝ} (hK : K.Countable)
    (hc : Continuous σ) (hd : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    (h : ∀ z, z ∉ K → (z - z₀) * deriv σ z = ρ * σ z) {z : ℝ} (hz : z < z₀) :
    σ z = σ (z₀ - 1) * (z₀ - z) ^ ρ := by
  have hK' : (Neg.neg ⁻¹' K).Countable := hK.preimage neg_injective
  have hd' : ∀ y, y ∉ Neg.neg ⁻¹' K → DifferentiableAt ℝ (fun y => σ (-y)) y := fun y hy =>
    (hd (-y) hy).comp y differentiableAt_id.neg
  have h' : ∀ y, y ∉ Neg.neg ⁻¹' K →
      (y - -z₀) * deriv (fun y => σ (-y)) y = ρ * (fun y => σ (-y)) y := by
    intro y hy
    rw [deriv_comp_neg]
    have := h (-y) hy
    simp only
    linear_combination this
  have := eq_rpow_of_eqn_right (σ := fun y => σ (-y)) (z₀ := -z₀) hK' (hc.comp continuous_neg)
    hd' h' (z := -z) (by linarith)
  simp only [neg_neg] at this
  rw [this]
  congr 2 <;> ring

/-! ### The classification -/

/-- **Proposition `app-prop:classH`, second direction, with the normal form.** Let `σ` be
continuous, `C¹` outside of the finite set `K`, and not identically zero, and let
`(p z + q) σ' = r σ` outside of `K`. If `p = 0`, then `σ = c e^{(r/q) z}` with `c ≠ 0`
(class (E)). If `p ≠ 0`, then `r / p > 0` and `σ` is the power about `z₀ = -q/p` of degree
`r / p` (class (P)). -/
theorem PropertyHOff.classification {σ : ℝ → ℝ} {K : Set ℝ} {p q r : ℝ}
    (hσ : IsActivation σ K) (h0 : σ ≠ 0) (h : PropertyHOff K σ p q r) :
    (p = 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ σ = fun z => c * Real.exp (r / q * z)) ∨
    (p ≠ 0 ∧ 0 < r / p ∧ ∃ cp cm : ℝ, (cp ≠ 0 ∨ cm ≠ 0) ∧
      σ = powerAbout cp cm (-q / p) (r / p)) := by
  have hK := hσ.finite.countable
  have hc := hσ.continuous
  have hd : ∀ z, z ∉ K → DifferentiableAt ℝ σ z := fun z hz => hσ.differentiableAt hz
  by_cases hp : p = 0
  · left
    subst hp
    have hq : q ≠ 0 := by simpa using h.pq_ne
    have he : ∀ z, z ∉ K → deriv σ z = r / q * σ z := by
      intro z hz
      have := h.eqn z hz
      field_simp
      linear_combination this
    have hform := eq_exp_of_eqn hK hc hd he
    refine ⟨rfl, σ 0, ?_, funext hform⟩
    intro hz
    apply h0
    funext z
    rw [hform z, hz]
    simp
  · right
    set z₀ : ℝ := -q / p with hz₀
    set ρ : ℝ := r / p with hρ
    have hρ0 : ρ ≠ 0 := div_ne_zero h.r_ne hp
    have he : ∀ z, z ∉ K → (z - z₀) * deriv σ z = ρ * σ z := by
      intro z hz
      have := h.eqn z hz
      rw [hz₀, hρ]
      field_simp
      linear_combination this
    have hR : ∀ z, z₀ < z → σ z = σ (z₀ + 1) * (z - z₀) ^ ρ := fun z hz =>
      eq_rpow_of_eqn_right hK hc hd he hz
    have hL : ∀ z, z < z₀ → σ z = σ (z₀ - 1) * (z₀ - z) ^ ρ := fun z hz =>
      eq_rpow_of_eqn_left hK hc hd he hz
    have hclR : closure (Ioi z₀) = Ici z₀ := closure_Ioi z₀
    have hclL : closure (Iio z₀) = Iic z₀ := closure_Iio z₀
    have hρpos : 0 < ρ := by
      by_contra hneg
      have hρneg : 0 < -ρ := by
        rcases lt_or_gt_of_ne hρ0 with h' | h'
        · linarith
        · exact absurd h' hneg
      -- both constants vanish, by continuity at `z₀`
      have hcR : σ (z₀ + 1) = 0 := by
        have hG : Continuous fun z => σ z * (z - z₀) ^ (-ρ) :=
          hc.mul ((continuous_id.sub continuous_const).rpow_const fun _ => Or.inr hρneg.le)
        have heq : EqOn (fun z => σ z * (z - z₀) ^ (-ρ)) (fun _ => σ (z₀ + 1)) (Ioi z₀) := by
          intro z hz
          have hz' : 0 < z - z₀ := sub_pos.mpr hz
          simp only
          rw [hR z hz, mul_assoc, ← Real.rpow_add hz']
          simp
        have := heq.closure hG continuous_const (hclR ▸ (mem_Ici.mpr le_rfl : z₀ ∈ Ici z₀))
        simpa [Real.zero_rpow hρneg.ne'] using this.symm
      have hcL : σ (z₀ - 1) = 0 := by
        have hG : Continuous fun z => σ z * (z₀ - z) ^ (-ρ) :=
          hc.mul ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hρneg.le)
        have heq : EqOn (fun z => σ z * (z₀ - z) ^ (-ρ)) (fun _ => σ (z₀ - 1)) (Iio z₀) := by
          intro z hz
          have hz' : 0 < z₀ - z := sub_pos.mpr hz
          simp only
          rw [hL z hz, mul_assoc, ← Real.rpow_add hz']
          simp
        have := heq.closure hG continuous_const (hclL ▸ (mem_Iic.mpr le_rfl : z₀ ∈ Iic z₀))
        simpa [Real.zero_rpow hρneg.ne'] using this.symm
      have hz0 : σ z₀ = 0 := by
        have heq : EqOn σ (fun _ => (0 : ℝ)) (Ioi z₀) := fun z hz => by
          simp only
          rw [hR z hz, hcR, zero_mul]
        exact heq.closure hc continuous_const (hclR ▸ (mem_Ici.mpr le_rfl : z₀ ∈ Ici z₀))
      apply h0
      funext z
      rcases lt_trichotomy z z₀ with h' | rfl | h'
      · rw [hL z h', hcL]; simp
      · simpa using hz0
      · rw [hR z h', hcR]; simp
    have hz0 : σ z₀ = 0 := by
      have hG : Continuous fun z => σ (z₀ + 1) * (z - z₀) ^ ρ :=
        continuous_const.mul
          ((continuous_id.sub continuous_const).rpow_const fun _ => Or.inr hρpos.le)
      have heq : EqOn σ (fun z => σ (z₀ + 1) * (z - z₀) ^ ρ) (Ioi z₀) := fun z hz => hR z hz
      have := heq.closure hc hG (hclR ▸ (mem_Ici.mpr le_rfl : z₀ ∈ Ici z₀))
      simpa [Real.zero_rpow hρpos.ne'] using this
    have hform : σ = powerAbout (σ (z₀ + 1)) (σ (z₀ - 1)) z₀ ρ := by
      funext z
      rcases lt_trichotomy z z₀ with h' | rfl | h'
      · rw [powerAbout_of_lt h', hL z h']
      · rw [powerAbout_self hρpos, hz0]
      · rw [powerAbout_of_le h'.le, hR z h']
    refine ⟨hp, hρpos, σ (z₀ + 1), σ (z₀ - 1), ?_, hform⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply h0
    rw [hform, hcon.1, hcon.2]
    funext z
    simp [powerAbout]

/-- **Design decision D6.** For an activation in the sense of the paper (continuous, `C¹`
outside of the finite set `K` of kinks), property (H) as stated in the paper (the equation
outside of `K`) is equivalent to `PropertyH` (the equation wherever `σ` is differentiable),
with the same triple `(p, q, r)`. In particular the paper's property does not depend on the
choice of the set of kinks. -/
theorem propertyHOff_iff_propertyH {σ : ℝ → ℝ} {K : Set ℝ} {p q r : ℝ}
    (hσ : IsActivation σ K) : PropertyHOff K σ p q r ↔ PropertyH σ p q r := by
  refine ⟨fun h => ?_, fun h => h.off fun z hz => hσ.differentiableAt hz⟩
  by_cases h0 : σ = 0
  · subst h0
    exact propertyH_zero h.pq_ne h.r_ne
  rcases h.classification hσ h0 with ⟨hp, c, -, rfl⟩ | ⟨hp, hρ, cp, cm, -, hform⟩
  · subst hp
    have hq : q ≠ 0 := by simpa using h.pq_ne
    have := (propertyH_exp c (div_ne_zero h.r_ne hq)).smul hq
    rwa [mul_zero, mul_one, mul_div_cancel₀ _ hq] at this
  · have := (propertyH_powerAbout cp cm (-q / p) hρ).smul hp
    have e : p * -(-q / p) = q := by field_simp
    rw [hform]
    rwa [mul_one, e, mul_div_cancel₀ _ hp] at this

/-- **Proposition `prop:classH` / `app-prop:classH`, first statement.** Let `σ` be continuous,
`C¹` outside of the finite set `K` of kinks, and not identically zero. Then `σ` has property
(H) if and only if it is a power about a point, `c₊ (z - z₀)^r` for `z ≥ z₀` and
`c₋ (z₀ - z)^r` for `z ≤ z₀` with `r > 0` and `(c₊, c₋) ≠ (0, 0)`, or an exponential
`c e^{γ z}` with `c, γ ≠ 0`. -/
theorem propertyH_iff_powerAbout_or_exp {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    (h0 : σ ≠ 0) :
    (∃ p q r : ℝ, PropertyHOff K σ p q r) ↔
      (∃ z₀ r cp cm : ℝ, 0 < r ∧ (cp ≠ 0 ∨ cm ≠ 0) ∧ σ = powerAbout cp cm z₀ r) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := by
  constructor
  · rintro ⟨p, q, r, h⟩
    rcases h.classification hσ h0 with ⟨hp, c, hc, hform⟩ | ⟨hp, hρ, cp, cm, hne, hform⟩
    · subst hp
      have hq : q ≠ 0 := by simpa using h.pq_ne
      exact Or.inr ⟨c, r / q, hc, div_ne_zero h.r_ne hq, hform⟩
    · exact Or.inl ⟨-q / p, r / p, cp, cm, hρ, hne, hform⟩
  · rintro (⟨z₀, r, cp, cm, hr, -, rfl⟩ | ⟨c, γ, -, hγ, rfl⟩)
    · exact ⟨1, -z₀, r, (propertyH_powerAbout cp cm z₀ hr).off
        fun z hz => hσ.differentiableAt hz⟩
    · exact ⟨0, 1, γ, (propertyH_exp c hγ).off fun z hz => hσ.differentiableAt hz⟩

/-- **Proposition `prop:classH` / `app-prop:classH`, second statement.** Under the same
assumptions, `σ` has property (H₀) if and only if it is a power about `z₀ = 0`. -/
theorem propertyH₀_iff_powerAbout_zero {σ : ℝ → ℝ} {K : Set ℝ} (hσ : IsActivation σ K)
    (h0 : σ ≠ 0) :
    (∃ p r : ℝ, PropertyHOff K σ p 0 r) ↔
      ∃ r cp cm : ℝ, 0 < r ∧ (cp ≠ 0 ∨ cm ≠ 0) ∧ σ = powerAbout cp cm 0 r := by
  constructor
  · rintro ⟨p, r, h⟩
    have hp : p ≠ 0 := by simpa using h.pq_ne
    rcases h.classification hσ h0 with ⟨hp', -⟩ | ⟨-, hρ, cp, cm, hne, hform⟩
    · exact absurd hp' hp
    · refine ⟨r / p, cp, cm, hρ, hne, ?_⟩
      simpa using hform
  · rintro ⟨r, cp, cm, hr, -, rfl⟩
    refine ⟨1, r, ?_⟩
    have := (propertyH_powerAbout cp cm 0 hr).off (K := K) fun z hz => hσ.differentiableAt hz
    simpa using this

/-! ### The classes consist of activations in the sense of the paper -/

/-- A power about a point is continuous and `C¹` outside of `{z₀}`. -/
theorem isActivation_powerAbout (cp cm z₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    IsActivation (powerAbout cp cm z₀ r) {z₀} where
  finite := finite_singleton z₀
  continuous := continuous_powerAbout cp cm z₀ hr
  contDiffOn := by
    intro z hz
    have hz' : z ≠ z₀ := hz
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne hz' with h | h
    · have hev : powerAbout cp cm z₀ r =ᶠ[𝓝 z] fun y => cm * (z₀ - y) ^ r := by
        filter_upwards [Iio_mem_nhds h] with y hy using powerAbout_of_lt hy
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact contDiffAt_const.mul
        ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne (sub_pos.mpr h).ne')
    · have hev : powerAbout cp cm z₀ r =ᶠ[𝓝 z] fun y => cp * (y - z₀) ^ r := by
        filter_upwards [Ioi_mem_nhds h] with y hy using powerAbout_of_le (le_of_lt hy)
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr h).ne')

/-- A real-analytic function is an activation without kinks. -/
theorem isActivation_of_analytic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) :
    IsActivation σ ∅ where
  finite := finite_empty
  continuous := hσ.continuous
  contDiffOn := hσ.contDiff.contDiffOn

/-! ### The real-analytic case -/

/-- Reflection of a power about a point. -/
theorem powerAbout_neg (cp cm z₀ : ℝ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    powerAbout cp cm z₀ r (-y) = powerAbout cm cp (-z₀) r y := by
  rcases lt_trichotomy y (-z₀) with h | rfl | h
  · rw [powerAbout_of_le (by linarith), powerAbout_of_lt h]
    congr 2; ring
  · rw [neg_neg, powerAbout_self hr, powerAbout_self hr]
  · rw [powerAbout_of_lt (by linarith), powerAbout_of_le h.le]
    congr 2; ring

/-- A power about `z₀` with `c₊ ≠ 0` which is analytic at `z₀` is `c (z - z₀)^n` with an
integer `n ≥ 1`. -/
theorem powerAbout_eq_pow_of_analyticAt {cp cm z₀ r : ℝ} (hr : 0 < r) (hcp : cp ≠ 0)
    (ha : AnalyticAt ℝ (powerAbout cp cm z₀ r) z₀) :
    ∃ n : ℕ, n ≠ 0 ∧ powerAbout cp cm z₀ r = fun z => cp * (z - z₀) ^ n := by
  have hnz : ¬ ∀ᶠ z in 𝓝 z₀, powerAbout cp cm z₀ r z = 0 := by
    intro h
    have h' : ∀ᶠ z in 𝓝[>] z₀, powerAbout cp cm z₀ r z = 0 := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨z, hz, hzmem⟩ := (h'.and self_mem_nhdsWithin).exists
    have hzpos : 0 < z - z₀ := sub_pos.mpr hzmem
    rw [powerAbout_of_le (le_of_lt hzmem)] at hz
    exact (mul_ne_zero hcp (Real.rpow_pos_of_pos hzpos r).ne') hz
  obtain ⟨n, g, hg, hg0, hev⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  have hgc : ContinuousAt g z₀ := hg.continuousAt
  -- on the right of `z₀`
  have hevR : ∀ᶠ z in 𝓝[>] z₀, cp * (z - z₀) ^ r = (z - z₀) ^ n * g z := by
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzmem
    rw [← powerAbout_of_le (le_of_lt hzmem), hz, smul_eq_mul]
  have hrn : r = n := by
    rcases lt_trichotomy r n with h | h | h
    · exfalso
      apply hcp
      have hF : ContinuousAt (fun z => (z - z₀) ^ ((n : ℝ) - r) * g z) z₀ :=
        ((continuousAt_id.sub continuousAt_const).rpow_const
          (Or.inr (sub_pos.mpr h).le)).mul hgc
      have hEq : (fun z => (z - z₀) ^ ((n : ℝ) - r) * g z) =ᶠ[𝓝[>] z₀] fun _ => cp := by
        filter_upwards [hevR, self_mem_nhdsWithin] with z hz hzmem
        have hzpos : 0 < z - z₀ := sub_pos.mpr hzmem
        have h1 : (z - z₀) ^ n = (z - z₀) ^ r * (z - z₀) ^ ((n : ℝ) - r) := by
          rw [← Real.rpow_add hzpos, add_sub_cancel, Real.rpow_natCast]
        rw [h1] at hz
        have h2 : (z - z₀) ^ r ≠ 0 := (Real.rpow_pos_of_pos hzpos r).ne'
        have h3 : (z - z₀) ^ r * cp = (z - z₀) ^ r * ((z - z₀) ^ ((n : ℝ) - r) * g z) := by
          linear_combination hz
        exact (mul_left_cancel₀ h2 h3).symm
      have h1 := (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z₀)))
      have h2 := h1.congr' hEq
      have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
      simpa [Real.zero_rpow (sub_pos.mpr h).ne'] using h3.symm
    · exact h
    · exfalso
      apply hg0
      have hF : ContinuousAt (fun z => cp * (z - z₀) ^ (r - n)) z₀ :=
        continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).rpow_const
          (Or.inr (sub_pos.mpr h).le))
      have hEq : (fun z => cp * (z - z₀) ^ (r - n)) =ᶠ[𝓝[>] z₀] g := by
        filter_upwards [hevR, self_mem_nhdsWithin] with z hz hzmem
        have hzpos : 0 < z - z₀ := sub_pos.mpr hzmem
        have h1 : (z - z₀) ^ r = (z - z₀) ^ n * (z - z₀) ^ (r - n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hzpos, add_sub_cancel]
        rw [h1] at hz
        have h2 : (z - z₀) ^ n ≠ 0 := (pow_pos hzpos n).ne'
        have h3 : (z - z₀) ^ n * (cp * (z - z₀) ^ (r - n)) = (z - z₀) ^ n * g z := by
          linear_combination hz
        exact mul_left_cancel₀ h2 h3
      have h1 := (hF.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi z₀)))
      have h2 := h1.congr' hEq
      have h3 := tendsto_nhds_unique h2 (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      simpa [Real.zero_rpow (sub_pos.mpr h).ne'] using h3.symm
  subst hrn
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hr
  -- the value of `g` at `z₀`, from the right and from the left
  have hgR : g z₀ = cp := by
    have hEq : g =ᶠ[𝓝[>] z₀] fun _ => cp := by
      filter_upwards [hevR, self_mem_nhdsWithin] with z hz hzmem
      have hzpos : 0 < z - z₀ := sub_pos.mpr hzmem
      rw [Real.rpow_natCast] at hz
      have h3 : (z - z₀) ^ n * g z = (z - z₀) ^ n * cp := by linear_combination -hz
      exact mul_left_cancel₀ (pow_pos hzpos n).ne' h3
    exact tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hEq.symm)
  have hgL : g z₀ = cm * (-1) ^ n := by
    have hEq : g =ᶠ[𝓝[<] z₀] fun _ => cm * (-1) ^ n := by
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzmem
      have hzneg : z - z₀ ≠ 0 := (sub_neg.mpr hzmem).ne
      rw [powerAbout_of_lt hzmem, Real.rpow_natCast, smul_eq_mul] at hz
      have h4 : (z₀ - z) ^ n = (-1) ^ n * (z - z₀) ^ n := by
        rw [← mul_pow]; congr 1; ring
      have h3 : (z - z₀) ^ n * g z = (z - z₀) ^ n * (cm * (-1) ^ n) := by
        rw [← hz, h4]; ring
      exact mul_left_cancel₀ (pow_ne_zero n hzneg) h3
    exact tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hEq.symm)
  refine ⟨n, hn, funext fun z => ?_⟩
  rcases lt_or_ge z z₀ with h | h
  · rw [powerAbout_of_lt h, Real.rpow_natCast, ← hgR, hgL]
    have h4 : (z₀ - z) ^ n = (-1) ^ n * (z - z₀) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [h4]; ring
  · rw [powerAbout_of_le h, Real.rpow_natCast]

/-- **Proposition `prop:classH` / `app-prop:classH`, third statement.** A real-analytic
function `σ ≠ 0` has property (H) if and only if `σ(z) = c (z - z₀)^n` with an integer
`n ≥ 1`, or `σ(z) = c e^{γ z}` (with `c ≠ 0`, and `γ ≠ 0` in the second case). -/
theorem analytic_propertyH_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (h0 : σ ≠ 0) :
    (∃ p q r : ℝ, PropertyH σ p q r) ↔
      (∃ (c z₀ : ℝ) (n : ℕ), c ≠ 0 ∧ n ≠ 0 ∧ σ = fun z => c * (z - z₀) ^ n) ∨
      (∃ c γ : ℝ, c ≠ 0 ∧ γ ≠ 0 ∧ σ = fun z => c * Real.exp (γ * z)) := by
  have hact := isActivation_of_analytic hσ
  constructor
  · rintro ⟨p, q, r, h⟩
    have hoff : ∃ p q r : ℝ, PropertyHOff ∅ σ p q r :=
      ⟨p, q, r, (propertyHOff_iff_propertyH hact).mpr h⟩
    rcases (propertyH_iff_powerAbout_or_exp hact h0).mp hoff with
      ⟨z₀, ρ, cp, cm, hρ, hne, hform⟩ | hexp
    · left
      by_cases hcp : cp = 0
      · -- reflect, so that the nonzero constant is on the right
        have hcm : cm ≠ 0 := hne.resolve_left (not_not.mpr hcp)
        have hrefl : (fun y => σ (-y)) = powerAbout cm cp (-z₀) ρ := by
          funext y; rw [hform, powerAbout_neg cp cm z₀ hρ]
        have ha : AnalyticAt ℝ (powerAbout cm cp (-z₀) ρ) (-z₀) := by
          rw [← hrefl]
          exact (hσ (- -z₀) (mem_univ _)).comp (analyticAt_id.neg)
        obtain ⟨n, hn, hpow⟩ := powerAbout_eq_pow_of_analyticAt hρ hcm ha
        refine ⟨cm * (-1) ^ n, z₀, n, mul_ne_zero hcm (pow_ne_zero n (by norm_num)), hn, ?_⟩
        funext z
        have := congrFun hrefl (-z)
        rw [neg_neg, hpow] at this
        rw [this]
        have h4 : (-z - -z₀) ^ n = (-1) ^ n * (z - z₀) ^ n := by
          rw [← mul_pow]; congr 1; ring
        show cm * (-z - -z₀) ^ n = _
        rw [h4]; ring
      · have ha : AnalyticAt ℝ (powerAbout cp cm z₀ ρ) z₀ := hform ▸ hσ z₀ (mem_univ _)
        obtain ⟨n, hn, hpow⟩ := powerAbout_eq_pow_of_analyticAt hρ hcp ha
        exact ⟨cp, z₀, n, hcp, hn, hform.trans hpow⟩
    · exact Or.inr hexp
  · rintro (⟨c, z₀, n, -, hn, rfl⟩ | ⟨c, γ, -, hγ, rfl⟩)
    · exact ⟨1, -z₀, n, propertyH_pow c z₀ hn⟩
    · exact ⟨0, 1, γ, propertyH_exp c hγ⟩

/-! ### Proposition `app-prop:whyH`: the statements about `σ` alone -/

/-- **Proposition `app-prop:whyH`, equation `app-eq:affsym-inf`.** Let
`λ(τ) σ(α(τ) z + β(τ)) = σ(z) + s(τ)` for all `z` along a curve `(α, β, λ, s)` through
`(1, 0, 1, ·)` at `τ = 0` which is differentiable at `0` with derivative `(p, q, -r, s₀)`.
Then `(p z + q) σ'(z) = r σ(z) + s₀`. (The paper asks for a `C¹` curve and `σ ∈ C¹`;
differentiability at `τ = 0` and of `σ` is enough.) -/
theorem affsym_infinitesimal {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {α β lam s : ℝ → ℝ}
    {p q r s₀ : ℝ} (hα : HasDerivAt α p 0) (hβ : HasDerivAt β q 0)
    (hlam : HasDerivAt lam (-r) 0) (hs : HasDerivAt s s₀ 0)
    (hα0 : α 0 = 1) (hβ0 : β 0 = 0) (hlam0 : lam 0 = 1)
    (hsym : ∀ τ z, lam τ * σ (α τ * z + β τ) = σ z + s τ) (z : ℝ) :
    (p * z + q) * deriv σ z = r * σ z + s₀ := by
  have h1 : HasDerivAt (fun τ => α τ * z + β τ) (p * z + q) 0 := (hα.mul_const z).add hβ
  have h2 : HasDerivAt (fun τ => σ (α τ * z + β τ)) (deriv σ z * (p * z + q)) 0 :=
    (hσ z).hasDerivAt.comp_of_eq 0 h1 (by simp [hα0, hβ0])
  have h3 := hlam.mul h2
  have h4 : HasDerivAt (fun τ => σ z + s τ) s₀ 0 := hs.const_add (σ z)
  have h5 : (fun τ => σ z + s τ) = fun τ => lam τ * σ (α τ * z + β τ) :=
    funext fun τ => (hsym τ z).symm
  rw [h5] at h4
  have h6 := h3.unique h4
  simp only [hα0, hβ0, hlam0, one_mul, add_zero] at h6
  linear_combination h6

/-- **Proposition `app-prop:whyH`, last step.** If `(p z + q) σ'(z) = 0` for all `z`, with
`(p, q) ≠ (0, 0)` and `σ` differentiable, then `σ` is constant. So in `app-eq:affsym-inf`
with `s₀ = 0` we have `r ≠ 0` unless `σ` is constant. -/
theorem const_of_eqn_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {p q : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) (h : ∀ z, (p * z + q) * deriv σ z = 0) (a b : ℝ) : σ a = σ b := by
  have hs : ({z : ℝ | p * z + q = 0}).Countable := by
    apply Set.Subsingleton.countable
    intro x hx y hy
    have hx' : p * x + q = 0 := hx
    have hy' : p * y + q = 0 := hy
    have hp : p ≠ 0 := by
      rcases hpq with hp | hq
      · exact hp
      · intro hp; rw [hp] at hx'; simp at hx'; exact hq hx'
    have : p * (x - y) = 0 := by linear_combination hx' - hy'
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hp
    · linarith
  refine eq_of_hasDerivAt_zero_off_countable hs hσ.continuous.continuousOn fun x hx => ?_
  have hx' : p * x + q ≠ 0 := hx.2
  have := (mul_eq_zero.mp (h x)).resolve_left hx'
  simpa [this] using (hσ x).hasDerivAt

end ConservationLaws
