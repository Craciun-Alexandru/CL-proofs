/-
The second observation of the case "`R ∉ 𝒯` without biases" in the proof of Theorem
`app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), and the
deduction that `R` is a polynomial of degree at least two when the layer `k - 1` has several
neurons.

The paper uses `na-eq:cn`, `A_n u^n + t B_{n-2} u^{n-2} ∈ V_k`, "first on an open set of `ω` and
then for all `ω ≠ 0`", and chooses `ω` such that `u` has a zero. The left side is not analytic in
`ω` where `u` vanishes, so the extension is done here with the denominators cleared, along a line
`u_τ = u₀ + τ a_i` of rows (only the weight `ω_i` moves): membership in a finite-dimensional space
`V` is the linear condition `F(x) = ∑_l F(x_l) ℓ_l(x)` (`exists_lagrange`); multiplied by
`u_τ(x)^N ∏_l u_τ(x_l)^N` with `N = 2 - n` it becomes a polynomial identity in `τ`. At a
parameter `τ*` for which `u_{τ*}` has a zero `x₀` but does not vanish at the points `x_l`, the
function `α u^n + t β u^{n-2}` agrees near `x₀` with an analytic function, which forces `β = 0`,
and then `α = 0` if `n < 0`. Such `τ*` and `x₀` exist as soon as `u₀` and `a_i` are linearly
independent; this is where two neurons in the layer `k - 1` are used.

* `coeff_eq_zero_of_pole`: the argument for one exponent `n`, without the network.
* `pa_add_single`, `tw_add_single`, `varSp_le_sepSpace`: moving the weight `ω_i` gives
  `u = u₀ + τ a_i`, `t = t₀ + τ ω_i + τ²/2`, and the variations stay in one space `V` which does
  not depend on the row of the neuron (the space `V_k` of the paper).
* `exists_indep_act`: for generic rows two activations `a₁, a₂` of the layer `k - 1` are linearly
  independent (Lemma `an-dil` for the functions `1, σ` and the row of `u₂`).
* `ExactAt.laurent_neg_eq_zero`: **the second observation**: `A_n = B_n = 0` for `n < 0`.
* `ExactAt.laurent_two_le_deg`: **`R` is a polynomial of degree at least two**, for a Laurent
  polynomial `R ∉ 𝒯` which is exact at the layer `k` and not exact at the layer `k - 1`.
-/
import ConservationLaws.NonPoly.Observations2

namespace ConservationLaws

namespace NonPoly

open scoped Topology Classical ContDiff
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

/-- Clearing the denominator: `u^N (α u^n + T β u^{n-2}) = α u² + T β` for `N = 2 - n`. -/
theorem zpow_clear {u : ℝ} (hu : u ≠ 0) {n : ℤ} {N : ℕ} (hN : (N : ℤ) = 2 - n) (α β T : ℝ) :
    u ^ N * (α * u ^ n + T * (β * u ^ (n - 2))) = α * u ^ 2 + T * β := by
  have h1 : u ^ N * u ^ n = u ^ 2 := by
    rw [← zpow_natCast, ← zpow_add₀ hu, hN, sub_add_cancel]
    norm_cast
  have h2 : u ^ N * u ^ (n - 2) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu, hN]
    simp
  calc u ^ N * (α * u ^ n + T * (β * u ^ (n - 2)))
      = α * (u ^ N * u ^ n) + T * β * (u ^ N * u ^ (n - 2)) := by ring
    _ = α * u ^ 2 + T * β := by rw [h1, h2]; ring

/-- Clearing the denominator when `β = 0`: `u^M α u^n = α` for `M = -n`. -/
theorem zpow_clear_neg {u : ℝ} (hu : u ≠ 0) {n : ℤ} {M : ℕ} (hM : (M : ℤ) = -n) (α : ℝ) :
    u ^ M * (α * u ^ n) = α := by
  rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hu, hM, neg_add_cancel, zpow_zero, mul_one]

/-- A function continuous at `x₀` which equals a function continuous at `x₀` on a punctured
neighbourhood equals it at `x₀`. -/
theorem eq_at_of_eventually_punctured {f g : ℝ → ℝ} {x₀ : ℝ} (hf : ContinuousAt f x₀)
    (hg : ContinuousAt g x₀) (hfg : ∀ᶠ x in 𝓝[≠] x₀, f x = g x) : f x₀ = g x₀ := by
  have h1 : Tendsto f (𝓝[≠] x₀) (𝓝 (f x₀)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[≠] x₀) (𝓝 (g x₀)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (h1.congr' hfg) h2

/-- **The pole argument behind the second observation.** Let `V` be a finite-dimensional space
of functions analytic on `ℝ`, let `u₀, a` be analytic on `ℝ` and linearly independent, and let
`T` be a polynomial such that `T(τ) = 0` only if `u₀ + τ a = 0`. Suppose that for `τ` near `0`
the function `α u_τ^n + T(τ) β u_τ^{n-2}`, `u_τ = u₀ + τ a`, agrees on a nonempty open set `J`
with an element of `V`. Then `β = 0` if `n ≤ 1`, and `α = 0` if `n < 0`. -/
theorem coeff_eq_zero_of_pole {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V]
    (hV : V ≤ An univ) {u₀ a : ℝ → ℝ} (hu₀ : AnalyticOnNhd ℝ u₀ univ)
    (ha : AnalyticOnNhd ℝ a univ)
    (hind : ∀ c₁ c₂ : ℝ, (∀ x, c₁ * u₀ x + c₂ * a x = 0) → c₁ = 0 ∧ c₂ = 0)
    (T : ℝ[X]) (hT : ∀ τ, T.eval τ = 0 → ∀ x, u₀ x + τ * a x = 0)
    {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ))
    (n : ℤ) (α β : ℝ)
    (hmem : ∀ τ ∈ I, ∃ w ∈ V, ∀ x ∈ J,
      w x = α * (u₀ x + τ * a x) ^ n + T.eval τ * (β * (u₀ x + τ * a x) ^ (n - 2))) :
    (n ≤ 1 → β = 0) ∧ (n < 0 → α = 0) := by
  by_cases hn : 1 < n
  · exact ⟨fun h => absurd h (not_le.mpr hn), fun h => absurd h (by omega)⟩
  push Not at hn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 - n := ⟨(2 - n).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hN1 : 1 ≤ N := by omega
  set f : ℝ → ℝ → ℝ := fun τ y =>
    α * (u₀ y + τ * a y) ^ n + T.eval τ * (β * (u₀ y + τ * a y) ^ (n - 2)) with hf
  have hclear : ∀ τ y, u₀ y + τ * a y ≠ 0 →
      (u₀ y + τ * a y) ^ N * f τ y = α * (u₀ y + τ * a y) ^ 2 + T.eval τ * β :=
    fun τ y hy => zpow_clear hy hN α β _
  -- an open set where `u₀ ≠ 0`
  obtain ⟨x₁, hx₁⟩ : ∃ x, u₀ x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (hind 1 0 fun x => by simp [h x]).1
  set J' := J ∩ {x | u₀ x ≠ 0} with hJ'def
  have hJ'o : IsOpen J' := hJ.inter (isOpen_ne_fun hu₀.continuous continuous_const)
  have hJ'ne : J'.Nonempty := (dense_ne_zero hu₀ hx₁).inter_open_nonempty J hJ hJne
  -- the relations between values
  obtain ⟨L, pts, ℓ, hpts, hℓ, hiff⟩ := exists_lagrange V J'
  have hrel : ∀ τ ∈ I, ∀ x ∈ J', f τ x = ∑ l, f τ (pts l) * ℓ l x := by
    intro τ hτ
    obtain ⟨w, hw, hwx⟩ := hmem τ hτ
    exact (hiff (f τ)).mp ⟨w, hw, fun x hx => (hwx x hx.1).symm⟩
  -- the relations with cleared denominators are polynomial identities in `τ`
  set U : ℝ → ℝ[X] := fun y => C (u₀ y) + C (a y) * X with hUdef
  have hU : ∀ y τ, (U y).eval τ = u₀ y + τ * a y := fun y τ => by
    simp only [hUdef, eval_add, eval_C, eval_mul, eval_X]
    ring
  set E : ℝ → ℝ[X] := fun y => C α * U y ^ 2 + T * C β with hEdef
  have hE : ∀ y τ, (E y).eval τ = α * (u₀ y + τ * a y) ^ 2 + T.eval τ * β := fun y τ => by
    simp only [hEdef, eval_add, eval_mul, eval_C, eval_pow, hU]
  set P : ℝ → ℝ[X] := fun x => E x * ∏ l, U (pts l) ^ N
    - U x ^ N * ∑ l, C (ℓ l x) * E (pts l) * ∏ l' ∈ Finset.univ.erase l, U (pts l') ^ N
    with hPdef
  have hPeval : ∀ x τ, u₀ x + τ * a x ≠ 0 → (∀ l, u₀ (pts l) + τ * a (pts l) ≠ 0) →
      (P x).eval τ = ((u₀ x + τ * a x) ^ N * ∏ l, (u₀ (pts l) + τ * a (pts l)) ^ N)
        * (f τ x - ∑ l, f τ (pts l) * ℓ l x) := by
    intro x τ hx hl
    simp only [hPdef, eval_sub, eval_mul, eval_prod, eval_pow, eval_finsetSum, eval_C, hU, hE]
    rw [← hclear τ x hx, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hclear τ (pts l) (hl l), ← Finset.mul_prod_erase Finset.univ
        (fun l => (u₀ (pts l) + τ * a (pts l)) ^ N) (Finset.mem_univ l)]
      ring
  have hP0 : ∀ x ∈ J', P x = 0 := by
    intro x hx
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ∈ I ∧ u₀ x + τ * a x ≠ 0 ∧
        ∀ l, u₀ (pts l) + τ * a (pts l) ≠ 0 := by
      refine Filter.Eventually.and hI (Filter.Eventually.and ?_ ?_)
      · have hc : ContinuousAt (fun τ : ℝ => u₀ x + τ * a x) 0 := by fun_prop
        exact hc.eventually_ne (by simpa using hx.2)
      · refine Filter.eventually_all.mpr fun l => ?_
        have hc : ContinuousAt (fun τ : ℝ => u₀ (pts l) + τ * a (pts l)) 0 := by fun_prop
        exact hc.eventually_ne (by simpa using (hpts l).2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := Metric.ball 0 ε) (fun τ hτ => ?_) ?_
    · obtain ⟨hτI, hτx, hτl⟩ := hball τ hτ
      show IsRoot (P x) τ
      rw [IsRoot, hPeval x τ hτx hτl, ← hrel τ hτI x hx, sub_self, mul_zero]
    · rw [Real.ball_eq_Ioo]
      exact Set.Ioo_infinite (by linarith)
  -- a point `x₀` and a parameter `τ*` with `u_{τ*}(x₀) = 0` and `u_{τ*}(x_l) ≠ 0`
  obtain ⟨y₁, hy₁⟩ : ∃ y, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (hind 0 1 fun x => by simp [h x]).2
  set hl : Fin L → ℝ → ℝ := fun l y => u₀ (pts l) * a y - a (pts l) * u₀ y with hldef
  have hlan : ∀ l, AnalyticOnNhd ℝ (hl l) univ := fun l =>
    (analyticOnNhd_const.mul ha).sub (analyticOnNhd_const.mul hu₀)
  have hlne : ∀ l, ∃ y, hl l y ≠ 0 := by
    intro l
    by_contra h
    push Not at h
    have h2 := (hind (-a (pts l)) (u₀ (pts l)) fun y => by
      have := h y
      simp only [hldef] at this
      linarith).2
    exact (hpts l).2 h2
  have hdense : Dense ({y | a y ≠ 0} ∩ ⋂ l, {y | hl l y ≠ 0}) :=
    (dense_ne_zero ha hy₁).inter_of_isOpen_left
      (dense_iInter_of_isOpen (fun l => isOpen_ne_fun (hlan l).continuous continuous_const)
        fun l => dense_ne_zero (hlan l) (hlne l).choose_spec)
      (isOpen_ne_fun ha.continuous continuous_const)
  obtain ⟨x₀, hx₀J', hx₀a, hx₀h⟩ := hdense.inter_open_nonempty J' hJ'o hJ'ne
  have hx₀a' : a x₀ ≠ 0 := hx₀a
  have hx₀h' : ∀ l, hl l x₀ ≠ 0 := fun l => mem_iInter.mp hx₀h l
  set τs := -u₀ x₀ / a x₀ with hτs
  have hus0 : u₀ x₀ + τs * a x₀ = 0 := by
    rw [hτs]
    field_simp
    ring
  have husl : ∀ l, u₀ (pts l) + τs * a (pts l) ≠ 0 := by
    intro l
    have e : u₀ (pts l) + τs * a (pts l) = hl l x₀ / a x₀ := by
      rw [hτs, hldef]
      field_simp
      ring
    rw [e]
    exact div_ne_zero (hx₀h' l) hx₀a'
  have hTs : T.eval τs ≠ 0 := by
    intro h0
    exact one_ne_zero (hind 1 τs fun x => by simpa using hT τs h0 x).1
  have husan : AnalyticOnNhd ℝ (fun y => u₀ y + τs * a y) univ :=
    hu₀.add (analyticOnNhd_const.mul ha)
  have husne : ∀ᶠ x in 𝓝[≠] x₀, u₀ x + τs * a x ≠ 0 := by
    rcases (husan x₀ (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      have hall := husan.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ x₀) h0
      exact one_ne_zero (hind 1 τs fun x => by simpa using hall (mem_univ x)).1
    · exact h0
  -- near `x₀` the function `f τ*` agrees with an analytic function
  set ws : ℝ → ℝ := fun x => ∑ l, f τs (pts l) * ℓ l x with hws
  have hwsc : ContinuousAt ws x₀ := by
    have : ∀ l, ContinuousAt (ℓ l) x₀ := fun l => (hV (hℓ l) x₀ (mem_univ _)).continuousAt
    exact tendsto_finsetSum _ fun l _ => continuousAt_const.mul (this l)
  have husc : ContinuousAt (fun y => u₀ y + τs * a y) x₀ := (husan x₀ (mem_univ _)).continuousAt
  have hfx : ∀ᶠ x in 𝓝[≠] x₀, f τs x = ws x := by
    filter_upwards [husne, nhdsWithin_le_nhds (hJ'o.mem_nhds hx₀J')] with x hx hxJ
    have h1 := hPeval x τs hx husl
    rw [hP0 x hxJ, eval_zero] at h1
    have hD : (u₀ x + τs * a x) ^ N * ∏ l, (u₀ (pts l) + τs * a (pts l)) ^ N ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx)
        (Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (husl l))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hD)
  -- `β = 0`
  have hβ : β = 0 := by
    have heq : ∀ᶠ x in 𝓝[≠] x₀, (u₀ x + τs * a x) ^ N * ws x
        = α * (u₀ x + τs * a x) ^ 2 + T.eval τs * β := by
      filter_upwards [hfx, husne] with x hx hx0
      rw [← hx]
      exact hclear τs x hx0
    have h : (u₀ x₀ + τs * a x₀) ^ N * ws x₀
        = α * (u₀ x₀ + τs * a x₀) ^ 2 + T.eval τs * β :=
      eq_at_of_eventually_punctured (f := fun x => (u₀ x + τs * a x) ^ N * ws x)
        (g := fun x => α * (u₀ x + τs * a x) ^ 2 + T.eval τs * β) ((husc.pow N).mul hwsc)
        ((continuousAt_const.mul (husc.pow 2)).add continuousAt_const) heq
    rw [hus0, zero_pow (by omega : N ≠ 0), zero_mul, zero_pow two_ne_zero, mul_zero,
      zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hTs
  refine ⟨fun _ => hβ, fun hneg => ?_⟩
  -- `α = 0` for `n < 0`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = -n := ⟨(-n).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hM1 : 1 ≤ M := by omega
  have heq : ∀ᶠ x in 𝓝[≠] x₀, (u₀ x + τs * a x) ^ M * ws x = α := by
    filter_upwards [hfx, husne] with x hx hx0
    rw [← hx, hf]
    simp only [hβ, zero_mul, mul_zero, add_zero]
    exact zpow_clear_neg hx0 hM α
  have h : (u₀ x₀ + τs * a x₀) ^ M * ws x₀ = α :=
    eq_at_of_eventually_punctured (f := fun x => (u₀ x + τs * a x) ^ M * ws x)
      (g := fun _ => α) ((husc.pow M).mul hwsc) continuousAt_const heq
  rw [hus0, zero_pow (by omega : M ≠ 0), zero_mul] at h
  exact h.symm

/-! ### Two linearly independent functions -/

/-- If `a₁, a₂` are linearly independent and `u ≠ 0`, then `u` is linearly independent of `a₁`
or of `a₂`. -/
theorem indep_left_or_right {u a₁ a₂ : ℝ → ℝ} (hu : ∃ x, u x ≠ 0)
    (h12 : ∀ c₁ c₂ : ℝ, (∀ x, c₁ * a₁ x + c₂ * a₂ x = 0) → c₁ = 0 ∧ c₂ = 0) :
    (∀ c₁ c₂ : ℝ, (∀ x, c₁ * u x + c₂ * a₁ x = 0) → c₁ = 0 ∧ c₂ = 0) ∨
      (∀ c₁ c₂ : ℝ, (∀ x, c₁ * u x + c₂ * a₂ x = 0) → c₁ = 0 ∧ c₂ = 0) := by
  -- a dependence of `u` on `a` with `a ≠ 0` makes `u` a multiple of `a`
  have hmul : ∀ a : ℝ → ℝ, (∃ x, a x ≠ 0) →
      ¬ (∀ c₁ c₂ : ℝ, (∀ x, c₁ * u x + c₂ * a x = 0) → c₁ = 0 ∧ c₂ = 0) →
      ∃ k : ℝ, ∀ x, u x = k * a x := by
    intro a ⟨y, hy⟩ hdep
    push Not at hdep
    obtain ⟨c₁, c₂, hrel, hne⟩ := hdep
    by_cases hc₁ : c₁ = 0
    · have hc₂ : c₂ ≠ 0 := hne hc₁
      exact absurd (by simpa [hc₁, hc₂] using hrel y) hy
    · refine ⟨-c₂ / c₁, fun x => ?_⟩
      have := hrel x
      field_simp
      linarith
  have ha₁ : ∃ x, a₁ x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (h12 1 0 fun x => by simp [h x]).1
  have ha₂ : ∃ x, a₂ x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (h12 0 1 fun x => by simp [h x]).2
  by_contra hboth
  obtain ⟨k₁, hk₁⟩ := hmul a₁ ha₁ (fun h => hboth (Or.inl h))
  obtain ⟨k₂, hk₂⟩ := hmul a₂ ha₂ (fun h => hboth (Or.inr h))
  obtain ⟨hk₁0, -⟩ := h12 k₁ (-k₂) fun x => by linarith [hk₁ x, hk₂ x]
  obtain ⟨x, hx⟩ := hu
  exact hx (by rw [hk₁ x, hk₁0, zero_mul])

/-- If `u` is continuous and not constant and `σ` is analytic and not constant, then `σ ∘ u` does
not vanish identically. -/
theorem exists_sigma_comp_ne_zero {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) {u : ℝ → ℝ} (hu : Continuous u) (hnc : ∃ x x', u x ≠ u x') :
    ∃ x, σ (u x) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, x', hxx⟩ := hnc
  obtain ⟨p, q, hpq, hsub⟩ : ∃ p q, p < q ∧ Icc p q ⊆ range u := by
    rcases lt_or_gt_of_ne hxx with hl | hl
    · exact ⟨_, _, hl, intermediate_value_univ x x' hu⟩
    · exact ⟨_, _, hl, intermediate_value_univ x' x hu⟩
  have hev : ∀ᶠ z in 𝓝 ((p + q) / 2), σ z = 0 := by
    filter_upwards [Icc_mem_nhds (by linarith : p < (p + q) / 2)
      (by linarith : (p + q) / 2 < q)] with z hz
    obtain ⟨y, rfl⟩ := hsub hz
    exact h y
  have hall := hσ.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) hev
  exact hc ⟨0, fun z => hall (mem_univ z)⟩

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Moving the row of `v` along one weight -/

section line

variable {m : ℕ} (hm : m + 1 + 1 < h + 1) (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))

theorem low_of_inNet_le {a : LayeredVertex d} (ha : a.1.val ≤ m + 1)
    {k : (layered d False).Index} (hk : InNet a k) : Low (m + 1) k := by
  rcases hk with hk | hk
  · exact (le_of_lt hk).trans ha
  · show (tgt k).1.val ≤ m + 1
    rw [hk]
    exact ha

theorem weight_add_single_obsIdx (θ : (layered d False).Param) (τ : ℝ)
    (i : Fin (d ⟨m + 1, hm1⟩)) (a : LayeredVertex d) :
    Graph.weight (θ + τ • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)) a
        ⟨⟨m + 1 + 1, hm⟩, j⟩
      = Graph.weight θ a ⟨⟨m + 1 + 1, hm⟩, j⟩
        + if a = ⟨⟨m + 1, hm1⟩, i⟩ then τ else 0 := by
  rw [Graph.weight_add, Graph.weight_smul, obsIdx, weight_single_inl]
  by_cases ha : a = ⟨⟨m + 1, hm1⟩, i⟩
  · subst ha
    simp
  · have : (a, (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d))
        ≠ (⟨⟨m + 1, hm1⟩, i⟩, ⟨⟨m + 1 + 1, hm⟩, j⟩) := fun he => ha (congrArg Prod.fst he)
    simp [ha, this]

/-- Moving the weight `ω_i` by `τ`: `u_v = u₀ + τ a_i`. -/
theorem pa_add_single {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d False).Param) (τ : ℝ)
    (i : Fin (d ⟨m + 1, hm1⟩)) (x : ℝ) :
    pa σ (θ + τ • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)) x ⟨⟨m + 1 + 1, hm⟩, j⟩
      = pa σ θ x ⟨⟨m + 1 + 1, hm⟩, j⟩ + τ * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩) := by
  set θτ := θ + τ • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ) with hθτ
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  have hact : ∀ a, (layered d False).adj a v →
      (layered d False).act σ θτ (fun _ => x) a = (layered d False).act σ θ (fun _ => x) a := by
    intro a hav
    have hav' : a.1.val + 1 = m + 1 + 1 := hav
    unfold Graph.act
    split_ifs with hin
    · rfl
    · have := pa_congr σ (θ := θτ) (θ' := θ) x a (fun k hk => by
        have hk' : k ≠ obsIdx hm hm1 j i := fun he =>
          not_low_obsIdx hm hm1 j i (he ▸ low_of_inNet_le (by omega) hk)
        simp [hθτ, hk'])
      unfold pa at this
      rw [this]
  have hvi : ¬ (layered d False).IsInput ⟨⟨m + 1, hm1⟩, i⟩ := fun hI =>
    absurd ((layered.isInput_iff hd _).mp hI) (by simp)
  unfold pa
  rw [Graph.pre_eq, Graph.pre_eq, Graph.bias_of_not_biased _ (not_biased_false _),
    Graph.bias_of_not_biased _ (not_biased_false _), add_zero, add_zero]
  have e : ∀ a, Graph.weight θτ a v * (layered d False).act σ θτ (fun _ => x) a
      = Graph.weight θ a v * (layered d False).act σ θ (fun _ => x) a
        + if a = ⟨⟨m + 1, hm1⟩, i⟩ then τ * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩) else 0 := by
    intro a
    by_cases hav : (layered d False).adj a v
    · rw [hθτ, weight_add_single_obsIdx, ← hθτ, hact a hav]
      split_ifs with ha
      · subst ha
        rw [Graph.act_of_not_isInput _ _ _ hvi]
        unfold pa
        ring
      · ring
    · have ha : a ≠ ⟨⟨m + 1, hm1⟩, i⟩ := fun he => hav (by rw [he]; rfl)
      rw [Graph.weight_of_not_adj θτ hav, Graph.weight_of_not_adj θ hav]
      simp [ha]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- Moving the weight `ω_i` by `τ`: `t = t₀ + τ ω_i + τ² / 2`. -/
theorem tw_add_single (θ : (layered d False).Param) (τ : ℝ) (i : Fin (d ⟨m + 1, hm1⟩)) :
    tw (θ + τ • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)) ⟨⟨m + 1 + 1, hm⟩, j⟩
      = tw θ ⟨⟨m + 1 + 1, hm⟩, j⟩ + τ * θ (obsIdx hm hm1 j i) + τ ^ 2 / 2 := by
  unfold tw
  simp only [weight_add_single_obsIdx]
  have e : ∀ a : LayeredVertex d, (Graph.weight θ a ⟨⟨m + 1 + 1, hm⟩, j⟩
      + if a = ⟨⟨m + 1, hm1⟩, i⟩ then τ else 0) ^ 2
      = Graph.weight θ a ⟨⟨m + 1 + 1, hm⟩, j⟩ ^ 2
        + if a = ⟨⟨m + 1, hm1⟩, i⟩ then
          2 * τ * Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ + τ ^ 2 else 0 := by
    intro a
    split_ifs with ha
    · subst ha
      ring
    · ring
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [weight_eq_obsIdx hm hm1 j]
  ring

/-- The variations of `u_v` at a parameter which agrees with `θ` on the first `m + 1` layers lie
in the space `sepSpace θ` of the layer `m + 1`. -/
theorem varSp_le_sepSpace {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    {θ θ' : (layered d False).Param} (hθ : ∀ k, Low (m + 1) k → θ' k = θ k) :
    varSp σ θ' ⟨⟨m + 1 + 1, hm⟩, j⟩ ≤ sepSpace σ θ ⟨m + 1, hm1⟩ := by
  rintro w ⟨g, rfl⟩
  have e : varMap σ θ' ⟨⟨m + 1 + 1, hm⟩, j⟩ g = ∑ k : Fin (d ⟨m + 1, hm1⟩),
      (Graph.weight g ⟨⟨m + 1, hm1⟩, k⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          • (fun y => σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩))
        + (LinearMap.mulLeft ℝ (fun y => deriv σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)))
          (varMap σ θ ⟨⟨m + 1, hm1⟩, k⟩
            (Graph.weight θ' ⟨⟨m + 1, hm1⟩, k⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ • g))) := by
    funext y
    show fderiv ℝ (fun θ'' => pa σ θ'' y ⟨⟨m + 1 + 1, hm⟩, j⟩) θ' g = _
    rw [fderiv_pa_succ hσd hd θ' g y hm j, Graph.bias_of_not_biased _ (not_biased_false _),
      add_zero]
    simp only [show m + 1 ≠ 0 from Nat.succ_ne_zero m, ↓reduceIte, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.mulLeft_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∀ idx, InNet (⟨⟨m + 1, hm1⟩, k⟩ : LayeredVertex d) idx → θ' idx = θ idx :=
      fun idx hidx => hθ idx (low_of_inNet_row hidx)
    rw [pa_congr σ y _ hk, fderiv_pa_congr σ y _ hk]
    simp [varMap]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun k _ => Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))))
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_sup_left
      (Submodule.mem_sup_right ⟨_, ⟨_, rfl⟩, rfl⟩)))

end line

/-! ### Generic parameters: two independent activations -/

/-- **Two activations of the layer `m + 1` are linearly independent for generic rows** (the
paper: "for generic rows `a₁` and `a₂` are linearly independent, by Lemma `an-dil` for the
functions `1, σ` and the row of `u₂`"). In every nonempty open set `O` there is a parameter at
which moreover `u_v` is not constant. -/
theorem exists_indep_act {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)}
    (hi : i₁ ≠ i₂) {O : Set (layered d False).Param} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ θ₀ ∈ O, (∃ x x', pa σ θ₀ x ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ pa σ θ₀ x' ⟨⟨m + 1 + 1, hm⟩, j⟩) ∧
      ∀ c₁ c₂ : ℝ, (∀ x, c₁ * σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₁⟩)
        + c₂ * σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₂⟩) = 0) → c₁ = 0 ∧ c₂ = 0 := by
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact A.not_isPoly ⟨C c, funext fun z => by simp [hc z]⟩
  set Nv := {θ : (layered d False).Param |
    ∃ x x', pa σ θ x ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ pa σ θ x' ⟨⟨m + 1 + 1, hm⟩, j⟩} with hNv
  set N₁ := {θ : (layered d False).Param |
    ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i₁⟩} with hN₁
  set N₂ := {θ : (layered d False).Param |
    ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i₂⟩} with hN₂
  have hNvo : IsOpen Nv := isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id _
  have hN₁o : IsOpen N₁ := isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id _
  have hNvd : Dense Nv := dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)
  have hN₁d : Dense N₁ := dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i₁
    (e₀ := onesParam) (fun _ _ => rfl)
  have hN₂d : Dense N₂ := dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i₂
    (e₀ := onesParam) (fun _ _ => rfl)
  have h1 : (O ∩ Nv).Nonempty := hNvd.inter_open_nonempty O hO hOne
  have h2 : (O ∩ Nv ∩ N₁).Nonempty := hN₁d.inter_open_nonempty _ (hO.inter hNvo) h1
  obtain ⟨θ, ⟨⟨hθO, hθv⟩, hθ₁⟩, hθ₂⟩ :=
    hN₂d.inter_open_nonempty _ ((hO.inter hNvo).inter hN₁o) h2
  -- scale the row of `u₂`
  set v₂ : LayeredVertex d := ⟨⟨m + 1, hm1⟩, i₂⟩ with hv₂
  have htend : Tendsto (fun s => scaleRow v₂ s θ) (𝓝[≠] (1 : ℝ)) (𝓝 θ) := by
    have := (continuous_scaleRow (wb := False) v₂ θ).tendsto 1
    rw [scaleRow_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow v₂ s θ ∈ O ∩ Nv :=
    htend.eventually ((hO.inter hNvo).mem_nhds ⟨hθO, hθv⟩)
  have hg : (fun y => pa σ θ y v₂) ∈ An (Icc (0 : ℝ) 1) := fun y _ =>
    analyticAt_pa_input hσ θ v₂ y
  have hgc := not_const_Icc (fun y _ => analyticAt_pa_input hσ θ v₂ y) hθ₂
  set E : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {fun _ => (1 : ℝ)}
    ⊔ Submodule.span ℝ {fun y => σ (pa σ θ y ⟨⟨m + 1, hm1⟩, i₁⟩)} with hE
  have hEA : E ≤ An (Icc (0 : ℝ) 1) := by
    refine sup_le ?_ ?_
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun _ _ => analyticAt_const)
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun y _ =>
        (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ y))
  have hsep := sep_dense hσ A.hind hg hgc E hEA 1
  obtain ⟨s, hs, hsO⟩ := (hsep.and hO').exists
  refine ⟨scaleRow v₂ s θ, hsO.1, hsO.2, fun c₁ c₂ hrel => ?_⟩
  have hp₁ : ∀ y, pa σ (scaleRow v₂ s θ) y ⟨⟨m + 1, hm1⟩, i₁⟩ = pa σ θ y ⟨⟨m + 1, hm1⟩, i₁⟩ := by
    intro y
    refine pa_congr σ y _ fun k hk => ?_
    rw [scaleRow_apply, ite_eq_right_iff]
    intro ht
    exfalso
    rcases hk with hk | hk
    · rw [ht] at hk
      exact lt_irrefl _ hk
    · rw [ht] at hk
      exact hi (by simpa [hv₂] using hk.symm)
  have hp₂ : ∀ y, pa σ (scaleRow v₂ s θ) y v₂ = s * pa σ θ y v₂ := fun y =>
    pa_scaleRow σ (not_biased_false v₂) s θ y
  have hc₂ : c₂ = 0 := by
    have h := hs (c₁ • fun y => σ (pa σ θ y ⟨⟨m + 1, hm1⟩, i₁⟩))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      (c₂ • fun _ => (1 : ℝ))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (fun y _ => by
        have := hrel y
        rw [hp₁, hp₂] at this
        simpa using this) 0 ⟨le_rfl, zero_le_one⟩
    simpa using h
  refine ⟨?_, hc₂⟩
  obtain ⟨y, hy⟩ := exists_sigma_comp_ne_zero hσ hc
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ _ x).continuousAt) hθ₁
  have := hrel y
  rw [hc₂, zero_mul, add_zero, hp₁] at this
  exact (mul_eq_zero.mp this).resolve_right hy

/-! ### The second observation -/

/-- **Second observation of the case "`R ∉ 𝒯` without biases"**, for a layer `k - 1 = m + 1`
with at least two neurons. Let `(A, B)` be exact at a neuron of the layer `m + 2` of a network
without biases, with `A z = ∑_{e ∈ S} a_e z^e` and `B z = ∑_{e ∈ S} b_e z^e` (Laurent
polynomials). Then `a_n = 0` and `b_n = 0` for all `n < 0`. -/
theorem ExactAt.laurent_neg_eq_zero {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)}
    (hi : i₁ ≠ i₂) {Af Bf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1 + 1, hm⟩, j⟩ Af Bf) (S : Finset ℤ) (a b : ℤ → ℝ)
    (hA : ∀ z, Af z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z, Bf z = ∑ e ∈ S, b e * z ^ e)
    (ha : ∀ e ∉ S, a e = 0) (hb : ∀ e ∉ S, b e = 0) :
    (∀ n < 0, a n = 0) ∧ (∀ n < 0, b n = 0) := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  obtain ⟨O, hO, hOne, J, hJ, hJne, hmem⟩ :=
    hex.coeff_mem_varSp hσs (not_biased_false v) S a b hA hB ha hb
  obtain ⟨θ₀, hθ₀O, hnc, hind12⟩ := exists_indep_act hσ A hd hd0 hm hm1 j hi hO hOne
  set u₀ : ℝ → ℝ := fun x => pa σ θ₀ x v with hu₀
  have hu₀an : AnalyticOnNhd ℝ u₀ univ := fun x _ => analyticAt_pa_input hσ θ₀ v x
  have hu₀ne : ∃ x, u₀ x ≠ 0 := by
    obtain ⟨x, x', hxx⟩ := hnc
    by_contra h
    push Not at h
    exact hxx (by rw [show pa σ θ₀ x v = u₀ x from rfl, h x, show pa σ θ₀ x' v = u₀ x' from rfl,
      h x'])
  -- a neuron `i` of the layer `m + 1` such that `u₀` and `a_i` are independent
  obtain ⟨i, hind⟩ : ∃ i : Fin (d ⟨m + 1, hm1⟩), ∀ c₁ c₂ : ℝ,
      (∀ x, c₁ * u₀ x + c₂ * σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i⟩) = 0) → c₁ = 0 ∧ c₂ = 0 := by
    rcases indep_left_or_right hu₀ne hind12 with h | h
    · exact ⟨i₁, h⟩
    · exact ⟨i₂, h⟩
  set a₁ : ℝ → ℝ := fun x => σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i⟩) with ha₁
  have ha₁an : AnalyticOnNhd ℝ a₁ univ := fun x _ =>
    (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ₀ _ x)
  -- the line `θ₀ + τ e_i` of parameters
  set θτ : ℝ → (layered d False).Param :=
    fun τ => θ₀ + τ • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ) with hθτ
  have hθτc : Continuous θτ := by
    simp only [hθτ]
    fun_prop
  have hI : θτ ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    hθτc.continuousAt.preimage_mem_nhds (by simpa [hθτ] using hO.mem_nhds hθ₀O)
  set T : ℝ[X] := C (tw θ₀ v) + C (θ₀ (obsIdx hm hm1 j i)) * X + C (1 / 2) * X ^ 2 with hT
  have hTe : ∀ τ, T.eval τ = tw (θτ τ) v := by
    intro τ
    rw [hθτ, tw_add_single]
    simp only [hT, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hpa : ∀ τ x, pa σ (θτ τ) x v = u₀ x + τ * a₁ x := fun τ x =>
    pa_add_single hm hm1 j hd θ₀ τ i x
  have hTz : ∀ τ, T.eval τ = 0 → ∀ x, u₀ x + τ * a₁ x = 0 := by
    intro τ h0 x
    rw [hTe] at h0
    have hw : ∀ a, Graph.weight (θτ τ) a v = 0 := by
      have hsum : ∑ a, Graph.weight (θτ τ) a v ^ 2 = 0 := by
        unfold tw at h0
        linarith
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg
        (Graph.weight (θτ τ) a v))).mp hsum a (Finset.mem_univ _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [← hpa]
    unfold pa
    rw [Graph.pre_eq, Graph.bias_of_not_biased _ (not_biased_false _), add_zero]
    exact Finset.sum_eq_zero fun a _ => by rw [hw a, zero_mul]
  have hlow : ∀ τ k, Low (m + 1) k → θτ τ k = θ₀ k := by
    intro τ k hk
    have hk' : k ≠ obsIdx hm hm1 j i := fun he => not_low_obsIdx hm hm1 j i (he ▸ hk)
    simp [hθτ, hk']
  have hpole : ∀ n, (n ≤ 1 → b (n - 2) = 0) ∧ (n < 0 → a n = 0) := by
    intro n
    refine coeff_eq_zero_of_pole (V := sepSpace σ θ₀ ⟨m + 1, hm1⟩)
      (sepSpace_le_An hσ θ₀ _ univ) hu₀an ha₁an hind T hTz hJ hJne hI n (a n) (b (n - 2)) ?_
    intro τ hτ
    obtain ⟨w, hw, hwx⟩ := hmem (θτ τ) hτ n
    refine ⟨w, varSp_le_sepSpace hm hm1 j hσd hd (hlow τ) hw, fun x hx => ?_⟩
    rw [hwx x hx, hpa, ← hTe]
  refine ⟨fun n hn => (hpole n).2 hn, fun n hn => ?_⟩
  have := (hpole (n + 2)).1 (by omega)
  simpa using this

/-! ### `R` is a polynomial of degree at least two -/

/-- **"`R` is a polynomial of degree at least two"** (case "`R ∉ 𝒯` without biases", several
neurons in the layer `k - 1 = m + 1`). Assume `na-eq:R` (`RelData`, `R = -P₂/P₁`), the induction
hypothesis at the neurons of the layer `m + 1`, and that `R` is not exact there in the cleared
form `ExactCl` (the depth `k = m + 2` is the least one at which `R` is exact). Let a function
`R` be exact at a neuron of the layer `m + 2`, in the form `ExactAt` with second component `0`,
let it be the Laurent polynomial `R z = ∑_{e ∈ S} r_e z^e`, and let `R ∉ 𝒯`, that is, `R` is not
a multiple of `z`. Then `r_e = 0` for `e < 0`, and `r_e ≠ 0` for some `e ≥ 2`. -/
theorem ExactAt.laurent_two_le_deg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1)
    (hlaw : ∀ i, NoLawAt False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d))
    (hR : ∀ i, ¬ ExactCl False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) A.P1 (-A.P2))
    (j : Fin (d ⟨m + 1 + 1, hm⟩)) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)} (hi : i₁ ≠ i₂) {Rf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1 + 1, hm⟩, j⟩ Rf (fun _ => 0)) (S : Finset ℤ) (r : ℤ → ℝ)
    (hRf : ∀ z, Rf z = ∑ e ∈ S, r e * z ^ e) (hr : ∀ e ∉ S, r e = 0)
    (hRT : ¬ ∃ c : ℝ, ∀ z, Rf z = c * z) :
    (∀ e < 0, r e = 0) ∧ ∃ e, 2 ≤ e ∧ r e ≠ 0 := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hB : ∀ z : ℝ, (fun _ : ℝ => (0 : ℝ)) z = ∑ e ∈ S, (fun _ : ℤ => (0 : ℝ)) e * z ^ e :=
    fun z => by simp
  have hneg : ∀ e < 0, r e = 0 :=
    (hex.laurent_neg_eq_zero hσ A hd hd0 hm hm1 j hi S r (fun _ => (0 : ℝ)) hRf hB hr
      (fun _ _ => rfl)).1
  refine ⟨hneg, ?_⟩
  by_contra hdeg
  push Not at hdeg
  -- `R = r₀ + r₁ z`
  have hpoly : ∀ z, Rf z = r 0 + r 1 * z := by
    intro z
    rw [hRf z]
    calc ∑ e ∈ S, r e * z ^ e = ∑ e ∈ S ∪ {0, 1}, r e * z ^ e :=
          Finset.sum_subset Finset.subset_union_left (fun e _ he => by simp [hr e he])
      _ = ∑ e ∈ ({0, 1} : Finset ℤ), r e * z ^ e := by
          refine (Finset.sum_subset Finset.subset_union_right fun e _ he => ?_).symm
          have h01 : e ≠ 0 ∧ e ≠ 1 := by simpa using he
          rcases lt_or_ge e 0 with hl | hl
          · simp [hneg e hl]
          · simp [hdeg e (by omega)]
      _ = r 0 + r 1 * z := by
          rw [Finset.sum_pair (by norm_num)]
          simp
  -- subtracting the trivial pair `(r₁ z, 0)` leaves the constant pair `(r₀, 0)`
  obtain ⟨ψ, hψ, hψid⟩ := exactAt_trivial_unbiased (σ := σ) hσd
    (not_biased_false (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d)) (r 1) 0
  have hc := hex.sub_global (A' := fun z => r 1 * z) (B' := fun z => 0 * z) hψ hψid
  have e1 : (fun z => Rf z - r 1 * z) = fun _ => r 0 := funext fun z => by rw [hpoly]; ring
  have e2 : (fun z : ℝ => (fun _ : ℝ => (0 : ℝ)) z - 0 * z) = fun _ => 0 := funext fun z => by
    simp
  rw [e1, e2] at hc
  have h0 := (hc.const_eq_zero_of_layer_succ hσ A hd hd0 hm hm1 hlaw hR j).1
  exact hRT ⟨r 1, fun z => by rw [hpoly, h0, zero_add]⟩

end NonPoly

end ConservationLaws
