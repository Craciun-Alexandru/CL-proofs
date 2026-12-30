/-
Lemma `na-lem:sep` (Separation) of the appendix on the proof of the tangent kernel theorem
(`appendix/proof-details.tex`), in the generality of the paper: `B ⊆ ℝ^N` open and connected,
`g` nonconstant and analytic on `B`, `V` a finite-dimensional space of analytic functions on `B`,
and all scales `s ∈ ℝ` outside a discrete set.

* `powSpace`: the span of the products `g^k v`, `k ≤ D`, `v ∈ V`. It contains `P(s g) v` for
  every polynomial `P` of degree at most `D` and every `s`, and does not depend on `s`.
* `eq_zero_of_mul_eq_zero`: a continuous `u` with `u h = 0` on a connected open set, where `h` is
  analytic and not identically zero there, vanishes.
* `exists_eval_ne_zero`: `P(s g)` is not identically zero on `B` for `P ≠ 0` and `s ≠ 0`.
* `sep_two`: Lemma `an-dil` for the two functions `1, σ`, `σ` not rational.
* `separation_indep`, `separation_ratDeriv`, `separation_rel`: the parts (a), (b), (c), and
  `separation`: the lemma with one common discrete set of exceptional scales.
-/
import ConservationLaws.Appendix.DilGeneral
import ConservationLaws.MainText.RationalAct

namespace ConservationLaws

namespace Appendix

namespace DilSep

open scoped Topology
open Finset Polynomial Filter Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Spaces of products with powers -/

/-- The span of the products `g^k v`, `k ≤ D`, `v ∈ V`. -/
noncomputable def powSpace (g : E → ℝ) (V : Submodule ℝ (E → ℝ)) (D : ℕ) :
    Submodule ℝ (E → ℝ) :=
  ⨆ k : Fin (D + 1), V.map (LinearMap.mulLeft ℝ (g ^ (k : ℕ)))

instance powSpace_finite (g : E → ℝ) (V : Submodule ℝ (E → ℝ)) [Module.Finite ℝ V] (D : ℕ) :
    Module.Finite ℝ (powSpace g V D) := by
  unfold powSpace
  infer_instance

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pow_mul_mem_powSpace {g : E → ℝ} {V : Submodule ℝ (E → ℝ)} {D k : ℕ} (hk : k ≤ D)
    {v : E → ℝ} (hv : v ∈ V) : (fun x => g x ^ k * v x) ∈ powSpace g V D :=
  (le_iSup (fun k : Fin (D + 1) => V.map (LinearMap.mulLeft ℝ (g ^ (k : ℕ)))) ⟨k, by omega⟩)
    ⟨v, hv, rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem eval_mul_mem_powSpace {g : E → ℝ} {V : Submodule ℝ (E → ℝ)} {D : ℕ} (P : ℝ[X])
    (hP : P.natDegree ≤ D) (s : ℝ) {v : E → ℝ} (hv : v ∈ V) :
    (fun x => P.eval (s * g x) * v x) ∈ powSpace g V D := by
  have e : (fun x => P.eval (s * g x) * v x)
      = ∑ k ∈ range (D + 1), (P.coeff k * s ^ k) • (fun x => g x ^ k * v x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (pow_mul_mem_powSpace (by have := mem_range.mp hk; omega) hv)

theorem analyticOnNhd_of_mem_powSpace {B : Set E} {g : E → ℝ} (hg : AnalyticOnNhd ℝ g B)
    {V : Submodule ℝ (E → ℝ)} (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) (D : ℕ) :
    ∀ w ∈ powSpace g V D, AnalyticOnNhd ℝ w B := by
  let A : Submodule ℝ (E → ℝ) :=
    { carrier := {w | AnalyticOnNhd ℝ w B}
      add_mem' := fun hu hv => hu.add hv
      zero_mem' := fun _ _ => analyticAt_const
      smul_mem' := fun c _ hv => (analyticOnNhd_const (v := c)).smul hv }
  have hle : powSpace g V D ≤ A := by
    refine iSup_le fun k => ?_
    rintro _ ⟨v, hv, rfl⟩
    have h1 : AnalyticOnNhd ℝ (g ^ (k : ℕ)) B := AnalyticOnNhd.pow hg _
    exact h1.mul (hV v hv)
  exact fun w hw => hle hw

/-! ### Products with analytic functions -/

/-- A continuous function `u` with `u h = 0` on a connected open set `B`, where `h` is analytic on
`B` and not identically zero, vanishes on `B`. -/
theorem eq_zero_of_mul_eq_zero {B : Set E} (hBo : IsOpen B) (hBc : IsPreconnected B)
    {u h : E → ℝ} (hu : ContinuousOn u B) (hh : AnalyticOnNhd ℝ h B)
    (hne : ∃ x₀ ∈ B, h x₀ ≠ 0) (huh : ∀ x ∈ B, u x * h x = 0) : ∀ x ∈ B, u x = 0 := by
  intro x hx
  by_contra hux
  obtain ⟨x₀, hx₀, hhx₀⟩ := hne
  have hev : ∀ᶠ y in 𝓝 x, u y ≠ 0 :=
    ((hu.continuousAt (hBo.mem_nhds hx)).eventually_ne hux)
  have hz : h =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev, hBo.mem_nhds hx] with y hy hyB
    exact (mul_eq_zero.mp (huh y hyB)).resolve_left hy
  exact hhx₀ (hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBc hx hz hx₀)

omit [NormedSpace ℝ E] in
/-- `P(s g)` is not identically zero on `B` if `P ≠ 0`, `s ≠ 0` and `g` is continuous and not
constant on the connected set `B`. -/
theorem exists_eval_ne_zero {B : Set E} (hBc : IsPreconnected B) {g : E → ℝ}
    (hg : ContinuousOn g B) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) {P : ℝ[X]} (hP : P ≠ 0)
    {s : ℝ} (hs : s ≠ 0) : ∃ x ∈ B, P.eval (s * g x) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, -⟩ : ∃ x ∈ B, g x ≠ 0 := by
    by_contra h
    push Not at h
    exact hgc ⟨0, h⟩
  obtain ⟨x₂, hx₂, h12⟩ : ∃ x ∈ B, g x ≠ g x₁ := by
    by_contra h
    push Not at h
    exact hgc ⟨g x₁, h⟩
  let T : Set ℝ := (P.roots.toFinset : Set ℝ)
  have hT : T.Finite := Finset.finite_toSet _
  have himg : IsPreconnected ((fun x => s * g x) '' B) :=
    hBc.image _ (continuousOn_const.mul hg)
  have hsub : (fun x => s * g x) '' B ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [T, Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).mpr (hcon x hx)
  have hne : s * g x₁ ≠ s * g x₂ := fun h => h12 (mul_left_cancel₀ hs h).symm
  have ha := Set.mem_image_of_mem (fun x => s * g x) hx₁
  have hb := Set.mem_image_of_mem (fun x => s * g x) hx₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hT.not_infinite ((Set.Icc_infinite hlt).mono ((himg.Icc_subset ha hb).trans hsub))
  · exact hT.not_infinite ((Set.Icc_infinite hlt).mono ((himg.Icc_subset hb ha).trans hsub))

/-- A polynomial identity which holds off the zeros of a nonzero polynomial `H` holds
everywhere, for continuous data. -/
theorem eq_zero_of_eval_ne_zero {u : ℝ → ℝ} (hu : Continuous u) {H : ℝ[X]} (hH : H ≠ 0)
    (h : ∀ z, H.eval z ≠ 0 → u z = 0) : ∀ z, u z = 0 := by
  have hne : ∃ z ∈ (Set.univ : Set ℝ), H.eval z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hH (Polynomial.funext fun z => by simpa using hc z (Set.mem_univ z))
  intro z
  refine eq_zero_of_mul_eq_zero isOpen_univ isPreconnected_univ hu.continuousOn
    (AnalyticOnNhd.eval_polynomial H) hne (fun z _ => ?_) z (Set.mem_univ z)
  by_cases hz : H.eval z = 0
  · rw [hz, mul_zero]
  · rw [h z hz, zero_mul]

/-! ### The lemma -/

variable {σ : ℝ → ℝ} {B : Set E} {g : E → ℝ} {V : Submodule ℝ (E → ℝ)} [Module.Finite ℝ V]

/-- `1, σ` are linearly independent over `ℝ(z)` if `σ` is not rational. -/
theorem indep_one_of_not_rational (hrat : ¬ MainText.IsRationalFun σ) :
    ∀ P : Fin 2 → ℝ[X], (∀ z ∈ (Set.univ : Set ℝ),
      ∑ i, (P i).eval z * (![fun _ => (1 : ℝ), σ] : Fin 2 → ℝ → ℝ) i z = 0) → P = 0 := by
  intro P hP
  have hP' : ∀ z, (P 0).eval z + (P 1).eval z * σ z = 0 := fun z => by
    simpa [Fin.sum_univ_two] using hP z (Set.mem_univ z)
  have h1 : P 1 = 0 := by
    by_contra h1
    refine hrat ⟨-P 0, P 1, h1, fun z hz => ?_⟩
    rw [eval_neg, eq_div_iff hz]
    linear_combination hP' z
  have h0 : P 0 = 0 := Polynomial.funext fun z => by simpa [h1] using hP' z
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Lemma `an-dil` for the two functions `1, σ`, `σ` analytic and not rational. -/
theorem sep_two (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : ¬ MainText.IsRationalFun σ)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (W : Submodule ℝ (E → ℝ)) [Module.Finite ℝ W]
    (hW : ∀ w ∈ W, AnalyticOnNhd ℝ w B) :
    ∀ᶠ s in codiscrete ℝ, ∀ A ∈ W, ∀ C ∈ W, (∀ x ∈ B, A x * σ (s * g x) + C x = 0) →
      ∀ x ∈ B, A x = 0 ∧ C x = 0 := by
  have hf : ∀ i, AnalyticOnNhd ℝ ((![fun _ => (1 : ℝ), σ] : Fin 2 → ℝ → ℝ) i) Set.univ := by
    intro i
    fin_cases i
    · exact analyticOnNhd_const
    · exact hσ
  have h := DilGeneral.dilation (J := Set.univ) (I := Set.univ) (V := W) isPreconnected_univ
    (Set.mem_univ _) hf (indep_one_of_not_rational hrat) hBo hBc hg hgc hW isOpen_univ
    isPreconnected_univ (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _)
  filter_upwards [h] with s hs A hA C hC hrel x hx
  have h2 := hs ![C, A] (fun i => by fin_cases i <;> simpa) (fun x hx => by
    simpa [Fin.sum_univ_two, add_comm] using hrel x hx)
  exact ⟨by simpa using h2 1 x hx, by simpa using h2 0 x hx⟩

/-- **Lemma `na-lem:sep` (a).** Let `σ` be real-analytic on `ℝ` and let `B`, `g`, `V` be as in
Lemma `an-dil`. If `1, σ, σ'` are linearly independent over `ℝ(z)`, then for all `s ∈ ℝ` outside a
discrete set a relation `α σ(s g) + β σ'(s g) + η = 0` on `B` with `α, β, η ∈ V` implies
`α = β = η = 0` on `B`. -/
theorem separation_indep (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : ∀ P₀ P₁ P₂ : ℝ[X],
      (∀ z, P₀.eval z + P₁.eval z * σ z + P₂.eval z * deriv σ z = 0) →
        P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) :
    ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      ∀ x ∈ B, α x = 0 ∧ β x = 0 ∧ η x = 0 := by
  let f : Fin 3 → ℝ → ℝ := ![fun _ => 1, σ, deriv σ]
  have hf : ∀ i, AnalyticOnNhd ℝ (f i) Set.univ := by
    intro i
    fin_cases i
    · exact analyticOnNhd_const
    · exact hσ
    · exact fun z _ => (hσ z (Set.mem_univ z)).deriv
  have hfi : ∀ P : Fin 3 → ℝ[X], (∀ z ∈ (Set.univ : Set ℝ), ∑ i, (P i).eval z * f i z = 0) →
      P = 0 := by
    intro P hP
    obtain ⟨h0, h1, h2⟩ := hind (P 0) (P 1) (P 2) (fun z => by
      simpa [Fin.sum_univ_three, f] using hP z (Set.mem_univ z))
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h := DilGeneral.dilation (J := Set.univ) (I := Set.univ) (V := V) isPreconnected_univ
    (Set.mem_univ _) hf hfi hBo hBc hg hgc hV isOpen_univ isPreconnected_univ (Set.mem_univ _)
    (fun _ _ _ _ => Set.mem_univ _)
  filter_upwards [h] with s hs α hα β hβ η hη hrel x hx
  have h2 := hs ![η, α, β] (fun i => by fin_cases i <;> simpa) (fun x hx => by
    have h3 := hrel x hx
    simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
    linarith)
  exact ⟨by simpa using h2 1 x hx, by simpa using h2 2 x hx, by simpa using h2 0 x hx⟩

/-- The scales `s ≠ 0` form a codiscrete set. -/
theorem eventually_ne_zero : ∀ᶠ s in codiscrete ℝ, s ≠ 0 :=
  (Set.finite_singleton (0 : ℝ)).compl_mem_codiscrete

/-- **Lemma `na-lem:sep` (b).** Let `σ` be real-analytic on `ℝ` and not rational, and let `B`,
`g`, `V` be as in Lemma `an-dil`. If `σ'` is rational, then for all `s ∈ ℝ` outside a discrete set
a relation `α σ(s g) + β σ'(s g) + η = 0` on `B` with `α, β, η ∈ V` implies `α = 0` on `B`. -/
theorem separation_ratDeriv (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hrat : ¬ MainText.IsRationalFun σ) (hd : MainText.IsRationalFun (deriv σ))
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) :
    ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      ∀ x ∈ B, α x = 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hd
  have hcd : Continuous (deriv σ) :=
    continuous_iff_continuousAt.mpr fun z => (hσ z (Set.mem_univ z)).deriv.continuousAt
  have hid : ∀ z, Q.eval z * deriv σ z - P.eval z = 0 :=
    eq_zero_of_eval_ne_zero ((Q.continuous.mul hcd).sub P.continuous) hQ fun z hz => by
      rw [hPQ z hz, mul_div_cancel₀ _ hz, sub_self]
  set D := max P.natDegree Q.natDegree
  filter_upwards [eventually_ne_zero, sep_two hσ hrat hBo hBc hg hgc (powSpace g V D)
    (analyticOnNhd_of_mem_powSpace hg hV D)] with s hs0 hs α hα β hβ η hη hrel
  have hA := eval_mul_mem_powSpace (g := g) (D := D) Q (le_max_right _ _) s hα
  have hC : (fun x => P.eval (s * g x) * β x + Q.eval (s * g x) * η x) ∈ powSpace g V D :=
    Submodule.add_mem _ (eval_mul_mem_powSpace (g := g) (D := D) P (le_max_left _ _) s hβ)
      (eval_mul_mem_powSpace (g := g) (D := D) Q (le_max_right _ _) s hη)
  have h := hs _ hA _ hC (fun x hx => by
    have h1 := hrel x hx
    have h2 := hid (s * g x)
    linear_combination Q.eval (s * g x) * h1 - β x * h2)
  have hgcont : ContinuousOn g B := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  refine eq_zero_of_mul_eq_zero hBo hBc (fun x hx => (hV α hα x hx).continuousAt.continuousWithinAt)
    (fun x hx => (AnalyticOnNhd.eval_polynomial Q _ (Set.mem_univ _)).comp
      (analyticAt_const.mul (hg x hx)))
    (exists_eval_ne_zero hBc hgcont hgc hQ hs0) (fun x hx => ?_)
  rw [mul_comm]
  exact (h x hx).1

/-- **Lemma `na-lem:sep` (c).** Let `σ` be real-analytic on `ℝ` and not rational, and let `B`,
`g`, `V` be as in Lemma `an-dil`. Suppose that `R σ' = σ - Q` (equation `na-eq:R`) with rational
functions `R = R₁/R₂ ≠ 0` and `Q = Q₁/Q₂`, at every `z` where both are defined. Then for all
`s ∈ ℝ` outside a discrete set a relation `α σ(s g) + β σ'(s g) + η = 0` on `B` with
`α, β, η ∈ V` implies `β = -α R(s g)` and `η = -α Q(s g)` on `B`, at every point where `R(s g)`,
respectively `Q(s g)`, is defined. -/
theorem separation_rel (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : ¬ MainText.IsRationalFun σ)
    {R₁ R₂ Q₁ Q₂ : ℝ[X]} (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hR : ∀ z, R₂.eval z ≠ 0 → Q₂.eval z ≠ 0 →
      R₁.eval z / R₂.eval z * deriv σ z = σ z - Q₁.eval z / Q₂.eval z)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) :
    ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      (∀ x ∈ B, R₂.eval (s * g x) ≠ 0 →
        β x = -α x * (R₁.eval (s * g x) / R₂.eval (s * g x))) ∧
      (∀ x ∈ B, Q₂.eval (s * g x) ≠ 0 →
        η x = -α x * (Q₁.eval (s * g x) / Q₂.eval (s * g x))) := by
  have hcd : Continuous (deriv σ) :=
    continuous_iff_continuousAt.mpr fun z => (hσ z (Set.mem_univ z)).deriv.continuousAt
  have hcσ : Continuous σ :=
    continuous_iff_continuousAt.mpr fun z => (hσ z (Set.mem_univ z)).continuousAt
  -- the relation with the denominators cleared: `Q₂R₁ σ' = R₂Q₂ σ - R₂Q₁`
  have hid : ∀ z, (Q₂ * R₁).eval z * deriv σ z - ((R₂ * Q₂).eval z * σ z - (R₂ * Q₁).eval z)
      = 0 := by
    refine eq_zero_of_eval_ne_zero (by fun_prop) (mul_ne_zero hR₂ hQ₂) fun z hz => ?_
    rw [eval_mul] at hz
    have hr := mul_ne_zero_iff.mp hz
    have h1 := hR z hr.1 hr.2
    have e1 : R₁.eval z / R₂.eval z * R₂.eval z = R₁.eval z := div_mul_cancel₀ _ hr.1
    have e2 : Q₁.eval z / Q₂.eval z * Q₂.eval z = Q₁.eval z := div_mul_cancel₀ _ hr.2
    simp only [eval_mul]
    linear_combination (R₂.eval z * Q₂.eval z) * h1 - Q₂.eval z * deriv σ z * e1
      - R₂.eval z * e2
  set D := max (Q₂ * R₁).natDegree (max (R₂ * Q₂).natDegree (R₂ * Q₁).natDegree)
  have hD1 : (Q₂ * R₁).natDegree ≤ D := le_max_left _ _
  have hD2 : (R₂ * Q₂).natDegree ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD3 : (R₂ * Q₁).natDegree ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hgcont : ContinuousOn g B := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcomp : ∀ (P : ℝ[X]) (s : ℝ), AnalyticOnNhd ℝ (fun x => P.eval (s * g x)) B :=
    fun P s x hx => (AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)).comp
      (analyticAt_const.mul (hg x hx))
  have hcont : ∀ v ∈ V, ContinuousOn v B :=
    fun v hv x hx => (hV v hv x hx).continuousAt.continuousWithinAt
  filter_upwards [eventually_ne_zero, sep_two hσ hrat hBo hBc hg hgc (powSpace g V D)
    (analyticOnNhd_of_mem_powSpace hg hV D)] with s hs0 hs α hα β hβ η hη hrel
  have hA : (fun x => (Q₂ * R₁).eval (s * g x) * α x + (R₂ * Q₂).eval (s * g x) * β x)
      ∈ powSpace g V D :=
    Submodule.add_mem _ (eval_mul_mem_powSpace _ hD1 s hα) (eval_mul_mem_powSpace _ hD2 s hβ)
  have hC : (fun x => (Q₂ * R₁).eval (s * g x) * η x - (R₂ * Q₁).eval (s * g x) * β x)
      ∈ powSpace g V D :=
    Submodule.sub_mem _ (eval_mul_mem_powSpace _ hD1 s hη) (eval_mul_mem_powSpace _ hD3 s hβ)
  have h := hs _ hA _ hC (fun x hx => by
    have h1 := hrel x hx
    have h2 := hid (s * g x)
    linear_combination (Q₂ * R₁).eval (s * g x) * h1 - β x * h2)
  -- `Q₂(s g) (α R₁(s g) + β R₂(s g)) = 0`, hence `α R₁(s g) + β R₂(s g) = 0`
  have hαβ : ∀ x ∈ B, α x * R₁.eval (s * g x) + β x * R₂.eval (s * g x) = 0 := by
    refine eq_zero_of_mul_eq_zero hBo hBc
      (((hcont α hα).mul (hcomp R₁ s).continuousOn).add ((hcont β hβ).mul
        (hcomp R₂ s).continuousOn)) (hcomp Q₂ s) (exists_eval_ne_zero hBc hgcont hgc hQ₂ hs0)
      fun x hx => ?_
    have h1 := (h x hx).1
    simp only [eval_mul] at h1
    linear_combination h1
  -- `R₁(s g) (η Q₂(s g) + α Q₁(s g)) = 0`, hence `η Q₂(s g) + α Q₁(s g) = 0`
  have hηα : ∀ x ∈ B, η x * Q₂.eval (s * g x) + α x * Q₁.eval (s * g x) = 0 := by
    refine eq_zero_of_mul_eq_zero hBo hBc
      (((hcont η hη).mul (hcomp Q₂ s).continuousOn).add ((hcont α hα).mul
        (hcomp Q₁ s).continuousOn)) (hcomp R₁ s) (exists_eval_ne_zero hBc hgcont hgc hR₁ hs0)
      fun x hx => ?_
    have h1 := (h x hx).2
    have h2 := hαβ x hx
    simp only [eval_mul] at h1
    linear_combination h1 + Q₁.eval (s * g x) * h2
  refine ⟨fun x hx hx2 => ?_, fun x hx hx2 => ?_⟩
  · field_simp
    linear_combination hαβ x hx
  · field_simp
    linear_combination hηα x hx

/-- **Lemma `na-lem:sep` (Separation).** Let `σ` be real-analytic on `ℝ` and not rational, and let
`B`, `g`, `V` be as in Lemma `an-dil`. Then, for all `s ∈ ℝ` outside a discrete set, a relation
`α σ(s g) + β σ'(s g) + η = 0` on `B` with `α, β, η ∈ V` has the following consequences.
(a) If `1, σ, σ'` are linearly independent over `ℝ(z)`, then `α = β = η = 0`.
(b) If `σ'` is rational, then `α = 0`.
(c) In case `na-eq:R`, with `R = R₁/R₂` and `Q = Q₁/Q₂`, `β = -α R(s g)` and `η = -α Q(s g)`
where these are defined. -/
theorem separation (hσ : AnalyticOnNhd ℝ σ Set.univ) (hrat : ¬ MainText.IsRationalFun σ)
    (R₁ R₂ Q₁ Q₂ : ℝ[X])
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B) :
    ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      ((∀ P₀ P₁ P₂ : ℝ[X],
          (∀ z, P₀.eval z + P₁.eval z * σ z + P₂.eval z * deriv σ z = 0) →
            P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0) →
        ∀ x ∈ B, α x = 0 ∧ β x = 0 ∧ η x = 0) ∧
      (MainText.IsRationalFun (deriv σ) → ∀ x ∈ B, α x = 0) ∧
      (R₁ ≠ 0 → R₂ ≠ 0 → Q₂ ≠ 0 →
        (∀ z, R₂.eval z ≠ 0 → Q₂.eval z ≠ 0 →
          R₁.eval z / R₂.eval z * deriv σ z = σ z - Q₁.eval z / Q₂.eval z) →
        (∀ x ∈ B, R₂.eval (s * g x) ≠ 0 →
          β x = -α x * (R₁.eval (s * g x) / R₂.eval (s * g x))) ∧
        (∀ x ∈ B, Q₂.eval (s * g x) ≠ 0 →
          η x = -α x * (Q₁.eval (s * g x) / Q₂.eval (s * g x)))) := by
  classical
  have ha : ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      ((∀ P₀ P₁ P₂ : ℝ[X],
          (∀ z, P₀.eval z + P₁.eval z * σ z + P₂.eval z * deriv σ z = 0) →
            P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0) →
        ∀ x ∈ B, α x = 0 ∧ β x = 0 ∧ η x = 0) := by
    by_cases hind : ∀ P₀ P₁ P₂ : ℝ[X],
        (∀ z, P₀.eval z + P₁.eval z * σ z + P₂.eval z * deriv σ z = 0) →
          P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0
    · filter_upwards [separation_indep hσ hind hBo hBc hg hgc hV] with s hs α hα β hβ η hη hr _
      exact hs α hα β hβ η hη hr
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ h => absurd h hind
  have hb : ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      (MainText.IsRationalFun (deriv σ) → ∀ x ∈ B, α x = 0) := by
    by_cases hd : MainText.IsRationalFun (deriv σ)
    · filter_upwards [separation_ratDeriv hσ hrat hd hBo hBc hg hgc hV]
        with s hs α hα β hβ η hη hr _
      exact hs α hα β hβ η hη hr
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ h => absurd h hd
  have hc : ∀ᶠ s in codiscrete ℝ, ∀ α ∈ V, ∀ β ∈ V, ∀ η ∈ V,
      (∀ x ∈ B, α x * σ (s * g x) + β x * deriv σ (s * g x) + η x = 0) →
      (R₁ ≠ 0 → R₂ ≠ 0 → Q₂ ≠ 0 →
        (∀ z, R₂.eval z ≠ 0 → Q₂.eval z ≠ 0 →
          R₁.eval z / R₂.eval z * deriv σ z = σ z - Q₁.eval z / Q₂.eval z) →
        (∀ x ∈ B, R₂.eval (s * g x) ≠ 0 →
          β x = -α x * (R₁.eval (s * g x) / R₂.eval (s * g x))) ∧
        (∀ x ∈ B, Q₂.eval (s * g x) ≠ 0 →
          η x = -α x * (Q₁.eval (s * g x) / Q₂.eval (s * g x)))) := by
    by_cases hR : R₁ ≠ 0 ∧ R₂ ≠ 0 ∧ Q₂ ≠ 0 ∧ ∀ z, R₂.eval z ≠ 0 → Q₂.eval z ≠ 0 →
        R₁.eval z / R₂.eval z * deriv σ z = σ z - Q₁.eval z / Q₂.eval z
    · filter_upwards [separation_rel hσ hrat hR.1 hR.2.1 hR.2.2.1 hR.2.2.2 hBo hBc hg hgc hV]
        with s hs α hα β hβ η hη hr _ _ _ _
      exact hs α hα β hβ η hη hr
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hR
  filter_upwards [ha, hb, hc] with s hsa hsb hsc α hα β hβ η hη hr
  exact ⟨hsa α hα β hβ η hη hr, hsb α hα β hβ η hη hr, hsc α hα β hβ η hη hr⟩

end DilSep

end Appendix

end ConservationLaws
