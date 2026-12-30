/-
Theorem `app-thm:kernel` (c) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`): for
`σ = c_± |z - z₀|^r` of class (P) (`powerAbout cp cm z₀ r`) with `r > 0` not an integer, on a
network on a directed acyclic graph in which every hidden neuron carries a bias, or `z₀ = 0` and
every hidden neuron without a bias has two distinct antecedents,
`N(θ) = span{ζ_v(θ) : v hidden}` (`(p, q, r) = (1, -z₀, r)`) on a dense open subset
`Graph.powerGood` of the set `U` (`Graph.powerU`).

* `Graph.sepAtPow_of_abs`, `Graph.eventually_sepAtPow`: the paragraph "Separation" in case
  (c). On the side `s (u - z₀) > 0` of `z₀` we have `σ(u) = c_s |u - z₀|^r` and
  `(u - z₀) σ'(u) = r σ(u)`, so the relation `ẇ σ(u) + y σ'(u) + z = 0` becomes
  `(ẇ (u - z₀) + r y) |u - z₀|^{r - 1} = -(s / c_s) z`, and Lemma `an-dil` for the functions
  `1, (1 + z)^{r - 1}` (`Dilation.sepRow_power_abs`) applies to the row `ϱ + s ϱ'`.
* `Graph.sinCurve`, `Graph.curveIndep_sinCurve`: a bounded analytic curve of inputs around `x₀`
  on which the constants and the input coordinates are independent.
* `Graph.exists_box_powerU`: the paragraph "The domain": a ball `Ω` around `θ₀ ∈ U` and a ball
  `B` around `x₀` such that the hidden pre-activations stay on their sides of `z₀`.
* `Graph.exists_curve_span_zeta_power`: the induction over the hidden neurons; a biased neuron
  is moved along its bias, a neuron without a bias along the weight of an edge from an
  antecedent whose activation is not proportional to that of another antecedent.
* `Graph.exists_near_kernel_eq_span_zeta_power`: near every point of `U` there is a parameter
  in `U` with `N(θ) = span{ζ_v(θ)}`.
* `Graph.isOpen_kernel_eq_span_zeta_power`, `Graph.kernel_eq_span_zeta_power`,
  `Graph.kernel_eq_span_zeta_power_of_case`: the parameters of `U` with `N(θ) = span{ζ_v(θ)}`
  form an open subset of `U` which is dense in `U`.
* `Graph.exists_analytic_powerGood`: every point of `U` has a connected neighbourhood in `U`
  on which `N(θ) = span{ζ_v(θ)}` holds outside of the zero set of a real-analytic function that
  does not vanish identically there.

The paper states the result for almost every `θ ∈ U`. Here the exceptional set is shown to be
closed and nowhere dense in `U`, and locally contained in the zero set of a real-analytic
function `≢ 0`. That it is a null set is proved in `Kernel/PowerNull.lean`.
-/
import ConservationLaws.Kernel.PowerDescent

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Graph

open scoped Topology Classical
open Finset Filter Polynomial

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The sides of `z₀` -/

/-- `(s, c_s)` is a side of `z₀`: `s = 1` with `c_s = c₊`, or `s = -1` with `c_s = c₋`. -/
def IsSide (cp cm s cs : ℝ) : Prop := (s = 1 ∧ cs = cp) ∨ (s = -1 ∧ cs = cm)

section Side

variable {cp cm z0 r s cs z : ℝ}

theorem IsSide.mul_self (h : IsSide cp cm s cs) : s * s = 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem IsSide.sub_eq (h : IsSide cp cm s cs) (hz : 0 < s * (z - z0)) :
    z - z0 = s * |z - z0| := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

theorem IsSide.powerAbout_eq (h : IsSide cp cm s cs) (hz : 0 < s * (z - z0)) :
    powerAbout cp cm z0 r z = cs * |z - z0| ^ r := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [powerAbout_of_le (by linarith), abs_of_pos (by linarith)]
  · rw [powerAbout_of_lt (by linarith), abs_of_neg (by linarith), neg_sub]

/-- **The relation on one side of `z₀`.** If `0 < s (u - z₀)` and `ẇ σ(u) + y σ'(u) + z = 0`,
then `(ẇ (u - z₀) + r y) |u - z₀|^{r - 1} = -(s / c_s) z`. -/
theorem IsSide.rel (h : IsSide cp cm s cs) (hcs : cs ≠ 0) (hr0 : 0 < r) {u β y w : ℝ}
    (hu : 0 < s * (u - z0))
    (hrel : β * powerAbout cp cm z0 r u + y * deriv (powerAbout cp cm z0 r) u + w = 0) :
    (β * (u - z0) + r * y) * |u - z0| ^ (r - 1) = -(s / cs) * w ∧
      (β * (u - z0) + r * y = 0 → w = 0) := by
  have hne : u ≠ z0 := fun e => by rw [e, sub_self, mul_zero] at hu; exact lt_irrefl _ hu
  have habs : 0 < |u - z0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hH := (propertyH_powerAbout cp cm z0 hr0).eqn u (analyticAt_powerAbout hne).differentiableAt
  have hσ := h.powerAbout_eq (r := r) hu
  have hsub := h.sub_eq hu
  have hss := h.mul_self
  have hpow : |u - z0| ^ r = |u - z0| ^ (r - 1) * |u - z0| := by
    rw [Real.rpow_sub_one habs.ne']
    field_simp
  -- `σ(u) (ẇ (u - z₀) + r y) = -(u - z₀) w`
  have key : powerAbout cp cm z0 r u * (β * (u - z0) + r * y) = -((u - z0) * w) := by
    linear_combination (u - z0) * hrel - y * hH
  refine ⟨?_, fun h0 => ?_⟩
  · have key2 : |u - z0| * (cs * ((β * (u - z0) + r * y) * |u - z0| ^ (r - 1)) + s * w) = 0 := by
      rw [hσ, hpow] at key
      linear_combination key - w * hsub
    have h2 := (mul_eq_zero.mp key2).resolve_left habs.ne'
    field_simp
    linear_combination h2
  · rw [h0, mul_zero] at key
    have : (u - z0) * w = 0 := by linear_combination key
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end Side

/-! ### The separation step of case (c) -/

/-- The pre-activation of `a` for any row of `a` lies in `varSpace a (κ a)`, which depends only
on the rows of the vertices before `a`. -/
theorem pre_mem_varSpace_of_rowsAgree (σ : ℝ → ℝ) {θ θ' : G.Param} (c : ℝ → G.Input → ℝ)
    {κ : V → ℕ} (hκ : G.IsTopNumbering κ) {a : V} (h : G.RowsAgree κ θ θ' (κ a)) :
    (fun ξ => G.pre σ θ' (c ξ) a) ∈ G.varSpace σ θ c κ a (κ a) := by
  have e : (fun ξ => G.pre σ θ' (c ξ) a) = (fun _ => bias θ' a) + ∑ b,
      (if G.adj b a then weight θ' b a • (fun ξ => G.act σ θ (c ξ) b) else 0) := by
    funext ξ
    rw [pre_eq_sum_ite, add_comm]
    simp only [Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : G.adj b a
    · simp only [hb, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
      rw [h.act_eq hκ σ _ (hκ.2 b a hb)]
    · simp only [hb, ↓reduceIte, Pi.zero_apply]
  rw [e]
  refine Submodule.add_mem _ (const_mem_varSpace σ θ c κ a _ _)
    (Submodule.sum_mem _ fun b _ => ?_)
  split_ifs with hb
  · exact Submodule.smul_mem _ _ (act_mem_varSpace σ θ c κ hb (hκ.2 b a hb))
  · exact Submodule.zero_mem _

section Step

variable {cp cm z0 r : ℝ}

theorem differentiableAt_powerAbout_of_notMem {z : ℝ} (hz : z ∉ ({z0} : Set ℝ)) :
    DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
  (analyticAt_powerAbout (Set.mem_singleton_iff.not.mp hz)).differentiableAt

theorem analyticAt_powerAbout_of_notMem {z : ℝ} (hz : z ∉ ({z0} : Set ℝ)) :
    AnalyticAt ℝ (powerAbout cp cm z0 r) z :=
  analyticAt_powerAbout (Set.mem_singleton_iff.not.mp hz)

/-- **The separation conclusion of case (c) for one row.** Let `θ'` agree with `θ` before `a`,
let the pre-activation `u_a` of `θ'` lie on the side `s` of `z₀` on `I`, and let `E` contain the
spaces `sepSpace a t`. If `η |u_a - z₀|^{r - 1} ∈ E` with `η ∈ E` forces `η = 0` on `I`, then
the separation conclusion of case (c) holds at every edge `a → t` at `θ'`. -/
theorem sepAtPow_of_abs (hr0 : 0 < r) {θ θ' : G.Param} {c : ℝ → G.Input → ℝ} {κ : V → ℕ}
    (hκ : G.IsTopNumbering κ) {a : V} (hagree : G.RowsAgree κ θ θ' (κ a))
    (hadm : ∀ ξ, c ξ ∈ G.admissible (powerAbout cp cm z0 r) {z0} θ)
    (hadm' : ∀ ξ, c ξ ∈ G.admissible (powerAbout cp cm z0 r) {z0} θ')
    {I : Set ℝ} {s cs : ℝ} (hs : IsSide cp cm s cs) (hcs : cs ≠ 0)
    (hside : ∀ ξ ∈ I, 0 < s * (G.pre (powerAbout cp cm z0 r) θ' (c ξ) a - z0))
    (E : Submodule ℝ (ℝ → ℝ))
    (hE : ∀ t, G.adj a t → G.sepSpace (powerAbout cp cm z0 r) θ c κ a t ≤ E)
    (hsep : ∀ η ∈ E, (∃ w ∈ E, ∀ ξ ∈ I,
      η ξ * |G.pre (powerAbout cp cm z0 r) θ' (c ξ) a - z0| ^ (r - 1) = w ξ) →
        ∀ ξ ∈ I, η ξ = 0)
    (t : V) (hat : G.adj a t) : G.SepAtPow (powerAbout cp cm z0 r) θ' c κ I z0 r a t := by
  set σ := powerAbout cp cm z0 r with hσdef
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z hz => differentiableAt_powerAbout_of_notMem hz
  have hS := hagree.sepSpace_eq_of_admissible hK hκ (t := t) hadm hadm'
  intro β y hy z hz hrel
  rw [← hS] at hy hz
  have hpre : (fun ξ => G.pre σ θ' (c ξ) a) ∈ E :=
    hE t hat (Submodule.mem_sup_right (pre_mem_varSpace_of_rowsAgree σ c hκ hagree))
  have h1 : (fun _ : ℝ => (1 : ℝ)) ∈ E :=
    hE t hat (Submodule.mem_sup_left (const_mem_varSpace σ θ c κ t _ 1))
  have hη : (fun ξ => β * (G.pre σ θ' (c ξ) a - z0) + r * y ξ) ∈ E := by
    have e : (fun ξ => β * (G.pre σ θ' (c ξ) a - z0) + r * y ξ)
        = β • (fun ξ => G.pre σ θ' (c ξ) a) + (-(β * z0)) • (fun _ : ℝ => (1 : ℝ)) + r • y := by
      funext ξ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hpre)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ (hE t hat hy))
  have hw : (fun ξ => -(s / cs) * z ξ) ∈ E := Submodule.smul_mem _ (-(s / cs)) (hE t hat hz)
  have hrel' := fun ξ hξ => hs.rel hcs hr0 (hside ξ hξ) (hrel ξ hξ)
  have h0 := hsep _ hη ⟨_, hw, fun ξ hξ => (hrel' ξ hξ).1⟩
  exact ⟨fun ξ hξ => (hrel' ξ hξ).2 (h0 ξ hξ), h0⟩

/-- **The paragraph "Separation" in case (c)** for the row of the hidden neuron `a`. Let the
row of `a` be moved in the direction `ρ`, so that `u_a` becomes `u_a + s u'`, with `u'/(u_a - z₀)`
not constant on `[0, 1]`. For all `s ≠ 0` near `0`: if the new pre-activation of `a` lies on a
side of `z₀` on `[0, 1]`, the curve stays admissible and the rows before `a` do not change, then
the separation conclusion of case (c) holds at every edge `a → t`. -/
theorem eventually_sepAtPow (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n) {θ : G.Param}
    {c : ℝ → G.Input → ℝ} (hc : ∀ i ξ, AnalyticAt ℝ (fun ξ => c ξ i) ξ) {κ : V → ℕ}
    (hκ : G.IsTopNumbering κ) (hadm : ∀ ξ, c ξ ∈ G.admissible (powerAbout cp cm z0 r) {z0} θ)
    {a : V} {ρ : G.Param} {u' : ℝ → ℝ} (hu' : u' ∈ Dilation.An (Set.Icc 0 1))
    (hpre : ∀ (s : ℝ) ξ, G.pre (powerAbout cp cm z0 r) (θ + s • ρ) (c ξ) a
      = G.pre (powerAbout cp cm z0 r) θ (c ξ) a + s * u' ξ)
    (hu0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, G.pre (powerAbout cp cm z0 r) θ (c ξ) a ≠ z0)
    (hgc : ¬ ∃ C : ℝ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      u' ξ / (G.pre (powerAbout cp cm z0 r) θ (c ξ) a - z0) = C) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ sd cs : ℝ, IsSide cp cm sd cs → cs ≠ 0 →
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        0 < sd * (G.pre (powerAbout cp cm z0 r) (θ + s • ρ) (c ξ) a - z0)) →
      (∀ ξ, c ξ ∈ G.admissible (powerAbout cp cm z0 r) {z0} (θ + s • ρ)) →
      G.RowsAgree κ θ (θ + s • ρ) (κ a) → ∀ t, G.adj a t →
        G.SepAtPow (powerAbout cp cm z0 r) (θ + s • ρ) c κ (Set.Icc 0 1) z0 r a t := by
  set σ := powerAbout cp cm z0 r with hσdef
  have hKa : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z :=
    fun z hz => analyticAt_powerAbout_of_notMem hz
  set E : Submodule ℝ (ℝ → ℝ) :=
    ⨆ t : V, if G.adj a t then G.sepSpace σ θ c κ a t else ⊥ with hE
  have hEfg : E.FG := by
    refine Submodule.fg_iSup _ fun t => ?_
    split_ifs
    · exact Module.Finite.iff_fg.mp inferInstance
    · exact Submodule.fg_bot
  have : Module.Finite ℝ E := Module.Finite.iff_fg.mpr hEfg
  have hEAn : E ≤ Dilation.An (Set.Icc 0 1) := by
    refine iSup_le fun t => ?_
    split_ifs
    · exact sepSpace_le_An_of_admissible hKa hc hadm κ a t _
    · exact bot_le
  have hEle : ∀ t, G.adj a t → G.sepSpace σ θ c κ a t ≤ E := fun t ht =>
    le_trans (by simp only [ht, ↓reduceIte, le_refl]) (le_iSup _ t)
  have hu : (fun ξ => G.pre σ θ (c ξ) a - z0) ∈ Dilation.An (Set.Icc 0 1) := fun ξ _ =>
    (analyticAt_curve_pre_of_admissible hKa hc hadm a ξ).1.sub analyticAt_const
  filter_upwards [Dilation.sepRow_power_abs hr zero_lt_one hu hu'
    (fun ξ hξ => sub_ne_zero.mpr (hu0 ξ hξ)) hgc E E hEAn hEAn]
    with s hs sd cs hsd hcs hside hadm' hagree t hat
  refine sepAtPow_of_abs hr0 hκ hagree hadm hadm' hsd hcs hside E hEle
    (fun η hη ⟨w, hw, h⟩ => hs η hη ⟨w, hw, fun ξ hξ => ?_⟩) t hat
  rw [← h ξ hξ, hpre]
  congr 3
  ring

end Step

/-! ### A bounded curve of inputs -/

variable (G) in
/-- The curve `ξ ↦ (x₀_i + ε sin(ξ)^{κ i + 1})_i` in input space: analytic, within distance `ε`
of `x₀`, and through `x₀` at `ξ = 0`. -/
noncomputable def sinCurve (x0 : G.Input → ℝ) (ε : ℝ) (κ : V → ℕ) (ξ : ℝ) (i : G.Input) : ℝ :=
  x0 i + ε * Real.sin ξ ^ (κ i.1 + 1)

theorem analyticAt_sinCurve (x0 : G.Input → ℝ) (ε : ℝ) (κ : V → ℕ) (i : G.Input) (ξ₀ : ℝ) :
    AnalyticAt ℝ (fun ξ => G.sinCurve x0 ε κ ξ i) ξ₀ := by
  show AnalyticAt ℝ (fun ξ => x0 i + ε * Real.sin ξ ^ (κ i.1 + 1)) ξ₀
  fun_prop

theorem dist_sinCurve_le (x0 : G.Input → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (κ : V → ℕ) (ξ : ℝ) :
    dist (G.sinCurve x0 ε κ ξ) x0 ≤ ε :=
  (dist_pi_le_iff hε).mpr fun i => by
    rw [Real.dist_eq, sinCurve, add_sub_cancel_left, abs_mul, abs_of_nonneg hε, abs_pow]
    exact mul_le_of_le_one_right hε (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one ξ))

theorem sinCurve_zero (x0 : G.Input → ℝ) (ε : ℝ) (κ : V → ℕ) : G.sinCurve x0 ε κ 0 = x0 := by
  funext i
  simp [sinCurve]

/-- On the curve `sinCurve`, `ε ≠ 0`, the constants and the input coordinates are linearly
independent on `[0, 1]`: a relation is a polynomial in `sin ξ` which vanishes on the infinite set
`sin([0, 1])`. -/
theorem curveIndep_sinCurve (x0 : G.Input → ℝ) {ε : ℝ} (hε : ε ≠ 0) {κ : V → ℕ}
    (hκ : Function.Injective κ) : G.CurveIndep (G.sinCurve x0 ε κ) (Set.Icc 0 1) := by
  intro b₀ β h
  set β' : V → ℝ := fun a => if G.IsInput a then β a else 0 with hβ'
  set y : V → ℝ := fun a => if h : G.IsInput a then x0 ⟨a, h⟩ else 0 with hy
  set B := b₀ + ∑ a, β' a * y a with hB
  set P : ℝ[X] := C B + ∑ a, C (β' a * ε) * X ^ (κ a + 1) with hP
  have heval : ∀ ξ, P.eval (Real.sin ξ)
      = b₀ + ∑ a, β a * G.inputVal (G.sinCurve x0 ε κ) a ξ := by
    intro ξ
    simp only [hP, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, hB]
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hβ', hy, inputVal, sinCurve]
    split_ifs <;> ring
  have hinj : Set.InjOn Real.sin (Set.Icc 0 1) :=
    Real.injOn_sin.mono (Set.Icc_subset_Icc (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi]))
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      (Set.Infinite.mono ?_ ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj))
    rintro _ ⟨ξ, hξ, rfl⟩
    show P.IsRoot _
    rw [IsRoot, heval]
    exact h ξ hξ
  have hc : ∀ n, P.coeff n
      = (if n = 0 then B else 0) + ∑ a, if n = κ a + 1 then β' a * ε else 0 := by
    intro n
    simp only [hP, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  have hβ0 : ∀ a, β' a = 0 := by
    intro a
    have h1 := hc (κ a + 1)
    rw [hP0, coeff_zero, Finset.sum_eq_single a] at h1
    · have h2 : β' a = 0 ∨ ε = 0 := by simpa using h1.symm
      exact h2.resolve_right hε
    · intro b _ hb
      have : κ a + 1 ≠ κ b + 1 := fun e => hb (hκ (by omega)).symm
      simp only [this, ↓reduceIte]
    · simp
  refine ⟨?_, fun a ha => ?_⟩
  · have h0 := hc 0
    rw [hP0, coeff_zero] at h0
    have hB0 : B = 0 := by simpa using h0.symm
    simpa [hB, hβ0] using hB0
  · have := hβ0 a
    simpa [hβ', ha] using this

/-! ### The domain -/

/-- For a continuous activation every pre-activation is jointly continuous in the parameter
and the input. -/
theorem continuous_pre_prod {σ : ℝ → ℝ} (hσ : Continuous σ) (v : V) :
    Continuous (fun p : G.Param × (G.Input → ℝ) => G.pre σ p.1 p.2 v) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have hfun : (fun p : G.Param × (G.Input → ℝ) => G.pre σ p.1 p.2 v) = fun p =>
        (∑ a, if G.adj a v then weight p.1 a v * G.act σ p.1 p.2 a else 0) + bias p.1 v :=
      funext fun p => pre_eq_sum_ite σ p.1 p.2 v
    rw [hfun]
    have hterm : ∀ a, Continuous fun p : G.Param × (G.Input → ℝ) =>
        if G.adj a v then weight p.1 a v * G.act σ p.1 p.2 a else 0 := by
      intro a
      by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        have hw : Continuous fun p : G.Param × (G.Input → ℝ) => weight p.1 a v :=
          ((weightL (G := G) a v).continuous.comp continuous_fst).congr fun p => by simp
        refine hw.mul ?_
        by_cases ha : G.IsInput a
        · simp only [act_of_isInput σ _ _ ha]
          exact (continuous_apply _).comp continuous_snd
        · simp only [act_of_not_isInput σ _ _ ha]
          exact hσ.comp (ih a h)
      · simp only [h, ↓reduceIte]
        exact continuous_const
    have hb : Continuous fun p : G.Param × (G.Input → ℝ) => bias p.1 v :=
      ((biasL (G := G) v).continuous.comp continuous_fst).congr fun p => by simp
    exact (continuous_finsetSum _ fun a _ => hterm a).add hb

section Box

variable {cp cm z0 r : ℝ}

/-- **The paragraph "The domain"**: for `θ₀ ∈ U` with the input `x₀` there are sides `(s_v, c_v)`
and a radius `δ > 0` such that for all `θ` and `x` within `δ` of `θ₀` and `x₀` every hidden
pre-activation lies strictly on the side `s_v` of `z₀`, with `c_v ≠ 0`. -/
theorem exists_box_powerU (hr0 : 0 < r) {θ₀ : G.Param} (hθ₀ : θ₀ ∈ G.powerU cp cm z0 r) :
    ∃ x₀ : G.Input → ℝ, ∃ sd cs : V → ℝ,
      (∀ v, G.IsHidden v → IsSide cp cm (sd v) (cs v) ∧ cs v ≠ 0) ∧
      ∃ δ > 0, ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, dist x x₀ < δ → ∀ v, G.IsHidden v →
        0 < sd v * (G.pre (powerAbout cp cm z0 r) θ x v - z0) := by
  set σ := powerAbout cp cm z0 r with hσdef
  obtain ⟨x₀, hx₀⟩ := hθ₀
  set sd : V → ℝ := fun v => if z0 < G.pre σ θ₀ x₀ v ∧ cp ≠ 0 then 1 else -1 with hsd
  set cs : V → ℝ := fun v => if z0 < G.pre σ θ₀ x₀ v ∧ cp ≠ 0 then cp else cm with hcs
  have h0 : ∀ v, G.IsHidden v → (IsSide cp cm (sd v) (cs v) ∧ cs v ≠ 0) ∧
      0 < sd v * (G.pre σ θ₀ x₀ v - z0) := by
    intro v hv
    by_cases hc : z0 < G.pre σ θ₀ x₀ v ∧ cp ≠ 0
    · have e1 : sd v = 1 := by simp only [hsd]; exact ite_eq_left_iff.mpr fun h => absurd hc h
      have e2 : cs v = cp := by simp only [hcs]; exact ite_eq_left_iff.mpr fun h => absurd hc h
      rw [e1, e2]
      exact ⟨⟨Or.inl ⟨rfl, rfl⟩, hc.2⟩, by linarith [hc.1]⟩
    · have h2 := (hx₀ v hv).resolve_left hc
      have e1 : sd v = -1 := by simp only [hsd]; exact ite_eq_right_iff.mpr fun h => absurd h hc
      have e2 : cs v = cm := by simp only [hcs]; exact ite_eq_right_iff.mpr fun h => absurd h hc
      rw [e1, e2]
      exact ⟨⟨Or.inr ⟨rfl, rfl⟩, h2.2⟩, by linarith [h2.1]⟩
  set O : Set (G.Param × (G.Input → ℝ)) :=
    ⋂ v, {p | G.IsHidden v → 0 < sd v * (G.pre σ p.1 p.2 v - z0)} with hO
  have hOopen : IsOpen O := by
    refine isOpen_iInter_of_finite fun v => ?_
    by_cases hv : G.IsHidden v
    · simp only [hv, true_imp_iff]
      exact isOpen_lt continuous_const (continuous_const.mul
        ((continuous_pre_prod (continuous_powerAbout cp cm z0 hr0) v).sub continuous_const))
    · simp only [hv, false_imp_iff, Set.ofPred_true, isOpen_univ]
  have hmem : (θ₀, x₀) ∈ O := Set.mem_iInter.mpr fun v hv => (h0 v hv).2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOopen _ hmem
  refine ⟨x₀, sd, cs, fun v hv => (h0 v hv).1, δ, hδ, fun θ hθ x hx v hv => ?_⟩
  have hp : (θ, x) ∈ Metric.ball (θ₀, x₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hθ hx
  exact Set.mem_iInter.mp (hball hp) v hv

end Box

/-! ### One parameter near every point of `U` -/

section Exists

variable {cp cm z0 r : ℝ}

theorem ne_of_side {s p : ℝ} (h : 0 < s * (p - z0)) : p ≠ z0 := fun e => by
  rw [e, sub_self, mul_zero] at h
  exact lt_irrefl _ h

/-- A parameter near `θ₀` all of whose weights are nonzero. -/
theorem exists_weight_ne_zero_near (θ₀ : G.Param) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Metric.ball θ₀ δ, ∀ a t, G.adj a t → weight θ a t ≠ 0 := by
  set ν : G.Param := paramOf (G := G) (fun a v => if weight θ₀ a v = 0 then 1 else 0)
    (fun _ => 0) with hν
  have hB : ∀ᶠ τ in 𝓝 (0 : ℝ), θ₀ + τ • ν ∈ Metric.ball θ₀ δ := by
    have hc : Continuous fun τ : ℝ => θ₀ + τ • ν := continuous_const.add
      (continuous_id.smul continuous_const)
    exact hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by simpa using hδ))
  have hne : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, hτB, hτ0⟩ := ((hB.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨θ₀ + τ • ν, hτB, fun a t hat => ?_⟩
  rw [weight_add, weight_smul, hν, weight_paramOf]
  simp only [hat, ↓reduceIte]
  by_cases h0 : weight θ₀ a t = 0
  · simp only [h0, ↓reduceIte, mul_one, zero_add]
    exact hτ0
  · simp only [h0, ↓reduceIte, mul_zero, add_zero]
    exact h0

/-- **The activation of the moved row is not proportional to a given function** (paragraph "The
domain", case (c) without biases). Let `u` have no zeros on `[0, 1]`, let `u'/u` not be constant
there, and let `f` not vanish identically on `[0, 1]`. For all `s ≠ 0` near `0`, if
`u + s u'` lies on the side `s_0` of `0`, then `μ |u + s u'|^r + μ' f = 0` on `[0, 1]` forces
`μ = μ' = 0`. This is `Dilation.sepRow_power_abs` for the spaces `span{u, u'}` and `span{f}`,
applied to `η = μ s_0 (u + s u')`. -/
theorem eventually_abs_rpow_indep {r : ℝ} (hr : ∀ n : ℤ, r ≠ n) {u u' f : ℝ → ℝ}
    (hu : u ∈ Dilation.An (Set.Icc 0 1)) (hu' : u' ∈ Dilation.An (Set.Icc 0 1))
    (hu0 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, u ξ ≠ 0)
    (hgc : ¬ ∃ C : ℝ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, u' ξ / u ξ = C)
    (hf : f ∈ Dilation.An (Set.Icc 0 1)) {ξf : ℝ} (hξf : ξf ∈ Set.Icc (0 : ℝ) 1)
    (hf0 : f ξf ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ sd : ℝ, sd * sd = 1 →
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < sd * (u ξ + s * u' ξ)) → ∀ μ μ' : ℝ,
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, μ * |u ξ + s * u' ξ| ^ r + μ' * f ξ = 0) →
          μ = 0 ∧ μ' = 0 := by
  set V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {u, u'} with hVdef
  set W : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {f} with hWdef
  have : Module.Finite ℝ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  have : Module.Finite ℝ W := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  have hV : V ≤ Dilation.An (Set.Icc 0 1) := by
    refine Submodule.span_le.mpr ?_
    rintro g (rfl | rfl)
    · exact hu
    · exact hu'
  have hW : W ≤ Dilation.An (Set.Icc 0 1) := by
    refine Submodule.span_le.mpr ?_
    rintro g rfl
    exact hf
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  filter_upwards [Dilation.sepRow_power_abs hr zero_lt_one hu hu' hu0 hgc V W hV hW]
    with s hs sd hsd hside μ μ' hrel
  have hη : (fun ξ => μ * sd * (u ξ + s * u' ξ)) ∈ V := by
    have e : (fun ξ => μ * sd * (u ξ + s * u' ξ)) = (μ * sd) • u + (μ * sd * s) • u' := by
      funext ξ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hw : (fun ξ => -μ' * f ξ) ∈ W := by
    have e : (fun ξ => -μ' * f ξ) = (-μ') • f := by
      funext ξ
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
  have h0 := hs _ hη ⟨_, hw, fun ξ hξ => by
    show μ * sd * (u ξ + s * u' ξ) * |u ξ + s * u' ξ| ^ (r - 1) = -μ' * f ξ
    have hp := hside ξ hξ
    have habs : |u ξ + s * u' ξ| = sd * (u ξ + s * u' ξ) := by
      rcases mul_self_eq_one_iff.mp hsd with rfl | rfl
      · rw [abs_of_pos (by linarith)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    have hne : |u ξ + s * u' ξ| ≠ 0 := by rw [habs]; exact hp.ne'
    rw [Real.rpow_sub_one hne]
    calc μ * sd * (u ξ + s * u' ξ) * (|u ξ + s * u' ξ| ^ r / |u ξ + s * u' ξ|)
        = μ * |u ξ + s * u' ξ| ^ r * (sd * (u ξ + s * u' ξ) / |u ξ + s * u' ξ|) := by ring
      _ = μ * |u ξ + s * u' ξ| ^ r := by rw [← habs, div_self hne, mul_one]
      _ = -μ' * f ξ := by linarith [hrel ξ hξ]⟩
  have hμ : μ = 0 := by
    have e := h0 0 h0I
    have : μ * (sd * (u 0 + s * u' 0)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_right (hside 0 h0I).ne'
  refine ⟨hμ, ?_⟩
  have e2 := hrel ξf hξf
  rw [hμ, zero_mul, zero_add] at e2
  exact (mul_eq_zero.mp e2).resolve_right hf0

/-- **Theorem `app-thm:kernel` (c), the construction.** Let `σ = c_± |z - z₀|^r` with `r > 0`
not an integer, and let every hidden neuron carry a bias or have two antecedents. For `θ₀ ∈ U`
there are a ball of radius `δ` around `θ₀`, contained in `U`, and a curve `c` of inputs which
are admissible at all parameters of this ball, such that every smaller ball around `θ₀` contains
a parameter `θ` at which every variation `η` that leaves the outputs unchanged at the points
`c(ξ)`, `ξ ∈ [0, 1]`, is a combination of the vectors `ζ_v(θ)`, `(p, q, r) = (1, -z₀, r)`.

Proof as in the paper: in the domain of `θ₀` (`exists_box_powerU`) the weights are made nonzero,
and then the row of each hidden neuron `a`, in the topological order, is moved by `s ϱ'` with a
small `s ≠ 0` such that the separation conclusion holds (`eventually_sepAtPow`). For a biased
neuron `ϱ'` is the bias, so that `g = 1/(u_a - z₀)`, which is not constant because `u_a` is not.
Otherwise `ϱ'` is the weight of one of two antecedents whose activations are not proportional;
the choice of `s` also keeps the activations of all vertices treated so far pairwise not
proportional (`eventually_abs_rpow_indep`). The descent (`kernel_le_span_zeta_of_sepAtPow`) runs
on the curve `sinCurve` around `x₀`. -/
theorem exists_curve_span_zeta_power (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    {θ₀ : G.Param} (hθ₀ : θ₀ ∈ G.powerU cp cm z0 r) :
    ∃ δ > 0, ∃ c : ℝ → G.Input → ℝ,
      (∀ θ ∈ Metric.ball θ₀ δ, θ ∈ G.powerU cp cm z0 r ∧
        ∀ ξ, c ξ ∈ G.admissible (powerAbout cp cm z0 r) {z0} θ) ∧
      ∀ δ₀ > 0, ∃ θ ∈ Metric.ball θ₀ (min δ δ₀), ∀ η : G.Param,
        (∀ o, G.IsOutput o → ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          G.dpre (powerAbout cp cm z0 r) θ (c ξ) η o = 0) →
        η ∈ Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  set σ := powerAbout cp cm z0 r with hσdef
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z hz => differentiableAt_powerAbout_of_notMem hz
  have hKa : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z :=
    fun z hz => analyticAt_powerAbout_of_notMem hz
  obtain ⟨x₀, sd, cs, hsc, δ, hδ, hbox⟩ := exists_box_powerU hr0 hθ₀
  set ε := δ / 2 with hε
  have hε0 : ε ≠ 0 := by positivity
  obtain ⟨κ, hκ⟩ := G.exists_isTopNumbering
  set c := G.sinCurve x₀ ε κ with hcdef
  have hcd : ∀ ξ, dist (c ξ) x₀ < δ := fun ξ =>
    (dist_sinCurve_le x₀ (by positivity) κ ξ).trans_lt (half_lt_self hδ)
  refine ⟨δ, hδ, c, fun θ hθ => ⟨⟨x₀, fun v hv => ?_⟩, fun ξ v hv =>
    Set.mem_singleton_iff.not.mpr (ne_of_side (hbox θ hθ (c ξ) (hcd ξ) v hv))⟩,
    fun δ₀ hδ₀ => ?_⟩
  · have h := hbox θ hθ x₀ (by rw [dist_self]; exact hδ) v hv
    rcases (hsc v hv).1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at h
      exact Or.inl ⟨by linarith, e2 ▸ (hsc v hv).2⟩
    · rw [e1] at h
      exact Or.inr ⟨by linarith, e2 ▸ (hsc v hv).2⟩
  set δ' := min δ δ₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hδ₀
  set I : Set ℝ := Set.Icc 0 1 with hI
  have hc := analyticAt_sinCurve (G := G) x₀ ε κ
  have hcurve : G.CurveIndep c I := curveIndep_sinCurve x₀ hε0 hκ.1
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hball : ∀ θ ∈ Metric.ball θ₀ δ', θ ∈ Metric.ball θ₀ δ :=
    fun θ hθ => Metric.ball_subset_ball (min_le_left _ _) hθ
  have hside : ∀ θ ∈ Metric.ball θ₀ δ', ∀ ξ, ∀ v, G.IsHidden v →
      0 < sd v * (G.pre σ θ (c ξ) v - z0) :=
    fun θ hθ ξ v hv => hbox θ (hball θ hθ) (c ξ) (hcd ξ) v hv
  have hadm : ∀ θ ∈ Metric.ball θ₀ δ', ∀ ξ, c ξ ∈ G.admissible σ {z0} θ :=
    fun θ hθ ξ v hv => Set.mem_singleton_iff.not.mpr (ne_of_side (hside θ hθ ξ v hv))
  -- activations of inputs and hidden neurons: analytic, not identically zero
  have hactAn : ∀ θ ∈ Metric.ball θ₀ δ', ∀ b, G.IsInput b ∨ G.IsHidden b →
      (fun ξ => G.act σ θ (c ξ) b) ∈ Dilation.An I :=
    fun θ hθ b hb ξ _ => (analyticAt_curve_pre_of_admissible hKa hc (hadm θ hθ) b ξ).2 hb
  have hactNZ : ∀ θ ∈ Metric.ball θ₀ δ', ∀ b, G.IsInput b ∨ G.IsHidden b →
      ∃ ξ ∈ I, G.act σ θ (c ξ) b ≠ 0 := by
    intro θ hθ b hb
    rcases hb with hbi | hbh
    · by_contra hcon
      push Not at hcon
      have h := (hcurve 0 (fun x => if x = b then 1 else 0) (fun ξ hξ => by
        rw [zero_add, Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
        simp only [↓reduceIte, one_mul]
        rw [← act_eq_inputVal σ θ c hbi ξ]
        exact hcon ξ hξ)).2 b hbi
      simp at h
    · refine ⟨0, h0I, ?_⟩
      have e : σ (G.pre σ θ (c 0) b) = cs b * |G.pre σ θ (c 0) b - z0| ^ r :=
        (hsc b hbh).1.powerAbout_eq (hside θ hθ 0 b hbh)
      rw [act_of_not_isInput σ θ (c 0) (fun h => h _ hbh.1.choose_spec), e]
      exact mul_ne_zero (hsc b hbh).2 (Real.rpow_pos_of_pos (abs_pos.mpr
        (sub_ne_zero.mpr (ne_of_side (hside θ hθ 0 b hbh)))) r).ne'
  -- the vertices treated before step `n`
  set InS : ℕ → V → Prop := fun n b => G.IsInput b ∨ (G.IsHidden b ∧ κ b < n) with hInS
  set NP : ℕ → G.Param → Prop := fun n θ => ∀ b b', b ≠ b' → InS n b → InS n b' →
    ∀ μ μ' : ℝ, (∀ ξ ∈ I, μ * G.act σ θ (c ξ) b + μ' * G.act σ θ (c ξ) b' = 0) →
      μ = 0 ∧ μ' = 0 with hNP
  have hInS_or : ∀ n b, InS n b → G.IsInput b ∨ G.IsHidden b :=
    fun n b h => h.imp id And.left
  -- the rows, one after the other
  have P : ∀ n : ℕ, ∃ θ ∈ Metric.ball θ₀ δ', (∀ a t, G.adj a t → weight θ a t ≠ 0) ∧
      (∀ a t, G.adj a t → ¬ G.IsInput a → κ a < n → G.SepAtPow σ θ c κ I z0 r a t) ∧
      NP n θ := by
    intro n
    induction n with
    | zero =>
      obtain ⟨θ, hθ, hw⟩ := exists_weight_ne_zero_near (G := G) θ₀ hδ'0
      refine ⟨θ, hθ, hw, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      intro b b' hbb' hb hb' μ μ' hrel
      have hbi : G.IsInput b := hb.resolve_right fun h => Nat.not_lt_zero _ h.2
      have hbi' : G.IsInput b' := hb'.resolve_right fun h => Nat.not_lt_zero _ h.2
      have h := hcurve 0 (fun x => (if x = b then μ else 0) + (if x = b' then μ' else 0))
        (fun ξ hξ => by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
          rw [← act_eq_inputVal σ θ c hbi ξ, ← act_eq_inputVal σ θ c hbi' ξ]
          exact hrel ξ hξ)
      have h1 := h.2 b hbi
      have h2 := h.2 b' hbi'
      simp only [↓reduceIte, hbb', hbb'.symm, add_zero, zero_add] at h1 h2
      exact ⟨h1, h2⟩
    | succ n ih =>
      obtain ⟨θ, hθ, hw, hs, hnp⟩ := ih
      by_cases hex : ∃ a, G.IsHidden a ∧ κ a = n
      · obtain ⟨a, ha, han⟩ := hex
        have hu0 : ∀ ξ ∈ I, G.pre σ θ (c ξ) a ≠ z0 :=
          fun ξ _ => ne_of_side (hside θ hθ ξ a ha)
        have hantS : ∀ b, G.adj b a → InS n b := by
          intro b hba
          by_cases hbi : G.IsInput b
          · exact Or.inl hbi
          · exact Or.inr ⟨G.isHidden_of_adj_of_not_isInput hba hbi, han ▸ hκ.2 b a hba⟩
        -- the direction `ϱ'` in the row of `a`
        obtain ⟨ρ, u', hu', hagree, hpre, hgc, hwev⟩ : ∃ ρ : G.Param, ∃ u' : ℝ → ℝ,
            u' ∈ Dilation.An I ∧ (∀ s : ℝ, G.RowsAgree κ θ (θ + s • ρ) n) ∧
            (∀ (s : ℝ) ξ, G.pre σ (θ + s • ρ) (c ξ) a = G.pre σ θ (c ξ) a + s * u' ξ) ∧
            (¬ ∃ C : ℝ, ∀ ξ ∈ I, u' ξ / (G.pre σ θ (c ξ) a - z0) = C) ∧
            (∀ᶠ s in 𝓝 (0 : ℝ), ∀ b t, G.adj b t → weight (θ + s • ρ) b t ≠ 0) := by
          rcases hcase a ha with hab | ⟨b₁, b₂, hb12, hb1, hb2⟩
          · -- the bias
            set ρ : G.Param := paramOf (G := G) (fun _ _ => 0) (fun v => if v = a then 1 else 0)
              with hρ
            have wρ : ∀ b v, weight ρ b v = 0 := fun b v => by
              rw [hρ, weight_paramOf]; split_ifs <;> rfl
            have bρ : ∀ v, bias ρ v = if v = a then 1 else 0 := fun v => by
              rw [hρ, bias_paramOf]
              by_cases hva : v = a
              · subst hva; simp [hab]
              · simp [hva]
            have hagree : ∀ s : ℝ, G.RowsAgree κ θ (θ + s • ρ) n := by
              intro s u hu
              have hua : u ≠ a := fun e => by rw [e, han] at hu; exact lt_irrefl _ hu
              refine ⟨fun b => ?_, ?_⟩
              · rw [weight_add, weight_smul, wρ, mul_zero, add_zero]
              · rw [bias_add, bias_smul, bρ, ite_eq_right hua, mul_zero, add_zero]
            have hpre : ∀ (s : ℝ) ξ, G.pre σ (θ + s • ρ) (c ξ) a
                = G.pre σ θ (c ξ) a + s * (fun _ => (1 : ℝ)) ξ := by
              intro s ξ
              rw [pre_eq_sum_ite, pre_eq_sum_ite, bias_add, bias_smul, bρ, ite_eq_left rfl]
              have hsum : (∑ b, if G.adj b a then weight (θ + s • ρ) b a
                  * G.act σ (θ + s • ρ) (c ξ) b else 0)
                  = ∑ b, if G.adj b a then weight θ b a * G.act σ θ (c ξ) b else 0 := by
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases hba : G.adj b a
                · simp only [hba, ↓reduceIte, weight_add, weight_smul, wρ, mul_zero, add_zero]
                  rw [(hagree s).act_eq hκ σ _ (han ▸ hκ.2 b a hba)]
                · simp only [hba, ↓reduceIte]
              rw [hsum]
              ring
            have hgc : ¬ ∃ C : ℝ, ∀ ξ ∈ I,
                (fun _ => (1 : ℝ)) ξ / (G.pre σ θ (c ξ) a - z0) = C := by
              rintro ⟨C, hC⟩
              have hconst : ∀ ξ ∈ I, G.pre σ θ (c ξ) a = z0 + 1 / C := by
                intro ξ hξ
                have h1 := hC ξ hξ
                have hne : G.pre σ θ (c ξ) a - z0 ≠ 0 := sub_ne_zero.mpr (hu0 ξ hξ)
                have hC0 : C ≠ 0 := by rw [← h1]; exact one_div_ne_zero hne
                rw [← h1]
                field_simp
                ring
              obtain ⟨-, h1, h2⟩ := separate_pow hK (hadm θ hθ) hκ hcurve (z0 := z0) (r := r)
                (t := a) (fun b hba hbi => hs b a hba hbi (han ▸ hκ.2 b a hba))
                (bias θ a - (z0 + 1 / C)) (fun b => weight θ b a) (fun _ => 0) 0
                (fun ξ hξ => by
                  have h := hconst ξ hξ
                  rw [pre_eq_sum_ite] at h
                  simp only [zero_mul, add_zero]
                  linarith)
              obtain ⟨b, hba⟩ := ha.1
              by_cases hbi : G.IsInput b
              · exact hw b a hba (h1 b hba hbi)
              · have hbh := G.isHidden_of_adj_of_not_isInput hba hbi
                have e := h2 b hba hbi 0 h0I
                simp only [zero_mul, mul_zero, add_zero] at e
                exact hw b a hba ((mul_eq_zero.mp e).resolve_right
                  (sub_ne_zero.mpr (ne_of_side (hside θ hθ 0 b hbh))))
            refine ⟨ρ, fun _ => 1, fun ξ _ => analyticAt_const, hagree, hpre, hgc,
              Filter.Eventually.of_forall fun s b t hbt => ?_⟩
            rw [weight_add, weight_smul, wρ, mul_zero, add_zero]
            exact hw b t hbt
          · -- the weight of an antecedent whose activation is not proportional to `u_a - z₀`
            obtain ⟨b, hba, hgcb⟩ : ∃ b, G.adj b a ∧ ¬ ∃ C : ℝ, ∀ ξ ∈ I,
                G.act σ θ (c ξ) b / (G.pre σ θ (c ξ) a - z0) = C := by
              by_contra hcon
              push Not at hcon
              obtain ⟨C₁, hC₁⟩ := hcon b₁ hb1
              obtain ⟨C₂, hC₂⟩ := hcon b₂ hb2
              have hprop : ∀ i, ∀ C : ℝ, (∀ ξ ∈ I, G.act σ θ (c ξ) i
                  / (G.pre σ θ (c ξ) a - z0) = C) →
                  ∀ ξ ∈ I, G.act σ θ (c ξ) i = C * (G.pre σ θ (c ξ) a - z0) := by
                intro i C hC ξ hξ
                rw [← hC ξ hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr (hu0 ξ hξ))]
              have h12 := hnp b₁ b₂ hb12 (hantS b₁ hb1) (hantS b₂ hb2) C₂ (-C₁) (fun ξ hξ => by
                rw [hprop b₁ C₁ hC₁ ξ hξ, hprop b₂ C₂ hC₂ ξ hξ]
                ring)
              have h1 := hnp b₁ b₂ hb12 (hantS b₁ hb1) (hantS b₂ hb2) 1 0 (fun ξ hξ => by
                rw [hprop b₁ C₁ hC₁ ξ hξ, show C₁ = 0 by linarith [h12.2]]
                ring)
              exact one_ne_zero h1.1
            set ρ : G.Param := paramOf (G := G)
              (fun x y => if x = b ∧ y = a then 1 else 0) (fun _ => 0) with hρ
            have wρ : ∀ x y, weight ρ x y = if G.adj x y ∧ x = b ∧ y = a then 1 else 0 :=
              fun x y => by
                rw [hρ, weight_paramOf]
                by_cases hxy : G.adj x y
                · simp [hxy]
                · simp [hxy]
            have bρ : ∀ v, bias ρ v = 0 := fun v => by
              rw [hρ, bias_paramOf]; split_ifs <;> rfl
            have hagree : ∀ s : ℝ, G.RowsAgree κ θ (θ + s • ρ) n := by
              intro s u hu
              have hua : u ≠ a := fun e => by rw [e, han] at hu; exact lt_irrefl _ hu
              refine ⟨fun x => ?_, ?_⟩
              · rw [weight_add, weight_smul, wρ]
                simp [hua]
              · rw [bias_add, bias_smul, bρ, mul_zero, add_zero]
            have hpre : ∀ (s : ℝ) ξ, G.pre σ (θ + s • ρ) (c ξ) a
                = G.pre σ θ (c ξ) a + s * (fun ξ => G.act σ θ (c ξ) b) ξ := by
              intro s ξ
              rw [pre_eq_sum_ite, pre_eq_sum_ite, bias_add, bias_smul, bρ, mul_zero, add_zero]
              have hterm : ∀ x, (if G.adj x a then weight (θ + s • ρ) x a
                  * G.act σ (θ + s • ρ) (c ξ) x else 0)
                  = (if G.adj x a then weight θ x a * G.act σ θ (c ξ) x else 0)
                    + s * (if x = b then G.act σ θ (c ξ) x else 0) := by
                intro x
                by_cases hxa : G.adj x a
                · rw [(hagree s).act_eq hκ σ _ (han ▸ hκ.2 x a hxa) |>.symm]
                  simp only [hxa, ↓reduceIte, weight_add, weight_smul, wρ, true_and, and_true]
                  split_ifs <;> ring
                · have hxb : x ≠ b := fun e => hxa (e ▸ hba)
                  simp [hxa, hxb]
              rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib,
                ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)]
              ring
            have hev : ∀ᶠ s in 𝓝 (0 : ℝ), weight θ b a + s ≠ 0 :=
              (continuous_const.add continuous_id).continuousAt.eventually_ne
                (show weight θ b a + (0 : ℝ) ≠ 0 by rw [add_zero]; exact hw b a hba)
            refine ⟨ρ, fun ξ => G.act σ θ (c ξ) b, hactAn θ hθ b
              ((hantS b hba).imp id And.left), hagree, hpre, hgcb, ?_⟩
            filter_upwards [hev] with s hs' x t hxt
            rw [weight_add, weight_smul, wρ]
            by_cases hx : x = b ∧ t = a
            · obtain ⟨rfl, rfl⟩ := hx
              simpa [hxt] using hs'
            · simp only [hxt, hx, and_false, ↓reduceIte, mul_zero, add_zero]
              exact hw x t hxt
        -- the choice of `s`
        have F1 := eventually_sepAtPow hr0 hr hc hκ (hadm θ hθ) (a := a) (ρ := ρ) (u' := u')
          hu' hpre hu0 hgc
        have hB : ∀ᶠ s in 𝓝 (0 : ℝ), θ + s • ρ ∈ Metric.ball θ₀ δ' := by
          have hcont : Continuous fun s : ℝ => θ + s • ρ := continuous_const.add
            (continuous_id.smul continuous_const)
          exact hcont.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by simpa using hθ))
        have hu : (fun ξ => G.pre σ θ (c ξ) a - z0) ∈ Dilation.An I := fun ξ _ =>
          (analyticAt_curve_pre_of_admissible hKa hc (hadm θ hθ) a ξ).1.sub analyticAt_const
        have F4 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ b', InS n b' →
            (∀ ξ ∈ I, 0 < sd a * (G.pre σ (θ + s • ρ) (c ξ) a - z0)) → ∀ μ μ' : ℝ,
            (∀ ξ ∈ I, μ * G.act σ (θ + s • ρ) (c ξ) a + μ' * G.act σ θ (c ξ) b' = 0) →
              μ = 0 ∧ μ' = 0 := by
          refine Filter.eventually_all.mpr fun b' => ?_
          by_cases hb' : InS n b'
          · obtain ⟨ξf, hξf, hf0⟩ := hactNZ θ hθ b' (hInS_or n b' hb')
            filter_upwards [eventually_abs_rpow_indep hr hu hu' (fun ξ hξ => sub_ne_zero.mpr
              (hu0 ξ hξ)) hgc (hactAn θ hθ b' (hInS_or n b' hb')) hξf hf0]
              with s hs' _ hside' μ μ' hrel
            have hsd' : ∀ ξ ∈ I, 0 < sd a * (G.pre σ θ (c ξ) a - z0 + s * u' ξ) := by
              intro ξ hξ
              have := hside' ξ hξ
              rw [hpre] at this
              linarith
            have h := hs' (sd a) (hsc a ha).1.mul_self hsd' (μ * cs a) μ' (fun ξ hξ => by
              have e := hrel ξ hξ
              have hsideξ := hside' ξ hξ
              have eσ : σ (G.pre σ (θ + s • ρ) (c ξ) a)
                  = cs a * |G.pre σ (θ + s • ρ) (c ξ) a - z0| ^ r :=
                (hsc a ha).1.powerAbout_eq hsideξ
              rw [act_of_not_isInput σ _ _ (fun h => h _ ha.1.choose_spec), eσ, hpre] at e
              rw [show G.pre σ θ (c ξ) a - z0 + s * u' ξ
                = G.pre σ θ (c ξ) a + s * u' ξ - z0 by ring]
              linear_combination e)
            exact ⟨(mul_eq_zero.mp h.1).resolve_right (hsc a ha).2, h.2⟩
          · exact Filter.Eventually.of_forall fun _ h => absurd h hb'
        obtain ⟨s, hsF, hsB, hsW, hsI⟩ := (F1.and ((hB.filter_mono nhdsWithin_le_nhds).and
          ((hwev.filter_mono nhdsWithin_le_nhds).and F4))).exists
        set θ' := θ + s • ρ with hθ'
        have hactS : ∀ x, InS n x → ∀ ξ, G.act σ θ' (c ξ) x = G.act σ θ (c ξ) x := by
          intro x hx ξ
          rcases hx with hxi | ⟨-, hxn⟩
          · rw [act_of_isInput σ _ _ hxi, act_of_isInput σ _ _ hxi]
          · exact ((hagree s).act_eq hκ σ _ hxn).symm
        have hS1 : ∀ x, InS (n + 1) x → InS n x ∨ x = a := by
          intro x hx
          rcases hx with hxi | ⟨hxh, hxn⟩
          · exact Or.inl (Or.inl hxi)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hxn with h | h
            · exact Or.inl (Or.inr ⟨hxh, h⟩)
            · exact Or.inr (hκ.1 (h.trans han.symm))
        have hside'a : ∀ ξ ∈ I, 0 < sd a * (G.pre σ θ' (c ξ) a - z0) :=
          fun ξ _ => hside θ' hsB ξ a ha
        refine ⟨θ', hsB, hsW, fun a' t hat hai han' => ?_, ?_⟩
        · by_cases ha' : a' = a
          · subst ha'
            exact hsF (sd a') (cs a') (hsc a' ha).1 (hsc a' ha).2 hside'a (hadm _ hsB)
              (han ▸ hagree s) t hat
          · have hlt : κ a' < n := by
              have : κ a' ≠ n := fun e => ha' (hκ.1 (e.trans han.symm))
              omega
            exact SepAtPow.of_rowsAgree hK hκ ((hagree s).mono (by omega)) (hadm θ hθ)
              (hadm _ hsB) (hs a' t hat hai hlt)
        · intro b b' hbb' hb hb' μ μ' hrel
          rcases hS1 b hb with hbS | rfl <;> rcases hS1 b' hb' with hbS' | rfl
          · refine hnp b b' hbb' hbS hbS' μ μ' fun ξ hξ => ?_
            rw [← hactS b hbS ξ, ← hactS b' hbS' ξ]
            exact hrel ξ hξ
          · have h := hsI b hbS hside'a μ' μ fun ξ hξ => by
              rw [← hactS b hbS ξ]
              linear_combination hrel ξ hξ
            exact ⟨h.2, h.1⟩
          · exact hsI b' hbS' hside'a μ μ' fun ξ hξ => by
              rw [← hactS b' hbS' ξ]
              exact hrel ξ hξ
          · exact absurd rfl hbb'
      · push Not at hex
        have hS : ∀ x, InS (n + 1) x → InS n x := by
          intro x hx
          rcases hx with hxi | ⟨hxh, hxn⟩
          · exact Or.inl hxi
          · have := hex x hxh
            exact Or.inr ⟨hxh, by omega⟩
        refine ⟨θ, hθ, hw, fun a t hat hai han => hs a t hat hai ?_,
          fun b b' hbb' hb hb' => hnp b b' hbb' (hS b hb) (hS b' hb')⟩
        have := hex a (G.isHidden_of_adj_of_not_isInput hat hai)
        omega
  obtain ⟨θ, hθ, hw, hs, -⟩ := P (Finset.univ.sup κ + 1)
  have hsep : ∀ a t, G.adj a t → ¬ G.IsInput a → G.SepAtPow σ θ c κ I z0 r a t :=
    fun a t hat hai => hs a t hat hai (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a)))
  exact ⟨θ, hθ, fun η hη => mem_span_zeta_of_sepAtPow hK (hadm θ hθ) hκ hcurve hr0.ne'
    (fun a t hat _ => hw a t hat) (fun a ha ξ _ => ne_of_side (hside θ hθ ξ a ha)) hsep hη⟩

/-- **Theorem `app-thm:kernel` (c), one parameter near every point of `U`.** Let
`σ = c_± |z - z₀|^r` with `r > 0` not an integer. Let every hidden neuron carry a bias or have
two antecedents, and let it carry a bias if `z₀ ≠ 0`. Every ball around a point of `U` contains
a parameter `θ ∈ U` with `N(θ) = span{ζ_v(θ) : v hidden}`, `(p, q, r) = (1, -z₀, r)`. -/
theorem exists_near_kernel_eq_span_zeta_power (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) {θ₀ : G.Param}
    (hθ₀ : θ₀ ∈ G.powerU cp cm z0 r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ θ ∈ Metric.ball θ₀ δ₀, θ ∈ G.powerU cp cm z0 r ∧
      (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
        = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ) := by
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => differentiableAt_powerAbout_of_notMem hz
  obtain ⟨δ, hδ, c, hU, hgood⟩ := exists_curve_span_zeta_power hr0 hr hcase hθ₀
  obtain ⟨θ, hθ, hspan⟩ := hgood δ₀ hδ₀
  obtain ⟨hθU, hadm⟩ := hU θ (Metric.ball_subset_ball (min_le_left _ _) hθ)
  refine ⟨θ, Metric.ball_subset_ball (min_le_right _ _) hθ, hθU, le_antisymm
    (fun η hη => hspan η fun o ho ξ _ => dpre_output_eq_zero_of_mem_kernel hη ho (hadm ξ)) ?_⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  exact zeta_mem_kernel (propertyH_powerAbout cp cm z0 hr0) hK v.2
    ((hbias v.1 v.2).imp id fun h => by rw [h, neg_zero]) θ

end Exists

/-! ### The generic statement on `U` -/

section Generic

variable {cp cm z0 r : ℝ}

/-- On `U` the vectors `ζ_v(θ)` are linearly independent (the sentence after Theorem
`app-thm:kernel`): `u_v(x) ≠ z₀` for some `x` implies that the numbers `w_{av}` and `b_v - z₀`
do not all vanish. -/
theorem linearIndependent_zeta_of_mem_powerU (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0)
    {θ : G.Param} (hθ : θ ∈ G.powerU cp cm z0 r) :
    LinearIndependent ℝ fun v : G.Hidden => zeta 1 (-z0) r v.1 θ := by
  refine linearIndependent_zeta 1 (-z0) r θ fun v hv => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hb⟩ := hcon
  obtain ⟨x, hx⟩ := hθ
  have hpre : G.pre (powerAbout cp cm z0 r) θ x v = bias θ v := by
    rw [pre_eq_sum_ite, Finset.sum_eq_zero fun a _ => ?_, zero_add]
    split_ifs with ha
    · rw [show weight θ a v = 0 by simpa using hw a ha, zero_mul]
    · rfl
  have hne : G.pre (powerAbout cp cm z0 r) θ x v ≠ z0 := by
    rcases hx v hv with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  rw [hpre] at hne
  by_cases hbv : G.biased v
  · exact hne (by linarith [hb hbv])
  · rw [bias_of_not_biased θ hbv] at hne
    exact hne ((hbias v hv).resolve_left hbv).symm

/-- **The parameters of `U` with `N(θ) = span{ζ_v(θ)}` form an open set** (Lemma
`app-s-lem:kernel` (c): `dim N` is upper semicontinuous, and `dim N(θ) ≥ S` on `U`). -/
theorem isOpen_kernel_eq_span_zeta_power (hr0 : 0 < r)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) :
    IsOpen {θ : G.Param | θ ∈ G.powerU cp cm z0 r ∧
      (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
        = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ)} := by
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => differentiableAt_powerAbout_of_notMem hz
  rw [isOpen_iff_mem_nhds]
  rintro θ ⟨hU, hker⟩
  have hfin : Module.finrank ℝ ((G.family (powerAbout cp cm z0 r) {z0}).kernel θ)
      = Fintype.card G.Hidden := by
    rw [hker, finrank_span_eq_card (linearIndependent_zeta_of_mem_powerU hbias hU)]
  filter_upwards [G.eventually_finrank_kernel_le (isActivation_powerAbout cp cm z0 hr0) θ,
    (isOpen_powerU (G := G) cp cm z0 r).mem_nhds hU] with θ' h1 h2
  refine ⟨h2, ?_⟩
  have hle : Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ')
      ≤ (G.family (powerAbout cp cm z0 r) {z0}).kernel θ' := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    exact zeta_mem_kernel (propertyH_powerAbout cp cm z0 hr0) hK v.2
      ((hbias v.1 v.2).imp id fun h => by rw [h, neg_zero]) θ'
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [finrank_span_eq_card (linearIndependent_zeta_of_mem_powerU hbias h2)]
  omega

variable (G) in
/-- The parameters `θ ∈ U` with `N(θ) = span{ζ_v(θ) : v hidden}`, `(p, q, r) = (1, -z₀, r)`. -/
def powerGood (cp cm z0 r : ℝ) : Set G.Param :=
  {θ | θ ∈ G.powerU cp cm z0 r ∧ (G.family (powerAbout cp cm z0 r) {z0}).kernel θ
    = Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ)}

/-- **Theorem `app-thm:kernel` (c).** Let `σ = c_± |z - z₀|^r` with `r > 0` not an integer. Let
every hidden neuron carry a bias or have two antecedents, and let every hidden neuron carry a
bias if `z₀ ≠ 0`. The set of the parameters `θ ∈ U` with `N(θ) = span{ζ_v(θ) : v hidden}`,
`(p, q, r) = (1, -z₀, r)`, is open and dense in `U`, and it is not empty if `(c₊, c₋) ≠ 0`.
At these parameters `dim N(θ) = S`. -/
theorem kernel_eq_span_zeta_power (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) :
    IsOpen (G.powerGood cp cm z0 r) ∧ G.powerGood cp cm z0 r ⊆ G.powerU cp cm z0 r ∧
      G.powerU cp cm z0 r ⊆ closure (G.powerGood cp cm z0 r) ∧
      ((cp ≠ 0 ∨ cm ≠ 0) → (G.powerGood cp cm z0 r).Nonempty) := by
  have hdense : G.powerU cp cm z0 r ⊆ closure (G.powerGood cp cm z0 r) := by
    intro θ₀ hθ₀
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨θ, hθ, hU, hker⟩ :=
      exists_near_kernel_eq_span_zeta_power hr0 hr hcase hbias hθ₀ hδ
    exact ⟨θ, ⟨hU, hker⟩, by rw [dist_comm]; exact hθ⟩
  refine ⟨isOpen_kernel_eq_span_zeta_power hr0 hbias, fun θ hθ => hθ.1, hdense, fun hc => ?_⟩
  have hb' : (∀ v, G.IsHidden v → G.biased v) ∨ z0 = 0 := by
    by_cases hz : z0 = 0
    · exact Or.inr hz
    · exact Or.inl fun v hv => (hbias v hv).resolve_right hz
  obtain ⟨θ₀, hθ₀⟩ := powerU_nonempty (G := G) (z0 := z0) r hc hb'
  exact closure_nonempty_iff.mp ⟨θ₀, hdense hθ₀⟩

/-- **Theorem `app-thm:kernel` (c), with the hypothesis of the paper**: the network has biases,
or `z₀ = 0` and every hidden neuron has at least two antecedents. -/
theorem kernel_eq_span_zeta_power_of_case (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hG : G.WithBiases ∨
      (z0 = 0 ∧ ∀ v, G.IsHidden v → ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)) :
    IsOpen (G.powerGood cp cm z0 r) ∧ G.powerGood cp cm z0 r ⊆ G.powerU cp cm z0 r ∧
      G.powerU cp cm z0 r ⊆ closure (G.powerGood cp cm z0 r) ∧
      ((cp ≠ 0 ∨ cm ≠ 0) → (G.powerGood cp cm z0 r).Nonempty) := by
  rcases hG with hG | ⟨hz, h2⟩
  · exact kernel_eq_span_zeta_power hr0 hr (fun v hv => Or.inl (biased_of_withBiases hG hv))
      (fun v hv => Or.inl (biased_of_withBiases hG hv))
  · exact kernel_eq_span_zeta_power hr0 hr (fun v hv => Or.inr (h2 v hv))
      (fun v _ => Or.inr hz)

/-- **`dim N(θ) = S` on the dense open subset of `U`.** -/
theorem finrank_kernel_of_mem_powerGood (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0)
    {θ : G.Param} (hθ : θ ∈ G.powerGood cp cm z0 r) :
    Module.finrank ℝ ((G.family (powerAbout cp cm z0 r) {z0}).kernel θ)
      = Fintype.card G.Hidden := by
  rw [hθ.2, finrank_span_eq_card (linearIndependent_zeta_of_mem_powerU hbias hθ.1)]

end Generic

/-! ### Outside of a locally proper analytic subset of `U` -/

section LocalAnalytic

open scoped RealInnerProductSpace Gradient

/-- The gradient of a function which is analytic near the points of a set `s`, on a
finite-dimensional space, is analytic near the points of `s`. -/
theorem analyticOnNhd_gradient_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {s : Set E}
    (hg : AnalyticOnNhd ℝ g s) : AnalyticOnNhd ℝ (∇ g) s := by
  have hd : AnalyticOnNhd ℝ (fderiv ℝ g) s := AnalyticOnNhd.fderiv (F := ℝ) hg
  set b := stdOrthonormalBasis ℝ E with hb
  have hrepr : ∇ g = fun θ => ∑ i, (fderiv ℝ g θ (b i)) • b i := by
    funext θ
    rw [← b.sum_repr' (∇ g θ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hrepr]
  intro θ hθ
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h1 : AnalyticAt ℝ (fun θ => fderiv ℝ g θ (b i)) θ :=
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp (hd θ hθ)
  exact h1.fun_smul analyticAt_const

variable {cp cm z0 r : ℝ}

/-- **Theorem `app-thm:kernel` (c), outside of a locally proper analytic subset of `U`.** Under
the hypotheses of `kernel_eq_span_zeta_power`, every `θ₀ ∈ U` has a connected open
neighbourhood `Ω ⊆ U` and a function `m`, analytic near every point of `Ω` and not identically
zero on `Ω`, such that `N(θ) = span{ζ_v(θ)}` at every `θ ∈ Ω` with `m(θ) ≠ 0`.

As in the paragraph "The domain" of the paper, `m` is a minor of the evaluation gradients at
finitely many points of a curve of inputs `c(ξ)` which are admissible on all of `Ω`; it does not
vanish at the parameter constructed in `exists_curve_span_zeta_power`. -/
theorem exists_analytic_powerGood (hr0 : 0 < r) (hr : ∀ n : ℤ, r ≠ n)
    (hcase : ∀ v, G.IsHidden v → G.biased v ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ G.adj b₁ v ∧ G.adj b₂ v)
    (hbias : ∀ v, G.IsHidden v → G.biased v ∨ z0 = 0) {θ₀ : G.Param}
    (hθ₀ : θ₀ ∈ G.powerU cp cm z0 r) :
    ∃ Ω : Set G.Param, IsOpen Ω ∧ IsPreconnected Ω ∧ θ₀ ∈ Ω ∧ Ω ⊆ G.powerU cp cm z0 r ∧
      ∃ m : G.Param → ℝ, AnalyticOnNhd ℝ m Ω ∧ (∃ θ ∈ Ω, m θ ≠ 0) ∧
        ∀ θ ∈ Ω, m θ ≠ 0 → θ ∈ G.powerGood cp cm z0 r := by
  classical
  set σ := powerAbout cp cm z0 r with hσdef
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ σ z :=
    fun z hz => differentiableAt_powerAbout_of_notMem hz
  have hKa : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z :=
    fun z hz => analyticAt_powerAbout_of_notMem hz
  obtain ⟨δ, hδ, c, hU, hgood⟩ := exists_curve_span_zeta_power hr0 hr hcase hθ₀
  obtain ⟨θs, hθs, hspan⟩ := hgood δ hδ
  rw [min_self] at hθs
  set Ω := Metric.ball θ₀ δ with hΩ
  -- the family of the evaluations at the points of the curve
  set Fc : Family G.Param (G.Input → ℝ) G.Output :=
    { f := (G.family σ {z0}).f, dom := fun _ => {x | ∃ ξ ∈ Set.Icc (0 : ℝ) 1, x = c ξ} }
    with hFc
  have hkerc : Fc.kernel θs
      ≤ Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θs) := by
    intro η hη
    rw [Family.mem_kernel_iff_fderiv] at hη
    exact hspan η fun o ho ξ hξ => hη (c ξ) ⟨ξ, hξ, rfl⟩ ⟨o, ho⟩
  have hfinc : Module.finrank ℝ (Fc.kernel θs) ≤ Fintype.card G.Hidden := by
    refine (Submodule.finrank_mono hkerc).trans ?_
    exact finrank_range_le_card _
  obtain ⟨k, xs, is, hdom, hli, hk⟩ := Fc.exists_basis_fields θs
  set v : G.Param → Fin k → G.Param := fun θ j => Fc.field θ (xs j) (is j) with hv
  set M : G.Param → Matrix (Fin k) (Fin k) ℝ :=
    fun θ => Matrix.of fun a b => ⟪v θs a, v θ b⟫ with hM
  have hadmΩ : ∀ θ ∈ Ω, ∀ j, xs j ∈ G.admissible σ {z0} θ := by
    intro θ hθ j
    obtain ⟨ξ, -, hξ⟩ := hdom j
    rw [hξ]
    exact (hU θ hθ).2 ξ
  -- the evaluation gradients are analytic on `Ω`
  have hvan : ∀ j, AnalyticOnNhd ℝ (fun θ => v θ j) Ω := by
    intro j
    refine analyticOnNhd_gradient_of_analyticOnNhd fun θ hθ => ?_
    exact analyticAt_pre_of_below hKa (Θ := id) (X := fun _ => xs j) analyticAt_id
      analyticAt_const (fun _ => True) (fun _ _ _ _ => trivial) rfl rfl
      (fun a ha _ => hadmΩ θ hθ j a ha) (is j : V) (fun _ _ => trivial)
  refine ⟨Ω, Metric.isOpen_ball, (convex_ball θ₀ δ).isPreconnected, Metric.mem_ball_self hδ,
    fun θ hθ => (hU θ hθ).1, fun θ => (M θ).det, ?_, ⟨θs, hθs, ?_⟩, fun θ hθ hm => ?_⟩
  · intro θ hθ
    have hent : ∀ a b, AnalyticAt ℝ (fun θ => M θ a b) θ := by
      intro a b
      exact ((innerSL ℝ (v θs a)).analyticAt _).comp (hvan b θ hθ)
    simp only [Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun τ _ => ?_
    have hprod : AnalyticAt ℝ (fun θ => ∏ a, M θ (τ a) a) θ :=
      Finset.analyticAt_fun_prod _ fun a _ => hent _ _
    exact analyticAt_const.fun_mul hprod
  · show (M θs).det ≠ 0
    have : M θs = Matrix.gram ℝ (v θs) := by
      ext a b
      simp [hM, Matrix.gram]
    rw [this]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli
  · have hli' : LinearIndependent ℝ (v θ) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : (M θ).mulVec g = 0 := by
        funext a
        have : (M θ).mulVec g a = ⟪v θs a, ∑ b, g b • v θ b⟫ := by
          simp [Matrix.mulVec, dotProduct, hM, inner_sum, inner_smul_right, mul_comm]
        rw [this, hg, inner_zero_right]
        rfl
      have := Matrix.eq_zero_of_mulVec_eq_zero hm hmul
      exact fun j => congrFun this j
    have h1 := (G.family σ {z0}).finrank_kernel_add_le (θ := θ) (xs := xs) (is := is)
      (hadmΩ θ hθ) hli'
    have hθU := (hU θ hθ).1
    have hle : Submodule.span ℝ (Set.range fun v : G.Hidden => zeta 1 (-z0) r v.1 θ)
        ≤ (G.family σ {z0}).kernel θ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact zeta_mem_kernel (propertyH_powerAbout cp cm z0 hr0) hK w.2
        ((hbias w.1 w.2).imp id fun h => by rw [h, neg_zero]) θ
    refine ⟨hθU, (Submodule.eq_of_le_of_finrank_le hle ?_).symm⟩
    rw [finrank_span_eq_card (linearIndependent_zeta_of_mem_powerU hbias hθU)]
    omega

end LocalAnalytic

end Graph

end ConservationLaws
