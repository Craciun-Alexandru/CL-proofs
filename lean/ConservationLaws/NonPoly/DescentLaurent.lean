/-
The remark at the beginning of Subsection `app-sec:laws` (sections/appendix/c-no-laws.tex) for
meromorphic functions, in cleared form, and its use for exact pairs: "the components of an exact
pair are Laurent polynomials", as it enters the proof of Lemma `na-lem:single` (b) (the steps
`i = M` and `i = M - 1` after equation `na-eq:descent`).

The quotients `Ψ / σ'` of the proof are meromorphic. We avoid meromorphic functions and state
everything for the analytic functions `Ψ` and `D = σ'`:

* `laurent_of_scale` (**the remark, cleared form**): let `W` be a finite-dimensional space of
  functions, `u` a function which does not vanish on a set `S` and takes infinitely many values
  there, and `D`, `Ψ₁`, `Ψ₂` analytic on `ℝ` with `D ≠ 0`. If for `s` in a set accumulating at
  some point there is `w ∈ W` with `D(s u) w = Ψ₁(s u) + s² Ψ₂(s u)` on `S`, then
  `z^N Ψ₁ = D T₁` and `z^N Ψ₂ = D T₂` with polynomials `T₁`, `T₂`: the quotients `Ψ_k / D` are
  Laurent polynomials. The proof is that of the paper: the relations `∑_j l_j v(x_j) = 0` which
  cut out `W` on `S` continue in `s` from the given set to all `s`, and the Taylor coefficients
  at `s = 0` of `s^N Ψ(s c) / D(s c)` give `na-eq:cn`; the powers of `u` are independent, so
  only finitely many coefficients occur.
* `laurent_of_cleared`: the same for a function `g` with
  `σ'(u) F^x g = Ψ₁(u) + t Ψ₂(u)` at a neuron without bias; the scale is that of the row of the
  neuron (`scaleRow`), which multiplies `u` by `s` and `t` by `s²`.
* `exactAt_of_cleared`: such a `g` makes `(T₁ / z^N, T₂ / z^N)` an exact pair, and
  `eval_div_pow_eq_sum` writes `T / z^N` in the form `∑_{e ∈ S} c_e z^e` of
  `exactAt_laurent_odd` (`lexps`, `lcoeff`).
* `LaurentTrivialAt`: all exact Laurent pairs with `b_{-1} = 0` at a neuron are trivial, the
  conclusion of Lemma `na-lem:single` (b); `laurent_trivial_of_cleared` applies it to the pair
  `(T₁ / z^N, T₂ / z^N)`.
-/
import ConservationLaws.NonPoly.Observations
import ConservationLaws.NonPoly.Remark

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric Polynomial

/-! ### Germs at `0` -/

/-- An analytic germ at `0` agrees near `0` with a smooth function on `ℝ`. -/
theorem exists_contDiff_eventuallyEq {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) :
    ∃ q' : ℝ → ℝ, ContDiff ℝ ∞ q' ∧ q' =ᶠ[𝓝 0] q := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq.eventually_analyticAt
  obtain ⟨q', h1, h2⟩ := exists_contDiff_eq_near hr (fun z hz => (hball z hz).contDiffAt)
  exact ⟨q', h1, Metric.eventually_nhds_iff_ball.mpr ⟨r / 2, by positivity, h2⟩⟩

/-- A function analytic at `0` whose derivatives at `0` vanish for all `n ∉ s`, `s` finite,
agrees near `0` with a polynomial. -/
theorem eventuallyEq_poly_of_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (s : Finset ℕ)
    (hs : ∀ n ∉ s, iteratedDeriv n f 0 = 0) :
    ∀ᶠ z in 𝓝 (0 : ℝ),
      f z = (∑ n ∈ s, C (iteratedDeriv n f 0 / n.factorial) * X ^ n).eval z := by
  set P : ℝ[X] := ∑ n ∈ s, C (iteratedDeriv n f 0 / n.factorial) * X ^ n with hPdef
  have hcoeff : ∀ n, P.coeff n = if n ∈ s then iteratedDeriv n f 0 / n.factorial else 0 := by
    intro n
    rw [hPdef, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hPd : ∀ n, iteratedDeriv n (fun z => P.eval z) 0 = iteratedDeriv n f 0 := by
    intro n
    rw [iteratedDeriv_eval]
    show eval 0 _ = _
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, hcoeff]
    split_ifs with hn
    · rw [nsmul_eq_mul]
      field_simp
    · rw [hs n hn, smul_zero]
  have hP : AnalyticAt ℝ (fun z => P.eval z) 0 :=
    AnalyticOnNhd.eval_polynomial P 0 (mem_univ _)
  have hg : AnalyticAt ℝ (fun z => f z - P.eval z) 0 := hf.sub hP
  have hgd : ∀ n, iteratedDeriv n (fun z => f z - P.eval z) 0 = 0 := by
    intro n
    rw [iteratedDeriv_fun_sub hf.contDiffAt hP.contDiffAt, hPd, sub_self]
  have htop : analyticOrderAt (fun z => f z - P.eval z) 0 = ⊤ := by
    refine ENat.eq_of_forall_natCast_le_iff fun n => ⟨fun _ => le_top, fun _ => ?_⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mpr fun i _ => hgd i
  filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz
  exact sub_eq_zero.mp hz

/-- The derivatives of a finite combination of the functions `r ↦ g(c_i r)`. -/
theorem iteratedDeriv_sum_comp_mul {ι : Type*} (s : Finset ι) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (c a : ι → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun r => ∑ i ∈ s, g (c i * r) * a i) t
      = ∑ i ∈ s, c i ^ n * iteratedDeriv n g (c i * t) * a i := by
  rw [iteratedDeriv_sum_mul_const s (fun i r => g (c i * r))
    (fun i => hg.comp (contDiff_const.mul contDiff_id)) a n t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDeriv_comp_const_mul (hg.of_le (by exact_mod_cast le_top)) (c i)]

/-- A continuous function which vanishes on a punctured neighbourhood of `a` vanishes on a
neighbourhood of `a`. -/
theorem eventually_eq_zero_of_punctured {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousAt f a)
    (h : ∀ᶠ s in 𝓝[≠] a, f s = 0) : ∀ᶠ s in 𝓝 a, f s = 0 := by
  have hval : f a = 0 := by
    have ht : Tendsto f (𝓝[≠] a) (𝓝 (f a)) := hf.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h.mono fun s hs => hs.symm))
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs
  by_cases hs0 : s = a
  · rw [hs0]; exact hval
  · exact hs hs0

/-! ### The remark, cleared form -/

/-- **The remark of `app-sec:laws` for meromorphic functions, cleared form.** Let `W` be a
finite-dimensional space of functions, let `u` vanish nowhere on `S` and take infinitely many
values on `S`, and let `D`, `Ψ₁`, `Ψ₂` be analytic on `ℝ` with `D ≠ 0`. If for `s` in a set
accumulating at `s₀` some `w ∈ W` satisfies `D(s u) w = Ψ₁(s u) + s² Ψ₂(s u)` on `S`, then
there are `N` and polynomials `T₁`, `T₂` with `z^N Ψ₁ = D T₁` and `z^N Ψ₂ = D T₂`. -/
theorem laurent_of_scale {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {S : Set ℝ}
    {u D Ψ₁ Ψ₂ : ℝ → ℝ} (hD : AnalyticOnNhd ℝ D univ) (hD0 : ∃ z, D z ≠ 0)
    (hΨ₁ : AnalyticOnNhd ℝ Ψ₁ univ) (hΨ₂ : AnalyticOnNhd ℝ Ψ₂ univ)
    (hu0 : ∀ x ∈ S, u x ≠ 0) (hinf : (u '' S).Infinite) {s₀ : ℝ}
    (hfreq : ∃ᶠ s in 𝓝[≠] s₀, ∃ w ∈ W, ∀ x ∈ S,
      D (s * u x) * w x = Ψ₁ (s * u x) + s ^ 2 * Ψ₂ (s * u x)) :
    ∃ (N : ℕ) (T₁ T₂ : ℝ[X]), ∀ z, z ^ N * Ψ₁ z = D z * T₁.eval z ∧
      z ^ N * Ψ₂ z = D z * T₂.eval z := by
  -- the order `N` of `D` at `0`: `D = z^N h` with `h(0) ≠ 0`
  have hDne : ¬ ∀ᶠ z in 𝓝 (0 : ℝ), D z = 0 := by
    intro hev
    obtain ⟨z, hz⟩ := hD0
    exact hz (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) hev (mem_univ z))
  obtain ⟨N, h, hh, hh0, hDh⟩ :=
    ((hD 0 (mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hDne
  -- the germs `q₁ = Ψ₁ / h` and `r₂ = z² Ψ₂ / h`, extended to smooth functions
  have hq₁ : AnalyticAt ℝ (fun z => Ψ₁ z / h z) 0 := (hΨ₁ 0 (mem_univ _)).div hh hh0
  have hr₂ : AnalyticAt ℝ (fun z => z ^ 2 * (Ψ₂ z / h z)) 0 :=
    (analyticAt_id.pow 2).mul ((hΨ₂ 0 (mem_univ _)).div hh hh0)
  obtain ⟨q₁, hq₁c, hq₁e⟩ := exists_contDiff_eventuallyEq hq₁
  obtain ⟨r₂, hr₂c, hr₂e⟩ := exists_contDiff_eventuallyEq hr₂
  set P : ℝ → Prop := fun z => D z = z ^ N * h z ∧ h z ≠ 0 ∧ q₁ z = Ψ₁ z / h z ∧
    r₂ z = z ^ 2 * (Ψ₂ z / h z) with hP
  have hPev : ∀ᶠ z in 𝓝 (0 : ℝ), P z := by
    filter_upwards [hDh, hh.continuousAt.eventually_ne hh0, hq₁e, hr₂e] with z h1 h2 h3 h4
    exact ⟨by simpa using h1, h2, h3, h4⟩
  -- the relations between values which cut out `W` on `S`
  obtain ⟨K, pts, ℓ, hpts, hℓ, hiff⟩ := exists_lagrange W S
  set Ψ : ℝ → ℝ → ℝ := fun s c => Ψ₁ (s * c) + s ^ 2 * Ψ₂ (s * c) with hΨ
  set G : ℝ → ℝ → ℝ := fun x s => Ψ s (u x) * ∏ j, D (s * u (pts j))
      - ∑ j, ℓ j x * (D (s * u x) * Ψ s (u (pts j))
        * ∏ i ∈ Finset.univ.erase j, D (s * u (pts i))) with hG
  have hcomp : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f univ → ∀ c : ℝ,
      AnalyticOnNhd ℝ (fun s => f (s * c)) univ := fun hf c s _ =>
    AnalyticAt.comp (g := _) (f := fun s => s * c) (hf _ (mem_univ _))
      (analyticAt_id.mul analyticAt_const)
  have hΨa : ∀ c, AnalyticOnNhd ℝ (fun s => Ψ s c) univ := fun c s _ =>
    ((hcomp hΨ₁ c) s (mem_univ _)).add ((analyticAt_id.pow 2).mul ((hcomp hΨ₂ c) s (mem_univ _)))
  have hGa : ∀ x, AnalyticOnNhd ℝ (G x) univ := by
    intro x s _
    have hpr : ∀ T : Finset (Fin K), AnalyticAt ℝ (fun s => ∏ i ∈ T, D (s * u (pts i))) s :=
      fun T => Finset.analyticAt_fun_prod (f := fun i s => D (s * u (pts i))) T
        fun i _ => hcomp hD _ s (mem_univ _)
    simp only [hG]
    refine AnalyticAt.sub (AnalyticAt.mul (hΨa _ s (mem_univ _)) (hpr Finset.univ)) ?_
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    exact ((hcomp hD _ s (mem_univ _)).mul (hΨa _ s (mem_univ _))).mul
      (hpr (Finset.univ.erase j))
  -- `G x` vanishes where a witness exists, hence everywhere
  have hG0 : ∀ x ∈ S, ∀ s, G x s = 0 := by
    intro x hx
    have hfr : ∃ᶠ s in 𝓝[≠] s₀, G x s = 0 := by
      refine hfreq.mono fun s ⟨w, hw, hwx⟩ => ?_
      have hrel := (hiff w).mp ⟨w, hw, fun _ _ => rfl⟩ x hx
      have hΨw : ∀ y ∈ S, Ψ s (u y) = D (s * u y) * w y := fun y hy => (hwx y hy).symm
      have e1 : G x s = D (s * u x) * (∏ i, D (s * u (pts i)))
          * (w x - ∑ j, w (pts j) * ℓ j x) := by
        simp only [hG]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · rw [hΨw x hx]; ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hΨw _ (hpts j), ← Finset.mul_prod_erase _ (fun i => D (s * u (pts i)))
            (Finset.mem_univ j)]
          ring
      rw [e1, ← hrel, sub_self, mul_zero]
    have h := (hGa x).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ s₀) hfr
    exact fun s => h (mem_univ s)
  -- the functions `s^N Ψ(s, c) / D(s c)`, smooth in `s`
  set F : ℝ → ℝ → ℝ := fun s c => q₁ (c * s) / c ^ N + r₂ (c * s) / c ^ (N + 2) with hF
  have hFeq : ∀ c ≠ 0, ∀ s ≠ 0, P (c * s) → F s c = s ^ N * (Ψ s c / D (s * c)) := by
    intro c hc s hs hPc
    obtain ⟨h1, h2, h3, h4⟩ := hPc
    simp only [hF, hΨ, h3, h4]
    rw [mul_comm s c, h1]
    field_simp
    ring
  set cc : ℝ → Option (Fin K) → ℝ := fun x o => o.elim (u x) fun j => u (pts j) with hcc
  set aa : ℝ → Option (Fin K) → ℝ := fun x o => o.elim 1 fun j => -ℓ j x with haa
  have hQ : ∀ x ∈ S, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∑ o, F s (cc x o) * aa x o = 0 := by
    intro x hx
    have hc : ∀ o, cc x o ≠ 0 := by
      rintro (_ | j)
      · exact hu0 x hx
      · exact hu0 _ (hpts j)
    have hev : ∀ o, ∀ᶠ s in 𝓝 (0 : ℝ), P (cc x o * s) := by
      intro o
      have ht : Tendsto (fun s : ℝ => cc x o * s) (𝓝 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (cc x o)
        rwa [mul_zero] at this
      exact ht.eventually hPev
    filter_upwards [nhdsWithin_le_nhds (eventually_all.mpr hev), self_mem_nhdsWithin]
      with s hs hs0
    have hs0' : s ≠ 0 := hs0
    have hDne : ∀ o, D (s * cc x o) ≠ 0 := fun o => by
      obtain ⟨h1, h2, -, -⟩ := hs o
      rw [mul_comm, h1]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (hc o) hs0')) h2
    have hDx : D (s * u x) ≠ 0 := hDne none
    have hDj : ∀ j, D (s * u (pts j)) ≠ 0 := fun j => hDne (some j)
    have hPi : ∀ j, ∏ i ∈ Finset.univ.erase j, D (s * u (pts i)) ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mpr fun i _ => hDj i
    have hdiv : Ψ s (u x) / D (s * u x)
        = ∑ j, ℓ j x * (Ψ s (u (pts j)) / D (s * u (pts j))) := by
      have hG' := hG0 x hx s
      simp only [hG] at hG'
      have e : ∀ j, ℓ j x * (Ψ s (u (pts j)) / D (s * u (pts j)))
          = ℓ j x * (D (s * u x) * Ψ s (u (pts j))
            * ∏ i ∈ Finset.univ.erase j, D (s * u (pts i)))
            / (D (s * u x) * ∏ i, D (s * u (pts i))) := by
        intro j
        rw [← Finset.mul_prod_erase _ (fun i => D (s * u (pts i))) (Finset.mem_univ j)]
        have := hDj j
        have := hPi j
        field_simp
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div, ← sub_eq_zero.mp hG']
      have : ∏ i, D (s * u (pts i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hDj i
      field_simp
    have hFx : F s (u x) = s ^ N * (Ψ s (u x) / D (s * u x)) :=
      hFeq _ (hu0 x hx) s hs0' (hs none)
    have hFj : ∀ j, F s (u (pts j)) = s ^ N * (Ψ s (u (pts j)) / D (s * u (pts j))) :=
      fun j => hFeq _ (hu0 _ (hpts j)) s hs0' (hs (some j))
    rw [Fintype.sum_option]
    show F s (u x) * 1 + ∑ j, F s (u (pts j)) * (-ℓ j x) = 0
    simp only [hFx, hFj, hdiv, Finset.mul_sum, mul_one, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  -- the Taylor coefficients at `s = 0`: equation `na-eq:cn`
  set Ac : ℕ → ℝ := fun n => iteratedDeriv n q₁ 0 with hAc
  set Bc : ℕ → ℝ := fun n => iteratedDeriv n r₂ 0 with hBc
  set E : ℕ → ℝ → ℝ := fun n c => c ^ n * Ac n / c ^ N + c ^ n * Bc n / c ^ (N + 2) with hE
  have hmem : ∀ n, MemOn W S (fun x => E n (u x)) := by
    intro n
    refine (hiff _).mpr fun x hx => ?_
    have hc0 := hQ x hx
    have hcont : Continuous fun s => ∑ o, F s (cc x o) * aa x o := by
      have := hq₁c.continuous
      have := hr₂c.continuous
      simp only [hF]
      fun_prop
    have hev := eventually_eq_zero_of_punctured hcont.continuousAt hc0
    have hd0 : iteratedDeriv n (fun s => ∑ o, F s (cc x o) * aa x o) 0 = 0 := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq n (f := fun s => ∑ o, F s (cc x o) * aa x o)
        (g := fun _ => (0 : ℝ)) hev]
      simp
    have hsplit : (fun s => ∑ o, F s (cc x o) * aa x o)
        = fun s => (∑ o, q₁ (cc x o * s) * (aa x o / cc x o ^ N))
          + ∑ o, r₂ (cc x o * s) * (aa x o / cc x o ^ (N + 2)) := by
      funext s
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      simp only [hF]
      ring
    have hc1 : ContDiffAt ℝ n (fun s => ∑ o, q₁ (cc x o * s) * (aa x o / cc x o ^ N)) 0 :=
      (ContDiff.sum fun o _ => (hq₁c.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ n
        (fun s => ∑ o, r₂ (cc x o * s) * (aa x o / cc x o ^ (N + 2))) 0 :=
      (ContDiff.sum fun o _ => (hr₂c.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)
    rw [hsplit, iteratedDeriv_fun_add hc1 hc2,
      iteratedDeriv_sum_comp_mul Finset.univ hq₁c (cc x) (fun o => aa x o / cc x o ^ N),
      iteratedDeriv_sum_comp_mul Finset.univ hr₂c (cc x) (fun o => aa x o / cc x o ^ (N + 2)),
      ← Finset.sum_add_distrib, Fintype.sum_option] at hd0
    simp only [hcc, haa, Option.elim_none, Option.elim_some, mul_zero] at hd0
    show E n (u x) = ∑ j, E n (u (pts j)) * ℓ j x
    rw [← sub_eq_zero, ← hd0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [hE]
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hE]
      ring
  -- only finitely many coefficients
  have hfin : {n : ℕ | Ac n ≠ 0 ∨ Bc n ≠ 0}.Finite := by
    by_contra hinfZ
    obtain ⟨r, hr⟩ : ∃ r : ℕ, {n : ℕ | (Ac n ≠ 0 ∨ Bc n ≠ 0) ∧ n % 3 = r}.Infinite := by
      by_contra hall
      push Not at hall
      apply hinfZ
      refine (((hall 0).union (hall 1)).union (hall 2)).subset fun n hn => ?_
      have hn' : Ac n ≠ 0 ∨ Bc n ≠ 0 := hn
      have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases h3 : n % 3 <;> simp [hn', h3]
    let ρ : W →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun v x => (v : ℝ → ℝ) x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    set Dm := finrank ℝ (LinearMap.range ρ)
    obtain ⟨t, htsub, htcard⟩ := hr.exists_subset_card_eq (Dm + 1)
    choose! w hw hwx using hmem
    let vec : t → LinearMap.range ρ := fun n =>
      ⟨ρ ⟨w n, hw n⟩, LinearMap.mem_range_self _ _⟩
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc n
      set Qp : ℝ[X] := ∑ k : t, (C (c k * Ac k) * X ^ ((k : ℕ) + 2) + C (c k * Bc k) * X ^ (k : ℕ))
        with hQp
      have hQ : ∀ x ∈ S, Qp.eval (u x) = 0 := by
        intro x hx
        have h1 := congrArg (fun v : LinearMap.range ρ => (v : S → ℝ) ⟨x, hx⟩) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, vec] at h1
        have h2 : ∑ k : t, c k * E k (u x) = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show E k (u x) = w k x from hwx k x hx]
          rfl
        have hux := hu0 x hx
        have h3 : Qp.eval (u x) = u x ^ (N + 2) * ∑ k : t, c k * E k (u x) := by
          simp only [hQp, eval_finsetSum, eval_add, eval_mul, eval_C, eval_pow, eval_X,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [hE]
          field_simp
          ring
        rw [h3, h2, mul_zero]
      have hQ0 : Qp = 0 := by
        by_contra hne
        apply hinf
        refine (Qp.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        simp [Multiset.mem_toFinset, mem_roots hne, IsRoot, hQ x hx]
      have hmod : ∀ k ∈ t, k % 3 = r := fun k hk => (htsub hk).2
      have hnZ : Ac n ≠ 0 ∨ Bc n ≠ 0 := (htsub n.2).1
      have hcA := congrArg (fun P : ℝ[X] => P.coeff ((n : ℕ) + 2)) hQ0
      have hcB := congrArg (fun P : ℝ[X] => P.coeff (n : ℕ)) hQ0
      simp only [hQp, finsetSum_coeff, coeff_add, coeff_C_mul_X_pow, coeff_zero] at hcA hcB
      rw [Finset.sum_eq_single n] at hcA hcB
      · simp only [ite_true, show (n : ℕ) + 2 ≠ n by omega, ite_false,
          add_zero] at hcA
        simp only [ite_true, show (n : ℕ) ≠ n + 2 by omega, ite_false, zero_add] at hcB
        rcases hnZ with h' | h'
        · exact (mul_eq_zero.mp hcA).resolve_right h'
        · exact (mul_eq_zero.mp hcB).resolve_right h'
      · intro k _ hk
        have hk' : (k : ℕ) ≠ n := fun h' => hk (Subtype.ext h')
        have h1 := hmod k k.2
        have h2 := hmod n n.2
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
      · intro k _ hk
        have hk' : (k : ℕ) ≠ n := fun h' => hk (Subtype.ext h')
        have h1 := hmod k k.2
        have h2 := hmod n n.2
        rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, htcard] at hcard
    omega
  -- `q₁` and `r₂` are polynomials near `0`
  set s₁ := hfin.toFinset
  have hA0 : ∀ n ∉ s₁, iteratedDeriv n q₁ 0 = 0 := fun n hn => by
    by_contra h'
    exact hn (hfin.mem_toFinset.mpr (Or.inl h'))
  have hB0 : ∀ n ∉ s₁, iteratedDeriv n r₂ 0 = 0 := fun n hn => by
    by_contra h'
    exact hn (hfin.mem_toFinset.mpr (Or.inr h'))
  have hp1 := eventuallyEq_poly_of_iteratedDeriv (hq₁.congr hq₁e.symm) s₁ hA0
  have hp2 := eventuallyEq_poly_of_iteratedDeriv (hr₂.congr hr₂e.symm) s₁ hB0
  set T₁ : ℝ[X] := ∑ n ∈ s₁, C (iteratedDeriv n q₁ 0 / n.factorial) * X ^ n
  set T₂ : ℝ[X] := ∑ n ∈ s₁, C (iteratedDeriv n r₂ 0 / n.factorial) * X ^ n
  have key : ∀ (Ψk : ℝ → ℝ) (T : ℝ[X]), AnalyticOnNhd ℝ Ψk univ →
      (∀ᶠ z in 𝓝 (0 : ℝ), z ^ (N + 2) * Ψk z = D z * T.eval z) →
      ∀ z, z ^ (N + 2) * Ψk z = D z * T.eval z := by
    intro Ψk T hΨk hev z
    have han : AnalyticOnNhd ℝ (fun z => z ^ (N + 2) * Ψk z - D z * T.eval z) univ :=
      fun z _ => ((analyticAt_id.pow _).mul (hΨk z (mem_univ _))).sub
        ((hD z (mem_univ _)).mul (AnalyticOnNhd.eval_polynomial T z (mem_univ _)))
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ 0) (hev.mono fun z hz => by simp [hz])
    exact sub_eq_zero.mp (this (mem_univ z))
  refine ⟨N + 2, X ^ 2 * T₁, T₂, fun z => ⟨key Ψ₁ _ hΨ₁ ?_ z, key Ψ₂ _ hΨ₂ ?_ z⟩⟩
  · filter_upwards [hPev, hp1] with z hPz hz
    obtain ⟨h1, h2, h3, -⟩ := hPz
    rw [h1, eval_mul, eval_pow, eval_X, ← hz, h3]
    field_simp
    ring
  · filter_upwards [hPev, hp2] with z hPz hz
    obtain ⟨h1, h2, -, h4⟩ := hPz
    rw [h1, ← hz, h4]
    field_simp
    ring

/-! ### Laurent polynomials in the form `∑_{e ∈ S} c_e z^e` -/

/-- The exponents `-N, …, D - N` of `T / z^N` for a polynomial `T` of degree at most `D`. -/
def lexps (N D : ℕ) : Finset ℤ := (Finset.range (D + 1)).image fun n : ℕ => (n : ℤ) - N

/-- The coefficient of `z^e` in `T / z^N`. -/
noncomputable def lcoeff (T : ℝ[X]) (N : ℕ) (e : ℤ) : ℝ :=
  if -(N : ℤ) ≤ e then T.coeff (e + N).toNat else 0

/-- `T(z) / z^N = ∑_{e} c_e z^e` for `z ≠ 0`. -/
theorem eval_div_pow_eq_sum {T : ℝ[X]} {N D : ℕ} (hD : T.natDegree ≤ D) {z : ℝ} (hz : z ≠ 0) :
    T.eval z / z ^ N = ∑ e ∈ lexps N D, lcoeff T N e * z ^ e := by
  rw [lexps, Finset.sum_image (fun a _ b _ hab => by simpa using hab),
    eval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [lcoeff]
  rw [ite_eq_left (by omega), show ((n : ℤ) - N + N).toNat = n by omega, zpow_sub₀ hz,
    zpow_natCast, zpow_natCast]
  ring

/-- The coefficients outside `lexps` vanish. -/
theorem lcoeff_eq_zero_of_notMem {T : ℝ[X]} {N D : ℕ} (hD : T.natDegree ≤ D) {e : ℤ}
    (he : e ∉ lexps N D) : lcoeff T N e = 0 := by
  unfold lcoeff
  split_ifs with h1
  · refine coeff_eq_zero_of_natDegree_lt ?_
    by_contra hle
    apply he
    refine Finset.mem_image.mpr ⟨(e + N).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · rfl

/-- If only the coefficient of `z` survives, `T / z^N = c z`. -/
theorem eval_div_pow_eq_of_lcoeff {T : ℝ[X]} {N : ℕ} (h1 : ∀ e : ℤ, e ≠ 1 → lcoeff T N e = 0)
    {z : ℝ} (hz : z ≠ 0) : T.eval z / z ^ N = lcoeff T N 1 * z := by
  rw [eval_div_pow_eq_sum (le_refl T.natDegree) hz]
  by_cases h1m : (1 : ℤ) ∈ lexps N T.natDegree
  · rw [Finset.sum_eq_single 1 (fun e _ he => by rw [h1 e he, zero_mul])
      (fun h' => absurd h1m h'), zpow_one]
  · rw [lcoeff_eq_zero_of_notMem (le_refl _) h1m, zero_mul]
    exact Finset.sum_eq_zero fun e he => by
      rw [h1 e (fun h' => h1m (h' ▸ he)), zero_mul]

/-! ### Exact pairs -/

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- At a neuron without bias, `t = 0` forces `u = 0`: all weights into the neuron vanish. -/
theorem pa_eq_zero_of_tw_eq_zero (σ : ℝ → ℝ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) {θ : (layered d wb).Param} (ht : tw θ v = 0) (x : ℝ) :
    pa σ θ x v = 0 := by
  have hw : ∀ a, Graph.weight θ a v = 0 := by
    intro a
    have h1 : ∑ a, Graph.weight θ a v ^ 2 = 0 := by
      unfold tw at ht
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (Graph.weight θ a v))).mp h1
      a (Finset.mem_univ _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  unfold pa
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ hv, add_zero]
  exact Finset.sum_eq_zero fun a _ => by rw [hw a, zero_mul]

/-- **Cleared exactness gives Laurent quotients.** At a neuron `v` without bias let
`σ'(u) F^x g = Ψ₁(u) + t Ψ₂(u)` on `O × J`, with `Ψ₁`, `Ψ₂` analytic. If at some `θ₁ ∈ O` the
function `u = u_v(θ₁, ·)` vanishes nowhere on `S ⊆ J` and takes infinitely many values there,
and `t(θ₁) ≠ 0`, then `z^N Ψ_k = σ' T_k` with polynomials `T_k`. -/
theorem laurent_of_cleared {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hσ' : ∃ z, deriv σ z ≠ 0)
    {v : LayeredVertex d} (hv : ¬ (layered d wb).biased v) {O : Set (layered d wb).Param}
    (hO : IsOpen O) {J : Set ℝ} {g : (layered d wb).Param → ℝ} {Ψ₁ Ψ₂ : ℝ → ℝ}
    (hΨ₁ : AnalyticOnNhd ℝ Ψ₁ univ) (hΨ₂ : AnalyticOnNhd ℝ Ψ₂ univ)
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = Ψ₁ (pa σ θ x v) + tw θ v * Ψ₂ (pa σ θ x v))
    {θ₁ : (layered d wb).Param} (hθ₁ : θ₁ ∈ O) {S : Set ℝ} (hSJ : S ⊆ J)
    (hu0 : ∀ x ∈ S, pa σ θ₁ x v ≠ 0) (hinf : ((fun x => pa σ θ₁ x v) '' S).Infinite)
    (ht : tw θ₁ v ≠ 0) :
    ∃ (N : ℕ) (T₁ T₂ : ℝ[X]), ∀ z, z ^ N * Ψ₁ z = deriv σ z * T₁.eval z ∧
      z ^ N * Ψ₂ z = deriv σ z * T₂.eval z := by
  have hσc : ContDiff ℝ ∞ σ := hσ.contDiff
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℝ), ∃ w ∈ varSp σ θ₁ v, ∀ x ∈ S,
      deriv σ (s * pa σ θ₁ x v) * w x
        = Ψ₁ (s * pa σ θ₁ x v) + s ^ 2 * (tw θ₁ v * Ψ₂ (s * pa σ θ₁ x v)) := by
    have hI : ∀ᶠ s in 𝓝 (1 : ℝ), scaleRow v s θ₁ ∈ O ∧ s ≠ 0 := by
      refine ((continuous_scaleRow v θ₁).continuousAt.eventually_mem ?_).and
        (eventually_ne_nhds one_ne_zero)
      show O ∈ 𝓝 (scaleRow v 1 θ₁)
      rw [scaleRow_one]
      exact hO.mem_nhds hθ₁
    refine (hI.filter_mono nhdsWithin_le_nhds).frequently.mono fun s hs => ?_
    obtain ⟨hsO, hs0⟩ := hs
    refine ⟨_, varSp_scaleRow_le hσc hv hs0 θ₁
      (fderiv_gradient_mem_varSp σ g (scaleRow v s θ₁) v), fun x hx => ?_⟩
    have h1 := hid _ hsO x (hSJ hx)
    rw [pa_scaleRow σ hv, tw_scaleRow] at h1
    rw [h1]
    ring
  obtain ⟨N, T₁, T₂, hT⟩ := laurent_of_scale (u := fun x => pa σ θ₁ x v) (D := deriv σ)
    (Ψ₂ := fun z => tw θ₁ v * Ψ₂ z) hσ.deriv hσ' hΨ₁
    (fun z _ => analyticAt_const.mul (hΨ₂ z (mem_univ _))) hu0 hinf hfreq
  refine ⟨N, T₁, C (tw θ₁ v)⁻¹ * T₂, fun z => ⟨(hT z).1, ?_⟩⟩
  have h2 := (hT z).2
  rw [eval_mul, eval_C]
  field_simp
  linear_combination h2

/-- **The exact pair of a cleared identity.** If `σ'(u) F^x g = Ψ₁(u) + t Ψ₂(u)` on `O × J` and
`z^N Ψ_k = σ' T_k`, then `(T₁ / z^N, T₂ / z^N)` is exact at `v`, provided `u ≠ 0` and
`σ'(u) ≠ 0` at some point of `O × J`. -/
theorem exactAt_of_cleared {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {v : LayeredVertex d}
    {O : Set (layered d wb).Param} (hO : IsOpen O) {J : Set ℝ} (hJ : IsOpen J)
    {g : (layered d wb).Param → ℝ} (hg : ContDiffOn ℝ ∞ g O) {Ψ₁ Ψ₂ : ℝ → ℝ}
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = Ψ₁ (pa σ θ x v) + tw θ v * Ψ₂ (pa σ θ x v))
    {N : ℕ} {T₁ T₂ : ℝ[X]} (hT : ∀ z, z ^ N * Ψ₁ z = deriv σ z * T₁.eval z ∧
      z ^ N * Ψ₂ z = deriv σ z * T₂.eval z)
    {θ₁ : (layered d wb).Param} (hθ₁ : θ₁ ∈ O) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    (hu : pa σ θ₁ x₁ v ≠ 0) (hd : deriv σ (pa σ θ₁ x₁ v) ≠ 0) :
    ExactAt wb σ v (fun z => T₁.eval z / z ^ N) (fun z => T₂.eval z / z ^ N) := by
  have hcont : Continuous (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) :=
    (contDiff_pa_prod hσ v (n := 0)).continuous
  have hdc : Continuous (deriv σ) := (hσ.deriv.contDiff (n := 0)).continuous
  set U := {q : (layered d wb).Param × ℝ | q.1 ∈ O ∧ q.2 ∈ J ∧ pa σ q.1 q.2 v ≠ 0 ∧
    deriv σ (pa σ q.1 q.2 v) ≠ 0} with hUdef
  have hU : IsOpen U :=
    (hO.preimage continuous_fst).inter ((hJ.preimage continuous_snd).inter
      ((isOpen_ne_fun hcont continuous_const).inter
        (isOpen_ne_fun (hdc.comp hcont) continuous_const)))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (θ₁, x₁) ⟨hθ₁, hx₁, hu, hd⟩
  have hmem : ∀ θ ∈ ball θ₁ r, ∀ x ∈ ball x₁ r, (θ, x) ∈ U := fun θ hθ x hx =>
    hball (by rw [← ball_prod_same]; exact ⟨hθ, hx⟩)
  refine ⟨ball θ₁ r, isOpen_ball, ⟨θ₁, mem_ball_self hr⟩, ball x₁ r, isOpen_ball,
    ⟨x₁, mem_ball_self hr⟩, g, hg.mono fun θ hθ => (hmem θ hθ x₁ (mem_ball_self hr)).1,
    fun θ hθ x hx => ?_⟩
  obtain ⟨hθO, hxJ, hu', hd'⟩ := hmem θ hθ x hx
  have h1 := hid θ hθO x hxJ
  have h2 := hT (pa σ θ x v)
  have hun : pa σ θ x v ^ N ≠ 0 := pow_ne_zero N hu'
  show fderiv ℝ g θ _ = T₁.eval (pa σ θ x v) / pa σ θ x v ^ N
    + tw θ v * (T₂.eval (pa σ θ x v) / pa σ θ x v ^ N)
  have e : deriv σ (pa σ θ x v) * pa σ θ x v ^ N * (T₁.eval (pa σ θ x v) / pa σ θ x v ^ N
      + tw θ v * (T₂.eval (pa σ θ x v) / pa σ θ x v ^ N))
      = deriv σ (pa σ θ x v) * T₁.eval (pa σ θ x v)
        + tw θ v * (deriv σ (pa σ θ x v) * T₂.eval (pa σ θ x v)) := by
    field_simp
  apply mul_left_cancel₀ (mul_ne_zero hd' hun)
  rw [e]
  linear_combination (pa σ θ x v ^ N) * h1 + h2.1 + tw θ v * h2.2

/-- **All exact Laurent pairs with `b_{-1} = 0` are trivial** at the neuron `v`, in a network
without biases: the hypothesis of Lemma `na-lem:single` (b) on the network of depth `k - 1`. -/
def LaurentTrivialAt (σ : ℝ → ℝ) (v : LayeredVertex d) : Prop :=
  ∀ (A B : ℝ → ℝ) (S : Finset ℤ) (a b : ℤ → ℝ), ExactAt False σ v A B →
    (∀ z ≠ 0, A z = ∑ e ∈ S, a e * z ^ e) → (∀ z ≠ 0, B z = ∑ e ∈ S, b e * z ^ e) →
    b (-1) = 0 → ∀ e ∈ S, e ≠ 1 → a e = 0 ∧ b e = 0

/-- **A cleared identity at a neuron where all Laurent pairs are trivial.** Under the
hypotheses of `laurent_of_cleared`, at a point `(θ₁, x₁)` with `u ≠ 0`, `σ'(u) ≠ 0` and
`∂_x u ≠ 0`, the quotients `Ψ_k / σ'` are `T_k / z^N`, and if the coefficient of `z^{-1}` in
`T₂ / z^N` vanishes, then all coefficients other than that of `z` vanish. -/
theorem laurent_trivial_of_cleared {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hσ' : ∃ z, deriv σ z ≠ 0) {v : LayeredVertex d} (hv : ¬ (layered d False).biased v)
    (hIH : LaurentTrivialAt σ v) {O : Set (layered d False).Param} (hO : IsOpen O) {J : Set ℝ}
    (hJ : IsOpen J) {g : (layered d False).Param → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {Ψ₁ Ψ₂ : ℝ → ℝ} (hΨ₁ : AnalyticOnNhd ℝ Ψ₁ univ) (hΨ₂ : AnalyticOnNhd ℝ Ψ₂ univ)
    (hid : ∀ θ ∈ O, ∀ x ∈ J, deriv σ (pa σ θ x v) * fderiv ℝ g θ (∇ (fun θ' => pa σ θ' x v) θ)
      = Ψ₁ (pa σ θ x v) + tw θ v * Ψ₂ (pa σ θ x v))
    {θ₁ : (layered d False).Param} (hθ₁ : θ₁ ∈ O) {x₁ : ℝ} (hx₁ : x₁ ∈ J)
    (hu : pa σ θ₁ x₁ v ≠ 0) (hd : deriv σ (pa σ θ₁ x₁ v) ≠ 0)
    (hder : deriv (fun x => pa σ θ₁ x v) x₁ ≠ 0) :
    ∃ (N : ℕ) (T₁ T₂ : ℝ[X]), (∀ z, z ^ N * Ψ₁ z = deriv σ z * T₁.eval z ∧
      z ^ N * Ψ₂ z = deriv σ z * T₂.eval z) ∧
      (lcoeff T₂ N (-1) = 0 → ∀ e : ℤ, e ≠ 1 → lcoeff T₁ N e = 0 ∧ lcoeff T₂ N e = 0) := by
  set u : ℝ → ℝ := fun x => pa σ θ₁ x v with hu_def
  have hua : ∀ x, AnalyticAt ℝ u x := fun x => analyticAt_pa_input hσ θ₁ v x
  have hucont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hua x).continuousAt
  -- an interval around `x₁` on which `u ≠ 0`
  have hSo : IsOpen (J ∩ {x | u x ≠ 0}) := hJ.inter (isOpen_ne_fun hucont continuous_const)
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hSo x₁ ⟨hx₁, hu⟩
  have hinf : (u '' ball x₁ r).Infinite := by
    have hev := ((hua x₁).differentiableAt.hasDerivAt).eventually_ne hder (c := u x₁)
    obtain ⟨x₂, hx₂, hx₂r⟩ := (hev.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₁ hr))).exists
    have hpc : IsPreconnected (u '' ball x₁ r) :=
      (convex_ball x₁ r).isPreconnected.image u hucont.continuousOn
    have h1 : u x₁ ∈ u '' ball x₁ r := ⟨x₁, mem_ball_self hr, rfl⟩
    have h2 : u x₂ ∈ u '' ball x₁ r := ⟨x₂, hx₂r, rfl⟩
    rcases lt_or_gt_of_ne hx₂ with hlt | hlt
    · exact (Set.Icc_infinite hlt).mono (hpc.Icc_subset h2 h1)
    · exact (Set.Icc_infinite hlt).mono (hpc.Icc_subset h1 h2)
  have ht : tw θ₁ v ≠ 0 := fun h0 => hu (pa_eq_zero_of_tw_eq_zero σ hv h0 x₁)
  obtain ⟨N, T₁, T₂, hT⟩ := laurent_of_cleared hσ hσ' hv hO hΨ₁ hΨ₂ hid hθ₁
    (fun x hx => (hrS hx).1) (fun x hx => (hrS hx).2) hinf ht
  refine ⟨N, T₁, T₂, hT, fun hb e he => ?_⟩
  have hex := exactAt_of_cleared hσ hO hJ hg hid hT hθ₁ hx₁ hu hd
  set Dg := max T₁.natDegree T₂.natDegree
  have hD1 : T₁.natDegree ≤ Dg := le_max_left _ _
  have hD2 : T₂.natDegree ≤ Dg := le_max_right _ _
  by_cases hmem : e ∈ lexps N Dg
  · exact hIH _ _ (lexps N Dg) (lcoeff T₁ N) (lcoeff T₂ N) hex
      (fun z hz => eval_div_pow_eq_sum hD1 hz) (fun z hz => eval_div_pow_eq_sum hD2 hz) hb
      e hmem he
  · exact ⟨lcoeff_eq_zero_of_notMem hD1 hmem, lcoeff_eq_zero_of_notMem hD2 hmem⟩

end NonPoly

end ConservationLaws
