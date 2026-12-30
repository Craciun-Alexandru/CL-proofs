/-
Lemma `na-lem:single` (b) for exact pairs of meromorphic functions (`app-sec:laws`,
`appendix/c-no-laws.tex`).

The pairs of the lemma are pairs `(A, B)` of meromorphic functions on `ℝ`, exact in the sense of
`DilCn.ExactMero`, and the hypothesis on `B` is that its Laurent coefficient `B_{-1}` at `0`
vanishes. The proof reduces to the case of Laurent polynomials (`NonPoly.exactAt_laurent_odd`,
`NonPoly.exactAt_laurent_trivial`): by `DilCn.ExactMero.laurent` the components are Laurent
polynomials, and the exactness passes to the Laurent polynomials on a smaller open set
(`exactAt_of_exactMero`). Conversely an exact pair of Laurent polynomials is an exact pair of
meromorphic functions (`laurentTrivialAt_of_meroTrivialAt`).

* `exactMero_odd`: the first assertion, `A` and `B` are odd polynomials.
* `MeroTrivialAt`, `meroTrivialAt_top`: the second assertion, `(A, B)` is trivial.
-/
import ConservationLaws.Appendix.DilCn
import ConservationLaws.NonPoly.DescentStep

namespace ConservationLaws

namespace Appendix

namespace DilSingle

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Filter Module Metric Polynomial NonPoly DilMero DilCn

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Laurent polynomials -/

/-- The coefficient of `z^e` in `P(z) / z^N`. -/
noncomputable def lcP (P : ℝ[X]) (N : ℕ) (e : ℤ) : ℝ :=
  if 0 ≤ e + N then P.coeff (e + N).toNat else 0

/-- The exponents of `P(z) / z^N`. -/
noncomputable def expS (P : ℝ[X]) (N : ℕ) : Finset ℤ :=
  (Finset.range (P.natDegree + 1)).image fun k : ℕ => (k : ℤ) - N

theorem lcP_natCast_sub (P : ℝ[X]) (N k : ℕ) : lcP P N ((k : ℤ) - N) = P.coeff k := by
  rw [lcP, ite_eq_left (by omega)]
  congr 1
  omega

theorem mem_expS {P : ℝ[X]} {k : ℕ} (hk : P.coeff k ≠ 0) (N : ℕ) : (k : ℤ) - N ∈ expS P N :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk)))

/-- `P(z) / z^N = ∑_{e ∈ S} P_{e+N} z^e` for `z ≠ 0`, for every finite set `S` of exponents
containing those of `P / z^N`. -/
theorem eval_div_eq_sum (P : ℝ[X]) (N : ℕ) {S : Finset ℤ} (hS : expS P N ⊆ S) {z : ℝ}
    (hz : z ≠ 0) : P.eval z / z ^ N = ∑ e ∈ S, lcP P N e * z ^ e := by
  rw [← Finset.sum_subset hS fun e _ he => ?_]
  · rw [expS, Finset.sum_image fun a _ b _ hab => by simpa using hab, eval_eq_sum_range,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lcP_natCast_sub, zpow_sub₀ hz, zpow_natCast, zpow_natCast, mul_div_assoc]
  · rw [lcP]
    split_ifs with h0
    · have hk : P.natDegree < (e + N).toNat := by
        by_contra hle
        apply he
        refine Finset.mem_image.mpr ⟨(e + N).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        omega
      rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]
    · rw [zero_mul]

/-- The derivatives of a polynomial at `0`. -/
theorem iteratedDeriv_eval_zero (P : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => P.eval z) 0 = k.factorial * P.coeff k := by
  rw [NonPoly.iteratedDeriv_eval]
  show eval 0 _ = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

/-- The coefficients of the Laurent form of `ExactMero.laurent` are the Laurent coefficients. -/
theorem lcP_eq_lc {B : ℝ → ℝ} {N : ℕ} {P : ℝ[X]}
    (hP : ∀ k, P.coeff k = iteratedDeriv k (fun z => z ^ N * B z) 0 / k.factorial) (e : ℤ) :
    lcP P N e = lc B N e := by
  rw [lcP, lc, lcoef]
  split_ifs
  · rw [hP]
  · rfl

/-- The points `y ≠ 0` near `z`. -/
theorem eventually_ne_zero_nhdsNE (z : ℝ) : ∀ᶠ y in 𝓝[≠] z, y ≠ 0 := by
  by_cases hz : z = 0
  · subst hz
    exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)

/-- An identity between a meromorphic function and a continuous function at the points `z ≠ 0`
where the first is analytic holds at all points where it is analytic. -/
theorem eq_of_ne_zero {A Q : ℝ → ℝ} (hA : MeromorphicOn A univ) (hQ : Continuous Q)
    (hAQ : ∀ z, z ≠ 0 → AnalyticAt ℝ A z → A z = Q z) :
    ∀ z, AnalyticAt ℝ A z → A z = Q z := by
  intro z hz
  have hev : ∀ᶠ y in 𝓝[≠] z, A y = Q y := by
    filter_upwards [(hA z (mem_univ _)).eventually_analyticAt, eventually_ne_zero_nhdsNE z]
      with y hy hy0
    exact hAQ y hy0 hy
  exact tendsto_nhds_unique (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h' => h'.symm))

/-- `P / z^N` with only positive odd exponents is an odd polynomial. -/
theorem odd_poly_of_laurent {P : ℝ[X]} {N : ℕ}
    (hodd : ∀ k, P.coeff k ≠ 0 → 0 < (k : ℤ) - N ∧ Odd ((k : ℤ) - N)) :
    ∃ Q : ℝ[X], (∀ z, z ≠ 0 → P.eval z / z ^ N = Q.eval z) ∧ ∀ j, Q.coeff j ≠ 0 → Odd j := by
  set Q : ℝ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k) * X ^ (k - N)
  refine ⟨Q, fun z hz => ?_, fun j hj => ?_⟩
  · rw [eval_eq_sum_range (p := P), Finset.sum_div]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · have hkN : N ≤ k := by have := (hodd k hk).1; omega
      rw [mul_div_assoc, pow_sub₀ _ hz hkN, div_eq_mul_inv]
  · simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow] at hj
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    split_ifs at hk with hjk
    · obtain ⟨hpos, ho⟩ := hodd k hk
      rw [Int.odd_iff] at ho
      rw [Nat.odd_iff]
      omega
    · exact absurd rfl hk

/-! ### From meromorphic pairs to Laurent pairs and back -/

/-- **Exactness passes to the Laurent forms.** Let `(A, B)` be an exact pair of meromorphic
functions at a neuron of the layer `m + 1 ≥ 1` of a network without biases, and let `L_A`, `L_B`
agree with `A`, `B` at the points `z ≠ 0` where these are analytic. Then `(L_A, L_B)` is exact
in the sense of `NonPoly.ExactAt`. -/
theorem exactAt_of_exactMero {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1)
    (j : Fin (d ⟨m + 1, hm⟩)) {A B LA LB : ℝ → ℝ} (hA : MeromorphicOn A univ)
    (hB : MeromorphicOn B univ) (hLA : ∀ z, z ≠ 0 → AnalyticAt ℝ A z → A z = LA z)
    (hLB : ∀ z, z ≠ 0 → AnalyticAt ℝ B z → B z = LB z)
    (hex : ExactMero False σ ⟨⟨m + 1, hm⟩, j⟩ A B) :
    ExactAt False σ ⟨⟨m + 1, hm⟩, j⟩ LA LB := by
  set v : LayeredVertex d := ⟨⟨m + 1, hm⟩, j⟩ with hv
  obtain ⟨O, hO, hOne, J, hJ, hJne, Φ, hΦ, hid⟩ := hex
  obtain ⟨θ, hθO, hθn⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  set u : ℝ → ℝ := fun x => pa σ θ x v with hu
  have hua : AnalyticOnNhd ℝ u univ := fun x _ => analyticAt_pa_input hσ θ v x
  obtain ⟨x, x', hxx⟩ := hθn
  obtain ⟨x₀, hx₀⟩ := hJne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ x₀ hx₀
  -- `u` is not constant on a ball in `J`
  obtain ⟨y₁, hy₁, y₂, hy₂, hlt⟩ : ∃ y₁ ∈ ball x₀ r, ∃ y₂ ∈ ball x₀ r, u y₁ < u y₂ := by
    by_contra hcon
    push Not at hcon
    have hev : u =ᶠ[𝓝 x₀] fun _ => u x₀ :=
      Filter.eventually_of_mem (ball_mem_nhds x₀ hr) fun y hy =>
        le_antisymm (hcon x₀ (mem_ball_self hr) y hy) (hcon y hy x₀ (mem_ball_self hr))
    have := hua.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ x₀) hev
    exact hxx ((this (mem_univ x)).trans (this (mem_univ x')).symm)
  have hIcc : Icc (u y₁) (u y₂) ⊆ u '' ball x₀ r :=
    ((convex_ball x₀ r).isPreconnected.image u
      (continuous_iff_continuousAt.mpr fun y => (hua y (mem_univ _)).continuousAt).continuousOn
      ).Icc_subset ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  -- a value of `u` where `A` and `B` are analytic and which is not `0`
  set c := (u y₁ + u y₂) / 2
  have hcI : c ∈ Ioo (u y₁) (u y₂) := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  obtain ⟨z, hzI, hzA, hzB, hz0⟩ : ∃ z, z ∈ Ioo (u y₁) (u y₂) ∧ AnalyticAt ℝ A z ∧
      AnalyticAt ℝ B z ∧ z ≠ 0 := by
    have hI : ∀ᶠ z in 𝓝[≠] c, z ∈ Ioo (u y₁) (u y₂) := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hcI)
    exact (hI.and
      (((hA c (mem_univ _)).eventually_analyticAt).and
        (((hB c (mem_univ _)).eventually_analyticAt).and (eventually_ne_zero_nhdsNE c)))).exists
  obtain ⟨x₁, hx₁, hux₁⟩ := hIcc (Ioo_subset_Icc_self hzI)
  -- the open set where everything is defined
  have hcont : Continuous (fun q : (layered d False).Param × ℝ => pa σ q.1 q.2 v) :=
    (contDiff_pa_prod hσ _ (n := 0)).continuous
  set U := {q : (layered d False).Param × ℝ | q.1 ∈ O ∧ q.2 ∈ J ∧ pa σ q.1 q.2 v ≠ 0 ∧
    AnalyticAt ℝ A (pa σ q.1 q.2 v) ∧ AnalyticAt ℝ B (pa σ q.1 q.2 v)}
  have hU : IsOpen U :=
    (hO.preimage continuous_fst).inter ((hJ.preimage continuous_snd).inter
      ((isOpen_ne_fun hcont continuous_const).inter
        ((isOpen_analyticAt (𝕜 := ℝ) (f := A)).preimage hcont |>.inter
          ((isOpen_analyticAt (𝕜 := ℝ) (f := B)).preimage hcont))))
  have hq₁ : (θ, x₁) ∈ U := by
    have e : pa σ θ x₁ v = z := hux₁
    exact ⟨hθO, hball hx₁, by rw [e]; exact hz0, by rw [e]; exact hzA, by rw [e]; exact hzB⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU _ hq₁
  have hmem : ∀ θ' ∈ ball θ ε, ∀ x' ∈ ball x₁ ε, (θ', x') ∈ U := fun θ' hθ' x' hx' =>
    hεU (by rw [← ball_prod_same]; exact ⟨hθ', hx'⟩)
  refine ⟨ball θ ε, isOpen_ball, ⟨θ, mem_ball_self hε⟩, ball x₁ ε, isOpen_ball,
    ⟨x₁, mem_ball_self hε⟩, Φ, hΦ.mono fun θ' hθ' => (hmem θ' hθ' x₁ (mem_ball_self hε)).1,
    fun θ' hθ' x' hx' => ?_⟩
  obtain ⟨hθ'O, hx'J, hu0, hAa, hBa⟩ := hmem θ' hθ' x' hx'
  rw [hid θ' hθ'O x' hx'J hAa hBa, hLA _ hu0 hAa, hLB _ hu0 hBa]

/-- A Laurent polynomial `∑_{e ∈ S} a_e z^e` (any value at `0`) is meromorphic. -/
theorem meromorphicOn_of_laurent {A : ℝ → ℝ} (S : Finset ℤ) (a : ℤ → ℝ)
    (hA : ∀ z ≠ 0, A z = ∑ e ∈ S, a e * z ^ e) : MeromorphicOn A univ := fun z _ => by
  have h1 : MeromorphicAt (fun y => ∑ e ∈ S, a e * y ^ e) z :=
    MeromorphicAt.fun_sum fun e _ => (MeromorphicAt.const (a e) z).mul ((MeromorphicAt.id z).zpow e)
  exact h1.congr ((eventually_ne_zero_nhdsNE z).mono fun y hy => (hA y hy).symm)

/-- A Laurent polynomial is analytic away from `0`. -/
theorem analyticAt_of_laurent {A : ℝ → ℝ} (S : Finset ℤ) (a : ℤ → ℝ)
    (hA : ∀ z ≠ 0, A z = ∑ e ∈ S, a e * z ^ e) {z : ℝ} (hz : z ≠ 0) : AnalyticAt ℝ A z := by
  have h1 : AnalyticAt ℝ (fun y => ∑ e ∈ S, a e * y ^ e) z :=
    Finset.analyticAt_fun_sum S fun e _ => analyticAt_const.mul (analyticAt_id.zpow hz)
  have h2 : ∀ᶠ y in 𝓝 z, y ≠ 0 := isOpen_ne.mem_nhds hz
  exact h1.congr (h2.mono fun y hy => (hA y hy).symm)

/-- For a Laurent polynomial `B = ∑_{e ∈ S} b_e z^e` there is a representation `z^N B` analytic at
`0` whose coefficient `B_{-1}` is `b_{-1}` (or `0` if `-1 ∉ S`). -/
theorem exists_rep_of_laurent {B : ℝ → ℝ} (S : Finset ℤ) (b : ℤ → ℝ)
    (hB : ∀ z ≠ 0, B z = ∑ e ∈ S, b e * z ^ e) (hb : b (-1) = 0) :
    ∃ N : ℕ, AnalyticAt ℝ (fun z => z ^ N * B z) 0 ∧ lc B N (-1) = 0 := by
  set N : ℕ := (∑ e ∈ S, e.natAbs) + 1 with hN
  have hNe : ∀ e ∈ S, 1 ≤ e + N := by
    intro e he
    have : e.natAbs ≤ ∑ e ∈ S, e.natAbs := Finset.single_le_sum (f := fun k : ℤ => k.natAbs)
      (fun _ _ => Nat.zero_le _) he
    omega
  set Q : ℝ[X] := ∑ e ∈ S, C (b e) * X ^ (e + N).toNat with hQ
  have hEq : (fun z => z ^ N * B z) = fun z => Q.eval z := by
    funext z
    simp only [hQ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow (by omega), zero_mul]
      refine (Finset.sum_eq_zero fun e he => ?_).symm
      rw [zero_pow (by have := hNe e he; omega), mul_zero]
    · rw [hB z hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← zpow_natCast z (e + N).toNat, Int.toNat_of_nonneg (by have := hNe e he; omega),
        zpow_add₀ hz, zpow_natCast]
      ring
  refine ⟨N, by rw [hEq]; exact AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) Q 0 (mem_univ _), ?_⟩
  rw [lc, lcoef, hEq, ite_eq_left (by omega), iteratedDeriv_eval_zero]
  have hcoeff : Q.coeff (-1 + (N : ℤ)).toNat = 0 := by
    simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun e he => ?_
    split_ifs with he'
    · have : e = -1 := by have := hNe e he; omega
      rw [this, hb]
    · rfl
  rw [hcoeff, mul_zero, zero_div]

/-! ### Lemma `na-lem:single` (b) -/

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)
  (hd1 : d ⟨m + 1, by omega⟩ = 1) (j : Fin (d ⟨m + 2, hk⟩))

include hd in
/-- The Laurent form of an exact meromorphic pair at `topV`, with a common set of exponents
containing `1`. -/
theorem laurent_form (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (hd0 : d 0 = 1)
    {A B : ℝ → ℝ} (hA : MeromorphicOn A univ) (hB : MeromorphicOn B univ) {NA NB : ℕ}
    (hNA : AnalyticAt ℝ (fun z => z ^ NA * A z) 0) (hNB : AnalyticAt ℝ (fun z => z ^ NB * B z) 0)
    (hex : ExactMero False σ (topV hk j) A B) :
    ∃ (PA PB : ℝ[X]) (S : Finset ℤ), 1 ∈ S ∧ expS PA NA ⊆ S ∧ expS PB NB ⊆ S ∧
      (∀ z, z ≠ 0 → AnalyticAt ℝ A z → A z = ∑ e ∈ S, lcP PA NA e * z ^ e) ∧
      (∀ z, z ≠ 0 → AnalyticAt ℝ B z → B z = ∑ e ∈ S, lcP PB NB e * z ^ e) ∧
      (∀ e, lcP PB NB e = lc B NB e) ∧
      ExactAt False σ (topV hk j) (fun z => ∑ e ∈ S, lcP PA NA e * z ^ e)
        (fun z => ∑ e ∈ S, lcP PB NB e * z ^ e) := by
  obtain ⟨⟨PA, hPA, -⟩, ⟨PB, hPB, hcB⟩⟩ :=
    ExactMero.laurent hσ hc hd hd0 (m := m + 1) hk j hA hB hNA hNB hex
  set S := insert 1 (expS PA NA ∪ expS PB NB)
  have hSA : expS PA NA ⊆ S :=
    (Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hSB : expS PB NB ⊆ S :=
    (Finset.subset_union_right).trans (Finset.subset_insert _ _)
  have hLA : ∀ z, z ≠ 0 → AnalyticAt ℝ A z → A z = ∑ e ∈ S, lcP PA NA e * z ^ e :=
    fun z hz hAz => by rw [hPA z hz hAz, eval_div_eq_sum PA NA hSA hz]
  have hLB : ∀ z, z ≠ 0 → AnalyticAt ℝ B z → B z = ∑ e ∈ S, lcP PB NB e * z ^ e :=
    fun z hz hBz => by rw [hPB z hz hBz, eval_div_eq_sum PB NB hSB hz]
  exact ⟨PA, PB, S, Finset.mem_insert_self _ _, hSA, hSB, hLA, hLB, lcP_eq_lc hcB,
    exactAt_of_exactMero hσ hc hd hd0 (m := m + 1) hk j hA hB hLA hLB hex⟩

include hd hd1 in
/-- **Lemma `na-lem:single` (b), first assertion**, for meromorphic pairs. In a network without
biases, let the layer `m + 1` consist of one neuron, and let `(A, B)` be an exact pair of
meromorphic functions at the neuron `v` of the layer `m + 2`, whose Laurent coefficient `B_{-1}`
at `0` vanishes. Then `A` and `B` are odd polynomials: they agree with odd polynomials at all
points where they are analytic. -/
theorem exactMero_odd (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c) (hd0 : d 0 = 1)
    {A B : ℝ → ℝ} (hA : MeromorphicOn A univ) (hB : MeromorphicOn B univ) {NA NB : ℕ}
    (hNA : AnalyticAt ℝ (fun z => z ^ NA * A z) 0) (hNB : AnalyticAt ℝ (fun z => z ^ NB * B z) 0)
    (hex : ExactMero False σ (topV hk j) A B) (hb : lc B NB (-1) = 0) :
    ∃ QA QB : ℝ[X], (∀ z, AnalyticAt ℝ A z → A z = QA.eval z) ∧
      (∀ z, AnalyticAt ℝ B z → B z = QB.eval z) ∧
      (∀ k, QA.coeff k ≠ 0 → Odd k) ∧ (∀ k, QB.coeff k ≠ 0 → Odd k) := by
  obtain ⟨PA, PB, S, -, hSA, hSB, hLA, hLB, hlc, hexL⟩ :=
    laurent_form hd hk j hσ hc hd0 hA hB hNA hNB hex
  have hodd := exactAt_laurent_odd hd hk hd1 j hσ hc hd0 hexL S (lcP PA NA) (lcP PB NB)
    (fun _ _ => rfl) (fun _ _ => rfl) (by rw [hlc, hb])
  obtain ⟨QA, hQA, hoA⟩ := odd_poly_of_laurent (P := PA) (N := NA) fun k hk' => by
    have := (hodd _ (hSA (mem_expS hk' NA))).1
    rw [lcP_natCast_sub] at this
    exact this hk'
  obtain ⟨QB, hQB, hoB⟩ := odd_poly_of_laurent (P := PB) (N := NB) fun k hk' => by
    have := (hodd _ (hSB (mem_expS hk' NB))).2
    rw [lcP_natCast_sub] at this
    exact this hk'
  refine ⟨QA, QB, eq_of_ne_zero hA (Polynomial.continuous QA) fun z hz hAz => ?_,
    eq_of_ne_zero hB (Polynomial.continuous QB) fun z hz hBz => ?_, hoA, hoB⟩
  · rw [hLA z hz hAz, ← eval_div_eq_sum PA NA hSA hz, hQA z hz]
  · rw [hLB z hz hBz, ← eval_div_eq_sum PB NB hSB hz, hQB z hz]

/-- **All exact meromorphic pairs with `B_{-1} = 0` are trivial** at the neuron `v`, in a network
without biases: the hypothesis of Lemma `na-lem:single` (b) on the network of depth `k - 1`, for
meromorphic pairs. Trivial means `A = α z` and `B = β z` at all points where they are
analytic. -/
def MeroTrivialAt (σ : ℝ → ℝ) (v : LayeredVertex d) : Prop :=
  ∀ A B : ℝ → ℝ, MeromorphicOn A univ → MeromorphicOn B univ → ExactMero False σ v A B →
    ∀ N : ℕ, AnalyticAt ℝ (fun z => z ^ N * B z) 0 → lc B N (-1) = 0 →
      ∃ α β : ℝ, (∀ z, AnalyticAt ℝ A z → A z = α * z) ∧ (∀ z, AnalyticAt ℝ B z → B z = β * z)

/-- The meromorphic hypothesis implies the hypothesis for Laurent polynomials. -/
theorem laurentTrivialAt_of_meroTrivialAt {v : LayeredVertex d} (hT : MeroTrivialAt σ v) :
    LaurentTrivialAt σ v := by
  intro A B S a b hex hA hB hb e he he1
  have hAm := meromorphicOn_of_laurent S a hA
  have hBm := meromorphicOn_of_laurent S b hB
  have hexM : ExactMero False σ v A B := by
    obtain ⟨O, hO, hOne, J, hJ, hJne, Φ, hΦ, hid⟩ := hex
    exact ⟨O, hO, hOne, J, hJ, hJne, Φ, hΦ, fun θ hθ x hx _ _ => hid θ hθ x hx⟩
  obtain ⟨N, hN, hlc⟩ := exists_rep_of_laurent S b hB hb
  obtain ⟨α, β, hα, hβ⟩ := hT A B hAm hBm hexM N hN hlc
  have hinf : ((fun z : ℝ => z) '' {z : ℝ | z ≠ 0}).Infinite := by
    rw [image_id']
    exact (finite_singleton (0 : ℝ)).infinite_compl
  -- the comparison of coefficients
  have hcmp : ∀ (c : ℤ → ℝ) (γ : ℝ), (∀ z ≠ 0, ∑ e ∈ S, c e * z ^ e = γ * z) → c e = 0 := by
    intro c γ hcz
    set F := insert 1 S
    set c' : ℤ → ℝ := fun k => (if k ∈ S then c k else 0) - (if k = 1 then γ else 0)
    have h0 := laurent_eq_zero (u := fun z : ℝ => z) (fun z hz => hz) hinf F c' (fun z hz => by
      simp only [c', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq' F 1, ite_eq_left (Finset.mem_insert_self 1 S),
        ← Finset.sum_subset (Finset.subset_insert 1 S) (fun k _ hk => by simp [hk]),
        Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk], hcz z hz, zpow_one, sub_self])
      e (Finset.mem_insert_of_mem he)
    simpa [c', he, he1] using h0
  refine ⟨hcmp a α fun z hz => ?_, hcmp b β fun z hz => ?_⟩
  · rw [← hA z hz, hα z (analyticAt_of_laurent S a hA hz)]
  · rw [← hB z hz, hβ z (analyticAt_of_laurent S b hB hz)]

include hd1 in
/-- **Lemma `na-lem:single` (b), second assertion**, for meromorphic pairs. In a network without
biases, let the layer `m + 1` consist of one neuron `v'` and let `v` be a neuron of the layer
`m + 2`. Assume that the networks ending at `v` and at `v'` have only constant laws, that all
exact meromorphic pairs at `v'` with `B_{-1} = 0` are trivial, and that `σ` satisfies `RelData`
with `P₂ = -R P₁`, where `R` is not of degree one. Then all exact meromorphic pairs at `v` with
`B_{-1} = 0` are trivial. -/
theorem meroTrivialAt_top (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd0 : d 0 = 1) (hlaw : NoLawAt False σ (topV hk j)) (hlaw' : NoLawAt False σ (lowV hd hk))
    (hIH : MeroTrivialAt σ (lowV hd hk)) (Rel : RelData σ) {R : ℝ[X]}
    (hRP : Rel.P2 = -(R * Rel.P1)) (hR : R.natDegree ≠ 1) :
    MeroTrivialAt σ (topV hk j) := by
  have hT := exactAt_laurent_trivial hd hk hd1 j hσ hc hd0 hlaw hlaw'
    (laurentTrivialAt_of_meroTrivialAt hIH) Rel hRP hR
  intro A B hA hB hex NB hNB hb
  obtain ⟨NA, hNA⟩ := hA 0 (mem_univ _)
  have hNA' : AnalyticAt ℝ (fun z => z ^ NA * A z) 0 := by simpa [smul_eq_mul] using hNA
  obtain ⟨PA, PB, S, h1S, -, -, hLA, hLB, hlc, hexL⟩ :=
    laurent_form hd hk j hσ hc hd0 hA hB hNA' hNB hex
  have hz := hT _ _ S (lcP PA NA) (lcP PB NB) hexL (fun _ _ => rfl) (fun _ _ => rfl)
    (by rw [hlc, hb])
  have hsum : ∀ c : ℤ → ℝ, (∀ e ∈ S, e ≠ 1 → c e = 0) → ∀ z : ℝ,
      ∑ e ∈ S, c e * z ^ e = c 1 * z := by
    intro c hc' z
    rw [Finset.sum_eq_single_of_mem 1 h1S fun e he he1 => by rw [hc' e he he1, zero_mul],
      zpow_one]
  refine ⟨lcP PA NA 1, lcP PB NB 1,
    eq_of_ne_zero hA (continuous_const.mul continuous_id) fun z hz0 hAz => ?_,
    eq_of_ne_zero hB (continuous_const.mul continuous_id) fun z hz0 hBz => ?_⟩
  · rw [hLA z hz0 hAz, hsum _ (fun e he he1 => (hz e he he1).1)]
  · rw [hLB z hz0 hBz, hsum _ (fun e he he1 => (hz e he he1).2)]

end DilSingle

end Appendix

end ConservationLaws
