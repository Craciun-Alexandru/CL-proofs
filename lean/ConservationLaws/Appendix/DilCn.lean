/-
Equation `na-eq:cn` for exact pairs of meromorphic functions, and the consequence that the
components of an exact pair are Laurent polynomials (paragraph "Exact functions" of
`app-sec:laws`, `appendix/c-no-laws.tex`).

A pair `(A, B)` of meromorphic functions on `ℝ` is exact for the scalar network ending at `v`
(`ExactMero`) if `F^x Φ = A(u(x)) + t B(u(x))` for `θ` in a nonempty open set and `x` in a
nonempty open set, at the points where `A` and `B` are analytic at `u(x)`. The Laurent
coefficients at `0` are taken from a representation `z^N A(z) = h(z)` with `h` analytic at `0`
(`lc A N n`); by `DilMero.lcoef_pow_mul` they do not depend on `N`.

* `ExactMero.coeff_mem_varSp`: equation `na-eq:cn`, `A_n u^n + t B_{n-2} u^{n-2} ∈ V_k` at the
  inputs with `u ≠ 0`, in a network without biases.
* `laurent_eq_zero`, `finite_coeff`: finitely many functions `α_n u^n + β_n u^{n+p}` in a
  finite-dimensional space.
* `laurent_of_finite_deriv`: a meromorphic function with finitely many nonzero Laurent
  coefficients at `0` is a Laurent polynomial.
* `ExactMero.laurent`: the components of an exact pair are Laurent polynomials.
-/
import ConservationLaws.Appendix.DilRemark
import ConservationLaws.NonPoly.Observations2
import ConservationLaws.NonPoly.Generic

namespace ConservationLaws

namespace Appendix

namespace DilCn

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Filter Module Metric Polynomial NonPoly DilMero

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The Laurent coefficient `A_n` of `A` at `0`, from the representation `z^N A(z)`. -/
noncomputable def lc (A : ℝ → ℝ) (N : ℕ) (n : ℤ) : ℝ := lcoef (fun z => z ^ N * A z) N n

/-- **The meromorphic pair `(A, B)` is exact for the scalar network ending at `v`**: there are a
nonempty open set `O` of parameters, a nonempty open set `J` of inputs and a smooth function `Φ`
on `O` with `F^x Φ = A(u(x)) + t B(u(x))` for `θ ∈ O` and `x ∈ J`, wherever `A` and `B` are
analytic at `u(x)`. -/
def ExactMero (wb : Prop) (σ : ℝ → ℝ) (v : LayeredVertex d) (A B : ℝ → ℝ) : Prop :=
  ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧
    ∃ Φ : (layered d wb).Param → ℝ, ContDiffOn ℝ ∞ Φ O ∧ ∀ θ ∈ O, ∀ x ∈ J,
      AnalyticAt ℝ A (pa σ θ x v) → AnalyticAt ℝ B (pa σ θ x v) →
      fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x v) θ) = A (pa σ θ x v) + tw θ v * B (pa σ θ x v)

theorem analyticAt_of_sq_mul {B : ℝ → ℝ} {y : ℝ} (hB : AnalyticAt ℝ (fun z => z ^ 2 * B z) y)
    (hy : y ≠ 0) : AnalyticAt ℝ B y := by
  have h1 : AnalyticAt ℝ (fun z => (z ^ 2)⁻¹ * (z ^ 2 * B z)) y :=
    ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hy)).mul hB
  refine h1.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  have : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp

/-- A neuron without bias whose incoming weights vanish has output zero. -/
theorem pa_eq_zero_of_tw {σ : ℝ → ℝ} {v : LayeredVertex d} (hv : ¬ (layered d wb).biased v)
    {θ : (layered d wb).Param} (htw : tw θ v = 0) (x : ℝ) : pa σ θ x v = 0 := by
  have hw : ∀ a, Graph.weight θ a v = 0 := by
    intro a
    have h1 : ∑ a, Graph.weight θ a v ^ 2 = 0 := by unfold tw at htw; linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)).mp h1 a
      (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  unfold pa
  rw [Graph.pre_eq, Graph.bias_of_not_biased _ hv, add_zero]
  simp [hw]

/-! ### Equation `na-eq:cn` -/

/-- **Equation `na-eq:cn`** for meromorphic pairs. Let `(A, B)` be an exact pair of meromorphic
functions at a neuron `v` without bias, with `z^{N_A} A` and `z^{N_B} B` analytic at `0`. Then on
a nonempty open set of parameters and a nonempty open set of inputs, `A_n u^n + t B_{n-2} u^{n-2}`
coincides with an element of the variation space of `u = u_v` at the inputs with `u ≠ 0`, for
every `n ∈ ℤ`. -/
theorem ExactMero.coeff_mem_varSp {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) {A B : ℝ → ℝ} (hA : MeromorphicOn A univ)
    (hB : MeromorphicOn B univ) {NA NB : ℕ} (hNA : AnalyticAt ℝ (fun z => z ^ NA * A z) 0)
    (hNB : AnalyticAt ℝ (fun z => z ^ NB * B z) 0) (hex : ExactMero wb σ v A B) :
    ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ J : Set ℝ, IsOpen J ∧
      J.Nonempty ∧ ∀ θ ∈ O, ∀ n : ℤ, ∃ w ∈ varSp σ θ v, ∀ x ∈ J, pa σ θ x v ≠ 0 →
        w x = lc A NA n * pa σ θ x v ^ n + tw θ v * (lc B NB (n - 2) * pa σ θ x v ^ (n - 2)) := by
  obtain ⟨O, hO, hOne, J, hJ, hJne, Φ, -, hid⟩ := hex
  refine ⟨O, hO, hOne, J, hJ, hJne, fun θ hθ n => ?_⟩
  set u : ℝ → ℝ := fun x => pa σ θ x v with hu
  set I := {s : ℝ | scaleRow v s θ ∈ O} ∩ Ioi 0 with hI
  have hIo : IsOpen I := (hO.preimage (continuous_scaleRow v θ)).inter isOpen_Ioi
  have h1I : (1 : ℝ) ∈ I :=
    ⟨by simp only [mem_ofPred_eq, scaleRow_one]; exact hθ, mem_Ioi.mpr one_pos⟩
  set S : Set ℝ := {x | x ∈ J ∧ u x ≠ 0} with hS
  set K : ℕ := NA + NB with hK
  set q₁ : ℝ → ℝ := fun z => z ^ NB * (z ^ NA * A z) with hq₁
  set q₂ : ℝ → ℝ := fun z => z ^ (NA + 2) * (z ^ NB * B z) with hq₂
  have hq₁a : AnalyticAt ℝ q₁ 0 := (analyticAt_id.pow NB).mul hNA
  have hq₂a : AnalyticAt ℝ q₂ 0 := (analyticAt_id.pow (NA + 2)).mul hNB
  set t := tw θ v
  have hcore := coeff_mem_core (S := S) (u := u) (W := varSp σ θ v) (r := 2)
    (f := ![A, fun z => z ^ 2 * B z]) (fun x hx => hx.2)
    (fun i => by
      fin_cases i
      · exact hA
      · exact fun z _ => ((MeromorphicAt.id z).pow 2).mul (hB z (mem_univ _)))
    ![fun _ => 1, fun x => t * (u x ^ 2)⁻¹] K (q := ![q₁, q₂])
    (fun i => by fin_cases i <;> assumption)
    (fun i => by
      fin_cases i
      · exact Eventually.of_forall fun z => by simp only [hq₁, hK]; simp; ring
      · exact Eventually.of_forall fun z => by simp only [hq₂, hK]; simp; ring)
    hIo ⟨1, h1I⟩
    (fun s hs => by
      have hs0 : s ≠ 0 := (show 0 < s from hs.2).ne'
      refine ⟨_, varSp_scaleRow_le hσ hv hs0 θ
        (fderiv_gradient_mem_varSp σ Φ (scaleRow v s θ) v), fun x hx han => ?_⟩
      have hux : u x ≠ 0 := hx.2
      have hA' : AnalyticAt ℝ A (s * u x) := by simpa using han 0
      have hB' : AnalyticAt ℝ B (s * u x) :=
        analyticAt_of_sq_mul (by simpa using han 1) (mul_ne_zero hs0 hux)
      have e := hid _ hs.1 x hx.1 (by rw [pa_scaleRow σ hv]; exact hA')
        (by rw [pa_scaleRow σ hv]; exact hB')
      rw [e, pa_scaleRow σ hv, tw_scaleRow]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : u x ^ 2 ≠ 0 := pow_ne_zero 2 hux
      field_simp
      ring)
  by_cases hn : 0 ≤ n + K
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n + K := ⟨(n + K).toNat, Int.toNat_of_nonneg hn⟩
    obtain ⟨w, hw, hwx⟩ := hcore k
    have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    refine ⟨(k.factorial : ℝ)⁻¹ • w, Submodule.smul_mem _ _ hw, fun x hx hux => ?_⟩
    have hA1 : lc A NA n = iteratedDeriv k q₁ 0 / k.factorial := by
      have := lcoef_pow_mul hNA NB NA n
      rw [lc, ← this, lcoef, ite_eq_left (by push_cast; omega)]
      have e1 : (n + ↑(NA + NB)).toNat = k := by push_cast; omega
      rw [e1]
    have hB1 : lc B NB (n - 2) = iteratedDeriv k q₂ 0 / k.factorial := by
      have := lcoef_pow_mul hNB (NA + 2) NB (n - 2)
      rw [lc, ← this, lcoef, ite_eq_left (by push_cast; omega)]
      have e1 : (n - 2 + ↑(NB + (NA + 2))).toNat = k := by push_cast; omega
      rw [e1]
    have hkK : (k : ℤ) - K = n := by omega
    rw [Pi.smul_apply, smul_eq_mul, ← hwx x ⟨hx, hux⟩]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hkK, hA1, hB1]
    have e2 : u x ^ (n - 2) = u x ^ n * (u x ^ 2)⁻¹ := by
      rw [zpow_sub₀ hux]
      simp [hu, div_eq_mul_inv]
    rw [e2]
    simp only [hu]
    field_simp
  · refine ⟨0, Submodule.zero_mem _, fun x _ _ => ?_⟩
    have hA0 : lc A NA n = 0 := by
      rw [lc, lcoef, ite_eq_right (by omega)]
    have hB0 : lc B NB (n - 2) = 0 := by
      rw [lc, lcoef, ite_eq_right (by omega)]
    simp [hA0, hB0]

/-! ### Finitely many exponents -/

/-- A Laurent polynomial in `u` that vanishes on a set where `u` takes infinitely many nonzero
values has zero coefficients. -/
theorem laurent_eq_zero {ι : Type*} {S : Set ι} {u : ι → ℝ} (hu : ∀ x ∈ S, u x ≠ 0)
    (hinf : (u '' S).Infinite) (F : Finset ℤ) (a : ℤ → ℝ)
    (h0 : ∀ x ∈ S, ∑ k ∈ F, a k * u x ^ k = 0) : ∀ k ∈ F, a k = 0 := by
  set M : ℕ := ∑ k ∈ F, k.natAbs with hM
  have hMk : ∀ k ∈ F, 0 ≤ k + M := by
    intro k hk
    have : k.natAbs ≤ M := Finset.single_le_sum (f := fun k : ℤ => k.natAbs)
      (fun _ _ => Nat.zero_le _) hk
    omega
  set Q : ℝ[X] := ∑ k ∈ F, C (a k) * X ^ (k + M).toNat with hQ
  have hQe : ∀ x ∈ S, Q.eval (u x) = 0 := by
    intro x hx
    have hx0 := hu x hx
    have : Q.eval (u x) = (∑ k ∈ F, a k * u x ^ k) * u x ^ M := by
      simp only [hQ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx0,
        Int.toNat_of_nonneg (hMk k hk)]
    rw [this, h0 x hx, zero_mul]
  have hQ0 : Q = 0 := by
    by_contra hQne
    apply hinf
    refine (Q.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [Multiset.mem_toFinset, mem_roots hQne, IsRoot, hQe x hx]
  intro k hk
  have hc := congrArg (fun P : ℝ[X] => P.coeff (k + M).toNat) hQ0
  simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem k hk] at hc
  · simpa using hc
  · intro j hj hjk
    have : (k + M).toNat ≠ (j + M).toNat := by
      have := hMk j hj; have := hMk k hk; omega
    simp [this]

/-- **Finitely many leading coefficients.** If `α_n u^n + β_n u^{n+p}` lies in a
finite-dimensional space `W` on `S` for every `n`, where `p` is not divisible by `3` and `u` takes
infinitely many nonzero values on `S`, then only finitely many `α_n` are nonzero. -/
theorem finite_coeff {ι : Type*} {S : Set ι} {u : ι → ℝ} {W : Submodule ℝ (ι → ℝ)}
    [Module.Finite ℝ W] (hu : ∀ x ∈ S, u x ≠ 0) (hinf : (u '' S).Infinite) (α β : ℤ → ℝ)
    {p : ℤ} (hp : p % 3 ≠ 0)
    (hmem : ∀ n, ∃ w ∈ W, ∀ x ∈ S, w x = α n * u x ^ n + β n * u x ^ (n + p)) :
    {n | α n ≠ 0}.Finite := by
  by_contra hinfn
  -- a residue class modulo `3` with infinitely many such `n`
  obtain ⟨r, hr⟩ : ∃ r : ℤ, ({n | α n ≠ 0} ∩ {n | n % 3 = r}).Infinite := by
    by_contra h'
    push Not at h'
    apply hinfn
    refine ((h' 0).union ((h' 1).union (h' 2))).subset fun n hn => ?_
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h3 | h3 | h3
    · exact Or.inl ⟨hn, h3⟩
    · exact Or.inr (Or.inl ⟨hn, h3⟩)
    · exact Or.inr (Or.inr ⟨hn, h3⟩)
  let ρ : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v x => (v : ι → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set D := finrank ℝ (LinearMap.range ρ)
  obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hr (D + 1)
  choose w hw hwx using hmem
  let vec : T → LinearMap.range ρ := fun n => ⟨ρ ⟨w n, hw n⟩, LinearMap.mem_range_self _ _⟩
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n₀
    set c' : ℤ → ℝ := fun n => if hn : n ∈ T then c ⟨n, hn⟩ else 0 with hc'
    set F : Finset ℤ := T ∪ T.image (· + p)
    set a : ℤ → ℝ := fun k => ∑ j ∈ T, c' j * ((if j = k then α j else 0)
      + (if j + p = k then β j else 0)) with ha
    have hsum : ∀ x ∈ S, ∑ k ∈ F, a k * u x ^ k = 0 := by
      intro x hx
      have h1 := congrArg (fun z : LinearMap.range ρ => (z : S → ℝ) ⟨x, hx⟩) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, vec] at h1
      rw [← h1]
      have h2 : ∑ i : T, c i * (ρ ⟨w i, hw i⟩ : S → ℝ) ⟨x, hx⟩
          = ∑ j ∈ T, c' j * (α j * u x ^ j + β j * u x ^ (j + p)) := by
        rw [← Finset.sum_coe_sort T]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hc', dite_eq_left i.2]
        show c i * w i x = c i * _
        rw [hwx i x hx]
      rw [h2]
      simp only [ha, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_union_left _ hj),
        ite_eq_left (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))]
    have hzero := laurent_eq_zero hu hinf F a hsum n₀ (Finset.mem_union_left _ n₀.2)
    have hn₀ : α n₀ ≠ 0 := (hTsub n₀.2).1
    have hval : a n₀ = c n₀ * α n₀ := by
      simp only [ha, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ j ∈ T, c' j * (if j + p = n₀ then β j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjT : j % 3 = r := (hTsub hj).2
          have hnT : (n₀ : ℤ) % 3 = r := (hTsub n₀.2).2
          have : j + p ≠ n₀ := by
            intro he
            omega
          rw [ite_eq_right this, mul_zero]
      rw [h2, add_zero]
      rw [Finset.sum_eq_single_of_mem (n₀ : ℤ) n₀.2 (fun j _ hj => by simp [hj])]
      simp [hc', n₀.2]
    rw [hval] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hn₀
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_coe, hTcard] at hcard
  omega

/-! ### Laurent polynomials -/

/-- **A meromorphic function with finitely many nonzero Laurent coefficients at `0` is a Laurent
polynomial**: if `z^N f` is analytic at `0` and has finitely many nonzero derivatives at `0`,
then `f = P / z^N` at every point `z ≠ 0` where `f` is analytic, where `P` is the Taylor
polynomial of `z^N f` at `0`. -/
theorem laurent_of_finite_deriv {f : ℝ → ℝ} (hf : MeromorphicOn f univ) {N : ℕ}
    (hN : AnalyticAt ℝ (fun z => z ^ N * f z) 0)
    (hfin : {k | iteratedDeriv k (fun z => z ^ N * f z) 0 ≠ 0}.Finite) :
    ∃ P : ℝ[X], (∀ z, z ≠ 0 → AnalyticAt ℝ f z → f z = P.eval z / z ^ N) ∧
      ∀ k, P.coeff k = iteratedDeriv k (fun z => z ^ N * f z) 0 / k.factorial := by
  set s := hfin.toFinset
  have hs : ∀ k ∉ s, iteratedDeriv k (fun z => z ^ N * f z) 0 = 0 := by
    intro k hk
    by_contra h'
    exact hk (hfin.mem_toFinset.mpr h')
  set P : ℝ[X] := ∑ k ∈ s, C (iteratedDeriv k (fun z => z ^ N * f z) 0 / k.factorial) * X ^ k
  have hP0 := DilRemark.eventually_eq_poly hN s hs
  refine ⟨P, ?_, fun k => ?_⟩
  swap
  · simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [hs k hk, zero_div]
  set F : ℝ → ℝ := fun z => f z - P.eval z / z ^ N with hF
  have hFm : MeromorphicOn F univ := fun z _ => by
    have h1 : MeromorphicAt (fun z => P.eval z / z ^ N) z :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P z (mem_univ _)).meromorphicAt).div
        ((MeromorphicAt.id z).pow N)
    exact (hf z (mem_univ _)).sub h1
  have hF0 : ∀ᶠ z in 𝓝[≠] (0 : ℝ), F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hP0, self_mem_nhdsWithin] with z hz hz0
    have hz0' : z ^ N ≠ 0 := pow_ne_zero _ hz0
    rw [hF]
    simp only
    rw [← hz]
    field_simp
    ring
  have htop : meromorphicOrderAt F 0 = ⊤ := meromorphicOrderAt_eq_top_iff.mpr hF0
  intro z hz hfz
  have htopz := hFm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ _) (mem_univ z) htop
  have hev := meromorphicOrderAt_eq_top_iff.mp htopz
  have hcont : ContinuousAt F z :=
    hfz.continuousAt.sub ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P z
      (mem_univ _)).continuousAt.div (continuousAt_id.pow N) (pow_ne_zero _ hz))
  have hlim : Tendsto F (𝓝[≠] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h' => h'.symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim)

/-- Finitely many nonzero Laurent coefficients give finitely many nonzero derivatives. -/
theorem finite_deriv_of_finite_lc {f : ℝ → ℝ} {N : ℕ} (hfin : {n | lc f N n ≠ 0}.Finite) :
    {k | iteratedDeriv k (fun z => z ^ N * f z) 0 ≠ 0}.Finite := by
  refine (hfin.preimage (f := fun k : ℕ => (k : ℤ) - N) (fun a _ b _ hab => by
    simp only at hab; omega)).subset fun k hk => ?_
  simp only [mem_preimage, mem_ofPred_eq, lc, lcoef] at hk ⊢
  rw [ite_eq_left (by omega)]
  have e : ((k : ℤ) - N + N).toNat = k := by omega
  rw [e]
  exact div_ne_zero hk (by exact_mod_cast k.factorial_ne_zero)

/-- **The components of an exact pair are Laurent polynomials** (paragraph "Exact functions",
after equation `na-eq:cn`). In a network without biases, let `(A, B)` be an exact pair of
meromorphic functions at a neuron of the layer `m + 1 ≥ 1`, with `z^{N_A} A` and `z^{N_B} B`
analytic at `0`. Then `A = P_A / z^{N_A}` and `B = P_B / z^{N_B}` at every point `z ≠ 0` where
they are analytic, where `P_A` and `P_B` are the Taylor polynomials of `z^{N_A} A` and
`z^{N_B} B` at `0`. -/
theorem ExactMero.laurent {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩))
    {A B : ℝ → ℝ} (hA : MeromorphicOn A univ) (hB : MeromorphicOn B univ) {NA NB : ℕ}
    (hNA' : AnalyticAt ℝ (fun z => z ^ NA * A z) 0)
    (hNB' : AnalyticAt ℝ (fun z => z ^ NB * B z) 0)
    (hex : ExactMero False σ ⟨⟨m + 1, hm⟩, j⟩ A B) :
    (∃ P : ℝ[X], (∀ z, z ≠ 0 → AnalyticAt ℝ A z → A z = P.eval z / z ^ NA) ∧
      ∀ k, P.coeff k = iteratedDeriv k (fun z => z ^ NA * A z) 0 / k.factorial) ∧
    (∃ P : ℝ[X], (∀ z, z ≠ 0 → AnalyticAt ℝ B z → B z = P.eval z / z ^ NB) ∧
      ∀ k, P.coeff k = iteratedDeriv k (fun z => z ^ NB * B z) 0 / k.factorial) := by
  set v : LayeredVertex d := ⟨⟨m + 1, hm⟩, j⟩ with hv
  have hnb : ¬ (layered d False).biased v := not_biased_false v
  obtain ⟨O, hO, hOne, J, hJ, hJne, hcn⟩ :=
    ExactMero.coeff_mem_varSp hσ.contDiff hnb hA hB hNA' hNB' hex
  obtain ⟨θ, hθO, hθn⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  set u : ℝ → ℝ := fun x => pa σ θ x v with hu
  have hua : AnalyticOnNhd ℝ u univ := fun x _ => analyticAt_pa_input hσ θ v x
  obtain ⟨x, x', hxx⟩ := hθn
  have htw : tw θ v ≠ 0 := fun h0 => hxx (by
    show pa σ θ x v = pa σ θ x' v
    rw [pa_eq_zero_of_tw hnb h0, pa_eq_zero_of_tw hnb h0])
  -- a ball in `J` on which `u` is not constant
  obtain ⟨x₀, hx₀⟩ := hJne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ x₀ hx₀
  have hgc : ¬ ∃ c : ℝ, ∀ y ∈ ball x₀ r, u y = c := by
    rintro ⟨c, hc'⟩
    have hev : u =ᶠ[𝓝 x₀] fun _ => c :=
      Filter.eventually_of_mem (ball_mem_nhds x₀ hr) hc'
    have := hua.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ x₀) hev
    exact hxx ((this (mem_univ x)).trans (this (mem_univ x')).symm)
  have hinf := DilRemark.infinite_image_ne_zero (convex_ball x₀ r).isPreconnected
    (continuous_iff_continuousAt.mpr fun y => (hua y (mem_univ _)).continuousAt).continuousOn
    hgc
  set S : Set ℝ := {y | y ∈ ball x₀ r ∧ u y ≠ 0}
  have hS : ∀ y ∈ S, u y ≠ 0 := fun y hy => hy.2
  -- the coefficients of `A`
  have hfA : {n | lc A NA n ≠ 0}.Finite := by
    refine finite_coeff (W := varSp σ θ v) hS hinf (lc A NA)
      (fun n => tw θ v * lc B NB (n - 2)) (p := -2) (by decide) fun n => ?_
    obtain ⟨w, hw, hwx⟩ := hcn θ hθO n
    refine ⟨w, hw, fun y hy => ?_⟩
    rw [hwx y (hball hy.1) hy.2, sub_eq_add_neg]
    ring
  -- the coefficients of `B`
  have hfB : {n | lc B NB n ≠ 0}.Finite := by
    have h1 : {n | tw θ v * lc B NB n ≠ 0}.Finite := by
      refine finite_coeff (W := varSp σ θ v) hS hinf (fun n => tw θ v * lc B NB n)
        (fun n => lc A NA (n + 2)) (p := 2) (by decide) fun n => ?_
      obtain ⟨w, hw, hwx⟩ := hcn θ hθO (n + 2)
      refine ⟨w, hw, fun y hy => ?_⟩
      rw [hwx y (hball hy.1) hy.2, add_sub_cancel_right]
      ring
    refine h1.subset fun n hn => ?_
    exact mul_ne_zero htw hn
  exact ⟨laurent_of_finite_deriv hA hNA' (finite_deriv_of_finite_lc hfA),
    laurent_of_finite_deriv hB hNB' (finite_deriv_of_finite_lc hfB)⟩

end DilCn

end Appendix

end ConservationLaws
