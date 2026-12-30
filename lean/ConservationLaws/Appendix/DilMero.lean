/-
Scaling families of meromorphic functions, for the remark at the beginning of the subsection on
the laws of nonpolynomial activations (`appendix/c-no-laws.tex`) and for equation `na-eq:cn`.

Setting: a set `S` of inputs, a function `u` without zeros on `S`, a finite-dimensional space `W`
of functions, and meromorphic functions `f_1, …, f_r` on `ℝ` with multipliers `m_i`. If
`∑ m_i f_i(s u) ∈ W` on `S` for all `s` in a nonempty open set, then
`∑ m_i A_{i,n} u^n ∈ W` on `S` for every `n ∈ ℤ`, where `A_{i,n}` are the Laurent coefficients of
`f_i` at zero.

The Laurent coefficients are taken from a representation `z^N f(z) = h(z)` near `0`, `z ≠ 0`,
with `h` analytic at `0`: `A_n = h^{(n+N)}(0) / (n+N)!` (`lcoef h N n`). They do not depend on
the representation (`lcoef_pow_mul`).

* `MemOn`, `exists_lagrange`: membership on `S` in a finite-dimensional space of functions on any
  type is a linear condition on finitely many values.
* `iteratedDeriv_pow_mul_zero`, `lcoef_pow_mul`: the derivatives of `z^K q(z)` at `0`.
* `coeff_mem_core`: the statement above. The proof follows the paper: the relations between
  values continue in `s` (identity theorem for meromorphic functions), and near `s = 0` the
  Laurent coefficients are compared.
-/
import ConservationLaws.Dilation.Points
import ConservationLaws.NonPoly.DescentLaurent
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ConservationLaws

namespace Appendix

namespace DilMero

open scoped Topology Nat ContDiff
open Set Filter Module

/-- The function `F` agrees on `S` with an element of the space `W`. -/
def MemOn {X : Type*} (W : Submodule ℝ (X → ℝ)) (S : Set X) (F : X → ℝ) : Prop :=
  ∃ w ∈ W, ∀ x ∈ S, F x = w x

/-- **Membership in a finite-dimensional space of functions is a linear condition on values.** -/
theorem exists_lagrange {X : Type*} (W : Submodule ℝ (X → ℝ)) [Module.Finite ℝ W] (S : Set X) :
    ∃ (M : ℕ) (pts : Fin M → X) (ℓ : Fin M → X → ℝ), (∀ j, pts j ∈ S) ∧ (∀ j, ℓ j ∈ W) ∧
      ∀ F : X → ℝ, MemOn W S F ↔ ∀ x ∈ S, F x = ∑ j, F (pts j) * ℓ j x := by
  classical
  let ρ : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v x => (v : X → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Module.finBasis ℝ (LinearMap.range ρ)
  have hb : ∀ k, ∃ e : W, ρ e = b k := fun k => (b k).2
  choose e he using hb
  have hex : ∀ v ∈ W, ∃ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      ∀ x ∈ S, v x = ∑ k, c k * (e k : X → ℝ) x := by
    intro v hv
    refine ⟨fun k => b.repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩ k, fun x hx => ?_⟩
    have h1 := b.sum_repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun u : LinearMap.range ρ => (u : S → ℝ) ⟨x, hx⟩) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← he] at h2
    exact h2.symm
  have hli : ∀ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      (∀ x ∈ S, ∑ k, (e k : X → ℝ) x * c k = 0) → c = 0 := by
    intro c hc
    have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← he, Submodule.coe_zero, Pi.zero_apply]
      rw [← hc x.1 x.2]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  obtain ⟨pts, hpts, hdet⟩ := Dilation.exists_det_ne_zero S (fun x k => (e k : X → ℝ) x) hli
  set M : Matrix (Fin (finrank ℝ (LinearMap.range ρ))) (Fin (finrank ℝ (LinearMap.range ρ))) ℝ :=
    Matrix.of fun j k => (e k : X → ℝ) (pts j) with hM
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨_, pts, fun j => ∑ k, M⁻¹ k j • (e k : X → ℝ), hpts,
    fun j => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2, fun F => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hFw⟩ x hx
    obtain ⟨c, hc⟩ := hex w hw
    have hpj : ∀ j, F (pts j) = (M.mulVec c) j := fun j => by
      rw [hFw _ (hpts j), hc _ (hpts j)]
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hpj]
    rw [hFw x hx, hc x hx]
    set a := M.mulVec c with ha
    have h3 : ∀ k', (M⁻¹.mulVec a) k' = c k' := fun k' => by
      rw [ha, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    calc ∑ k, c k * (e k : X → ℝ) x
        = ∑ k', (M⁻¹.mulVec a) k' * (e k' : X → ℝ) x := by simp_rw [h3]
      _ = ∑ k', ∑ j, M⁻¹ k' j * a j * (e k' : X → ℝ) x := by
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ∑ j, ∑ k', a j * (M⁻¹ k' j * (e k' : X → ℝ) x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
        ring
      _ = ∑ j, a j * (∑ k, M⁻¹ k j • (e k : X → ℝ)) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
  · intro hF
    refine ⟨∑ j, F (pts j) • ∑ k, M⁻¹ k j • (e k : X → ℝ),
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2), fun x hx => ?_⟩
    rw [hF x hx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Laurent coefficients -/

/-- The Laurent coefficient `A_n` at `0` of a function `A` with `z^N A(z) = h(z)` near `0`. -/
noncomputable def lcoef (h : ℝ → ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n + N then iteratedDeriv (n + N).toNat h 0 / ((n + N).toNat)! else 0

/-- The derivatives of `z^K q(z)` at `0`. -/
theorem iteratedDeriv_pow_mul_zero {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (K j : ℕ) :
    iteratedDeriv j (fun z => z ^ K * q z) 0
      = if K ≤ j then (j.choose K * K ! : ℝ) * iteratedDeriv (j - K) q 0 else 0 := by
  have h1 : (fun z : ℝ => z ^ K * q z) = (fun z : ℝ => z ^ K) * q := rfl
  have hp : ContDiffAt ℝ j (fun z : ℝ => z ^ K) 0 := by fun_prop
  rw [h1, iteratedDeriv_mul hp hq.contDiffAt]
  simp only [iteratedDeriv_pow]
  split_ifs with hKj
  · rw [Finset.sum_eq_single K]
    · simp [Nat.descFactorial_self]
    · intro i _ hiK
      rcases lt_or_gt_of_ne hiK with hlt | hgt
      · have : K - i ≠ 0 := by omega
        simp [zero_pow this]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    · intro hK
      exact absurd (Finset.mem_range.mpr (by omega)) hK
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : K - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this]

/-- **The Laurent coefficients do not depend on the representation**: `z^N A = h` and
`z^{N+K} A = z^K h` give the same coefficients. -/
theorem lcoef_pow_mul {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (K N : ℕ) (n : ℤ) :
    lcoef (fun z => z ^ K * q z) (N + K) n = lcoef q N n := by
  unfold lcoef
  rw [iteratedDeriv_pow_mul_zero hq]
  by_cases h0 : 0 ≤ n + N
  · have h1 : 0 ≤ n + ↑(N + K) := by push_cast; omega
    rw [ite_eq_left h1, ite_eq_left h0]
    have e1 : (n + ↑(N + K)).toNat = (n + N).toNat + K := by push_cast; omega
    rw [e1, ite_eq_left (by omega), Nat.add_sub_cancel]
    have hf : (((n + N).toNat + K)! : ℝ)
        = ((n + N).toNat + K).choose K * K ! * ((n + N).toNat)! := by
      have := Nat.add_choose_mul_factorial_mul_factorial (n + N).toNat K
      rw [← this]
      push_cast
      ring
    rw [hf]
    have hc : (((n + N).toNat + K).choose K : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hK : (K ! : ℝ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
    have hm : (((n + N).toNat)! : ℝ) ≠ 0 := by exact_mod_cast (n + N).toNat.factorial_ne_zero
    field_simp
  · rw [ite_eq_right h0]
    split_ifs with h1 h2
    · have : (n + ↑(N + K)).toNat < K := by push_cast; omega
      omega
    · simp
    · rfl

/-! ### The scaling lemma -/

theorem tendsto_mul_const_nhdsNE {c : ℝ} (hc : c ≠ 0) (s₀ : ℝ) :
    Tendsto (fun s => s * c) (𝓝[≠] s₀) (𝓝[≠] (s₀ * c)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hs h => hs (mul_right_cancel₀ hc h))

variable {X : Type*} {S : Set X} {u : X → ℝ} {W : Submodule ℝ (X → ℝ)} [Module.Finite ℝ W]
  {r : ℕ} {f : Fin r → ℝ → ℝ}

/-- **Scaling lemma, common exponent.** If `z^K f_i(z) = q_i(z)` near `0` and
`∑ m_i f_i(s u) ∈ W` on `S` for all `s` in a nonempty open set, then
`∑ m_i q_i^{(k)}(0) u^{k-K} ∈ W` on `S` for every `k`. -/
theorem coeff_mem_core (hu : ∀ x ∈ S, u x ≠ 0) (hf : ∀ i, MeromorphicOn (f i) univ)
    (m : Fin r → X → ℝ) (K : ℕ) {q : Fin r → ℝ → ℝ} (hq : ∀ i, AnalyticAt ℝ (q i) 0)
    (hqe : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℝ), z ^ K * f i z = q i z)
    {I : Set ℝ} (hI : IsOpen I) (hIne : I.Nonempty)
    (hmem : ∀ s ∈ I, ∃ w ∈ W, ∀ x ∈ S, (∀ i, AnalyticAt ℝ (f i) (s * u x)) →
      ∑ i, m i x * f i (s * u x) = w x) (k : ℕ) :
    MemOn W S (fun x => ∑ i, m i x * (iteratedDeriv k (q i) 0 * u x ^ ((k : ℤ) - K))) := by
  classical
  obtain ⟨M, pts, ℓ, hpts, hℓ, hiff⟩ := exists_lagrange W S
  rw [hiff]
  intro x hx
  -- the points `x, x_1, …, x_M` with the weights `1, -ℓ_1(x), …, -ℓ_M(x)`
  let y : Option (Fin M) → X := fun o => o.elim x pts
  let lam : Option (Fin M) → ℝ := fun o => o.elim 1 fun j => -ℓ j x
  have hyS : ∀ o, y o ∈ S := fun o => by
    cases o with
    | none => exact hx
    | some j => exact hpts j
  have huy : ∀ o, u (y o) ≠ 0 := fun o => hu _ (hyS o)
  -- the relation between values, as a function of the scale
  let Ψ : ℝ → ℝ := fun s => ∑ p : Option (Fin M) × Fin r,
    (lam p.1 * m p.2 (y p.1)) * f p.2 (s * u (y p.1))
  have hΨm : ∀ s, MeromorphicAt Ψ s := by
    intro s
    refine MeromorphicAt.fun_sum fun p _ => (MeromorphicAt.const _ s).mul ?_
    exact (hf p.2 (s * u (y p.1)) (mem_univ _)).comp_analyticAt
      (g := fun s => s * u (y p.1)) (analyticAt_id.mul analyticAt_const)
  -- `Ψ = 0` for the scales of `I` off a discrete set
  obtain ⟨s₀, hs₀⟩ := hIne
  have hΨ0 : ∀ᶠ s in 𝓝[≠] s₀, Ψ s = 0 := by
    have han : ∀ p : Option (Fin M) × Fin r,
        ∀ᶠ s in 𝓝[≠] s₀, AnalyticAt ℝ (f p.2) (s * u (y p.1)) := fun p =>
      (tendsto_mul_const_nhdsNE (huy p.1) s₀).eventually
        ((hf p.2 _ (mem_univ _)).eventually_analyticAt)
    filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds hs₀), Filter.eventually_all.2 han]
      with s hsI hsa
    obtain ⟨w, hw, hwx⟩ := hmem s hsI
    have hval : ∀ o, ∑ i, m i (y o) * f i (s * u (y o)) = w (y o) := fun o =>
      hwx _ (hyS o) fun i => hsa (o, i)
    have hlag := (hiff w).mp ⟨w, hw, fun _ _ => rfl⟩ x hx
    simp only [Ψ, Fintype.sum_prod_type]
    rw [Fintype.sum_option]
    have e : ∀ o, ∑ i, lam o * m i (y o) * f i (s * u (y o)) = lam o * w (y o) := fun o => by
      rw [← hval o, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]
    simp only [y, lam, Option.elim]
    rw [hlag, one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  -- hence `Ψ = 0` near `0`, `s ≠ 0`
  have hΨ00 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Ψ s = 0 := by
    have htop : meromorphicOrderAt Ψ s₀ = ⊤ := meromorphicOrderAt_eq_top_iff.mpr hΨ0
    have h0 : meromorphicOrderAt Ψ 0 = ⊤ :=
      MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (fun s _ => hΨm s)
        isPreconnected_univ (mem_univ s₀) (mem_univ 0) htop
    exact meromorphicOrderAt_eq_top_iff.mp h0
  -- smooth extensions of the `q_i`
  have hext : ∀ i, ∃ q' : ℝ → ℝ, ContDiff ℝ ∞ q' ∧ q' =ᶠ[𝓝 0] q i := fun i =>
    NonPoly.exists_contDiff_eventuallyEq (hq i)
  choose q' hq'c hq'e using hext
  -- the cleared relation `Φ = s^K Ψ`
  let coef : Option (Fin M) × Fin r → ℝ := fun p =>
    lam p.1 * m p.2 (y p.1) * u (y p.1) ^ (-(K : ℤ))
  let Φ : ℝ → ℝ := fun s => ∑ p : Option (Fin M) × Fin r, q p.2 (u (y p.1) * s) * coef p
  let Φ' : ℝ → ℝ := fun s => ∑ p : Option (Fin M) × Fin r, q' p.2 (u (y p.1) * s) * coef p
  have hΦΨ : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Φ s = s ^ K * Ψ s := by
    have hp : ∀ p : Option (Fin M) × Fin r, ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        (s * u (y p.1)) ^ K * f p.2 (s * u (y p.1)) = q p.2 (s * u (y p.1)) := fun p => by
      have ht := tendsto_mul_const_nhdsNE (huy p.1) 0
      rw [zero_mul] at ht
      exact ht.eventually (hqe p.2)
    filter_upwards [Filter.eventually_all.2 hp] with s hs
    simp only [Φ, Ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := hs p
    have hc : u (y p.1) ^ K ≠ 0 := pow_ne_zero _ (huy p.1)
    simp only [coef, mul_comm (u (y p.1)) s, ← h1, zpow_neg, zpow_natCast, mul_pow]
    field_simp
  have hΦ0 : Φ =ᶠ[𝓝 0] 0 := by
    have hΦa : AnalyticAt ℝ Φ 0 := by
      refine Finset.analyticAt_fun_sum _ fun p _ => AnalyticAt.mul ?_ analyticAt_const
      have := hq p.2
      rw [show (0 : ℝ) = u (y p.1) * 0 by ring] at this
      exact AnalyticAt.comp (g := q p.2) (f := fun s => u (y p.1) * s) this
        (analyticAt_const.mul analyticAt_id)
    refine (hΦa.frequently_zero_iff_eventually_zero).mp ?_
    refine (Filter.Eventually.frequently ?_)
    filter_upwards [hΦΨ, hΨ00] with s h1 h2
    rw [h1, h2, mul_zero]
  have hΦΦ' : Φ =ᶠ[𝓝 0] Φ' := by
    have hp : ∀ p : Option (Fin M) × Fin r, ∀ᶠ s in 𝓝 (0 : ℝ),
        q p.2 (u (y p.1) * s) = q' p.2 (u (y p.1) * s) := fun p => by
      have ht : Tendsto (fun s : ℝ => u (y p.1) * s) (𝓝 0) (𝓝 0) := by
        exact ((continuous_const (y := u (y p.1))).mul continuous_id).tendsto' 0 0 (by simp)
      exact ht.eventually ((hq'e p.2).symm)
    filter_upwards [Filter.eventually_all.2 hp] with s hs
    exact Finset.sum_congr rfl fun p _ => by rw [hs p]
  -- the `k`-th derivative at `0`
  have hder : iteratedDeriv k Φ' 0 = 0 := by
    rw [(hΦΦ'.symm.trans hΦ0).iteratedDeriv_eq k]
    simp
  have hder' : iteratedDeriv k Φ' 0 = ∑ p : Option (Fin M) × Fin r,
      u (y p.1) ^ k * iteratedDeriv k (q p.2) 0 * coef p := by
    have hsm : ∀ p : Option (Fin M) × Fin r, ContDiff ℝ ∞ (fun s => q' p.2 (u (y p.1) * s)) :=
      fun p => (hq'c p.2).comp (contDiff_const.mul contDiff_id)
    rw [NonPoly.iteratedDeriv_sum_mul_const _ _ hsm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [iteratedDeriv_comp_const_mul ((hq'c p.2).of_le (by exact_mod_cast le_top))]
    simp only [mul_zero]
    rw [(hq'e p.2).iteratedDeriv_eq k]
  rw [hder'] at hder
  -- read off the relation between the values
  simp only [coef, Fintype.sum_prod_type, Fintype.sum_option, y, lam, Option.elim] at hder
  have hz : ∀ v : X, v ∈ S → ∀ i, u v ^ k * iteratedDeriv k (q i) 0 * u v ^ (-(K : ℤ))
      = iteratedDeriv k (q i) 0 * u v ^ ((k : ℤ) - K) := by
    intro v hv i
    rw [sub_eq_add_neg, zpow_add₀ (hu v hv), zpow_natCast]
    ring
  have e1 : ∀ v : X, v ∈ S → ∀ (c : ℝ), ∑ i, u v ^ k * iteratedDeriv k (q i) 0
      * (c * m i v * u v ^ (-(K : ℤ)))
      = c * ∑ i, m i v * (iteratedDeriv k (q i) 0 * u v ^ ((k : ℤ) - K)) := by
    intro v hv c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hz v hv i]
    ring
  rw [e1 x hx 1] at hder
  simp only [fun j => e1 (pts j) (hpts j) (-ℓ j x)] at hder
  rw [one_mul] at hder
  have e2 : ∑ j, -ℓ j x * ∑ i, m i (pts j) * (iteratedDeriv k (q i) 0 * u (pts j) ^ ((k : ℤ) - K))
      = -∑ j, (∑ i, m i (pts j) * (iteratedDeriv k (q i) 0 * u (pts j) ^ ((k : ℤ) - K)))
        * ℓ j x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2] at hder
  linarith

end DilMero

end Appendix

end ConservationLaws
