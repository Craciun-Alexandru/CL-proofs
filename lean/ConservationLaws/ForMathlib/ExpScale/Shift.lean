/-
**Expansions in exponential scales: one new scale** (sections/appendix/c-no-laws.tex, the
expansions `ρ ∼ ∑_{n ≥ 1} E_ν^n ε_ν^n a_n(u)` in Step 1 of the proof of Theorem `app-s-thm:deep`,
and the extraction of the coefficients `Θ_{j,n}` in Step 3).

`shift ν Θ` is the series `∑_{n ≥ 1} X_ν^n Θ_n` for series `Θ_n` supported off `ν`: its
coefficient at `m` is `0` if `m_ν = 0` and the coefficient of `Θ_{m_ν}` at `m` with the `ν`-th
entry erased otherwise.

* `ExpScales.hasExp_shift`: if `f - ∑_{n=1}^N E_ν^n φ_n` is beyond `M` for all large `N` and
  `φ_n ∼ Θ_n`, then `f ∼ shift ν Θ`.
* `ExpScales.coeff_shift_add_single`: the coefficient of `shift ν Θ` at `m + n e_ν` is the
  coefficient of `Θ_n` at `m` (`m_ν = 0`, `n ≥ 1`).
-/
import ConservationLaws.ForMathlib.ExpScale.Comp

open Filter Finset Real

namespace Asymptotics

namespace ExpScales

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ExpScales ι}
variable {𝒞 : Subalgebra ℝ (ℝ → ℝ)}

/-- **The series `∑_{n ≥ 1} X_ν^n Θ_n`** (for `Θ_n` supported off `ν`). -/
noncomputable def shift (ν : ι) (Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)) : MvPowerSeries ι (ℝ → ℝ) :=
  fun m => if m ν = 0 then 0 else MvPowerSeries.coeff (Finsupp.erase ν m) (Θ (m ν))

theorem coeff_shift (ν : ι) (Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (shift ν Θ)
      = if m ν = 0 then 0 else MvPowerSeries.coeff (Finsupp.erase ν m) (Θ (m ν)) := rfl

theorem coeff_shift_of_eq_zero (ν : ι) (Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)) {m : ι →₀ ℕ}
    (hm : m ν = 0) : MvPowerSeries.coeff m (shift ν Θ) = 0 := by
  rw [coeff_shift, if_pos hm]

theorem constantCoeff_shift (ν : ι) (Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)) :
    MvPowerSeries.constantCoeff (shift ν Θ) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_shift_of_eq_zero ν Θ (by simp)

/-- The coefficient of `shift ν Θ` at `m + n e_ν` (`m_ν = 0`, `n ≥ 1`) is `(Θ_n)_m`. -/
theorem coeff_shift_add_single (ν : ι) (Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)) {m : ι →₀ ℕ}
    (hm : m ν = 0) {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries.coeff (m + Finsupp.single ν n) (shift ν Θ) = MvPowerSeries.coeff m (Θ n) := by
  have h1 : (m + Finsupp.single ν n) ν = n := by simp [hm]
  have h2 : Finsupp.erase ν (m + Finsupp.single ν n) = m := by
    ext μ
    by_cases hμ : μ = ν
    · subst hμ; simp [hm]
    · simp [Finsupp.erase_ne hμ, Finsupp.single_apply, Ne.symm hμ]
  rw [coeff_shift, h1, if_neg (by omega), h2]

theorem SuppIn.shift {J : Set ι} {ν : ι} {Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)}
    (h : ∀ n, SuppIn J (Θ n)) : SuppIn (insert ν J) (shift ν Θ) := by
  intro m ⟨μ, hμ, hm⟩
  rw [coeff_shift]
  split_ifs with h0
  · rfl
  · have hμν : μ ≠ ν := fun e => hμ (e ▸ Set.mem_insert _ _)
    exact h _ _ ⟨μ, fun h' => hμ (Set.mem_insert_of_mem _ h'),
      by rw [Finsupp.erase_ne hμν]; exact hm⟩

/-- `X_ν^n Θ` for `Θ` supported off `ν`: the coefficient at `m` is `Θ_{m - n e_ν}` if `m_ν = n`
and `0` otherwise. -/
theorem coeff_X_pow_mul_of_suppIn {J : Set ι} {ν : ι} (hν : ν ∉ J)
    {Θ : MvPowerSeries ι (ℝ → ℝ)} (hΘ : SuppIn J Θ) (n : ℕ) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X ν ^ n * Θ)
      = if m ν = n then MvPowerSeries.coeff (Finsupp.erase ν m) Θ else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases hle : Finsupp.single ν n ≤ m
  · rw [if_pos hle]
    by_cases hmn : m ν = n
    · rw [if_pos hmn]
      have : m - Finsupp.single ν n = Finsupp.erase ν m := by
        ext μ
        by_cases hμ : μ = ν
        · subst hμ; simp [hmn]
        · simp [Finsupp.erase_ne hμ, Finsupp.single_apply, Ne.symm hμ]
      rw [this]
    · rw [if_neg hmn]
      refine hΘ _ ⟨ν, hν, ?_⟩
      have := hle ν
      simp only [Finsupp.single_eq_same] at this
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
  · rw [if_neg hle, if_neg]
    intro hmn
    apply hle
    intro μ
    by_cases hμ : μ = ν
    · subst hμ; simp [hmn]
    · simp [Finsupp.single_apply, Ne.symm hμ]

/-- **One new scale.** Let `ν ∉ J`, `φ_n ∼ Θ_n ∈ 𝒟_J` (`n ≥ 1`), and suppose that for every `M`
the difference `f - ∑_{n=1}^N E_ν^n φ_n` is beyond `M` for all large `N`. Then
`f ∼ ∑_{n ≥ 1} X_ν^n Θ_n`. -/
theorem hasExp_shift (h𝒞 : IsModerate 𝒞) {J : Set ι} {ν : ι} (hν : ν ∉ J) {f : ℝ → ℝ}
    {φ : ℕ → ℝ → ℝ} {Θ : ℕ → MvPowerSeries ι (ℝ → ℝ)}
    (hΘ : ∀ n, 1 ≤ n → S.HasExp 𝒞 (φ n) (Θ n)) (hsupp : ∀ n, SuppIn J (Θ n))
    (happrox : ∀ M, ∃ N₀, ∀ N ≥ N₀,
      S.Small M fun x => f x - ∑ n ∈ Icc 1 N, S.E ν x ^ n * φ n x) :
    S.HasExp 𝒞 f (shift ν Θ) := by
  refine ⟨fun m => ?_, fun M => ?_⟩
  · rw [coeff_shift]
    split_ifs with h0
    · exact zero_mem _
    · exact (hΘ _ (Nat.one_le_iff_ne_zero.mpr h0)).1 _
  obtain ⟨N₀, hN₀⟩ := happrox M
  set N := max N₀ ⌈M / S.lam ν⌉₊
  set Q : MvPowerSeries ι (ℝ → ℝ) := ∑ n ∈ Icc 1 N, MvPowerSeries.X ν ^ n * Θ n
  have hQ : S.HasExp 𝒞 (∑ n ∈ Icc 1 N, S.E ν ^ n * φ n) Q :=
    HasExp.sum _ fun n hn => ((hasExp_X ν).pow h𝒞 n).mul h𝒞 (hΘ n (Finset.mem_Icc.mp hn).1)
  have hcoef : ∀ m ∈ S.low M, MvPowerSeries.coeff m Q = MvPowerSeries.coeff m (shift ν Θ) := by
    intro m hm
    have hmN : m ν ≤ N := by
      have h1 := (coord_le_wt (S := S) m ν).trans (mem_low.mp hm)
      have h2 : (m ν : ℝ) ≤ M / S.lam ν := by rw [le_div_iff₀ (S.lam_pos ν)]; exact h1
      have h3 : m ν ≤ ⌈M / S.lam ν⌉₊ := Nat.cast_le.mp (h2.trans (Nat.le_ceil _))
      exact h3.trans (le_max_right _ _)
    rw [map_sum, coeff_shift]
    simp_rw [coeff_X_pow_mul_of_suppIn hν (hsupp _)]
    split_ifs with h0
    · exact Finset.sum_eq_zero fun n hn => by
        rw [if_neg (by have := (Finset.mem_Icc.mp hn).1; omega)]
    · rw [Finset.sum_ite_eq (Icc 1 N) (m ν), if_pos (Finset.mem_Icc.mpr ⟨by omega, hmN⟩)]
  have hps : ∀ x, S.psum Q M x = S.psum (shift ν Θ) M x := fun x =>
    Finset.sum_congr rfl fun m hm => by rw [hcoef m hm]
  refine ((hN₀ N (le_max_left _ _)).add (hQ.2 M)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, hps]
  ring

end ExpScales

end Asymptotics
