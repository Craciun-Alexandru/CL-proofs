/-
**Proof of Theorem `app-s-thm:deep`, Steps 2 and 3, for one layer** (sections/appendix/c-no-laws.tex,
equations `app-s-eq:var`, `app-s-eq:key`).

Abstract setting: a layer of neurons `j < m` with scales `E_{v_j}` (`v_j ∉ J`), pre-activations
`u_j = c_j t + D_j + δ_j` and the data of `neuron_expansion`; variations `\dot u_j ∼ U_j ∈ 𝒟_J`.
For reals `η_j` (`= \dot W[k, j]`), `w_j` (`= W[k, j]`) and `η_b` (`= \dot b_k`), the variation
of the next neuron, `\dot u = ∑_j [η_j σ(u_j) + w_j σ'(u_j) \dot u_j] + η_b`, has the expansion
`G₀ + ∑_j ∑_{n ≥ 1} E_{v_j}^n Θ_{j,n}` (`var_step`). If it is `∼ 0`, then `G₀ ∼ 0` and all
`Θ_{j,n} ∼ 0` (`var_null`, the uniqueness of coefficients applied to all scales), and then (T3)
gives `η_j = 0` and `\dot u_j ∼ 0` (`key_step`, equation `app-s-eq:key`).
-/
import ConservationLaws.DeepKernel.Neuron

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ExpScales ι}
variable {𝒞 : Subalgebra ℝ (ℝ → ℝ)}

local notation "Cs" => MvPowerSeries.C (σ := ι)

/-- **The expansion of the next variation** (Step 3: `\dot u^{ℓ+1}_k = g_0 + ∑_j T_j`). -/
theorem var_step {σ : ℝ → ℝ} {A : ℝ} (h𝒞 : IsModerate 𝒞) (B : ℝ) {a b : ℕ → ℝ → ℝ}
    {J : Set ι} {m : ℕ} {vj : Fin m → ι} (hvJ : ∀ j, vj j ∉ J) (hid : (fun t : ℝ => t) ∈ 𝒞)
    {c D : Fin m → ℝ} {δ : Fin m → ℝ → ℝ} {δs : Fin m → MvPowerSeries ι (ℝ → ℝ)}
    (hδ : ∀ j, S.HasExp 𝒞 (δ j) (δs j)) (hδJ : ∀ j, SuppIn J (δs j))
    {e : Fin m → MvPowerSeries ι (ℝ → ℝ)} {α β : Fin m → ℕ → MvPowerSeries ι (ℝ → ℝ)}
    (hT : ∀ j (α₀ β₀ : ℝ) (w : ℝ → ℝ) (W : MvPowerSeries ι (ℝ → ℝ)), S.HasExp 𝒞 w W →
      SuppIn J W →
      S.HasExp 𝒞 (fun t => α₀ * (σ (c j * t + D j + δ j t) - A * (c j * t + D j + δ j t) - B)
          + β₀ * (deriv σ (c j * t + D j + δ j t) - A) * w t)
        (shift (vj j) fun n => e j ^ n * (Cs (fun _ => α₀) * α j n + Cs (fun _ => β₀) * β j n * W)))
    {ud : Fin m → ℝ → ℝ} {U : Fin m → MvPowerSeries ι (ℝ → ℝ)}
    (hU : ∀ j, S.HasExp 𝒞 (ud j) (U j)) (hUJ : ∀ j, SuppIn J (U j))
    (η w : Fin m → ℝ) (ηb : ℝ) :
    S.HasExp 𝒞 (fun t => ∑ j, (η j * σ (c j * t + D j + δ j t)
        + w j * deriv σ (c j * t + D j + δ j t) * ud j t) + ηb)
      ((∑ j, (Cs (fun _ => η j) * (Cs (fun t => A * (c j * t + D j) + B)
          + Cs (fun _ => A) * δs j) + Cs (fun _ => w j * A) * U j) + Cs (fun _ => ηb))
        + ∑ j, shift (vj j) fun n =>
          e j ^ n * (Cs (fun _ => η j) * α j n + Cs (fun _ => w j) * β j n * U j)) := by
  have hy : ∀ j, (fun t => A * (c j * t + D j) + B) ∈ 𝒞 := fun j => by
    have : (fun t => A * (c j * t + D j) + B) = fun t => (A * c j) * t + (A * D j + B) := by
      funext t; ring
    rw [this]; exact affine_mem hid
  have hg0 : S.HasExp 𝒞 (fun t => ∑ j, (η j * ((A * (c j * t + D j) + B) + A * δ j t)
      + (w j * A) * ud j t) + ηb)
      (∑ j, (Cs (fun _ => η j) * (Cs (fun t => A * (c j * t + D j) + B)
          + Cs (fun _ => A) * δs j) + Cs (fun _ => w j * A) * U j) + Cs (fun _ => ηb)) := by
    refine ((HasExp.sum Finset.univ (f := fun j t => η j * ((A * (c j * t + D j) + B)
      + A * δ j t) + (w j * A) * ud j t) fun j _ => ?_).add (hasExp_const h𝒞 ηb)).congr
      (Eventually.of_forall fun t => by simp [Finset.sum_apply])
    exact ((((hasExp_C h𝒞 (hy j)).add ((hδ j).const_mul h𝒞 A)).const_mul h𝒞 (η j)).add
      ((hU j).const_mul h𝒞 (w j * A))).congr (Eventually.of_forall fun t => rfl)
  have hTs := HasExp.sum Finset.univ fun j _ => hT j (η j) (w j) (ud j) (U j) (hU j) (hUJ j)
  refine (hg0.add hTs).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Extraction of the coefficients** (Step 3): if `G₀ + ∑_j shift_{v_j} Θ_j ∼ 0` with
`G₀, Θ_{j,n} ∈ 𝒟_J`, the `v_j ∉ J` distinct, then `G₀ ∼ 0` and `Θ_{j,n} ∼ 0` for `n ≥ 1`. -/
theorem var_null {J : Set ι} {m : ℕ} {vj : Fin m → ι} (hvj : Function.Injective vj)
    (hvJ : ∀ j, vj j ∉ J) {G₀ : MvPowerSeries ι (ℝ → ℝ)}
    {Θ : Fin m → ℕ → MvPowerSeries ι (ℝ → ℝ)} (hG₀ : SuppIn J G₀) (hΘ : ∀ j n, SuppIn J (Θ j n))
    (hnull : IsNull (G₀ + ∑ j, shift (vj j) (Θ j))) :
    IsNull G₀ ∧ ∀ j n, 1 ≤ n → IsNull (Θ j n) := by
  constructor
  · intro k
    by_cases hk : ∃ μ ∉ J, k μ ≠ 0
    · rw [hG₀ k hk]
    have hk' : ∀ μ ∉ J, k μ = 0 := by push_neg at hk; exact hk
    have := hnull k
    rw [map_add, map_sum, Finset.sum_eq_zero fun j _ => coeff_shift_of_eq_zero _ _
      (hk' _ (hvJ j)), add_zero] at this
    exact this
  · intro j n hn k
    by_cases hk : ∃ μ ∉ J, k μ ≠ 0
    · rw [hΘ j n k hk]
    have hk' : ∀ μ ∉ J, k μ = 0 := by push_neg at hk; exact hk
    have := hnull (k + Finsupp.single (vj j) n)
    rw [map_add, map_sum, Finset.sum_eq_single j, coeff_shift_add_single _ _ (hk' _ (hvJ j)) hn,
      hG₀ _ ⟨vj j, hvJ j, by simp [hk' _ (hvJ j)]; omega⟩, zero_add] at this
    · exact this
    · intro j' _ hj'
      refine coeff_shift_of_eq_zero _ _ ?_
      have hne : vj j ≠ vj j' := fun e => hj' (hvj e).symm
      simp [hk' _ (hvJ j'), Finsupp.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ j) h

theorem coeff_C_mem {g : ℝ → ℝ} (hg : g ∈ 𝒞) (k : ι →₀ ℕ) :
    MvPowerSeries.coeff k (Cs g) ∈ 𝒞 := by
  rw [MvPowerSeries.coeff_C]; split_ifs
  · exact hg
  · exact zero_mem _

theorem eventually_comp_affine {P : ℝ → Prop} {c D : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, P (c * t + D)) : ∀ᶠ z in atTop, P z := by
  have ht : Tendsto (fun z => (z - D) / c) atTop atTop :=
    Tendsto.atTop_div_const hc (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [ht.eventually h] with z hz
  have : c * ((z - D) / c) + D = z := by field_simp; ring
  rwa [this] at hz

/-- **The key step** (equation `app-s-eq:key` and (T3)): if `ε^n [η α_n + w β_n U] ∼ 0` for all
`n ≥ 1`, with `w ≠ 0` and the leading coefficient of `U` affine, then `η = 0` and `U ∼ 0`. -/
theorem key_step (S : ExpScales ι) {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) (h𝒞 : IsModerate 𝒞) {c D : ℝ} (hc : 0 < c)
    {e : MvPowerSeries ι (ℝ → ℝ)} {α β : ℕ → MvPowerSeries ι (ℝ → ℝ)}
    (he : ∀ k, MvPowerSeries.coeff k e ∈ 𝒞) (he1 : MvPowerSeries.constantCoeff e = 1)
    (hα : ∀ n, 1 ≤ n → (∀ k, MvPowerSeries.coeff k (α n) ∈ 𝒞) ∧
      MvPowerSeries.constantCoeff (α n) = (fun t => a n (c * t + D)))
    (hβ : ∀ n, 1 ≤ n → (∀ k, MvPowerSeries.coeff k (β n) ∈ 𝒞) ∧
      MvPowerSeries.constantCoeff (β n) = (fun t => b n (c * t + D)))
    {U : MvPowerSeries ι (ℝ → ℝ)} (hU : ∀ k, MvPowerSeries.coeff k U ∈ 𝒞)
    {g₁ g₀ : ℝ} (hU0 : MvPowerSeries.constantCoeff U = fun t => g₁ * t + g₀)
    {η w : ℝ} (hw : w ≠ 0)
    (hnull : ∀ n, 1 ≤ n → IsNull (e ^ n * (Cs (fun _ => η) * α n + Cs (fun _ => w) * β n * U))) :
    η = 0 ∧ IsNull U := by
  have hconst : ∀ r : ℝ, (fun _ : ℝ => r) ∈ 𝒞 := fun r => algebraMap_mem 𝒞 r
  have hK : ∀ n, 1 ≤ n → IsNull (Cs (fun _ => η) * α n + Cs (fun _ => w) * β n * U) := by
    intro n hn
    refine isNull_of_mul S h𝒞 (coeff_pow_mem he n) ?_ (hnull n hn) ?_
    · intro k
      rw [map_add]
      exact add_mem (coeff_mul_mem (coeff_C_mem (hconst η)) (hα n hn).1 k)
        (coeff_mul_mem (coeff_mul_mem (coeff_C_mem (hconst w)) (hβ n hn).1) hU k)
    · intro h0
      have := h0 0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, he1, one_pow] at this
      obtain ⟨t, ht⟩ := this.exists
      simp at ht
  -- the leading coefficients
  have hlead : ∀ n, 1 ≤ n → ∀ᶠ z in atTop,
      η * a n z + ((w * g₁ / c) * z + w * (g₀ - g₁ * D / c)) * b n z = 0 := by
    intro n hn
    have h0 := hK n hn 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    simp only [map_add, map_mul, MvPowerSeries.constantCoeff_C, (hα n hn).2, (hβ n hn).2,
      hU0] at h0
    refine eventually_comp_affine (D := D) (P := fun z =>
      η * a n z + ((w * g₁ / c) * z + w * (g₀ - g₁ * D / c)) * b n z = 0) hc ?_
    filter_upwards [h0] with t ht
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at ht
    have hc0 : c ≠ 0 := hc.ne'
    have : (w * g₁ / c) * (c * t + D) + w * (g₀ - g₁ * D / c) = w * (g₁ * t + g₀) := by
      field_simp; ring
    rw [this]
    linarith
  obtain ⟨hη, h1, h2⟩ := hσ.nonres _ _ _ hlead
  refine ⟨hη, ?_⟩
  -- some `b_n` does not vanish near `+∞`
  obtain ⟨n₀, hn₀, hb⟩ : ∃ n, 1 ≤ n ∧ ¬ b n =ᶠ[atTop] 0 := by
    by_contra hall
    push_neg at hall
    have := (hσ.nonres 0 0 1 fun n hn => (hall n hn).mono fun z hz => by
      simp [show b n z = 0 from hz]).2.2
    exact one_ne_zero this
  have hK0 := hK n₀ hn₀
  rw [hη, show (Cs fun _ => (0 : ℝ)) = 0 from by
    rw [show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, map_zero], zero_mul, zero_add] at hK0
  refine isNull_of_mul S h𝒞 (coeff_mul_mem (coeff_C_mem (hconst w)) (hβ n₀ hn₀).1) hU hK0 ?_
  intro h0
  apply hb
  have := h0 0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    MvPowerSeries.constantCoeff_C, (hβ n₀ hn₀).2] at this
  show ∀ᶠ z in atTop, b n₀ z = 0
  refine eventually_comp_affine (D := D) (P := fun z => b n₀ z = 0) hc ?_
  filter_upwards [this] with t ht
  simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at ht
  exact ht.resolve_left hw

end DeepKernel

end ConservationLaws
