/-
**The tower of exponentials along a line** (for Theorem `app-thm:exp`,
sections/appendix/g-other.tex).

This file replaces Lemma `app-lem:exp-indep` (whose proof uses the theorem of Ax) by an elementary
growth argument, for one explicit family of functions. The network of `ExpKernel/Net.lean` has,
along the line `x_0 + t e_0`, the pre-activations `γ u^m_k = (k + 1) V_m(t)` and the activations
`a^m_k = c Y_m^{k+1}`, with `Y_m = exp V_m` and
`V_1 = t + s`, `V_{m+1} = ∑_{i < d_m} Y_m^{i+1}`.

The variations `\dot u^m_k` lie in the classes `C_{m-1}` (`InC`): `C_0` = affine functions of `t`,
`C_{m} = ℝ + ∑_i Y_m^{i+1} C_{m-1}`. With the scales `Λ_0 = t`, `Λ_m = Y_m Λ_{m-1}` we have
`Λ_{m-1}^K = o(Y_m)` for all `K` (`ExpTower.isLittleO`), so by the dominant-power lemma
(`Asymptotics.IsPowTame.sum_pow_mul`) every element of `C_m` is power-tame for `Λ_m`, and
`β + ∑_i Y_m^{i+1} g_i ≡ 0` with `g_i ∈ C_{m-1}` forces `β = 0` and `g_i ≡ 0`
(`ExpTower.indep`). This is the "Step `ℓ`" of `app-lem:peel` for exponentials.
-/
import ConservationLaws.ForMathlib.DominantPower
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Finset Asymptotics

namespace ConservationLaws

namespace ExpTower

variable {h : ℕ} (d : Fin (h + 1) → ℕ) (s : ℝ)

/-- The widths, padded by `1` beyond the last layer. -/
def dd (m : ℕ) : ℕ := if hm : m < h + 1 then d ⟨m, hm⟩ else 1

theorem dd_pos (hd : ∀ ℓ, 0 < d ℓ) (m : ℕ) : 0 < dd d m := by
  unfold dd; split_ifs <;> simp [hd]

theorem dd_val (ℓ : Fin (h + 1)) : dd d ℓ.val = d ℓ := by
  simp [dd, ℓ.isLt]

/-- The exponents `V_m` along the line (`V_0` is a dummy copy of `V_1`). -/
noncomputable def V : ℕ → ℝ → ℝ
  | 0 => fun t => t + s
  | 1 => fun t => t + s
  | m + 2 => fun t => ∑ i ∈ range (dd d (m + 1)), Real.exp (V (m + 1) t) ^ (i + 1)

/-- The scales `Λ_0 = t`, `Λ_{m+1} = exp(V_{m+1}) Λ_m`. -/
noncomputable def Lam : ℕ → ℝ → ℝ
  | 0 => fun t => t
  | m + 1 => fun t => Real.exp (V d s (m + 1) t) * Lam m t

theorem V_one : V d s 1 = fun t => t + s := rfl

theorem V_succ_succ (m : ℕ) :
    V d s (m + 2) = fun t => ∑ i ∈ range (dd d (m + 1)), Real.exp (V d s (m + 1) t) ^ (i + 1) :=
  rfl

/-- The growth facts at the level `n + 1`: `V_{n+1} → ∞`, `Λ_n → ∞`, `Λ_n^K = o(exp V_{n+1})`. -/
theorem growth (hd : ∀ ℓ, 0 < d ℓ) (n : ℕ) :
    Tendsto (V d s (n + 1)) atTop atTop ∧ Tendsto (Lam d s n) atTop atTop ∧
      ∀ K : ℕ, (fun t => Lam d s n t ^ K) =o[atTop] fun t => Real.exp (V d s (n + 1) t) := by
  induction n with
  | zero =>
    refine ⟨tendsto_atTop_add_const_right _ _ tendsto_id, tendsto_id, fun K => ?_⟩
    have h1 : (fun t : ℝ => t ^ K) =o[atTop] fun t => Real.exp s * Real.exp t :=
      (isLittleO_const_mul_right_iff (Real.exp_pos s).ne').mpr Real.isLittleO_pow_exp_atTop
    refine h1.congr_right fun t => ?_
    simp [V, Real.exp_add, mul_comm]
  | succ n ih =>
    obtain ⟨hV, hL, hdom⟩ := ih
    have hY : Tendsto (fun t => Real.exp (V d s (n + 1) t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hV
    -- `exp V_{n+1} ≤ V_{n+2}`
    have hle : ∀ t, Real.exp (V d s (n + 1) t) ≤ V d s (n + 2) t := by
      intro t
      rw [V_succ_succ]
      dsimp only
      have hpos := dd_pos d hd (n + 1)
      obtain ⟨k, hk⟩ : ∃ k, dd d (n + 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk, Finset.sum_range_succ']
      simp only [zero_add, pow_one]
      have : 0 ≤ ∑ i ∈ range k, Real.exp (V d s (n + 1) t) ^ (i + 1 + 1) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hV2 : Tendsto (V d s (n + 2)) atTop atTop := tendsto_atTop_mono hle hY
    refine ⟨hV2, Tendsto.atTop_mul_atTop₀ hY hL, fun K => ?_⟩
    -- `Λ_n ≤ exp V_{n+1}` eventually
    have hLY : ∀ᶠ t in atTop, Lam d s n t ≤ Real.exp (V d s (n + 1) t) := by
      have := (hdom 1).def one_pos
      filter_upwards [this, hL.eventually_ge_atTop 0] with t ht ht0
      simpa [Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)] using ht
    have h1 : (fun t => Lam d s (n + 1) t ^ K)
        =O[atTop] fun t => Real.exp (V d s (n + 1) t) ^ (2 * K) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hLY, hL.eventually_ge_atTop 0] with t ht ht0
      simp only [Lam, Real.norm_eq_abs, one_mul]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc (Real.exp (V d s (n + 1) t) * Lam d s n t) ^ K
          ≤ (Real.exp (V d s (n + 1) t) * Real.exp (V d s (n + 1) t)) ^ K :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)) K
        _ = Real.exp (V d s (n + 1) t) ^ (2 * K) := by ring
    have h2 : (fun t => Real.exp (V d s (n + 1) t) ^ (2 * K))
        =o[atTop] fun t => Real.exp (Real.exp (V d s (n + 1) t)) :=
      Real.isLittleO_pow_exp_atTop.comp_tendsto hY
    have h3 : (fun t => Real.exp (Real.exp (V d s (n + 1) t)))
        =O[atTop] fun t => Real.exp (V d s (n + 1 + 1) t) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
      exact Real.exp_le_exp.mpr (hle t)
    exact h1.trans_isLittleO (h2.trans_isBigO h3)

/-- **The classes `C_m`**: `C_0` = affine functions of `t`; `C_{m+1}` = functions
`β + ∑_{i < d_{m+1}} Y_{m+1}^{i+1} g_i` with `g_i ∈ C_m`. -/
def InC : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∃ α β : ℝ, ∀ t, f t = α * t + β
  | m + 1, f => ∃ (β : ℝ) (g : ℕ → ℝ → ℝ), (∀ i, InC m (g i)) ∧
      ∀ t, f t = β + ∑ i ∈ range (dd d (m + 1)), Real.exp (V d s (m + 1) t) ^ (i + 1) * g i t

/-- `C_m` is closed under `f ↦ a + c f`. -/
theorem InC.affine : ∀ (m : ℕ) {f : ℝ → ℝ}, InC d s m f → ∀ a c : ℝ,
    InC d s m fun t => a + c * f t
  | 0, f, ⟨α, β, hf⟩, a, c => ⟨c * α, a + c * β, fun t => by
      show a + c * f t = _; rw [hf]; ring⟩
  | m + 1, f, ⟨β, g, hg, hf⟩, a, c =>
    ⟨a + c * β, fun i t => 0 + c * g i t, fun i => InC.affine m (hg i) 0 c, fun t => by
      show a + c * f t = _
      rw [hf, mul_add, Finset.mul_sum]
      simp only [zero_add]
      rw [add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun i _ => by ring⟩

/-- Constants lie in `C_m`. -/
theorem InC.const : ∀ (m : ℕ) (b : ℝ), InC d s m fun _ => b
  | 0, b => ⟨0, b, fun t => by ring⟩
  | m + 1, b => ⟨b, fun _ _ => 0, fun _ => InC.const m 0, fun t => by simp⟩

/-- The coefficient sequence `β, g_0, g_1, …` of `β + ∑ Y^{i+1} g_i`. -/
noncomputable def coef (β : ℝ) (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  fun i t => if i = 0 then β else g (i - 1) t

theorem sum_coef (β : ℝ) (g : ℕ → ℝ → ℝ) (n : ℕ) (Y : ℝ) (t : ℝ) :
    ∑ i ∈ range (n + 1), Y ^ i * coef β g i t = β + ∑ i ∈ range n, Y ^ (i + 1) * g i t := by
  rw [Finset.sum_range_succ']
  simp [coef, add_comm]

theorem coef_zero (β : ℝ) (g : ℕ → ℝ → ℝ) : coef β g 0 = fun _ => β := by
  funext t; simp [coef]

theorem coef_of_ne (β : ℝ) (g : ℕ → ℝ → ℝ) {i : ℕ} (hi : i ≠ 0) : coef β g i = g (i - 1) := by
  funext t; simp [coef, hi]

/-- An eventually vanishing affine function vanishes. -/
theorem affine_eq_zero {α β : ℝ} (h : ∀ᶠ t in atTop, α * t + β = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨T, hT⟩ := h.exists_forall_of_atTop
  have h1 := hT T le_rfl
  have h2 := hT (T + 1) (by linarith)
  have hα : α = 0 := by linarith
  subst hα
  exact ⟨rfl, by linarith⟩

/-- Affine functions are power-tame for the scale `t`. -/
theorem isPowTame_affine (α β : ℝ) : IsPowTame atTop (fun t : ℝ => t) fun t => α * t + β := by
  by_cases hα : α = 0
  · subst hα
    have : (fun t : ℝ => 0 * t + β) = fun _ => β := by funext t; ring
    rw [this]
    exact isPowTame_const (l := atTop) (Λ := fun t => t) tendsto_id β
  refine Or.inr ⟨2, ?_⟩
  have hα0 : 0 < |α| := abs_pos.mpr hα
  filter_upwards [eventually_ge_atTop (max 1 (max ((|β| + 1) / |α|) (|α| + |β|)))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : (|β| + 1) / |α| ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht3 : |α| + |β| ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have ht0 : 0 < t := by linarith
  have hαt : |β| + 1 ≤ |α| * t := by rwa [div_le_iff₀ hα0, mul_comm] at ht2
  have hlow : 1 ≤ |α * t + β| := by
    have := abs_sub_abs_le_abs_sub (α * t) (-β)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos ht0] at this
    linarith
  constructor
  · refine le_trans ?_ hlow
    rw [inv_le_one₀ (by positivity)]
    nlinarith
  · calc |α * t + β| ≤ |α * t| + |β| := abs_add_le _ _
      _ = |α| * t + |β| := by rw [abs_mul, abs_of_pos ht0]
      _ ≤ |α| * t + |β| * t := by nlinarith [abs_nonneg β]
      _ = (|α| + |β|) * t := by ring
      _ ≤ t * t := by nlinarith
      _ = t ^ 2 := by ring

/-- **Elements of `C_m` are power-tame for the scale `Λ_m`**, and the independence statement at
the level `m + 1`. -/
theorem tame_and_indep (hd : ∀ ℓ, 0 < d ℓ) : ∀ m : ℕ,
    (∀ f, InC d s m f → IsPowTame atTop (Lam d s m) f) ∧
    (∀ f, InC d s m f → (f =ᶠ[atTop] 0) → ∀ t, f t = 0)
  | 0 => by
    refine ⟨fun f ⟨α, β, hf⟩ => ?_, fun f ⟨α, β, hf⟩ h0 t => ?_⟩
    · have : f = fun t => α * t + β := funext hf
      subst this
      exact isPowTame_affine α β
    · obtain ⟨hα, hβ⟩ := affine_eq_zero (h0.mono fun t ht => by rw [← hf]; exact ht)
      rw [hf, hα, hβ]; ring
  | m + 1 => by
    obtain ⟨htame, hzero⟩ := tame_and_indep hd m
    obtain ⟨-, hL, hdom⟩ := growth d s hd m
    have hY : ∀ᶠ t in atTop, 0 < Real.exp (V d s (m + 1) t) :=
      Eventually.of_forall fun t => Real.exp_pos _
    have key : ∀ (β : ℝ) (g : ℕ → ℝ → ℝ), (∀ i, InC d s m (g i)) →
        ((fun t => ∑ i ∈ range (dd d (m + 1) + 1),
            Real.exp (V d s (m + 1) t) ^ i * coef β g i t) =ᶠ[atTop] 0 →
          ∀ i < dd d (m + 1) + 1, coef β g i =ᶠ[atTop] 0) ∧
        IsPowTame atTop (fun t => Real.exp (V d s (m + 1) t) * Lam d s m t)
          (fun t => ∑ i ∈ range (dd d (m + 1) + 1),
            Real.exp (V d s (m + 1) t) ^ i * coef β g i t) := by
      intro β g hg
      refine IsPowTame.sum_pow_mul hL hY hdom fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        rw [coef_zero]
        exact isPowTame_const (l := atTop) hL β
      · rw [coef_of_ne _ _ hi]
        exact htame _ (hg (i - 1))
    refine ⟨fun f ⟨β, g, hg, hf⟩ => ?_, fun f ⟨β, g, hg, hf⟩ h0 t => ?_⟩
    · have hfeq : f = fun t => ∑ i ∈ range (dd d (m + 1) + 1),
          Real.exp (V d s (m + 1) t) ^ i * coef β g i t := funext fun t => by rw [sum_coef, hf]
      rw [hfeq]
      exact (key β g hg).2
    · have hfeq : f = fun t => ∑ i ∈ range (dd d (m + 1) + 1),
          Real.exp (V d s (m + 1) t) ^ i * coef β g i t := funext fun t => by rw [sum_coef, hf]
      rw [hfeq] at h0
      have hc := (key β g hg).1 h0
      have hβ : β = 0 := by
        obtain ⟨t, ht⟩ := (hc 0 (by omega)).exists
        simpa [coef] using ht
      have hg0 : ∀ i < dd d (m + 1), ∀ t, g i t = 0 := by
        intro i hi
        refine hzero _ (hg i) ((hc (i + 1) (by omega)).mono fun t ht => ?_)
        simpa [coef] using ht
      rw [hf, hβ, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [hg0 i (mem_range.mp hi), mul_zero]

/-- **Independence at the level `m + 1`** (the replacement of `app-lem:exp-indep`): if
`β + ∑_{i < d_{m+1}} Y_{m+1}^{i+1} g_i` vanishes eventually, with `g_i ∈ C_m`, then `β = 0` and
all `g_i` vanish identically. -/
theorem indep (hd : ∀ ℓ, 0 < d ℓ) (m : ℕ) {β : ℝ} {g : ℕ → ℝ → ℝ} (hg : ∀ i, InC d s m (g i))
    (h0 : ∀ᶠ t in atTop,
      β + ∑ i ∈ range (dd d (m + 1)), Real.exp (V d s (m + 1) t) ^ (i + 1) * g i t = 0) :
    β = 0 ∧ ∀ i < dd d (m + 1), ∀ t, g i t = 0 := by
  have hz := (tame_and_indep d s hd (m + 1)).2 _ ⟨β, g, hg, fun t => rfl⟩ h0
  obtain ⟨htame, hzero⟩ := tame_and_indep d s hd m
  -- redo the argument to extract the coefficients
  obtain ⟨-, hL, hdom⟩ := growth d s hd m
  have hY : ∀ᶠ t in atTop, 0 < Real.exp (V d s (m + 1) t) :=
    Eventually.of_forall fun t => Real.exp_pos _
  have hc := (IsPowTame.sum_pow_mul (N := dd d (m + 1) + 1) (g := coef β g) hL hY hdom
    fun i _ => by
      by_cases hi : i = 0
      · subst hi
        rw [coef_zero]
        exact isPowTame_const (l := atTop) hL β
      · rw [coef_of_ne _ _ hi]
        exact htame _ (hg (i - 1))).1
    (Eventually.of_forall fun t => by simp only [sum_coef]; exact hz t)
  have hβ : β = 0 := by
    obtain ⟨t, ht⟩ := (hc 0 (by omega)).exists
    simpa [coef] using ht
  refine ⟨hβ, fun i hi => hzero _ (hg i) ((hc (i + 1) (by omega)).mono fun t ht => ?_)⟩
  simpa [coef] using ht

end ExpTower

end ConservationLaws
