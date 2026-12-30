/-
**Constancy of a subspace field stable under differentiation** (the constancy step of Lemma TL,
blueprint `polynomial-deep` §1.4, "a local frame `s_1, …, s_r` of `𝒱` satisfies
`∂ s = s Γ`, so … `𝒱` is constant"; blueprint `polynomial-heavy` §2.1).

Let `𝒱(b) ⊆ F` be subspaces of dimension `≤ ρ` near `b₁`, and `s_1, …, s_ρ` sections of `𝒱`,
`C¹` near `b₁`, linearly independent at `b₁`, whose derivatives `ds_k(b) u` lie in `𝒱(b)`. Then
every linear form `l` vanishing on `s_k(b₁)` vanishes on `𝒱(b)` for `b` near `b₁`
(`eventually_forall_mem_eq_zero`).

Proof: near `b₁` the `s_k(b)` stay independent with a uniform bound `‖c‖ ≤ 2K ‖Σ c_k s_k(b)‖`
(`K` an anti-Lipschitz constant at `b₁`), so they span `𝒱(b)`. Along the segment
`γ(t) = b₁ + t (b − b₁)` the vector `f(t) = (l(s_k(γ t)))_k` satisfies `‖f'‖ ≤ C ‖f‖` and
`f(0) = 0`; Gronwall's inequality gives `f ≡ 0`.
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module Filter Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- `|Σ_k c_k a_k| ≤ ρ ‖c‖ ‖a‖` for vectors in `ℝ^ρ` (sup norms). -/
theorem abs_sum_mul_le {ρ : ℕ} (c a : Fin ρ → ℝ) :
    |∑ k, c k * a k| ≤ ρ * ‖c‖ * ‖a‖ := by
  calc |∑ k, c k * a k| ≤ ∑ k, |c k * a k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin ρ, ‖c‖ * ‖a‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (by simpa using norm_le_pi_norm c k) (by simpa using norm_le_pi_norm a k)
          (abs_nonneg _) (norm_nonneg _)
    _ = ρ * ‖c‖ * ‖a‖ := by simp [mul_assoc]

/-- **Constancy of a subspace field stable under differentiation.** -/
theorem eventually_forall_mem_eq_zero {ρ : ℕ} {Vs : E → Submodule ℝ F} {s : Fin ρ → E → F}
    {b₁ : E} {U : Set E} (hU : IsOpen U) (hb₁ : b₁ ∈ U) (hs : ∀ k, ContDiffOn ℝ 1 (s k) U)
    (hmem : ∀ b ∈ U, ∀ k, s k b ∈ Vs b) (hdim : ∀ b ∈ U, finrank ℝ (Vs b) ≤ ρ)
    (hder : ∀ b ∈ U, ∀ k u, fderiv ℝ (s k) b u ∈ Vs b)
    (hli : LinearIndependent ℝ fun k => s k b₁) (l : F →L[ℝ] ℝ) (hl : ∀ k, l (s k b₁) = 0) :
    ∀ᶠ b in 𝓝 b₁, ∀ η ∈ Vs b, l η = 0 := by
  classical
  -- the anti-Lipschitz constant at `b₁`
  let G₀ : (Fin ρ → ℝ) →ₗ[ℝ] F := Fintype.linearCombination ℝ fun k => s k b₁
  have hinj : Function.Injective G₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext k
    rw [Fintype.linearCombination_apply] at hc
    exact Fintype.linearIndependent_iff.mp hli c hc k
  obtain ⟨K, hKpos, hK⟩ := G₀.injective_iff_antilipschitz.mp hinj
  have hK0 : ∀ c : Fin ρ → ℝ, ‖c‖ ≤ K * ‖∑ k, c k • s k b₁‖ := fun c => by
    have := ZeroHomClass.bound_of_antilipschitz G₀ hK c
    rwa [Fintype.linearCombination_apply] at this
  set κ : ℝ := (K : ℝ) with hκ
  have hκpos : 0 < κ := hKpos
  -- the neighbourhood
  set η₀ : ℝ := 1 / (2 * κ * (ρ + 1)) with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  have hcont : ∀ k, ContinuousAt (s k) b₁ := fun k =>
    ((hs k).continuousOn.continuousAt (hU.mem_nhds hb₁))
  have hdcont : ∀ k, ContinuousAt (fderiv ℝ (s k)) b₁ := fun k =>
    ((hs k).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hb₁)
  have hev : ∀ᶠ b in 𝓝 b₁, b ∈ U ∧ (∀ k, ‖s k b - s k b₁‖ < η₀) ∧
      ∀ k, ‖fderiv ℝ (s k) b‖ < ‖fderiv ℝ (s k) b₁‖ + 1 := by
    refine (show ∀ᶠ b in 𝓝 b₁, b ∈ U from hU.mem_nhds hb₁).and ((eventually_all.mpr fun k => ?_).and
      (eventually_all.mpr fun k => ?_))
    · exact (hcont k).eventually (Metric.ball_mem_nhds (s k b₁) hη₀pos) |>.mono fun b hb => by
        simpa [dist_eq_norm] using hb
    · exact (continuous_norm.continuousAt.comp (hdcont k)).eventually
        (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp hev
  set M : ℝ := ∑ k, (‖fderiv ℝ (s k) b₁‖ + 1) with hM
  have hMk : ∀ k, ‖fderiv ℝ (s k) b₁‖ + 1 ≤ M := fun k =>
    Finset.single_le_sum (f := fun k => ‖fderiv ℝ (s k) b₁‖ + 1)
      (fun k _ => by positivity) (Finset.mem_univ k)
  -- the uniform lower bound and the spanning property on the ball
  have hlow : ∀ b ∈ ball b₁ δ, ∀ c : Fin ρ → ℝ, ‖c‖ ≤ 2 * κ * ‖∑ k, c k • s k b‖ := by
    intro b hb c
    obtain ⟨-, hsb, -⟩ := hδ hb
    have h1 := hK0 c
    have h2 : ‖∑ k, c k • s k b₁ - ∑ k, c k • s k b‖ ≤ ρ * ‖c‖ * η₀ := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k, (c k • s k b₁ - c k • s k b)‖ ≤ ∑ k, ‖c k • s k b₁ - c k • s k b‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin ρ, ‖c‖ * η₀ := Finset.sum_le_sum fun k _ => by
            rw [← smul_sub, norm_smul, norm_sub_rev]
            exact mul_le_mul (norm_le_pi_norm c k) (hsb k).le (norm_nonneg _) (norm_nonneg _)
        _ = ρ * ‖c‖ * η₀ := by simp [mul_assoc]
    have h3 : ‖∑ k, c k • s k b₁‖ ≤ ‖∑ k, c k • s k b‖ + ρ * ‖c‖ * η₀ := by
      have := norm_le_insert' (∑ k, c k • s k b₁) (∑ k, c k • s k b)
      linarith
    have h4 : κ * (ρ * ‖c‖ * η₀) ≤ ‖c‖ / 2 := by
      rw [hη₀]
      have : (0 : ℝ) ≤ ‖c‖ := norm_nonneg _
      field_simp
      nlinarith
    nlinarith
  have hspan : ∀ b ∈ ball b₁ δ, Vs b = Submodule.span ℝ (range fun k => s k b) := by
    intro b hb
    have hbU := (hδ hb).1
    have hlib : LinearIndependent ℝ fun k => s k b := by
      refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
      have := hlow b hb c
      rw [hc, norm_zero, mul_zero] at this
      have h0 : c = 0 := norm_le_zero_iff.mp this
      simp [h0]
    refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_).symm
    · rintro _ ⟨k, rfl⟩; exact hmem b hbU k
    · rw [finrank_span_eq_card hlib, Fintype.card_fin]; exact hdim b hbU
  -- Gronwall along the segment
  have hzero : ∀ b ∈ ball b₁ δ, ∀ k, l (s k b) = 0 := by
    intro b hb
    set γ : ℝ → E := fun t => b₁ + t • (b - b₁) with hγ
    have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball b₁ δ := by
      intro t ht
      rw [mem_ball, dist_eq_norm, hγ]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have := mem_ball_iff_norm.mp hb
      nlinarith [ht.2, norm_nonneg (b - b₁)]
    set f : ℝ → Fin ρ → ℝ := fun t k => l (s k (γ t)) with hf
    set f' : ℝ → Fin ρ → ℝ := fun t k => l (fderiv ℝ (s k) (γ t) (b - b₁)) with hf'
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
      intro t ht
      have hU' := (hδ (hγball t ht)).1
      refine hasDerivAt_pi.mpr fun k => ?_
      have hγd : HasDerivAt γ (b - b₁) t := by
        have := ((hasDerivAt_id t).smul_const (b - b₁)).const_add b₁
        simp only [id, one_smul] at this
        exact this
      have hsd : DifferentiableAt ℝ (s k) (γ t) :=
        ((hs k).contDiffAt (hU.mem_nhds hU')).differentiableAt one_ne_zero
      exact l.hasFDerivAt.comp_hasDerivAt t (hsd.hasFDerivAt.comp_hasDerivAt t hγd)
    set C : ℝ := ρ * (2 * κ * (M * ‖b - b₁‖)) with hC
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ C * ‖f t‖ + 0 := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hgb := hγball t ht'
      obtain ⟨hgU, -, hgd⟩ := hδ hgb
      rw [add_zero]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      set v := fderiv ℝ (s k) (γ t) (b - b₁)
      have hv : v ∈ Vs (γ t) := hder _ hgU k _
      rw [hspan _ hgb, Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨c, hc⟩ := hv
      have hcn : ‖c‖ ≤ 2 * κ * (M * ‖b - b₁‖) := by
        have h1 := hlow _ hgb c
        rw [hc] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hgd k).le.trans (hMk k)) (norm_nonneg _))
      have hlv : l v = ∑ j, c j * f t j := by
        rw [← hc, map_sum]
        simp [hf, map_smul, smul_eq_mul]
      rw [Real.norm_eq_abs]
      show |l v| ≤ C * ‖f t‖
      rw [hlv]
      refine (abs_sum_mul_le c (f t)).trans ?_
      rw [hC]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (Nat.cast_nonneg _))
        (norm_nonneg _)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := 0)
      (K := C) (ε := 0) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by
        have : f 0 = 0 := by funext k; simp [hf, hγ, hl k]
        rw [this, norm_zero]) hbound 1 ⟨zero_le_one, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hgr
    have h1 : f 1 = 0 := norm_le_zero_iff.mp hgr
    intro k
    have := congr_fun h1 k
    simpa [hf, hγ] using this
  filter_upwards [Metric.ball_mem_nhds b₁ hδpos] with b hb η hη
  rw [hspan b hb, Submodule.mem_span_range_iff_exists_fun] at hη
  obtain ⟨c, rfl⟩ := hη
  simp [map_sum, hzero b hb]

end LiftTL

end ConservationLaws
