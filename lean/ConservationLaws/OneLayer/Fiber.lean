/-
Step (iv) of the proof of Proposition `prop:onelayer`.

Assume `R(z) = p z + q` (`P₂ = -(p X + q) P₁`), so that by step (iii)
`∇_{(w_k, b_k, a_k)} H = c_k ζ_k`, `ζ_k = (p w_k, p b_k + q, -a_k) = ∇Λ_k`, at the parameters of
`U` with no zero coordinate. Then `H` is constant along the moves `Psi` of one neuron which keep
its balance `Λ_k` (`OneLayer.H_Psi`): the derivative of `H` along such a move is
`c_k ⟨ζ_k, γ'⟩ = c_k (Λ_k ∘ γ)' = 0`. This is the form in which "`H` is locally a function of
`(Λ_1, …, Λ_m, b_0)`" is used.

Fix `x` and a direction `(v, β)` with `⟨v, x⟩ + β = 0`, so that the move keeps `u_k(x)`; with
`v = p w_k - (p b_k + q) x ≠ 0` it changes `a_k` (`a_k' ≠ a_k`). Since the move commutes with
the translations along `b_0` and along `a_j`, `j ≠ k`, the derivatives `∂_{b_0} H` and
`∂_{a_j} H`, `j ≠ k`, are the same at both ends, and `c_k = -∂_{a_k} H / a_k` too. Comparing the
identity `∂_{b_0} H + ∑_j ∂_{a_j} H Q(u_j(x)) = 0` of step (iii) at both ends gives
`c_k Q(u_k(x)) = 0` (`OneLayer.fiber_step`).
-/
import ConservationLaws.OneLayer.Move

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Polynomial

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

/-- The derivative of `H` along the direction `(v, β)` of the row of `k` and `c` along `a_k`. -/
theorem fderiv_dir (H : (layered D True).Param → ℝ) (θ : (layered D True).Param) (k : Fin (D 1))
    (v : (layered D True).Input → ℝ) (β c : ℝ) :
    fderiv ℝ H θ (dirV hd β k v + c • eA hd k)
      = ∑ i, v i * (∇ H θ) (iW hd k i) + β * (∇ H θ) (iB hd k) + c * (∇ H θ) (iA hd k) := by
  simp only [dirV, eA, map_add, map_sum, map_smul, smul_eq_mul, fderiv_single]

theorem Nsh_sub {p q β : ℝ} {k : Fin (D 1)} {v : (layered D True).Input → ℝ}
    (θ : (layered D True).Param) (ε : ℝ) :
    Nsh hd p q β k v θ ε - Nsh hd p q β k v θ 0
      = ε * Mder hd p q β k v θ 0 + ε ^ 2 * (p / 2 * (∑ i, v i ^ 2 + β ^ 2)) := by
  unfold Nsh Mder
  have h1 : ∑ i, (θ (iW hd k i) + ε * v i) ^ 2 = ∑ i, θ (iW hd k i) ^ 2
      + 2 * ε * ∑ i, θ (iW hd k i) * v i + ε ^ 2 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (θ (iW hd k i) + 0 * v i) ^ 2 = ∑ i, θ (iW hd k i) ^ 2 := by simp
  have h3 : ∑ i, (θ (iW hd k i) + 0 * v i) * v i = ∑ i, θ (iW hd k i) * v i := by simp
  rw [h1, h2, h3]
  ring

section network

variable {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : NonPoly.RelData σ)
  {U : Set (layered D True).Param} (hU : IsOpen U) {H : (layered D True).Param → ℝ}
  (hH : ContDiffOn ℝ 1 H U)
  (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered D True).family σ ∅).field θ x o⟫ = 0)
include hσ A hU hH hlaw

/-- **`H` is constant along the moves of one neuron which keep its balance**, near a parameter
of `U` with no zero coordinate. -/
theorem H_Psi {p q : ℝ} (hR : A.P2 = -(C p * X + C q) * A.P1) {θ : (layered D True).Param}
    (hθ : θ ∈ U) (hg : θ ∈ Good) (k : Fin (D 1)) (v : (layered D True).Input → ℝ) (β : ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (has : 0 < s * θ (iA hd k)) :
    ∃ η > 0, ∀ ε θ', |ε| < η → dist θ' θ < η →
      Psi hd p q s β k v θ' ε ∈ U ∩ Good ∧ H (Psi hd p q s β k v θ' ε) = H θ' := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- the neighbourhood
  set S : Set (ℝ × (layered D True).Param) := {z | Psi hd p q s β k v z.2 z.1 ∈ U ∩ Good ∧
    0 < Sq hd p q β k v z.2 z.1 ∧ 0 < s * z.2 (iA hd k)} with hSdef
  have hS : S ∈ 𝓝 ((0 : ℝ), θ) := by
    have h1 : {z : ℝ × (layered D True).Param | Psi hd p q s β k v z.2 z.1 ∈ U ∩ Good}
        ∈ 𝓝 ((0 : ℝ), θ) := by
      refine (continuous_Psi hd p q s β v).continuousAt.preimage_mem_nhds ?_
      rw [Psi_zero hd p q s β v θ hs has]
      exact (hU.inter isOpen_good).mem_nhds ⟨hθ, hg⟩
    have h2 : ∀ᶠ z in 𝓝 ((0 : ℝ), θ), 0 < Sq hd p q β k v z.2 z.1 := by
      refine Filter.Tendsto.eventually_const_lt ?_ (continuous_Sq hd p q β (k := k) v).continuousAt
      simp only
      rw [Sq_zero]
      have := hg (iA hd k)
      positivity
    have h3 : ∀ᶠ z in 𝓝 ((0 : ℝ), θ), 0 < s * z.2 (iA hd k) :=
      Filter.Tendsto.eventually_const_lt has
        (continuous_const.mul ((continuous_coord (iA hd k)).comp continuous_snd)).continuousAt
    filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hmem : ∀ ε θ', |ε| < η → dist θ' θ < η → (ε, θ') ∈ S := by
    intro ε θ' hε hθ'
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hε, hθ'⟩
  refine ⟨η, hη, fun ε θ' hε hθ' => ⟨(hmem ε θ' hε hθ').1, ?_⟩⟩
  -- constancy along `ε`
  have hderiv : ∀ ε ∈ Ioo (-η) η, HasDerivAt (fun ε => H (Psi hd p q s β k v θ' ε)) 0 ε := by
    intro ε hε
    have hε' : |ε| < η := abs_lt.mpr hε
    obtain ⟨⟨hPU, hPg⟩, hSq, -⟩ := hmem ε θ' hε' hθ'
    have hHd : DifferentiableAt ℝ H (Psi hd p q s β k v θ' ε) :=
      (hH.differentiableOn one_ne_zero _ hPU).differentiableAt (hU.mem_nhds hPU)
    have hc := hHd.hasFDerivAt.comp_hasDerivAt ε
      (hasDerivAt_Psi hd p q s β v θ' ε hSq.ne')
    refine hc.congr_deriv ?_
    obtain ⟨hW, hB⟩ := row_eq hd hσ A hU hH hlaw hR hPU hPg k
    rw [fderiv_dir]
    simp only [hW, hB, Psi_iA, Psi_iW, Psi_iB, Amv]
    set G := (∇ H (Psi hd p q s β k v θ' ε)) (iA hd k)
    set r := Real.sqrt (Sq hd p q β k v θ' ε)
    have hr : 0 < r := Real.sqrt_pos.mpr hSq
    have e1 : ∑ i, v i * (-G / (s * r) * p * (θ' (iW hd k i) + ε * v i))
        = -G / (s * r) * p * ∑ i, (θ' (iW hd k i) + ε * v i) * v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hinv : s⁻¹ = s := by rcases hs with rfl | rfl <;> norm_num
    have hc' : -G / (s * r) = -(s * G / r) := by
      rw [mul_comm s r, ← div_div, div_eq_mul_inv (-G / r) s, hinv]
      ring
    rw [e1, Mder, hc']
    ring
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (isPreconnected_Ioo (a := -η) (b := η))
    (f := fun ε => H (Psi hd p q s β k v θ' ε))
    (fun ε hε => (hderiv ε hε).differentiableAt.differentiableWithinAt)
    (fun ε hε => (hderiv ε hε).deriv) ⟨neg_lt_zero.mpr hη, hη⟩ (abs_lt.mp hε)
  rw [← hconst, Psi_zero hd p q s β v θ' hs (hmem 0 θ' (by simpa using hη) hθ').2.2]

/-- **Step (iv) of Proposition `prop:onelayer`.** If `R(z) = p z + q`, then at a parameter of `U`
with no zero coordinate, for every input `x` with `p w_k ≠ (p b_k + q) x`,
`∂_{a_k} H · Q(u_k(x)) = 0`, where `Q(z) = σ(z) - (p z + q) σ'(z)`. -/
theorem fiber_step {p q : ℝ} (hR : A.P2 = -(C p * X + C q) * A.P1) {θ : (layered D True).Param}
    (hθ : θ ∈ U) (hg : θ ∈ Good) (k : Fin (D 1)) (x : (layered D True).Input → ℝ)
    (hv : ∃ i, p * θ (iW hd k i) - (p * θ (iB hd k) + q) * x i ≠ 0) :
    (∇ H θ) (iA hd k) * (σ (u hd θ k x) - (p * u hd θ k x + q) * deriv σ (u hd θ k x)) = 0 := by
  set v : (layered D True).Input → ℝ := fun i => p * θ (iW hd k i) - (p * θ (iB hd k) + q) * x i
    with hvdef
  set β := -∑ i, v i * x i with hβ
  set s : ℝ := if 0 < θ (iA hd k) then 1 else -1 with hsdef
  have hs : s = 1 ∨ s = -1 := by rw [hsdef]; split_ifs <;> simp
  have has : 0 < s * θ (iA hd k) := by
    rw [hsdef]
    split_ifs with h
    · simpa using h
    · have h0 := hg (iA hd k)
      push Not at h
      have : θ (iA hd k) < 0 := lt_of_le_of_ne h h0
      linarith
  obtain ⟨η, hη, hPsi⟩ := H_Psi hd hσ A hU hH hlaw hR hθ hg k v β hs has
  -- the size of the move
  set S2 := ∑ i, v i ^ 2 with hS2def
  have hS2 : 0 < S2 := by
    obtain ⟨i, hi⟩ := hv
    exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, Finset.mem_univ _, by positivity⟩
  set Cc := p / 2 * (S2 + β ^ 2) with hCc
  set ε := min (η / 2) (S2 / (2 * (|Cc| + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hεη : |ε| < η := by
    rw [abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hMder : Mder hd p q β k v θ 0 = S2 := by
    simp only [Mder, zero_mul, add_zero, hS2def, hβ, hvdef]
    have e : ∀ i, (p * θ (iW hd k i) - (p * θ (iB hd k) + q) * x i) ^ 2
        = θ (iW hd k i) * (p * θ (iW hd k i) - (p * θ (iB hd k) + q) * x i) * p
          - (p * θ (iB hd k) + q) * ((p * θ (iW hd k i) - (p * θ (iB hd k) + q) * x i) * x i) :=
      fun i => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hpos : 0 < S2 + ε * Cc := by
    have h1 : ε * (|Cc| + 1) ≤ S2 / 2 := by
      have := min_le_right (η / 2) (S2 / (2 * (|Cc| + 1)))
      rw [← hεdef] at this
      calc ε * (|Cc| + 1) ≤ S2 / (2 * (|Cc| + 1)) * (|Cc| + 1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = S2 / 2 := by field_simp
    have h2 := neg_abs_le Cc
    nlinarith
  have hΔ : Nsh hd p q β k v θ ε - Nsh hd p q β k v θ 0 = ε * (S2 + ε * Cc) := by
    rw [Nsh_sub, hMder]; ring
  have hSq : 0 < Sq hd p q β k v θ ε := by
    unfold Sq
    rw [hΔ]
    have := hg (iA hd k)
    have : 0 < ε * (S2 + ε * Cc) := mul_pos hε0 hpos
    positivity
  set θ₂ := Psi hd p q s β k v θ ε with hθ₂
  obtain ⟨⟨hθ₂U, hθ₂g⟩, -⟩ := hPsi ε θ hεη (by simpa using hη)
  have hHd : ∀ θ' ∈ U, DifferentiableAt ℝ H θ' := fun θ' h' =>
    (hH.differentiableOn one_ne_zero θ' h').differentiableAt (hU.mem_nhds h')
  -- transfer of a derivative from `θ` to `θ₂`
  have htr : ∀ (e e' : (layered D True).Param) (φ : ℝ → ℝ) (φ' : ℝ), HasDerivAt φ φ' 0 →
      φ 0 = 0 → (∀ t, Psi hd p q s β k v (θ + t • e) ε = θ₂ + φ t • e') →
      fderiv ℝ H θ e = φ' * fderiv ℝ H θ₂ e' := by
    intro e e' φ φ' hφ hφ0 hcomm
    have hl1 : HasDerivAt (fun t : ℝ => θ + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    have h1 : HasDerivAt (fun t : ℝ => H (θ + t • e)) (fderiv ℝ H θ e) 0 :=
      (hHd θ hθ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl1 (by simp)
    have hl2 : HasDerivAt (fun t : ℝ => θ₂ + φ t • e') (φ' • e') 0 :=
      (hφ.smul_const e').const_add θ₂
    have h2 : HasDerivAt (fun t : ℝ => H (θ₂ + φ t • e')) (φ' * fderiv ℝ H θ₂ e') 0 := by
      refine ((hHd θ₂ hθ₂U).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl2 (by simp [hφ0])).congr_deriv ?_
      simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (θ + t • e) θ < η := by
      have hc : ContinuousAt (fun t : ℝ => θ + t • e) 0 := hl1.continuousAt
      have h0 : Metric.ball θ η ∈ 𝓝 (θ + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact Metric.ball_mem_nhds θ hη
      filter_upwards [hc.preimage_mem_nhds h0] with t ht
      exact ht
    have heq : (fun t : ℝ => H (θ₂ + φ t • e')) =ᶠ[𝓝 (0 : ℝ)] fun t => H (θ + t • e) := by
      filter_upwards [hev] with t ht
      rw [← hcomm t]
      exact (hPsi ε (θ + t • e) hεη ht).2
    exact h1.unique (h2.congr_of_eventuallyEq heq.symm)
  -- the three transfers
  have hsingle : ∀ idx, (∀ i, idx ≠ iW hd k i) → idx ≠ iB hd k → idx ≠ iA hd k →
      (∇ H θ) idx = (∇ H θ₂) idx := by
    intro idx h1 h2 h3
    have := htr (EuclideanSpace.single idx 1) (EuclideanSpace.single idx 1) id 1
      (hasDerivAt_id 0) rfl (fun t => by
        rw [Psi_add hd p q s β v θ ε (fun i => by simp [Ne.symm (h1 i)]) (by simp [Ne.symm h2])
          (by simp [Ne.symm h3])]
        rfl)
    rw [one_mul, fderiv_single, fderiv_single] at this
    exact this
  have hO : (∇ H θ) (iO hd) = (∇ H θ₂) (iO hd) :=
    hsingle _ (fun i => (iW_ne_iO hd k i).symm) (iB_ne_iO hd k).symm (iA_ne_iO hd k).symm
  have hAj : ∀ j, j ≠ k → (∇ H θ) (iA hd j) = (∇ H θ₂) (iA hd j) := fun j hj =>
    hsingle _ (fun i => (iW_ne_iA hd k j i).symm) (iB_ne_iA hd k j).symm
      (fun h => hj ((iA_inj hd).mp h))
  set r := s * θ (iA hd k) / Real.sqrt (Sq hd p q β k v θ ε) with hr
  have hAk : (∇ H θ) (iA hd k) = r * (∇ H θ₂) (iA hd k) := by
    have := htr (eA hd k) (eA hd k)
      (fun t => Amv hd p q s β k v (θ + t • eA hd k) ε - Amv hd p q s β k v θ ε) r
      ((hasDerivAt_Amv_eA hd p q s β v θ ε hSq.ne').sub_const _) (by simp)
      (fun t => Psi_add_eA hd p q s β v θ ε t)
    simpa only [eA, fderiv_single] using this
  have hr1 : r ≠ 1 := by
    intro h1
    have hsq : Real.sqrt (Sq hd p q β k v θ ε) = s * θ (iA hd k) := by
      rw [hr] at h1
      have hne : Real.sqrt (Sq hd p q β k v θ ε) ≠ 0 := (Real.sqrt_pos.mpr hSq).ne'
      field_simp at h1
      linarith
    have h2 := Real.sq_sqrt hSq.le
    rw [hsq] at h2
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    have : Sq hd p q β k v θ ε = θ (iA hd k) ^ 2 := by
      rw [← h2]; linear_combination θ (iA hd k) ^ 2 * hs2
    unfold Sq at this
    rw [hΔ] at this
    have : ε * (S2 + ε * Cc) = 0 := by linarith
    exact (mul_pos hε0 hpos).ne' this
  -- the identity of step (iii) at both ends
  have hu : ∀ j, u hd θ₂ j x = u hd θ j x := by
    intro j
    by_cases hj : j = k
    · subst hj
      rw [hθ₂, u_Psi_self, hβ]
      ring
    · exact u_Psi_ne hd p q s β v θ ε hj x
  have e1 := bias_eq hd hσ A hU hH hlaw hR hθ hg x
  have e2 := bias_eq hd hσ A hU hH hlaw hR (θ := θ₂) hθ₂U hθ₂g x
  simp only [hu] at e2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e1 e2
  have hsum : ∑ j ∈ univ.erase k, (∇ H θ) (iA hd j) * (σ (u hd θ j x)
        - (p * u hd θ j x + q) * deriv σ (u hd θ j x))
      = ∑ j ∈ univ.erase k, (∇ H θ₂) (iA hd j) * (σ (u hd θ j x)
        - (p * u hd θ j x + q) * deriv σ (u hd θ j x)) :=
    Finset.sum_congr rfl fun j hj => by rw [hAj j (Finset.ne_of_mem_erase hj)]
  rw [hsum, hO] at e1
  have e3 : ((∇ H θ) (iA hd k) - (∇ H θ₂) (iA hd k))
      * (σ (u hd θ k x) - (p * u hd θ k x + q) * deriv σ (u hd θ k x)) = 0 := by
    linear_combination e1 - e2
  rw [hAk] at e3 ⊢
  have e4 : (r - 1) * ((∇ H θ₂) (iA hd k)
      * (σ (u hd θ k x) - (p * u hd θ k x + q) * deriv σ (u hd θ k x))) = 0 := by
    linear_combination e3
  rcases mul_eq_zero.mp e4 with h | h
  · exact absurd (sub_eq_zero.mp h) hr1
  · rw [mul_assoc, h, mul_zero]

end network

end OneLayer

end ConservationLaws
