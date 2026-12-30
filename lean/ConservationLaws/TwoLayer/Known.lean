/-
**Theorem `app-s-thm:two` (i)** in the paper's forms, and the kernel part of
**Theorem `app-thm:known` (1)** (sections/appendix/c-no-laws.tex).

* `kernel_eq_bot_withBiases`, `kernel_eq_bot_withoutBiases`: `N(θ) = 0` for `σ` not resonant
  with biases (with biases), respectively not resonant (without biases)
  (`Dilation.ResonantBiases`, `Dilation.Resonant`).
* `goodPoly`: an analytic function of `θ` whose nonvanishing gives the hypotheses on `θ`
  (`a_k ≠ 0`, `w_k ≠ 0`, pairwise non-parallel); it is not identically zero if `d_0 ≥ 2`, so
  `N(θ) = 0` outside of a proper analytic subset (`dense_goodPoly`).
* `eq_of_isLaw`: no nonconstant conservation law on a connected open set.
* `known_one_withoutBiases`, `known_one_withBiases`: `app-thm:known` (1) for real-analytic `σ`
  (not a polynomial, respectively not a polynomial plus `c e^{λ z}`), via
  `app-s-lem:analytic` (`Dilation.resonant_iff_isPoly`, `Dilation.resonantBiases_iff`).
-/
import ConservationLaws.TwoLayer.Kernel
import ConservationLaws.SubNetwork

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoLayer

open scoped Classical Topology
open Finset Polynomial Set

theorem notResonantFor_true {σ : ℝ → ℝ} (h : ¬ Dilation.ResonantBiases σ) :
    NotResonantFor True σ := by
  intro A B Γ q _ hq
  by_contra hne
  exact h ⟨A, B, Γ, q, fun h0 => hne (by
    simp only [Prod.mk.injEq] at h0; exact ⟨h0.1, h0.2.1, h0.2.2⟩), hq⟩

theorem notResonantFor_false {σ : ℝ → ℝ} (h : ¬ Dilation.Resonant σ) :
    NotResonantFor False σ := by
  intro A B Γ q hΓ hq
  have hΓ : Γ = 0 := hΓ.resolve_left id
  subst hΓ
  by_contra hne
  exact h ⟨A, B, q, fun h0 => hne (by
    simp only [Prod.mk.injEq] at h0; exact ⟨h0.1, h0.2, rfl⟩),
    fun z hz => by rw [← hq z hz]; ring⟩

variable {d : Fin 3 → ℕ}

/-- **Theorem `app-s-thm:two` (i), with biases, kernel part.** -/
theorem kernel_eq_bot_withBiases (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : ¬ Dilation.ResonantBiases σ) (θ : (layered d True).Param)
    (ha : ∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d True).family σ {0}).kernel θ = ⊥ :=
  kernel_eq_bot hd hout hσ hnp (notResonantFor_true hres) θ ha hw hpar

/-- **Theorem `app-s-thm:two` (i), without biases, kernel part.** -/
theorem kernel_eq_bot_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : ¬ Dilation.Resonant σ) (θ : (layered d False).Param)
    (ha : ∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d False).family σ {0}).kernel θ = ⊥ :=
  kernel_eq_bot hd hout hσ hnp (notResonantFor_false hres) θ ha hw hpar

/-! ### Generic parameters -/

variable {wb : Prop}

@[fun_prop]
theorem analyticAt_weight {V : Type*} [Fintype V] {G : Graph V} (a v : V) (θ : G.Param) :
    AnalyticAt ℝ (fun θ : G.Param => Graph.weight θ a v) θ := by
  have e : (fun θ : G.Param => Graph.weight θ a v) = ⇑(Graph.weightL (G := G) a v) :=
    funext fun θ => (Graph.weightL_apply a v θ).symm
  rw [e]
  exact (Graph.weightL (G := G) a v).analyticAt θ

/-- The `2 × 2` minors of `(w_j, w_k)`, summed in squares. -/
noncomputable def minors (θ : (layered d wb).Param) (j k : Fin (d 1)) : ℝ :=
  ∑ i : Fin (d 0), ∑ i' : Fin (d 0),
    (Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ * Graph.weight θ ⟨0, i'⟩ ⟨1, k⟩
      - Graph.weight θ ⟨0, i'⟩ ⟨1, j⟩ * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ^ 2

/-- An analytic (polynomial) function of `θ` which vanishes outside of the parameters of
`app-s-thm:two` (i). -/
noncomputable def goodPoly (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param) : ℝ :=
  (∏ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd))
    * (∏ k : Fin (d 1), ∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ^ 2)
    * ∏ p ∈ (Finset.univ : Finset (Fin (d 1))).offDiag, minors θ p.1 p.2

theorem analytic_goodPoly (hd : ∀ ℓ, 0 < d ℓ) :
    AnalyticOnNhd ℝ (goodPoly (wb := wb) hd) univ := by
  intro θ _
  unfold goodPoly minors
  fun_prop

theorem hyp_of_goodPoly (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d wb).Param}
    (h : goodPoly hd θ ≠ 0) :
    (∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0) ∧
    (∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) ∧
    (∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) := by
  simp only [goodPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun k => h1 k (Finset.mem_univ _), fun k => ?_, fun j k hjk s => ?_⟩
  · by_contra hne
    push Not at hne
    exact h2 k (Finset.mem_univ _) (Finset.sum_eq_zero fun i _ => by rw [hne i]; ring)
  · by_contra hne
    push Not at hne
    refine h3 (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩) ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    simp only [hne i, hne i']
    ring

/-- With `d_0 ≥ 2`, `goodPoly` is not identically zero. -/
theorem exists_goodPoly_ne_zero (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    ∃ θ : (layered d wb).Param, goodPoly hd θ ≠ 0 := by
  let w : LayeredVertex d → LayeredVertex d → ℝ := fun a v =>
    if a.1 = 0 then (if a.2.val = 0 then 1 else if a.2.val = 1 then (v.2.val : ℝ) else 0) else 1
  refine ⟨Graph.paramOf w (fun _ => 0), ?_⟩
  have hW0 : ∀ (i : Fin (d 0)) (k : Fin (d 1)),
      Graph.weight (Graph.paramOf (G := layered d wb) w (fun _ => 0)) ⟨0, i⟩ ⟨1, k⟩
        = if i.val = 0 then 1 else if i.val = 1 then (k.val : ℝ) else 0 := by
    intro i k
    rw [Graph.weight_paramOf, if_pos (by simp [layered.adj_iff])]
    simp [w]
  have hW1 : ∀ k : Fin (d 1),
      Graph.weight (Graph.paramOf (G := layered d wb) w (fun _ => 0)) ⟨1, k⟩ (outV hd) = 1 := by
    intro k
    rw [Graph.weight_paramOf, if_pos (by simp [layered.adj_iff, outV])]
    simp [w]
  simp only [goodPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨⟨fun k _ => by rw [hW1]; norm_num, fun k _ => ?_⟩, fun p hp => ?_⟩
  · have hpos : 0 < ∑ i : Fin (d 0), Graph.weight
        (Graph.paramOf (G := layered d wb) w (fun _ => 0)) ⟨0, i⟩ ⟨1, k⟩ ^ 2 := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => sq_nonneg _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (d 0))))
      rw [hW0]; norm_num
    exact hpos.ne'
  · obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.mp hp
    have hpos : 0 < minors (Graph.paramOf (G := layered d wb) w (fun _ => 0)) p.1 p.2 := by
      unfold minors
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg
        fun i' _ => sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (d 0))))
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i' _ => sq_nonneg _)
        (Finset.mem_univ (⟨1, by omega⟩ : Fin (d 0))))
      rw [hW0, hW0, hW0, hW0]
      simp only [↓reduceIte, one_ne_zero]
      norm_num
      have : (p.2.val : ℝ) ≠ p.1.val := by
        intro h; exact hne (Fin.ext (by exact_mod_cast h.symm))
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr this)))
    exact hpos.ne'

theorem dense_goodPoly (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    Dense {θ : (layered d wb).Param | goodPoly hd θ ≠ 0} := by
  obtain ⟨θ0, hθ0⟩ := exists_goodPoly_ne_zero (wb := wb) hd h0
  exact Family.dense_ne_zero_of_analytic (analytic_goodPoly hd) hθ0

/-- **Theorem `app-s-thm:two` (i), law part**: with `d_0 ≥ 2`, every conservation law on a
connected open set `U` is constant. -/
theorem eq_of_isLaw (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : NotResonantFor wb σ) {U : Set (layered d wb).Param} {H : (layered d wb).Param → ℝ}
    (hH : ((layered d wb).family σ {0}).IsLaw U H) (hU : IsPreconnected U)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  refine hH.eq_of_kernel_eq_bot hU (S := {θ | goodPoly hd θ ≠ 0}) ?_ (fun θ hθS _ => ?_) hθ hθ'
  · rw [(dense_goodPoly hd h0).closure_eq]; exact subset_univ _
  · obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPoly hd hθS
    exact kernel_eq_bot hd hout hσ hnp hres θ ha hw hpar

/-! ### Theorem `app-thm:known` (1), kernel part -/

theorem not_polyOn_Ioi {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ AnalyticStatement.IsPoly σ) : ¬ PolyOn σ (Ioi 0) := by
  rintro ⟨p, hp⟩
  apply hP
  refine ⟨p, funext fun z => ?_⟩
  have h := (hσ.sub (AnalyticOnNhd.eval_polynomial p)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 1) (by
      filter_upwards [Ioi_mem_nhds one_pos] with y hy
      simp [hp y hy])
  have := h (mem_univ z)
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-- **Theorem `app-thm:known` (1), without biases, kernel part**: architectures `(d_0, m, 1)`,
`σ` real-analytic and not a polynomial; `N(θ) = 0` at the parameters of `app-s-thm:two` (i), in
particular outside of a proper analytic subset if `d_0 ≥ 2` (`dense_goodPoly`). -/
theorem known_one_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ AnalyticStatement.IsPoly σ)
    (θ : (layered d False).Param) (hθ : goodPoly hd θ ≠ 0) :
    ((layered d False).family σ {0}).kernel θ = ⊥ := by
  obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPoly hd hθ
  exact kernel_eq_bot_withoutBiases hd hout (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP)) (fun h => hP ((Dilation.resonant_iff_isPoly hσ).mp h))
    θ ha hw hpar

/-- **Theorem `app-thm:known` (1), with biases, kernel part**: architectures `(d_0, m, 1)`,
`σ` real-analytic and not of the form `p(z) + c e^{λ z}` (`p` a polynomial, `c = 0` allowed). -/
theorem known_one_withBiases (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ)
    (hE : ¬ ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z))
    (θ : (layered d True).Param) (hθ : goodPoly hd θ ≠ 0) :
    ((layered d True).family σ {0}).kernel θ = ⊥ := by
  have hP : ¬ AnalyticStatement.IsPoly σ := by
    rintro ⟨p, rfl⟩
    exact hE ⟨p, 0, 0, by simp⟩
  obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPoly hd hθ
  exact kernel_eq_bot_withBiases hd hout (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP)) (fun h => hE ((Dilation.resonantBiases_iff hσ).mp h))
    θ ha hw hpar

end TwoLayer

end ConservationLaws
