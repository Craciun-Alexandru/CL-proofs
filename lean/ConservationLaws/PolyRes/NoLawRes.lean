/-
**Proposition `app-s-prop:nolawres`** (sections/appendix/c-no-laws.tex, subsection "Sums of
homogeneous activations in two-layer networks").

Let `σ = σ_1 + ⋯ + σ_s` on `ℝ \ {0}`, `s ≥ 2`, with `σ_i` positively homogeneous of pairwise
distinct degrees `r_i ≥ 0` and not identically zero on `ℝ \ {0}`. Let `U` be an open set of
parameters of the two-layer network `(d_0, m, 1)` without biases on which all `a_k ≠ 0` and all
`w_k ≠ 0`. If every conservation law on `U` of the network with activation `σ_{i₀}` is locally a
`C¹` function of the balances `Λ_k = ½‖w_k‖² - (r_{i₀}/2) a_k²` (`= -δ_k/2`), then every
conservation law on `U` of the network with activation `σ` has `∇H = 0` on `U`; if `U` is
connected it is constant.

* `PolyRes.gradient_eq_zero_of_balances`: `∇H = 0` on `U` (no connectedness needed).
* `PolyRes.nolawres`: the proposition.

**The proof differs from the paper's at the last step.** The paper moves `(a_k, w_k)` in the
level set `S` of `δ_k` along tangent vectors, first `ȧ = 0`, `ẇ ⊥ w` (this needs `d_0 ≥ 2`
and differentiability of `σ_i`), then `ȧ = 1`. Here one moves along the explicit curve
`a ↦ (1 + t) a`, `w ↦ α(t) w` in `S` (`α(t) ≥ 1`), which gives
`c_k ((1 + t) α(t)^{r_i} - 1) a_k σ_i(w_k^T x) = 0` with `(1 + t) α^{r_i} > 1` directly.
So `d_0 ≥ 2` is not needed for this proposition.
-/
import ConservationLaws.PolyRes.Field
import ConservationLaws.PolyRes.Scale

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyRes

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Graph

variable {d : Fin 3 → ℕ} {s : ℕ}

/-- The hidden neuron `k` as an element of the type of hidden neurons. -/
def hid (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) : (layered d False).Hidden :=
  ⟨⟨1, k⟩, isHidden_one hd k⟩

theorem one_ne_one_iff {j k : Fin (d 1)} :
    (⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩ ↔ j = k := by
  constructor
  · intro h; simpa using h
  · rintro rfl; rfl

theorem sum_hidden_eq (hd : ∀ ℓ, 0 < d ℓ) (F : (layered d False).Hidden → ℝ) :
    ∑ v, F v = ∑ k, F (hid hd k) := by
  symm
  refine Fintype.sum_bijective (hid hd) ⟨fun j k h => ?_, fun v => ?_⟩ _ _ fun k => rfl
  · have := congrArg Subtype.val h
    exact one_ne_one_iff.mp this
  · obtain ⟨k, hk⟩ := hidden_eq hd v.1 v.2
    exact ⟨k, Subtype.ext hk.symm⟩

theorem outV_isOutput (hd : ∀ ℓ, 0 < d ℓ) : (layered d False).IsOutput (outV hd) :=
  (layered.isOutput_iff hd (by norm_num) _).mpr rfl

theorem outV_ne_one (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) :
    outV hd ≠ (⟨1, k⟩ : LayeredVertex d) := by
  intro h
  have := congrArg (fun v : LayeredVertex d => v.1.val) h
  simp [outV] at this

theorem input_ne_one (hd : ∀ ℓ, 0 < d ℓ) (i : (layered d False).Input) (k : Fin (d 1)) :
    i.1 ≠ (⟨1, k⟩ : LayeredVertex d) := by
  intro h
  have := (layered.isInput_iff hd _).mp i.2
  rw [h] at this
  simp at this

theorem not_adj_one (j k : Fin (d 1)) :
    ¬ (layered d False).adj (⟨1, j⟩ : LayeredVertex d) ⟨1, k⟩ := by
  intro h
  have := (layered.adj_iff (withBias := False)).mp h
  simp at this

theorem aw_zeta (hd : ∀ ℓ, 0 < d ℓ) (ρ : ℝ) (θ : (layered d False).Param) (j k : Fin (d 1)) :
    aw hd (zeta 1 0 ρ (⟨1, j⟩ : LayeredVertex d) θ) k
      = if k = j then -(ρ * aw hd θ k) else 0 := by
  rw [aw, weight_zeta, if_neg (outV_ne_one hd j)]
  by_cases hk : k = j
  · subst hk; simp [aw]
  · rw [if_neg (fun h => hk (one_ne_one_iff.mp h)), if_neg hk, add_zero]

theorem wl_zeta (hd : ∀ ℓ, 0 < d ℓ) (ρ : ℝ) (θ : (layered d False).Param) (j k : Fin (d 1))
    (x : (layered d False).Input → ℝ) :
    wl (zeta 1 0 ρ (⟨1, j⟩ : LayeredVertex d) θ) k x = if k = j then wl θ k x else 0 := by
  simp only [wl, lin_apply, weight_zeta]
  by_cases hk : k = j
  · subst hk
    simp [input_ne_one hd]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => hk (one_ne_one_iff.mp h)), if_neg (input_ne_one hd i j)]
    simp

theorem T_zeta (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ρ : ℝ) (θ : (layered d False).Param)
    (j : Fin (d 1)) (x : (layered d False).Input → ℝ) :
    T hd σ θ (zeta 1 0 ρ (⟨1, j⟩ : LayeredVertex d) θ) x
      = -(ρ * aw hd θ j) * σ (wl θ j x) + aw hd θ j * deriv σ (wl θ j x) * wl θ j x := by
  rw [T]
  simp only [aw_zeta hd, wl_zeta hd]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem aw_nscale (hd : ∀ ℓ, 0 < d ℓ) (k j : Fin (d 1)) (α β : ℝ) (θ : (layered d False).Param) :
    aw hd (nscale (⟨1, k⟩ : LayeredVertex d) α β θ) j = (if j = k then β else 1) * aw hd θ j := by
  rw [aw, weight_nscale, if_neg (outV_ne_one hd k), one_mul, aw]
  by_cases hj : j = k
  · subst hj; simp
  · rw [if_neg (fun h => hj (one_ne_one_iff.mp h)), if_neg hj]

theorem wl_nscale (hd : ∀ ℓ, 0 < d ℓ) (k j : Fin (d 1)) (α β : ℝ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) :
    wl (nscale (⟨1, k⟩ : LayeredVertex d) α β θ) j x = (if j = k then α else 1) * wl θ j x := by
  simp only [wl, lin_apply, weight_nscale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_neg (input_ne_one hd i k)]
  by_cases hj : j = k
  · subst hj; simp; ring
  · rw [if_neg (fun h => hj (one_ne_one_iff.mp h)), if_neg hj]; ring

/-- **`∇H = 0`** in Proposition `app-s-prop:nolawres`, at every point of `U` (`U` need not be
connected). Hypotheses: `σ = ∑ σ_i` off `0`; `σ_i` positively homogeneous of degree `r_i ≥ 0`,
the `r_i` pairwise distinct, each `σ_i` nonzero somewhere on `ℝ \ {0}`; some `i ≠ i₀` (`s ≥ 2`);
`a_k ≠ 0`, `w_k ≠ 0` on `U`; every law of the network with activation `σ_{i₀}` on `U` is locally
a `C¹` function of the balances `Λ_k = Λ^{1,0,r_{i₀}}_k`. -/
theorem gradient_eq_zero_of_balances (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i)
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hne : ∀ i, ∃ z, z ≠ 0 ∧ σs i z ≠ 0)
    (hσ : ∀ z, z ≠ 0 → σ z = ∑ i, σs i z) {i₀ : Fin s} (hs : ∃ i, i ≠ i₀)
    {U : Set (layered d False).Param}
    (hgood : ∀ θ ∈ U, (∀ k, aw hd θ k ≠ 0) ∧
      ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hbal : ∀ H' : (layered d False).Param → ℝ,
      ((layered d False).family (σs i₀) {0}).IsLaw U H' →
        (layered d False).LocallyFunOfBalances 1 0 (r i₀) U H')
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ₀ : (layered d False).Param} (hθ₀ : θ₀ ∈ U) : ∇ H θ₀ = 0 := by
  obtain ⟨i₁, hi₁⟩ := hs
  set ρ := r i₀ with hρ
  have hρi : r i₁ - ρ ≠ 0 := sub_ne_zero.mpr (hr.ne hi₁)
  have hH0 := isLaw_split hd hout hr hhom hσ hH i₀
  have hH1 := isLaw_split hd hout hr hhom hσ hH i₁
  obtain ⟨N, hN, W, hW, Ψ, hΨ, hNW⟩ := hbal H hH0 θ₀ hθ₀
  set N' := interior N ∩ U with hN'
  have hN'o : IsOpen N' := isOpen_interior.inter hH.isOpen
  have hθ₀N' : θ₀ ∈ N' := ⟨mem_interior_iff_mem_nhds.mpr hN, hθ₀⟩
  set bv := (layered d False).balVec 1 0 ρ with hbv
  set c : ((layered d False).Hidden → ℝ) → (layered d False).Hidden → ℝ :=
    fun y v => fderiv ℝ Ψ y (Pi.single v 1) with hc
  -- the gradient of `H = Ψ(Λ)` on `N'`
  have hgrad : ∀ θ ∈ N', ∀ ζ, ⟪∇ H θ, ζ⟫ = ∑ v, c (bv θ) v * ⟪zeta 1 0 ρ v.1 θ, ζ⟫ := by
    intro θ hθ ζ
    have hev : H =ᶠ[𝓝 θ] fun θ' => Ψ (bv θ') := by
      filter_upwards [hN'o.mem_nhds hθ] with θ' hθ' using (hNW θ' (interior_subset hθ'.1)).2
    have hΨd : DifferentiableAt ℝ Ψ (bv θ) :=
      (hΨ.contDiffAt (hW.mem_nhds (hNW θ (interior_subset hθ.1)).1)).differentiableAt
        one_ne_zero
    convert Graph.inner_gradient_of_comp 1 0 ρ hev hΨd ζ using 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [hc]
    congr
    exact Subsingleton.elim _ _
  -- the identity `∑_k c_k a_k σ_{i₁}(w_k^T x) = 0` on `N'`
  have hK1 : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ (σs i₁) z := fun z hz =>
    (hhom i₁).differentiableAt (by simpa using hz)
  have hident : ∀ θ ∈ N', ∀ x, (∀ j, wl θ j x ≠ 0) →
      ∑ j, c (bv θ) (hid hd j) * (aw hd θ j * σs i₁ (wl θ j x)) = 0 := by
    intro θ hθ x hx
    have hxa : x ∈ (layered d False).admissible (σs i₁) {0} θ :=
      (mem_admissible_iff hd _ θ x).mpr hx
    have h0 := hH1.orth θ hθ.2 x hxa ⟨outV hd, outV_isOutput hd⟩
    rw [hgrad θ hθ, sum_hidden_eq hd] at h0
    have hterm : ∀ j, ⟪zeta 1 0 ρ (hid hd j).1 θ,
        ((layered d False).family (σs i₁) {0}).field θ x ⟨outV hd, outV_isOutput hd⟩⟫
        = (r i₁ - ρ) * (aw hd θ j * σs i₁ (wl θ j x)) := by
      intro j
      rw [inner_field_eq hd hout hK1 hxa]
      simp only [hid]
      rw [T_zeta]
      have he := (hhom i₁).euler (hx j)
      linear_combination (aw hd θ j) * he
    simp only [hterm] at h0
    have h2 : (r i₁ - ρ) * ∑ j, c (bv θ) (hid hd j) * (aw hd θ j * σs i₁ (wl θ j x)) = 0 := by
      rw [Finset.mul_sum, ← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    exact (mul_eq_zero.mp h2).resolve_left hρi
  -- every coefficient vanishes at `θ₀`
  have hc0 : ∀ k, c (bv θ₀) (hid hd k) = 0 := by
    intro k
    obtain ⟨ha, hw⟩ := hgood θ₀ hθ₀
    set v : LayeredVertex d := ⟨1, k⟩ with hv
    set Nin := ∑ a, Graph.weight θ₀ a v ^ 2 with hNin_def
    set Nout := ∑ t, Graph.weight θ₀ v t ^ 2 with hNout_def
    have hNin : 0 < Nin := by
      obtain ⟨i, hi⟩ := hw k
      exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hi) 2 |>.trans_eq (sq_abs _))
        (Finset.single_le_sum (f := fun a => Graph.weight θ₀ a v ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨0, i⟩ : LayeredVertex d)))
    have hNout : 0 ≤ Nout := Finset.sum_nonneg fun _ _ => sq_nonneg _
    set α : ℝ → ℝ := fun t => Real.sqrt (1 + ρ * Nout * ((1 + t) ^ 2 - 1) / Nin) with hα
    set θt : ℝ → (layered d False).Param := fun t => nscale v (α t) (1 + t) θ₀ with hθt
    have hαc : Continuous α := by
      simp only [hα]
      fun_prop
    have hcont : ContinuousAt θt 0 :=
      ((continuous_nscale v θ₀).comp (hαc.prodMk (continuous_const.add continuous_id))).continuousAt
    have hθt0 : θt 0 = θ₀ := by simp [hθt, hα, nscale_one_one]
    obtain ⟨t, htN, ht0⟩ : ∃ t, θt t ∈ N' ∧ 0 < t := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), θt t ∈ N' :=
        hcont.preimage_mem_nhds (by rw [hθt0]; exact hN'o.mem_nhds hθ₀N')
      exact ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hA : 0 ≤ ρ * Nout * ((1 + t) ^ 2 - 1) / Nin :=
      div_nonneg (mul_nonneg (mul_nonneg (hr0 i₀) hNout) (by nlinarith)) hNin.le
    have hαsq : α t ^ 2 = 1 + ρ * Nout * ((1 + t) ^ 2 - 1) / Nin := Real.sq_sqrt (by linarith)
    have hα1 : 1 ≤ α t := by
      simp only [hα]
      rw [Real.one_le_sqrt]
      linarith
    have hαpos : 0 < α t := by linarith
    -- the balances do not change along the curve
    have hbal_eq : bv (θt t) = bv θ₀ := by
      funext u
      simp only [hbv, Graph.balVec]
      by_cases hu : u.1 = v
      · rw [hu, Lambda_nscale_self]
        unfold Lambda
        rw [← hNin_def, ← hNout_def]
        have : α t ^ 2 * Nin = Nin + ρ * Nout * ((1 + t) ^ 2 - 1) := by
          rw [hαsq]; field_simp
        linear_combination (1 / 2 : ℝ) * this
      · obtain ⟨j, hj⟩ := hidden_eq hd u.1 u.2
        rw [hj] at hu ⊢
        exact Lambda_nscale_of_ne 1 0 ρ hu (not_adj_one j k) (not_adj_one k j) _ _ θ₀
    -- an admissible input with `σ_{i₁}(w_k^T x) ≠ 0`
    obtain ⟨z₀, hz₀, hσz₀⟩ := hne i₁
    obtain ⟨x, hx, hxk⟩ := exists_admissible_eq hd hw k hz₀
    have hxt : ∀ j, wl (θt t) j x ≠ 0 := by
      intro j
      rw [wl_nscale hd]
      split_ifs
      · exact mul_ne_zero hαpos.ne' (hx j)
      · rw [one_mul]; exact hx j
    have e0 := hident θ₀ hθ₀N' x hx
    have e1 := hident (θt t) htN x hxt
    rw [hbal_eq] at e1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e0 e1
    have hrest : ∑ j ∈ Finset.univ.erase k,
        c (bv θ₀) (hid hd j) * (aw hd (θt t) j * σs i₁ (wl (θt t) j x))
        = ∑ j ∈ Finset.univ.erase k, c (bv θ₀) (hid hd j) * (aw hd θ₀ j * σs i₁ (wl θ₀ j x)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      rw [aw_nscale, wl_nscale hd, if_neg hjk, if_neg hjk, one_mul, one_mul]
    rw [hrest, aw_nscale, wl_nscale hd, if_pos rfl, if_pos rfl, hxk, (hhom i₁) _ hαpos] at e1
    rw [hxk] at e0
    have hfac : c (bv θ₀) (hid hd k) * aw hd θ₀ k * σs i₁ z₀ * ((1 + t) * α t ^ r i₁ - 1) = 0 := by
      linear_combination e1 - e0
    have hgt : 0 < (1 + t) * α t ^ r i₁ - 1 := by
      have h1 : 1 ≤ α t ^ r i₁ := Real.one_le_rpow hα1 (hr0 i₁)
      nlinarith
    have := (mul_eq_zero.mp hfac).resolve_right hgt.ne'
    have := (mul_eq_zero.mp this).resolve_right hσz₀
    exact (mul_eq_zero.mp this).resolve_right (ha k)
  -- hence `∇H(θ₀) = 0`
  have h := hgrad θ₀ hθ₀N' (∇ H θ₀)
  rw [sum_hidden_eq hd] at h
  simp only [hc0, zero_mul, Finset.sum_const_zero] at h
  exact inner_self_eq_zero.mp h

/-- **Proposition `app-s-prop:nolawres`.** Let `σ = σ_1 + ⋯ + σ_s` on `ℝ \ {0}` with `s ≥ 2`
(here: some index `i ≠ i₀`), where each `σ_i` is positively homogeneous of degree `r_i ≥ 0`, the
`r_i` are pairwise distinct, and each `σ_i` is not identically zero on `ℝ \ {0}`. Let `U` be a
connected open set of parameters of the two-layer network `(d_0, m, 1)` without biases with all
`a_k ≠ 0` and all `w_k ≠ 0`. Assume that every conservation law on `U` of the network with
activation `σ_{i₀}` is locally a `C¹` function of the balances (`Λ_k = -δ_k/2` with
`δ_k = r_{i₀} a_k² - ‖w_k‖²`). Then every conservation law on `U` of the network with activation
`σ` is constant.

Conservation laws are taken with the kink set `{0}` (admissible inputs: all `w_k^T x ≠ 0`), for
`σ` and for the `σ_i`. `d_0 ≥ 2` and continuity of the `σ_i` are not needed. -/
theorem nolawres (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i)
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hne : ∀ i, ∃ z, z ≠ 0 ∧ σs i z ≠ 0)
    (hσ : ∀ z, z ≠ 0 → σ z = ∑ i, σs i z) {i₀ : Fin s} (hs : ∃ i, i ≠ i₀)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    (hgood : ∀ θ ∈ U, (∀ k, aw hd θ k ≠ 0) ∧
      ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hbal : ∀ H' : (layered d False).Param → ℝ,
      ((layered d False).family (σs i₀) {0}).IsLaw U H' →
        (layered d False).LocallyFunOfBalances 1 0 (r i₀) U H')
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  Family.eq_of_gradient_eq_zero_of_isPreconnected hH.isOpen hconn hH.contDiffOn
    (fun _ h => gradient_eq_zero_of_balances hd hout hr hr0 hhom hne hσ hs hgood hbal hH h)
    hθ hθ'

end PolyRes

end ConservationLaws
