/-
The change of coordinates and the claim in the proof of Lemma `na-lem:single`
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), for the scalar network ending at a
neuron `v` of the layer `m + 2` above the neuron `v'` of the layer `m + 1`.

The proof of the paper writes `F^x = ω y (∂_t + G_y) + ∂_b` at `x = x(y, θ')`, where
`t = ω² / 2`, `y = σ(u_{v'}(x))` and `G_y = (σ'(u_{v'}) / σ(u_{v'})) F'^x` at `x = x(y, θ')`,
and applies the claim (`SingleClaim.lean`) to `(∂_t + G_y) ψ = h_y(t)`.

Here:
* `x(y, θ')` is the implicit function of `exists_implicit_pa`, analytic near `(θ₀, y₀)`;
  the fields `G_y` are extended to smooth fields on the whole parameter space by a bump function
  (`exists_contDiff_eq_near`), without change near `θ₀`.
* The coordinates `(t, θ')` are realized by the map `piMap`: it keeps the coordinates of the
  network ending at `v'`, sets `ω = ε √(2 t)` (`ε` the sign of `ω` at `θ₀`), and gives all other
  coordinates (the bias of `v` and the parameters outside the network ending at `v`) their values
  at `θ₀`.
* The claim is used for affine combinations of the fields `G_y`: for finitely many `y` and
  coefficients `λ_y` with `Σ λ_y = 0`, all derivatives of `Σ λ_y h_y` lie in one
  finite-dimensional space (`single_core`). The paper uses the differences `h_y - h_{y'}`.

The hypothesis of `single_core` is the identity
`σ(u_{v'}(x)) ∂_ω φ + ω σ'(u_{v'}(x)) F'^x φ = K(ω, σ(u_{v'}(x)))`, that is
`F^x φ - ∂_b φ = K(ω, y)`, on the slice where the coordinates other than those of the network
ending at `v'` and `ω` are those of `θ₀`. Then `h_y(t) = K(ω, y) / (ω y)` with `ω = ε √(2t)`.
-/
import ConservationLaws.NonPoly.SingleSetup
import ConservationLaws.NonPoly.SingleClaim

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### The projection onto the parameters of a sub-network -/

/-- Keep the coordinates of the network ending at `v'` and set the others to zero. -/
noncomputable def projNet (v' : LayeredVertex d) :
    (layered d wb).Param →L[ℝ] (layered d wb).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun i => if InNet v' i then θ i else 0
      map_add' := fun θ θ' => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c θ => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem projNet_apply (v' : LayeredVertex d) (θ : (layered d wb).Param) (i : (layered d wb).Index) :
    projNet v' θ i = if InNet v' i then θ i else 0 := by
  simp [projNet]

/-- A vector supported on the parameters of the network ending at `v'` is fixed by `projNet`. -/
theorem projNet_of_supp {v' : LayeredVertex d} {η : (layered d wb).Param}
    (hη : ∀ i, ¬ InNet v' i → η i = 0) : projNet v' η = η := by
  ext i
  rw [projNet_apply]
  split_ifs with hi
  · rfl
  · rw [hη i hi]

/-- `∇_θ u_{v'}(x)` is supported on the parameters of the network ending at `v'`. -/
theorem projNet_gradient_pa {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (v' : LayeredVertex d)
    (θ : (layered d wb).Param) (x : ℝ) :
    projNet v' (∇ (fun θ' => pa σ θ' x v') θ) = ∇ (fun θ' => pa σ θ' x v') θ :=
  projNet_of_supp fun _ hi => gradient_pa_apply_eq_zero hσ θ x v' hi

section core

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)
  (j : Fin (d ⟨m + 2, hk⟩))

/-! ### The coordinates `(t, θ')` -/

/-- The parameter with the coordinates `(t, θ')`: the coordinates of the network ending at `v'`
from `θ'`, the weight `ω = ε √(2 t)` of the edge `v' → v`, all other coordinates from `θ₀`. -/
noncomputable def piMap (θ₀ : (layered d wb).Param) (ε : ℝ) (p : ℝ × (layered d wb).Param) :
    (layered d wb).Param :=
  projNet (lowV hd hk) p.2
    + (θ₀ - projNet (lowV hd hk) θ₀
      - θ₀ (edgeIdx hd hk j) • EuclideanSpace.single (edgeIdx hd hk j) 1)
    + (ε * √(2 * p.1)) • EuclideanSpace.single (edgeIdx hd hk j) 1

theorem edgeIdx_not_inNet : ¬ InNet (wb := wb) (lowV hd hk) (edgeIdx hd hk j) :=
  not_inNet_lowV_of_tgt hd hk j (tgt_edgeIdx hd hk j)

theorem piMap_apply_of_inNet (θ₀ : (layered d wb).Param) (ε : ℝ) (p : ℝ × (layered d wb).Param)
    {i : (layered d wb).Index} (hi : InNet (lowV hd hk) i) : piMap hd hk j θ₀ ε p i = p.2 i := by
  have hne : i ≠ edgeIdx hd hk j := fun he => edgeIdx_not_inNet hd hk j (he ▸ hi)
  simp [piMap, projNet_apply, hi, hne]

theorem piMap_apply_edge (θ₀ : (layered d wb).Param) (ε : ℝ) (p : ℝ × (layered d wb).Param) :
    piMap hd hk j θ₀ ε p (edgeIdx hd hk j) = ε * √(2 * p.1) := by
  simp [piMap, projNet_apply, edgeIdx_not_inNet hd hk j]

theorem piMap_apply_other (θ₀ : (layered d wb).Param) (ε : ℝ) (p : ℝ × (layered d wb).Param)
    {i : (layered d wb).Index} (hi : ¬ InNet (lowV hd hk) i) (hne : i ≠ edgeIdx hd hk j) :
    piMap hd hk j θ₀ ε p i = θ₀ i := by
  simp [piMap, projNet_apply, hi, hne]

theorem piMap_base (θ₀ : (layered d wb).Param) {ε t₀ : ℝ}
    (h₀ : ε * √(2 * t₀) = θ₀ (edgeIdx hd hk j)) : piMap hd hk j θ₀ ε (t₀, θ₀) = θ₀ := by
  ext i
  by_cases hi : InNet (lowV hd hk) i
  · exact piMap_apply_of_inNet hd hk j θ₀ ε _ hi
  · by_cases hne : i = edgeIdx hd hk j
    · subst hne
      rw [piMap_apply_edge, h₀]
    · exact piMap_apply_other hd hk j θ₀ ε _ hi hne

theorem continuous_piMap (θ₀ : (layered d wb).Param) (ε : ℝ) :
    Continuous (piMap hd hk j θ₀ ε) := by
  unfold piMap
  refine ((projNet (lowV hd hk)).continuous.comp continuous_snd).add continuous_const |>.add ?_
  exact (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.mul continuous_fst))).smul continuous_const

/-- The derivative of `piMap` in the direction `(1, η)`: `P η + (ε / √(2 t)) e_ω`. -/
theorem hasFDerivAt_piMap (θ₀ : (layered d wb).Param) (ε : ℝ) {p : ℝ × (layered d wb).Param}
    (hp : 0 < p.1) :
    ∃ L : ℝ × (layered d wb).Param →L[ℝ] (layered d wb).Param,
      HasFDerivAt (piMap hd hk j θ₀ ε) L p ∧ ∀ η, L (1, η) = projNet (lowV hd hk) η
        + (ε / √(2 * p.1)) • EuclideanSpace.single (edgeIdx hd hk j) 1 := by
  have h2 : (2 * p.1) ≠ 0 := by positivity
  have hs : HasDerivAt (fun t : ℝ => ε * √(2 * t)) (ε * (1 / (2 * √(2 * p.1)) * 2)) p.1 := by
    have := ((Real.hasDerivAt_sqrt h2).comp p.1 ((hasDerivAt_id p.1).const_mul 2)).const_mul ε
    simpa using this
  have hs' := (hs.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).smul_const
    (EuclideanSpace.single (edgeIdx (wb := wb) hd hk j) (1 : ℝ))
  have hP := (projNet (wb := wb) (lowV hd hk)).hasFDerivAt.comp p (hasFDerivAt_snd (p := p))
  refine ⟨_, (hP.add_const _).add hs', fun η => ?_⟩
  have hr : 0 < √(2 * p.1) := Real.sqrt_pos.mpr (by positivity)
  have e : ε * (1 / (2 * √(2 * p.1)) * 2) = ε / √(2 * p.1) := by field_simp
  simp only [e]
  simp

theorem contDiffOn_piMap (θ₀ : (layered d wb).Param) (ε : ℝ) :
    ContDiffOn ℝ ∞ (piMap hd hk j θ₀ ε) {p | 0 < p.1} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  unfold piMap
  refine ((((projNet (wb := wb) (lowV hd hk)).contDiff.comp contDiff_snd).add
    contDiff_const).contDiffAt).add
    ?_
  refine ContDiffAt.smul (𝕜 := ℝ) (f := fun p : ℝ × (layered d wb).Param => ε * √(2 * p.1))
    (g := fun _ => EuclideanSpace.single (edgeIdx (wb := wb) hd hk j) (1 : ℝ))
    (contDiffAt_const.mul ?_) contDiffAt_const
  have h2 : (2 * p.1) ≠ 0 := by simp only [mem_ofPred_eq] at hp; positivity
  exact (Real.contDiffAt_sqrt h2).comp p (contDiffAt_const.mul contDiffAt_fst)

/-! ### The claim in the coordinates `(t, θ')` -/

/-- **The claim of the proof of Lemma `na-lem:single`, in the network.** Let `ω ≠ 0` at `θ₀`,
`y₀ = σ(u_{v'}(θ₀, x₀)) ≠ 0` and `∂_x σ(u_{v'}(θ₀, x₀)) ≠ 0`, let `φ` be smooth on an open
set `B ∋ θ₀`, and let
`σ(u_{v'}(x)) ∂_ω φ + ω σ'(u_{v'}(x)) F'^x φ = K(ω, σ(u_{v'}(x)))` for `x ∈ J` and all
parameters in `B` whose coordinates outside the network ending at `v'` and the weight `ω` are
those of `θ₀`. Then there are a sign `ε`, a nonempty open set `U ⊆ (0, ∞)` of values of `t`, an
open interval `Y ∋ y₀` with `0 ∉ Y` and finitely many functions `w_l` such that, for
`h_y(t) = K(ω, y) / (ω y)` with `ω = ε √(2t)`, every derivative of `Σ_y λ_y h_y` with `y ∈ Y` and
`Σ_y λ_y = 0` agrees on `U` with a linear combination of the `w_l` (the values `y` are given as a
family `y_k`, not necessarily distinct). -/
theorem single_core (hσ : AnalyticOnNhd ℝ σ univ) {θ₀ : (layered d wb).Param}
    {B : Set (layered d wb).Param} (hB : IsOpen B) (hθ₀B : θ₀ ∈ B)
    (hw₀ : Graph.weight θ₀ (lowV hd hk) (topV hk j) ≠ 0) {J : Set ℝ} (hJ : IsOpen J) {x₀ : ℝ}
    (hx₀ : x₀ ∈ J) (hy₀ : σ (pa σ θ₀ x₀ (lowV hd hk)) ≠ 0)
    (hder : deriv (fun x => σ (pa σ θ₀ x (lowV hd hk))) x₀ ≠ 0)
    {φ : (layered d wb).Param → ℝ} (hφ : ContDiffOn ℝ ∞ φ B) (K : ℝ → ℝ → ℝ)
    (hK : ∀ θ ∈ B, (∀ i, ¬ InNet (lowV hd hk) i → i ≠ edgeIdx hd hk j → θ i = θ₀ i) →
      ∀ x ∈ J, σ (pa σ θ x (lowV hd hk)) * fderiv ℝ φ θ (EuclideanSpace.single (edgeIdx hd hk j) 1)
        + Graph.weight θ (lowV hd hk) (topV hk j) * (deriv σ (pa σ θ x (lowV hd hk))
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ))
        = K (Graph.weight θ (lowV hd hk) (topV hk j)) (σ (pa σ θ x (lowV hd hk)))) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∃ U : Set ℝ, IsOpen U ∧ U ⊆ Ioi 0 ∧ U.Nonempty ∧
      ∃ Y : Set ℝ, IsOpen Y ∧ IsPreconnected Y ∧ σ (pa σ θ₀ x₀ (lowV hd hk)) ∈ Y ∧ (0 : ℝ) ∉ Y ∧
      ∃ (N : ℕ) (w : Fin N → ℝ → ℝ), ∀ (n : ℕ) (yv : Fin n → ℝ) (lam : Fin n → ℝ),
        (∀ k, yv k ∈ Y) → ∑ k, lam k = 0 → ∀ i : ℕ, ∃ c : Fin N → ℝ, ∀ t ∈ U,
          iteratedDeriv i (fun t => ∑ k, lam k
            * (K (ε * √(2 * t)) (yv k) / (ε * √(2 * t) * yv k))) t = ∑ l, c l * w l t := by
  set v' := lowV (d := d) hd hk
  set iw := edgeIdx (wb := wb) hd hk j
  set w₀ := θ₀ iw with hw₀def
  have hw₀' : w₀ ≠ 0 := by rwa [hw₀def, ← weight_eq_edgeIdx]
  -- the sign and the base value of `t`
  set ε : ℝ := if 0 < w₀ then 1 else -1 with hεdef
  have hε2 : ε ^ 2 = 1 := by simp only [hεdef]; split_ifs <;> norm_num
  set t₀ : ℝ := w₀ ^ 2 / 2 with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hεt₀ : ε * √(2 * t₀) = w₀ := by
    have : 2 * t₀ = w₀ ^ 2 := by rw [ht₀]; ring
    rw [this, Real.sqrt_sq_eq_abs]
    simp only [hεdef]
    split_ifs with hpos
    · rw [abs_of_pos hpos, one_mul]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hw₀')]; ring
  have hPm0 : piMap hd hk j θ₀ ε (t₀, θ₀) = θ₀ := piMap_base hd hk j θ₀ hεt₀
  -- the implicit function
  set y₀ := σ (pa σ θ₀ x₀ v')
  obtain ⟨ξ, r, hr, hξ⟩ := exists_implicit_pa hσ v' hder hJ hx₀
  set r' := min r (|y₀| / 2) with hr'
  have hr'pos : 0 < r' := lt_min hr (by positivity)
  have hr'r : r' ≤ r := min_le_left _ _
  set Y := ball y₀ r' with hY
  have h0Y : (0 : ℝ) ∉ Y := by
    intro h0
    rw [hY, mem_ball, Real.dist_eq, zero_sub, abs_neg] at h0
    have : r' ≤ |y₀| / 2 := min_le_right _ _
    have hpos : 0 < |y₀| := abs_pos.mpr hy₀
    linarith
  have hmemξ : ∀ θ ∈ ball θ₀ r', ∀ y ∈ Y, ((θ, y) : (layered d wb).Param × ℝ) ∈ ball (θ₀, y₀) r :=
    fun θ hθ y hy => by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball hr'r hθ, ball_subset_ball hr'r hy⟩
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  -- the fields `G_y`
  set G : ℝ → (layered d wb).Param → (layered d wb).Param := fun y θ =>
    (deriv σ (pa σ θ (ξ (θ, y)) v') / y) • ∇ (fun θ' => pa σ θ' (ξ (θ, y)) v') θ with hG
  have hGc : ∀ y ∈ Y, ∀ θ ∈ ball θ₀ r', ContDiffAt ℝ ∞ (G y) θ := by
    intro y hy θ hθ
    have hξθ : ContDiffAt ℝ ω (fun θ => ξ (θ, y)) θ :=
      (hξ _ (hmemξ θ hθ y hy)).1.comp θ (contDiffAt_id.prodMk contDiffAt_const)
    have hq : ContDiffAt ℝ ω (fun θ : (layered d wb).Param => (θ, ξ (θ, y))) θ :=
      contDiffAt_id.prodMk hξθ
    have h1 := ContDiffAt.comp (g := fun q : (layered d wb).Param × ℝ =>
        ∇ (fun θ' => pa σ θ' q.2 v') q.1) (f := fun θ => (θ, ξ (θ, y))) θ
      (contDiff_gradient_pa_prod (wb := wb) hσ v').contDiffAt hq
    have h2 := ContDiffAt.comp (g := fun q : (layered d wb).Param × ℝ =>
        deriv σ (pa σ q.1 q.2 v')) (f := fun θ => (θ, ξ (θ, y))) θ
      ((hσ.deriv.contDiff (n := ω)).contDiffAt.comp _
        (contDiff_pa_prod (wb := wb) hσ v').contDiffAt) hq
    have h3 := ((h2.div_const y).smul h1).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
    exact h3
  have hGt : ∀ y : ℝ, ∃ G' : (layered d wb).Param → (layered d wb).Param, y ∈ Y →
      ContDiff ℝ ∞ G' ∧ ∀ θ ∈ ball θ₀ (r' / 2), G' θ = G y θ := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨G', h1, h2⟩ := exists_contDiff_eq_near hr'pos (hGc y hy)
      exact ⟨G', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' hy⟩
  choose Gt hGt using hGt
  -- the domain and the function `ψ(t, θ') = φ(piMap (t, θ'))`
  set Pm := piMap hd hk j θ₀ ε with hPm
  set D : Set (ℝ × (layered d wb).Param) :=
    {p | 0 < p.1} ∩ (Prod.snd ⁻¹' ball θ₀ (r' / 2) ∩ Pm ⁻¹' B) with hD
  have hDo : IsOpen D :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_ball.preimage continuous_snd).inter (hB.preimage (continuous_piMap hd hk j θ₀ ε)))
  set Ψ := fun p => φ (Pm p) with hΨ
  have hΨc : ContDiffOn ℝ ∞ Ψ D :=
    hφ.comp ((contDiffOn_piMap hd hk j θ₀ ε).mono fun p hp => hp.1) fun p hp => hp.2.2
  set hfun : ℝ → ℝ → ℝ := fun y t => K (ε * √(2 * t)) y / (ε * √(2 * t) * y) with hhfun
  -- the identity `(∂_t + G_y) ψ = h_y(t)`
  have hh : ∀ y ∈ Y, ∀ p ∈ D, fderiv ℝ Ψ p (1, Gt y p.2) = hfun y p.1 := by
    intro y hy p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hp2' : p.2 ∈ ball θ₀ r' := ball_subset_ball (half_le_self hr'pos.le) hp2
    obtain ⟨-, hξy, hξJ⟩ := hξ _ (hmemξ p.2 hp2' y hy)
    set x := ξ (p.2, y)
    set θh := Pm p
    obtain ⟨L, hL, hL1⟩ := hasFDerivAt_piMap hd hk j θ₀ ε (p := p) hp1
    have hφd : DifferentiableAt ℝ φ θh :=
      (hφ.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hp3)
    have hΨd : HasFDerivAt Ψ ((fderiv ℝ φ θh).comp L) p := hφd.hasFDerivAt.comp p hL
    rw [hΨd.fderiv, ContinuousLinearMap.comp_apply, hL1, (hGt y hy).2 p.2 hp2]
    -- transport to `θh`
    have hagree : ∀ i, InNet v' i → p.2 i = θh i := fun i hi =>
      (piMap_apply_of_inNet hd hk j θ₀ ε p hi).symm
    have hpa : pa σ p.2 x v' = pa σ θh x v' := pa_congr σ x v' hagree
    have hgrad : ∇ (fun θ' => pa σ θ' x v') p.2 = ∇ (fun θ' => pa σ θ' x v') θh :=
      gradient_pa_congr σ x v' hagree
    have hGy : G y p.2 = (deriv σ (pa σ θh x v') / y) • ∇ (fun θ' => pa σ θ' x v') θh := by
      simp only [hG]
      rw [hpa, hgrad]
    rw [hGy, map_smul, projNet_gradient_pa hσd, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    -- the hypothesis at `θh`
    have hslice : ∀ i, ¬ InNet v' i → i ≠ iw → θh i = θ₀ i := fun i hi hne =>
      piMap_apply_other hd hk j θ₀ ε p hi hne
    have hKθ := hK θh hp3 hslice x hξJ
    have hωθ : Graph.weight θh v' (topV hk j) = ε * √(2 * p.1) := by
      rw [weight_eq_edgeIdx]; exact piMap_apply_edge hd hk j θ₀ ε p
    have hyθ : σ (pa σ θh x v') = y := by rw [← hpa]; exact hξy
    rw [hωθ, hyθ] at hKθ
    have hy0 : y ≠ 0 := fun h' => h0Y (h' ▸ hy)
    have hp1' : 0 < p.1 := hp1
    have hR : 0 < √(2 * p.1) := Real.sqrt_pos.mpr (by positivity)
    have hε0 : ε ≠ 0 := by intro h0; rw [h0] at hε2; norm_num at hε2
    simp only [hhfun]
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hε0 hR.ne') hy0), ← hKθ]
    field_simp
    linear_combination y * fderiv ℝ φ θh (EuclideanSpace.single iw 1) * hε2
  -- the set of values of `t`
  set U := {t : ℝ | (t, θ₀) ∈ D} with hU
  have hUo : IsOpen U := hDo.preimage (continuous_id.prodMk continuous_const)
  have hU0 : U ⊆ Ioi 0 := fun t ht => ht.1
  have ht₀U : t₀ ∈ U := ⟨ht₀pos, (mem_ball_self (half_pos hr'pos) : θ₀ ∈ ball θ₀ (r' / 2)), by
    show piMap hd hk j θ₀ ε (t₀, θ₀) ∈ B
    rw [piMap_base hd hk j θ₀ hεt₀]; exact hθ₀B⟩
  set bas := Module.finBasis ℝ (layered d wb).Param
  refine ⟨ε, hε2, U, hUo, hU0, ⟨t₀, ht₀U⟩, Y, isOpen_ball, (convex_ball y₀ r').isPreconnected,
    mem_ball_self hr'pos, h0Y, _, fun l t => fderiv ℝ Ψ (t, θ₀) (0, bas l),
    fun n yv lam hs hsum i => ?_⟩
  -- the affine combination of the fields
  have hy₀Y : y₀ ∈ Y := mem_ball_self hr'pos
  set Gs : (layered d wb).Param → (layered d wb).Param :=
    fun θ => Gt y₀ θ + ∑ k, lam k • Gt (yv k) θ with hGs
  have hGsc : ContDiff ℝ ∞ Gs :=
    (hGt y₀ hy₀Y).1.add (ContDiff.sum fun k _ =>
      (contDiff_const (c := lam k)).smul (hGt (yv k) (hs k)).1)
  set hs' : ℝ → ℝ := fun t => hfun y₀ t + ∑ k, lam k * hfun (yv k) t with hhs'
  have hhs : ∀ p ∈ D, fderiv ℝ Ψ p (1, Gs p.2) = hs' p.1 := by
    intro p hp
    have e : ((1 : ℝ), Gs p.2) = ((1 : ℝ), Gt y₀ p.2)
        + ∑ k, lam k • (((1 : ℝ), Gt (yv k) p.2) - ((1 : ℝ), (0 : (layered d wb).Param))) := by
      simp only [hGs, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_self, smul_zero,
        Finset.sum_const_zero, add_zero, sub_zero, and_self]
    rw [e, map_add, map_sum, hh y₀ hy₀Y p hp]
    simp only [map_smul, map_sub, smul_eq_mul]
    simp only [hhs']
    congr 1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have : ∀ k ∈ Finset.univ, lam k * (fderiv ℝ Ψ p (1, Gt (yv k) p.2) - fderiv ℝ Ψ p (1, 0))
        - lam k * hfun (yv k) p.1 = - (lam k * fderiv ℝ Ψ p (1, 0)) := by
      intro k _
      rw [hh (yv k) (hs k) p hp]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum, zero_mul,
      neg_zero]
  have hh₀ : ∀ p ∈ D, fderiv ℝ Ψ p (1, Gt y₀ p.2) = hfun y₀ p.1 := hh y₀ hy₀Y
  obtain ⟨c, hc⟩ := iteratedDeriv_sub_mem_span bas hDo hΨc hGsc (hGt y₀ hy₀Y).1 hhs hh₀ i θ₀
  refine ⟨c, fun t ht => ?_⟩
  have e : (hs' - hfun y₀)
      = fun t => ∑ k, lam k * (K (ε * √(2 * t)) (yv k) / (ε * √(2 * t) * yv k)) := by
    funext t
    simp only [hhs', hhfun, Pi.sub_apply]
    ring
  rw [← e]
  exact hc t ht

end core

end NonPoly

end ConservationLaws
