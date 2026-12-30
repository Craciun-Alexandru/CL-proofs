/-
Theorem `thm:weights` (Reweighting) of Section `sec:selection` (sections/selection.tex).

* `Selection.isLawFor_of_agree`: if the maps `θ₀ ↦ g(Π_λ(θ₀))` agree on `U` for `m` linearly
  independent weight vectors, then `g` is on `U ∩ ℳ` the restriction of a conservation law for
  `F` on `U`.
* `Selection.agree_of_isLawFor`: conversely, if `g = H` on `U ∩ ℳ` for a law `H` for `F` on `U`,
  then `g(Π_λ(θ₀)) = H(θ₀)` for every weight vector `λ`.
* `Selection.weights_iff`: Theorem `thm:weights`.
* `Selection.comp_limitMap_const`, `Selection.linearIndependent_one_add`: the two remarks after
  the theorem.
-/
import ConservationLaws.Selection.Defs

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter

namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- The derivative of a `C¹` function along a curve, from the right. -/
theorem hasDerivWithinAt_comp_curve {U : Set E} (hU : IsOpen U) {H : E → ℝ}
    (hH : ContDiffOn ℝ 1 H U) {γ : ℝ → E} {t : ℝ} {v : E} (hγU : γ t ∈ U)
    (hγ : HasDerivWithinAt γ v (Ici t) t) :
    HasDerivWithinAt (fun s => H (γ s)) ⟪∇ H (γ t), v⟫ (Ici t) t := by
  have hd : DifferentiableAt ℝ H (γ t) :=
    (hH.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hγU)
  have h1 : HasFDerivAt H (InnerProductSpace.toDual ℝ E (∇ H (γ t))) (γ t) :=
    hd.hasGradientAt.hasFDerivAt
  have := h1.comp_hasDerivWithinAt t hγ
  rw [InnerProductSpace.toDual_apply_apply] at this
  exact this

theorem inner_gradLoss (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (w θ : E) :
    ⟪w, gradLoss F y lam θ⟫ = ∑ j, lam j * ((F j θ - y j) * ⟪w, ∇ (F j) θ⟫) := by
  unfold gradLoss
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  ring

/-- A vector which is orthogonal to `m` linearly independent vectors of `ℝ^m` vanishes. -/
theorem eq_zero_of_forall_sum_eq_zero {Lam : Fin m → Fin m → ℝ} (hLam : LinearIndependent ℝ Lam)
    {c : Fin m → ℝ} (h : ∀ k, ∑ j, Lam k j * c j = 0) : c = 0 := by
  have htop : Submodule.span ℝ (Set.range Lam) = ⊤ :=
    hLam.span_eq_top_of_card_eq_finrank' (by simp)
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ j, v j * c j
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ v : Fin m → ℝ, φ v = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℝ (Set.range Lam) := htop ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h k
    | zero => exact map_zero φ
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul a _ _ h1 => rw [map_smul, h1, smul_zero]
  funext j
  have := hφ (Pi.single j 1)
  simpa [φ, Pi.single_apply] using this

/-- If `F_j` has nonvanishing gradient on the open set `U` and `(F_j - y_j) q = 0` on `U` for a
function `q` which is continuous on `U`, then `q = 0` on `U` ("`F_j = y_j` has empty interior,
continuity gives the claim"). -/
theorem eq_zero_of_mul_eq_zero {U : Set E} (hU : IsOpen U) {f : E → ℝ} {c : ℝ}
    (hgrad : ∀ θ ∈ U, ∇ f θ ≠ 0) {q : E → ℝ} (hq : ContinuousOn q U)
    (h : ∀ θ ∈ U, (f θ - c) * q θ = 0) {θ : E} (hθ : θ ∈ U) : q θ = 0 := by
  by_contra hne
  have hcont : ContinuousAt q θ := hq.continuousAt (hU.mem_nhds hθ)
  have hev : ∀ᶠ θ' in 𝓝 θ, f θ' = c := by
    filter_upwards [hU.eventually_mem hθ, hcont.eventually_ne hne] with θ' h1 h2
    have := h θ' h1
    rcases mul_eq_zero.mp this with h3 | h3
    · linarith
    · exact absurd h3 h2
  have hfd : fderiv ℝ f θ = 0 := by
    have : f =ᶠ[𝓝 θ] fun _ => c := hev
    rw [this.fderiv_eq]
    simp
  apply hgrad θ hθ
  show (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f θ) = 0
  rw [hfd, map_zero]

/-- **Theorem `thm:weights`, first direction.** If the maps `θ₀ ↦ g(Π_λ(θ₀))` for `m` linearly
independent weight vectors agree on `U`, then the common function `H` is a conservation law for
`F` on `U`, and `H = g` on `U ∩ ℳ`. -/
theorem isLawFor_of_agree {F : Fin m → E → ℝ} {y : Fin m → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hgrad : ∀ θ ∈ U, ∀ j, ∇ (F j) θ ≠ 0)
    (Lam : Fin m → Fin m → ℝ) (hLam : LinearIndependent ℝ Lam)
    (Pi : Fin m → E → E) (hPi : ∀ k, IsLimitMap F y (Lam k) U 1 (Pi k))
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hagree : ∀ k l, ∀ θ ∈ U, g (Pi k θ) = g (Pi l θ)) :
    ∃ H : E → ℝ, IsLawFor F U H ∧ ∀ θ ∈ U ∩ interp F y, H θ = g θ := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨g, ⟨hg, fun _ _ j => j.elim0⟩, fun _ _ => rfl⟩
  let k₀ : Fin m := ⟨0, hm⟩
  let H : E → ℝ := fun θ => g (Pi k₀ θ)
  have hH : ContDiffOn ℝ 1 H U :=
    hg.comp (hPi k₀).contDiffOn fun θ hθ => ((hPi k₀).mem θ hθ).1
  have hHg : ContinuousOn (∇ H) U := Family.continuousOn_gradient hU hH
  refine ⟨H, ⟨hH, fun θ hθ j => ?_⟩, fun θ hθ => by show g (Pi k₀ θ) = g θ; rw [(hPi k₀).fix θ hθ]⟩
  -- the derivative along the trajectory of each weight vanishes
  have hk : ∀ θ₀ ∈ U, ∀ k, ⟪∇ H θ₀, gradLoss F y (Lam k) θ₀⟫ = 0 := by
    intro θ₀ hθ₀ k
    obtain ⟨γ, hγ0, hγU, -, hγd, -, hγPi⟩ := (hPi k).traj θ₀ hθ₀
    have h1 := hasDerivWithinAt_comp_curve hU hH (hγU 0 le_rfl) (hγd 0 le_rfl)
    have h2 : HasDerivWithinAt (fun s => H (γ s)) 0 (Ici (0 : ℝ)) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (g (Pi k θ₀))).congr (fun s hs => ?_) ?_
      · show g (Pi k₀ (γ s)) = g (Pi k θ₀)
        rw [hagree k₀ k (γ s) (hγU s hs), hγPi s hs]
      · show g (Pi k₀ (γ 0)) = g (Pi k θ₀)
        rw [hagree k₀ k (γ 0) (hγU 0 le_rfl), hγPi 0 le_rfl]
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
    rw [hγ0, inner_neg_right, neg_eq_zero] at h3
    exact h3
  have hc : ∀ θ₀ ∈ U, ∀ j, (F j θ₀ - y j) * ⟪∇ H θ₀, ∇ (F j) θ₀⟫ = 0 := by
    intro θ₀ hθ₀
    have := eq_zero_of_forall_sum_eq_zero hLam
      (c := fun j => (F j θ₀ - y j) * ⟪∇ H θ₀, ∇ (F j) θ₀⟫)
      (fun k => by rw [← inner_gradLoss]; exact hk θ₀ hθ₀ k)
    exact fun j => congrFun this j
  have hq : ContinuousOn (fun θ => ⟪∇ H θ, ∇ (F j) θ⟫) U :=
    hHg.inner (Family.continuousOn_gradient hU (hF j))
  exact eq_zero_of_mul_eq_zero hU (hgrad · · j) hq (fun θ' hθ' => hc θ' hθ' j) hθ

/-- A law for `F` is constant along the gradient flow of every weighted loss, and so equals its
value at the limit: `H(Π_λ(θ₀)) = H(θ₀)` ("by conservation and continuity"). -/
theorem IsLawFor.comp_limitMap {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E}
    (hU : IsOpen U) {H : E → ℝ} (hH : IsLawFor F U H) {Pi : E → E} {n : ℕ}
    (hPi : IsLimitMap F y lam U n Pi) {θ₀ : E} (hθ₀ : θ₀ ∈ U) :
    H (Pi θ₀) = H θ₀ := by
  obtain ⟨γ, hγ0, hγU, hγc, hγd, hγlim, -⟩ := hPi.traj θ₀ hθ₀
  have hconst : ∀ t, 0 ≤ t → H (γ t) = H θ₀ := by
    intro t ht
    have hcont : ContinuousOn (fun s => H (γ s)) (Icc 0 t) :=
      hH.contDiffOn.continuousOn.comp (hγc.mono Icc_subset_Ici_self) fun s hs => hγU s hs.1
    have hder : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun s => H (γ s)) 0 (Ici s) s := by
      intro s hs
      have h1 := hasDerivWithinAt_comp_curve hU hH.contDiffOn (hγU s hs.1) (hγd s hs.1)
      have h0 : ⟪∇ H (γ s), -gradLoss F y lam (γ s)⟫ = 0 := by
        rw [inner_neg_right, inner_gradLoss]
        simp [hH.orth (γ s) (hγU s hs.1)]
      rwa [h0] at h1
    have := constant_of_has_deriv_right_zero hcont hder t (right_mem_Icc.mpr ht)
    rw [this, hγ0]
  have hPiU : Pi θ₀ ∈ U := (hPi.mem θ₀ hθ₀).1
  have hHc : ContinuousAt H (Pi θ₀) := hH.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hPiU)
  have h1 : Tendsto (fun t => H (γ t)) atTop (𝓝 (H (Pi θ₀))) := hHc.tendsto.comp hγlim
  have h2 : Tendsto (fun t => H (γ t)) atTop (𝓝 (H θ₀)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hconst t ht).symm)
  exact tendsto_nhds_unique h1 h2

/-- **Theorem `thm:weights`, converse direction.** If `g = H` on `U ∩ ℳ` for a conservation law
`H` for `F` on `U`, then `g(Π_λ(θ₀)) = H(θ₀)` for every weight vector. -/
theorem agree_of_isLawFor {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E} (hU : IsOpen U)
    {H g : E → ℝ} (hH : IsLawFor F U H) (hHg : ∀ θ ∈ U ∩ interp F y, H θ = g θ) {Pi : E → E}
    {n : ℕ} (hPi : IsLimitMap F y lam U n Pi) {θ₀ : E}
    (hθ₀ : θ₀ ∈ U) : g (Pi θ₀) = H θ₀ := by
  rw [← hHg _ (hPi.mem θ₀ hθ₀), hH.comp_limitMap hU hPi hθ₀]

/-- **Theorem `thm:weights` (Reweighting).** Let `Lam` be `m` linearly independent weight
vectors, with limit maps `Π_k` on the open set `U`, on which the gradients of the `F_j` do not
vanish, and let `g` be of class `C¹`. Then the maps `θ₀ ↦ g(Π_k(θ₀))` agree on `U` if and only
if `g` is on `U ∩ ℳ` the restriction of a conservation law for `F` on `U`. -/
theorem weights_iff {F : Fin m → E → ℝ} {y : Fin m → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hgrad : ∀ θ ∈ U, ∀ j, ∇ (F j) θ ≠ 0)
    (Lam : Fin m → Fin m → ℝ) (hLam : LinearIndependent ℝ Lam)
    (Pi : Fin m → E → E) (hPi : ∀ k, IsLimitMap F y (Lam k) U 1 (Pi k))
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    (∀ k l, ∀ θ ∈ U, g (Pi k θ) = g (Pi l θ))
      ↔ ∃ H : E → ℝ, IsLawFor F U H ∧ ∀ θ ∈ U ∩ interp F y, H θ = g θ := by
  constructor
  · exact isLawFor_of_agree hU hF hgrad Lam hLam Pi hPi hg
  · rintro ⟨H, hH, hHg⟩ k l θ hθ
    rw [agree_of_isLawFor hU hH hHg (hPi k) hθ, agree_of_isLawFor hU hH hHg (hPi l) hθ]

/-! ### The remarks after the theorem -/

/-- "For a single loss, every coordinate of `Π_λ` is constant along its own trajectories": for
every function `g`, the map `g ∘ Π_λ` is constant along a trajectory of the flow of `L_λ`. -/
theorem comp_limitMap_const {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E} {Pi : E → E}
    {n : ℕ} (hPi : IsLimitMap F y lam U n Pi) (g : E → ℝ) {θ₀ : E} (hθ₀ : θ₀ ∈ U) :
    ∃ γ : ℝ → E, γ 0 = θ₀ ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (-gradLoss F y lam (γ t)) (Ici t) t) ∧
      ∀ t, 0 ≤ t → g (Pi (γ t)) = g (Pi θ₀) := by
  obtain ⟨γ, hγ0, -, -, hγd, -, hγPi⟩ := hPi.traj θ₀ hθ₀
  exact ⟨γ, hγ0, hγd, fun t ht => by rw [hγPi t ht]⟩

/-- The weight vectors `𝟏 + ε e_k`, `ε > 0`, are positive. -/
theorem one_add_pos {ε : ℝ} (hε : 0 < ε) (k j : Fin m) :
    0 < (1 : ℝ) + if k = j then ε else 0 := by
  split_ifs <;> linarith

/-- The weight vectors `𝟏 + ε e_k`, `ε > 0`, are linearly independent: "one can take the `m`
weight vectors to be arbitrarily close to equal weighting". -/
theorem linearIndependent_one_add {ε : ℝ} (hε : 0 < ε) :
    LinearIndependent ℝ fun k j : Fin m => (1 : ℝ) + if k = j then ε else 0 := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hj : ∀ j, (∑ k, a k) + ε * a j = 0 := by
    intro j
    have := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_add, mul_one,
      mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at this
    linarith
  have hS : (∑ k, a k) * (ε + m) = 0 := by
    have := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl fun j _ => hj j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have hS0 : ∑ k, a k = 0 := by
    rcases mul_eq_zero.mp hS with h | h
    · exact h
    · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
  intro j
  have := hj j
  rw [hS0, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left hε.ne'

end Selection

end ConservationLaws
