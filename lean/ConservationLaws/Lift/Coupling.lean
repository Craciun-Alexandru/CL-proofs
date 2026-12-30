/-
**First order in the coupling** (Appendix D, equation `app-m-eq:first`).

Let `X_k` be vector fields on `E`, `ψ_k : E → F`, and `L : Y → (F →L[ℝ] Y)`, so that for every
`φ ∈ F` the map `y ↦ L_y φ` is a vector field on `Y`, linear in `φ`. The *coupled fields* on
`E × Y` are

  `Z^κ_k(θ, y) = (X_k(θ), κ L_y(ψ_k(θ)))`  (`coupled`),

and `X̃_k(θ, τ) = (X_k(θ), ψ_k(θ))` is the translation lift on `E × F` (`transLift`).

* `exists_coupled_of_lieSpan`: every element `W` of `Lie{X̃}` (it does not depend on `τ`; write
  `W(θ, 0) = (A(θ), c(θ))`) has a companion `W^κ ∈ Lie{Z^κ}` for every `κ`, of the form
  `W^κ(θ, y) = (A(θ), κ g(κ, θ, y))` with `g` jointly smooth and `g(0, θ, y) = L_y(c(θ))`.
  Since `g` is smooth, `κ g(κ, ·) = κ L_y(c(θ)) + O(κ²)`; this is the expansion of the paper.
* `eventually_add_le_lieDim_coupled`: **first order in the coupling.** If every `(0, φ_j)` is,
  near `θ₀` and along `τ = 0`, a combination with smooth coefficients of elements of `Lie{X̃}`,
  then for all small `κ ≠ 0`
  `dim ev_{θ₀} Lie{X} + dim ev_{y₀} Lie{y ↦ L_y φ_j} ≤ dim ev_{(θ₀, y₀)} Lie{Z^κ}`.

The proof: the corresponding combinations of the `W^κ` are `κ (0, G^κ_j)` near `(θ₀, y₀)`, with
`G^κ_j` jointly smooth in `(κ, θ, y)` and `G^0_j(θ, y) = L_y φ_j`. The rank of the fields
`(0, G^κ_j)` is lower semicontinuous in `κ`; they are vertical, and the projection to `E` maps
`ev Lie{Z^κ}` onto `ev Lie{X}`.
-/
import ConservationLaws.Lift.TLBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I J : Type*}

/-- **The coupled fields** `Z^κ_k(θ, y) = (X_k(θ), κ L_y(ψ_k(θ)))` on `E × Y`. -/
def coupled (X : I → E → E) (ψ : I → E → F) (L : Y → F →L[ℝ] Y) (κ : ℝ) (k : I) :
    E × Y → E × Y :=
  fun p => (X k p.1, κ • L p.2 (ψ k p.1))

variable {X : I → E → E} {ψ : I → E → F} {L : Y → F →L[ℝ] Y}

theorem contDiff_coupled (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hL : ContDiff ℝ ∞ L) (κ : ℝ) (k : I) : ContDiff ℝ ∞ (coupled X ψ L κ k) :=
  ((hX k).comp contDiff_fst).prodMk
    (contDiff_const.smul ((hL.comp contDiff_snd).clm_apply ((hψ k).comp contDiff_fst)))

/-- The derivative of `(θ, y) ↦ L_y(c(θ))` in a direction `(a, 0)`. -/
theorem fderiv_clm_apply_inl (hL : Differentiable ℝ L) {c : E → F} (hc : Differentiable ℝ c)
    (θ : E) (y : Y) (a : E) :
    fderiv ℝ (fun q : E × Y => L q.2 (c q.1)) (θ, y) (a, 0) = L y (fderiv ℝ c θ a) := by
  have hd : Differentiable ℝ fun q : E × Y => L q.2 (c q.1) :=
    (hL.comp differentiable_snd).clm_apply (hc.comp differentiable_fst)
  rw [TwoScale.fderiv_inl hd]
  have H : HasFDerivAt (fun v => L y (c v)) ((L y).comp (fderiv ℝ c θ)) θ :=
    (L y).hasFDerivAt.comp θ (hc θ).hasFDerivAt
  rw [H.fderiv]
  rfl

/-- **The elements of `Lie{X̃}` to first order in the coupling.** For every `W ∈ Lie{X̃}` there
are fields `W^κ ∈ Lie{Z^κ}` with `W^κ(θ, y) = (A(θ), κ g(κ, θ, y))`, where
`(A(θ), c(θ)) = W(θ, 0)`, `g` is jointly smooth and `g(0, θ, y) = L_y(c(θ))`. -/
theorem exists_coupled_of_lieSpan (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) (hL : ContDiff ℝ ∞ L) {W : E × F → E × F}
    (hW : LieSpan (transLift X ψ) W) :
    ∃ (Wκ : ℝ → E × Y → E × Y) (g : ℝ × (E × Y) → Y),
      (∀ κ, LieSpan (coupled X ψ L κ) (Wκ κ)) ∧ ContDiff ℝ ∞ g ∧
      (∀ κ p, Wκ κ p = ((W (p.1, 0)).1, κ • g (κ, p))) ∧
      ∀ p, g (0, p) = L p.2 (W (p.1, 0)).2 := by
  induction hW with
  | gen k =>
    exact ⟨fun κ => coupled X ψ L κ k, fun x => L x.2.2 (ψ k x.2.1), fun _ => LieSpan.gen k,
      (hL.comp (contDiff_snd.comp contDiff_snd)).clm_apply
        ((hψ k).comp (contDiff_fst.comp contDiff_snd)), fun _ _ => rfl, fun _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨W₁, g₁, hW₁, hg₁, e₁, z₁⟩ := ih₁
    obtain ⟨W₂, g₂, hW₂, hg₂, e₂, z₂⟩ := ih₂
    refine ⟨fun κ => W₁ κ + W₂ κ, fun x => g₁ x + g₂ x, fun κ => (hW₁ κ).add (hW₂ κ),
      hg₁.add hg₂, fun κ p => ?_, fun p => ?_⟩
    · simp only [Pi.add_apply, e₁, e₂, Prod.mk_add_mk, smul_add, Prod.fst_add]
    · simp only [Pi.add_apply, Prod.snd_add, map_add, z₁, z₂]
  | smul a _ ih =>
    obtain ⟨W₁, g₁, hW₁, hg₁, e₁, z₁⟩ := ih
    refine ⟨fun κ => a • W₁ κ, fun x => a • g₁ x, fun κ => (hW₁ κ).smul a,
      hg₁.const_smul a, fun κ p => ?_, fun p => ?_⟩
    · simp only [Pi.smul_apply, e₁, Prod.smul_mk, Prod.smul_fst]
      rw [smul_comm]
    · simp only [Pi.smul_apply, Prod.smul_snd, map_smul, z₁]
  | @bracket V V' hV hV' ih₁ ih₂ =>
    obtain ⟨W₁, g₁, hW₁, hg₁, e₁, z₁⟩ := ih₁
    obtain ⟨W₂, g₂, hW₂, hg₂, e₂, z₂⟩ := ih₂
    have pV := hV.lift_props hX hψ
    have pV' := hV'.lift_props hX hψ
    have hsec : ContDiff ℝ ∞ fun v : E => (v, (0 : F)) := contDiff_id.prodMk contDiff_const
    have hA₁ : ContDiff ℝ ∞ fun v => (V (v, 0)).1 := contDiff_fst.comp (pV.1.comp hsec)
    have hA₂ : ContDiff ℝ ∞ fun v => (V' (v, 0)).1 := contDiff_fst.comp (pV'.1.comp hsec)
    have hc₁ : ContDiff ℝ ∞ fun v => (V (v, 0)).2 := contDiff_snd.comp (pV.1.comp hsec)
    have hc₂ : ContDiff ℝ ∞ fun v => (V' (v, 0)).2 := contDiff_snd.comp (pV'.1.comp hsec)
    have hu₁ : ContDiff ℝ ∞ fun x : ℝ × (E × Y) => ((V (x.2.1, 0)).1, x.1 • g₁ x) :=
      (hA₁.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_fst.smul hg₁)
    have hu₂ : ContDiff ℝ ∞ fun x : ℝ × (E × Y) => ((V' (x.2.1, 0)).1, x.1 • g₂ x) :=
      (hA₂.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_fst.smul hg₂)
    refine ⟨fun κ => lieBracket ℝ (W₁ κ) (W₂ κ),
      fun x => fderiv ℝ (fun p => g₂ (x.1, p)) x.2 ((V (x.2.1, 0)).1, x.1 • g₁ x)
        - fderiv ℝ (fun p => g₁ (x.1, p)) x.2 ((V' (x.2.1, 0)).1, x.1 • g₂ x),
      fun κ => (hW₁ κ).bracket (hW₂ κ),
      (TwoScale.contDiff_fderiv_apply hg₂ hu₁).sub (TwoScale.contDiff_fderiv_apply hg₁ hu₂),
      fun κ p => ?_, fun p => ?_⟩
    · have dg : ∀ {g : ℝ × (E × Y) → Y}, ContDiff ℝ ∞ g → Differentiable ℝ fun p => g (κ, p) :=
        fun hg => (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable_top
      have eW₁ : W₁ κ = fun p => ((fun v => (V (v, 0)).1) p.1, (fun p => κ • g₁ (κ, p)) p) :=
        funext (e₁ κ)
      have eW₂ : W₂ κ = fun p => ((fun v => (V' (v, 0)).1) p.1, (fun p => κ • g₂ (κ, p)) p) :=
        funext (e₂ κ)
      show lieBracket ℝ (W₁ κ) (W₂ κ) p = _
      have dP₁ : Differentiable ℝ fun p => κ • g₁ (κ, p) := fun p => (dg hg₁ p).const_smul κ
      have dP₂ : Differentiable ℝ fun p => κ • g₂ (κ, p) := fun p => (dg hg₂ p).const_smul κ
      rw [eW₁, eW₂, lieBracket_prod hA₁.differentiable_top hA₂.differentiable_top dP₁ dP₂ p,
        lieBracket_fstOnly pV.1.differentiable_top pV'.1.differentiable_top pV.2.1 pV'.2.1 0
          (p.1, 0)]
      refine Prod.ext rfl ?_
      simp only
      have h₁ : fderiv ℝ (fun p => κ • g₁ (κ, p)) p = κ • fderiv ℝ (fun p => g₁ (κ, p)) p :=
        fderiv_const_smul (dg hg₁ p) κ
      have h₂ : fderiv ℝ (fun p => κ • g₂ (κ, p)) p = κ • fderiv ℝ (fun p => g₂ (κ, p)) p :=
        fderiv_const_smul (dg hg₂ p) κ
      rw [h₁, h₂]
      rw [smul_sub]
      rfl
    · obtain ⟨θ, y⟩ := p
      have eg₁ : (fun q => g₁ (0, q)) = fun q : E × Y => L q.2 ((V (q.1, 0)).2) := funext z₁
      have eg₂ : (fun q => g₂ (0, q)) = fun q : E × Y => L q.2 ((V' (q.1, 0)).2) := funext z₂
      simp only [zero_smul]
      rw [eg₁, eg₂, fderiv_clm_apply_inl hL.differentiable_top hc₂.differentiable_top,
        fderiv_clm_apply_inl hL.differentiable_top hc₁.differentiable_top,
        lieBracket_fstOnly pV.1.differentiable_top pV'.1.differentiable_top pV.2.1 pV'.2.1 0
          (θ, 0), map_sub]

/-! ### Vertical fields -/

/-- The Lie algebra generated by the zero fields evaluates to `0`. -/
theorem lieEval_zero_family (p : E) : lieEval (fun (_ : J) (_ : E) => (0 : E)) p = ⊥ := by
  have key : ∀ {V : E → E}, LieSpan (fun (_ : J) (_ : E) => (0 : E)) V → V = 0 := by
    intro V hV
    induction hV with
    | gen k => rfl
    | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    | smul a _ ih => rw [ih, smul_zero]
    | bracket _ _ ih₁ _ => rw [ih₁]; exact lieBracket_zero_left
  refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨V, hV, rfl⟩
  rw [key hV]
  exact Submodule.zero_mem _

/-- The values of the Lie algebra generated by vertical fields `(0, G_j)` are vertical. -/
theorem lieEval_le_ker_fst {G : J → E × Y → E × Y} (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hv : ∀ j p, (G j p).1 = 0) (p : E × Y) :
    lieEval G p ≤ LinearMap.ker (LinearMap.fst ℝ E Y) := by
  have h := map_lieEval_of_related (ContinuousLinearMap.fst ℝ E Y) 0 (B := G)
    (B' := fun (_ : J) (_ : E) => (0 : E)) hG (fun _ => contDiff_const)
    (fun j q => by simpa using hv j q) p
  rw [lieEval_zero_family] at h
  exact LinearMap.le_ker_iff_map.mpr h

/-- **Rank–nullity for the coupled fields.** If the Lie algebra generated by vertical fields
`(0, G_j)` evaluates at `p` inside `ev_p Lie{Z^κ}`, then
`dim ev_{p.1} Lie{X} + dim ev_p Lie{G} ≤ dim ev_p Lie{Z^κ}`. -/
theorem add_le_lieDim_coupled [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) (hL : ContDiff ℝ ∞ L)
    (κ : ℝ) {G : J → E × Y → E × Y} (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hv : ∀ j p, (G j p).1 = 0) (p : E × Y) (hle : lieEval G p ≤ lieEval (coupled X ψ L κ) p) :
    lieDim X p.1 + lieDim G p ≤ lieDim (coupled X ψ L κ) p := by
  set S := lieEval (coupled X ψ L κ) p
  set T := lieEval G p
  let f : S →ₗ[ℝ] E := (LinearMap.fst ℝ E Y).comp S.subtype
  have hrange : LinearMap.range f = lieEval X p.1 := by
    have h := map_lieEval_of_related (ContinuousLinearMap.fst ℝ E Y) 0 (B := coupled X ψ L κ)
      (B' := X) (contDiff_coupled hX hψ hL κ) hX (fun k q => by simp [coupled]) p
    simp only [ContinuousLinearMap.coe_fst', add_zero] at h
    rw [LinearMap.range_comp, Submodule.range_subtype]
    exact h
  have hker : Submodule.comap S.subtype T ≤ LinearMap.ker f := by
    intro x hx
    exact lieEval_le_ker_fst hG hv p hx
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank ℝ T = finrank ℝ (Submodule.comap S.subtype T) :=
    (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)).symm
  have h3 := Submodule.finrank_mono hker
  unfold lieDim
  rw [← hrange]
  change finrank ℝ (LinearMap.range f) + finrank ℝ T ≤ finrank ℝ S
  omega

/-- The fields `(0, L_y φ_j)` on `E × Y` have the rank of the fields `y ↦ L_y φ_j` on `Y`. -/
theorem lieDim_vert_eq [FiniteDimensional ℝ Y] (hL : ContDiff ℝ ∞ L) (φ : J → F) (θ₀ : E)
    (y₀ : Y) :
    lieDim (fun j (p : E × Y) => ((0 : E), L p.2 (φ j))) (θ₀, y₀)
      = lieDim (fun j y => L y (φ j)) y₀ := by
  have h := map_lieEval_of_related (ContinuousLinearMap.inr ℝ E Y) (θ₀, 0)
    (B := fun j y => L y (φ j)) (B' := fun j (p : E × Y) => ((0 : E), L p.2 (φ j)))
    (fun j => hL.clm_apply contDiff_const)
    (fun j => contDiff_const.prodMk ((hL.comp contDiff_snd).clm_apply contDiff_const))
    (fun j y => by simp) y₀
  have hp : (ContinuousLinearMap.inr ℝ E Y) y₀ + (θ₀, 0) = (θ₀, y₀) := by simp
  rw [hp] at h
  have hinj : Function.Injective
      ((ContinuousLinearMap.inr ℝ E Y : Y →L[ℝ] E × Y) : Y →ₗ[ℝ] E × Y) :=
    fun a b hab => by simpa using congrArg Prod.snd hab
  unfold lieDim
  rw [← h]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

/-! ### Cut-off coefficients -/

/-- A smooth cut-off `χ` supported in an open set `U` times a function smooth on `U` is smooth. -/
theorem contDiff_mul_of_tsupport_subset {χ c : E → ℝ} {U : Set E} (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) (hU : IsOpen U) (hc : ContDiffOn ℝ ∞ c U) :
    ContDiff ℝ ∞ fun θ => χ θ * c θ := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  by_cases hθ : θ ∈ U
  · exact hχ.contDiffAt.mul (hc.contDiffAt (hU.mem_nhds hθ))
  · have hθ' : θ ∉ tsupport χ := fun h => hθ (hχU h)
    have hev : (fun θ => χ θ * c θ) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hθ'] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A smooth function equal to `1` near `θ₀` whose support is contained in the open set
`U ∋ θ₀`. -/
theorem exists_cutoff [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {θ₀ : E}
    (hθ₀ : θ₀ ∈ U) : ∃ χ : E → ℝ, ∃ r > 0, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧
      Metric.ball θ₀ r ⊆ U ∧ ∀ θ ∈ Metric.ball θ₀ r, χ θ = 1 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU θ₀ hθ₀
  have hr4 : 0 < r / 4 := by linarith
  let χ : ContDiffBump θ₀ := ⟨r / 4, r / 2, hr4, by linarith⟩
  refine ⟨χ, r / 4, hr4, χ.contDiff, ?_, (Metric.ball_subset_ball (by linarith)).trans hrU,
    fun θ hθ => χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hθ)⟩
  rw [χ.tsupport_eq]
  exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrU

/-! ### First order in the coupling -/

/-- **First order in the coupling** (Appendix D, equation `app-m-eq:first`), for finitely many
vertical directions `φ_j`. -/
theorem eventually_add_le_lieDim_coupled_of_finite [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ Y] [Nonempty I] [Finite J]
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) (hL : ContDiff ℝ ∞ L)
    (φ : J → F) (θ₀ : E) (y₀ : Y)
    (hspan : ∀ j, ∃ (N : ℕ) (W : Fin N → E × F → E × F) (U : Set E) (c : Fin N → E → ℝ),
      (∀ a, LieSpan (transLift X ψ) (W a)) ∧ IsOpen U ∧ θ₀ ∈ U ∧
      (∀ a, ContDiffOn ℝ ∞ (c a) U) ∧ ∀ θ ∈ U, ∑ a, c a θ • W a (θ, 0) = (0, φ j)) :
    ∀ᶠ κ in 𝓝[≠] (0 : ℝ),
      lieDim X θ₀ + lieDim (fun j y => L y (φ j)) y₀ ≤ lieDim (coupled X ψ L κ) (θ₀, y₀) := by
  classical
  choose N W U c hW hU hθU hc hsum using hspan
  choose Wκ g hWκ hg eW zg using fun j a => exists_coupled_of_lieSpan (L := L) hX hψ hL (hW j a)
  choose χ r hr hχ hχU hrU hχ1 using fun j => exists_cutoff (hU j) (hθU j)
  -- a common neighbourhood of `θ₀`
  set V : Set E := ⋂ j, Metric.ball θ₀ (r j) with hVdef
  have hVo : IsOpen V := isOpen_iInter_of_finite fun j => Metric.isOpen_ball
  have hθV : θ₀ ∈ V := mem_iInter.mpr fun j => Metric.mem_ball_self (hr j)
  have hVU : ∀ j, ∀ θ ∈ V, θ ∈ U j ∧ χ j θ = 1 := fun j θ hθ =>
    ⟨hrU j (mem_iInter.mp hθ j), hχ1 j θ (mem_iInter.mp hθ j)⟩
  set V' : Set (E × Y) := V ×ˢ univ
  have hV'o : IsOpen V' := hVo.prod isOpen_univ
  have hpV' : (θ₀, y₀) ∈ V' := ⟨hθV, mem_univ _⟩
  -- the fields `(0, G^κ_j)`
  have hd : ∀ j a, ContDiff ℝ ∞ fun θ => χ j θ * c j a θ := fun j a =>
    contDiff_mul_of_tsupport_subset (hχ j) (hχU j) (hU j) (hc j a)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → J → E × Y → E × Y, ∀ κ j p,
      G κ j p = ((0 : E), ∑ a, (χ j p.1 * c j a p.1) • g j a (κ, p)) := ⟨_, fun _ _ _ => rfl⟩
  have hGs : ∀ j, ContDiff ℝ ∞ fun x : ℝ × (E × Y) => G x.1 j x.2 := by
    intro j
    simp only [hGdef]
    exact contDiff_const.prodMk (ContDiff.sum fun a _ =>
      ((hd j a).comp (contDiff_fst.comp contDiff_snd)).smul (hg j a))
  have hG : ∀ κ j, ContDiff ℝ ∞ (G κ j) := contDiff_param hGs
  have hGv : ∀ κ j p, (G κ j p).1 = 0 := fun κ j p => by rw [hGdef]
  have hcV : ∀ j a, ContDiffOn ℝ ∞ (fun p : E × Y => c j a p.1) V' := fun j a =>
    (hc j a).comp contDiff_fst.contDiffOn fun p hp => (hVU j p.1 hp.1).1
  have hfst : ∀ j, ∀ θ ∈ V, ∑ a, c j a θ • (W j a (θ, 0)).1 = 0 := fun j θ hθ => by
    have h := congrArg Prod.fst (hsum j θ (hVU j θ hθ).1)
    simpa [Prod.fst_sum] using h
  have hsnd : ∀ j, ∀ θ ∈ V, ∑ a, c j a θ • (W j a (θ, 0)).2 = φ j := fun j θ hθ => by
    have h := congrArg Prod.snd (hsum j θ (hVU j θ hθ).1)
    simpa [Prod.snd_sum] using h
  -- `κ (0, G^κ_j)` is near `(θ₀, y₀)` a smooth combination of elements of `Lie{Z^κ}`
  have hloc : ∀ κ j, LocSpan (coupled X ψ L κ) V' (κ • G κ j) := by
    intro κ j
    refine TwoScale.locSpan_sum Finset.univ (hcV j) (fun a => hWκ j a κ) fun p hp => ?_
    rw [Pi.smul_apply, hGdef]
    simp only [eW]
    refine Prod.ext ?_ ?_
    · simp only [smul_zero, Prod.fst_sum, Prod.smul_mk]
      rw [hfst j p.1 hp.1]
    · simp only [Prod.snd_sum, Prod.smul_mk, Finset.smul_sum, (hVU j p.1 hp.1).2,
        one_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm]
  have hle : ∀ κ, κ ≠ 0 → lieEval (G κ) (θ₀, y₀) ≤ lieEval (coupled X ψ L κ) (θ₀, y₀) := by
    intro κ hκ
    rw [← lieEval_const_smul (B := G κ) hκ]
    exact TwoScale.lieEval_le_of_locSpan (contDiff_coupled hX hψ hL κ) hV'o (hloc κ) hpV'
  -- at `κ = 0` the fields are `(0, L_y φ_j)` near `(θ₀, y₀)`
  have h0 : lieEval (fun j (p : E × Y) => ((0 : E), L p.2 (φ j))) (θ₀, y₀)
      ≤ lieEval (G 0) (θ₀, y₀) := by
    refine TwoScale.lieEval_le_of_locSpan (hG 0) hV'o (fun j => ?_) hpV'
    refine .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen j) fun p hp => ?_
    rw [one_smul, hGdef]
    simp only [zg, (hVU j p.1 hp.1).2, one_mul, ← map_smul, ← map_sum, hsnd j p.1 hp.1]
  have hfin0 := Submodule.finrank_mono h0
  rw [← lieDim, ← lieDim, lieDim_vert_eq hL] at hfin0
  filter_upwards [(eventually_lieDim_le hGs 0 (θ₀, y₀)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with κ hκ hne
  have := add_le_lieDim_coupled hX hψ hL κ (hG κ) (hGv κ) (θ₀, y₀) (hle κ hne)
  simp only at this
  omega

/-- **First order in the coupling** (Appendix D, equation `app-m-eq:first`). Let every vertical
vector `(0, φ_j)` be, for `θ` near `θ₀`, a combination `∑_a c_a(θ) W_a(θ, 0)` of elements `W_a`
of `Lie{X̃}` with coefficients smooth near `θ₀`. Then for all small `κ ≠ 0`
`dim ev_{θ₀} Lie{X} + dim ev_{y₀} Lie{y ↦ L_y φ_j} ≤ dim ev_{(θ₀, y₀)} Lie{Z^κ}`. -/
theorem eventually_add_le_lieDim_coupled [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    [Nonempty I] (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hL : ContDiff ℝ ∞ L) (φ : J → F) (θ₀ : E) (y₀ : Y)
    (hspan : ∀ j, ∃ (N : ℕ) (W : Fin N → E × F → E × F) (U : Set E) (c : Fin N → E → ℝ),
      (∀ a, LieSpan (transLift X ψ) (W a)) ∧ IsOpen U ∧ θ₀ ∈ U ∧
      (∀ a, ContDiffOn ℝ ∞ (c a) U) ∧ ∀ θ ∈ U, ∑ a, c a θ • W a (θ, 0) = (0, φ j)) :
    ∀ᶠ κ in 𝓝[≠] (0 : ℝ),
      lieDim X θ₀ + lieDim (fun j y => L y (φ j)) y₀ ≤ lieDim (coupled X ψ L κ) (θ₀, y₀) := by
  obtain ⟨s, hs⟩ := exists_finset_lieEval_eq (B := fun j y => L y (φ j))
    (fun j => hL.clm_apply contDiff_const) y₀
  have h := eventually_add_le_lieDim_coupled_of_finite (J := s) hX hψ hL (fun j => φ j) θ₀ y₀
    (fun j => hspan j)
  have e : lieDim (fun (j : s) y => L y (φ j)) y₀ = lieDim (fun j y => L y (φ j)) y₀ := by
    unfold lieDim
    rw [← hs]
  rwa [e] at h

/-- Some `κ ≠ 0` works. -/
theorem exists_ne_add_le_lieDim_coupled [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]
    [Nonempty I] (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hL : ContDiff ℝ ∞ L) (φ : J → F) (θ₀ : E) (y₀ : Y)
    (hspan : ∀ j, ∃ (N : ℕ) (W : Fin N → E × F → E × F) (U : Set E) (c : Fin N → E → ℝ),
      (∀ a, LieSpan (transLift X ψ) (W a)) ∧ IsOpen U ∧ θ₀ ∈ U ∧
      (∀ a, ContDiffOn ℝ ∞ (c a) U) ∧ ∀ θ ∈ U, ∑ a, c a θ • W a (θ, 0) = (0, φ j)) :
    ∃ κ ≠ 0,
      lieDim X θ₀ + lieDim (fun j y => L y (φ j)) y₀ ≤ lieDim (coupled X ψ L κ) (θ₀, y₀) := by
  obtain ⟨κ, hκ, hne⟩ :=
    ((eventually_add_le_lieDim_coupled hX hψ hL φ θ₀ y₀ hspan).and self_mem_nhdsWithin).exists
  exact ⟨κ, hne, hκ⟩

end LiftTL

end ConservationLaws
