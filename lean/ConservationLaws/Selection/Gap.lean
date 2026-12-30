/-
The symmetry–conservation law gap: Theorem `thm:gap` and Corollary `cor:robustcount` of the
main text (sections/selection.tex, subsection "The Symmetry–Conservation Law Gap").

Setting: `F = (F_1, …, F_m)` of class `C¹` on the open set `U ∋ θ_*`, `F(θ_*) = y`, the gradients
`∇F_j(θ_*)` linearly independent; `Π` a limit map (`IsLimitMap`, a hypothesis, see
`Selection/Defs.lean`); `H = (H_1, …, H_n)` laws for `F` with independent gradients at `θ_*`. In
the paper `n = D - K`, and the dimension `D - m - n` below is `K - m`.

* Conservation along the flow, `H(Π θ_0) = H(θ_0)` ("By conservation"), is
  `IsLawFor.comp_limitMap` of `Selection/Weights.lean`.
* `mem_orthogonal_of_orth`, `linearIndependent_sumElim`, `linearIndependent_restrict_of_orth`,
  `finrank_inf_orthogonal_of_orth`, and their forms for gradients (`gradient_law_mem`, …): the linear algebra at `θ_*` (Corollary `cor:robustcount`:
  "restricting to `ℳ` preserves their independence"; "`(D-m)-(D-K) = K-m` degrees of freedom").
* `exists_chart`: the set `{q ∈ ℳ : H(q) = c}` is, near `θ_*`, a level set of a submersion whose
  kernel has dimension `D - m - n`: a chart of `E` near `θ_*` whose first component is `(F, H)`.
  This is the formal meaning of "locally a manifold of dimension `K - m`".
* `fderiv_limitMap_eq_self`: `DΠ(θ_*) v = v` for `v ∈ T_{θ_*}ℳ = ker DF(θ_*)`.
* `attainable`: **Theorem `thm:gap`**, the set of attainable limits: near `θ_*`, the limits
  `Π θ_0` of the initializations `θ_0` with `F(θ_0) = a`, `H(θ_0) = c` are exactly the points of
  `ℳ` with `H = c`.
-/
import ConservationLaws.Selection.Weights
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Module Submodule

namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m n : ℕ}

/-! ### Linear algebra at `θ_*` -/

theorem mem_orthogonal_span_range {ι : Type*} (g : ι → E) (v : E) :
    v ∈ (span ℝ (range g))ᗮ ↔ ∀ j, ⟪g j, v⟫ = 0 := by
  constructor
  · intro h j
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j)) h
  · intro h
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨j, rfl⟩ := hu; exact h j
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c _ _ h1 => rw [inner_smul_left, h1, mul_zero]

section linalg

variable {g : Fin m → E} {k : Fin n → E}

/-- The gradients of the laws lie in `T = (span ∇F_j)ᗮ = ker DF = T_{θ_*}ℳ`. -/
theorem mem_orthogonal_of_orth (hgk : ∀ i j, ⟪k i, g j⟫ = 0) (i : Fin n) :
    k i ∈ (span ℝ (range g))ᗮ :=
  (mem_orthogonal_span_range g _).mpr fun j => by rw [real_inner_comm]; exact hgk i j

theorem span_le_orthogonal (hgk : ∀ i j, ⟪k i, g j⟫ = 0) :
    span ℝ (range k) ≤ (span ℝ (range g))ᗮ :=
  span_le.mpr (by rintro _ ⟨i, rfl⟩; exact mem_orthogonal_of_orth hgk i)

/-- The `m + n` gradients `∇F_j`, `∇H_i` are jointly linearly independent. -/
theorem linearIndependent_sumElim (hg : LinearIndependent ℝ g) (hk : LinearIndependent ℝ k)
    (hgk : ∀ i j, ⟪k i, g j⟫ = 0) : LinearIndependent ℝ (Sum.elim g k) :=
  hg.sum_type hk
    ((disjoint_iff.mpr (Submodule.inf_orthogonal_eq_bot _)).mono_right (span_le_orthogonal hgk))

/-- **Restricting to `ℳ` preserves the independence** (proof of Corollary `cor:robustcount`):
the differentials of the laws, restricted to `T = T_{θ_*}ℳ`, are linearly independent. -/
theorem linearIndependent_restrict_of_orth (hk : LinearIndependent ℝ k)
    (hgk : ∀ i j, ⟪k i, g j⟫ = 0) :
    LinearIndependent ℝ fun i => (innerSL ℝ (k i)).comp ((span ℝ (range g))ᗮ).subtypeL := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hw : ∑ i, c i • k i ∈ (span ℝ (range g))ᗮ :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem_orthogonal_of_orth hgk i)
  have h1 := congrArg (fun f : (span ℝ (range g))ᗮ →L[ℝ] ℝ => f ⟨_, hw⟩) hc
  simp at h1
  have hww : ⟪∑ i, c i • k i, ∑ i, c i • k i⟫ = 0 := by
    rw [sum_inner]
    simp only [inner_smul_left, inner_sum, inner_smul_right, conj_trivial]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  exact Fintype.linearIndependent_iff.mp hk c (inner_self_eq_zero.mp hww)

variable [FiniteDimensional ℝ E]

/-- **The dimension count** of Theorem `thm:gap`: the common kernel of the differentials of
the `F_j` and of the laws `H_i` at `θ_*` has dimension `D - m - n` (`= K - m` for
`n = D - K`). -/
theorem finrank_inf_orthogonal_of_orth (hg : LinearIndependent ℝ g)
    (hk : LinearIndependent ℝ k) (hgk : ∀ i j, ⟪k i, g j⟫ = 0) :
    finrank ℝ ((span ℝ (range g))ᗮ ⊓ (span ℝ (range k))ᗮ : Submodule ℝ E) + m + n
      = finrank ℝ E := by
  rw [Submodule.inf_orthogonal, ← span_union, ← Set.Sum.elim_range]
  have h1 := finrank_span_eq_card (linearIndependent_sumElim hg hk hgk)
  have h2 := (span ℝ (range (Sum.elim g k))).finrank_add_finrank_orthogonal
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  omega

end linalg

/-! ### The gradients at `θ_*` -/

section gradients

variable {F : Fin m → E → ℝ} {U : Set E} {H : Fin n → E → ℝ} {θs : E}

theorem IsLawFor.orth_at (hH : ∀ i, IsLawFor F U (H i)) (hθ : θs ∈ U) (i : Fin n) (j : Fin m) :
    ⟪∇ (H i) θs, ∇ (F j) θs⟫ = 0 := (hH i).orth θs hθ j

/-- `∇H_i(θ_*) ∈ T = (span ∇F_j(θ_*))ᗮ = ker DF(θ_*) = T_{θ_*}ℳ` ("The gradients of the `H_i`
belong to `T_{θ_*}ℳ`", proof of Theorem `thm:gap`). -/
theorem gradient_law_mem (hH : ∀ i, IsLawFor F U (H i)) (hθ : θs ∈ U) (i : Fin n) :
    ∇ (H i) θs ∈ (span ℝ (range fun j => ∇ (F j) θs))ᗮ :=
  mem_orthogonal_of_orth (IsLawFor.orth_at hH hθ) i

/-- **Corollary `cor:robustcount`, "restricting to `ℳ` preserves their independence"**: the
differentials at `θ_*` of independent laws for `F`, restricted to `T_{θ_*}ℳ`, are linearly
independent. -/
theorem linearIndependent_restrict (hH : ∀ i, IsLawFor F U (H i)) (hθ : θs ∈ U)
    (hk : LinearIndependent ℝ fun i => ∇ (H i) θs) :
    LinearIndependent ℝ fun i =>
      (innerSL ℝ (∇ (H i) θs)).comp ((span ℝ (range fun j => ∇ (F j) θs))ᗮ).subtypeL :=
  linearIndependent_restrict_of_orth hk (IsLawFor.orth_at hH hθ)

/-- **The dimension in Theorem `thm:gap`**: `dim (T_{θ_*}ℳ ∩ ⋂ ker dH_i) = D - m - n`; for
`n = D - K` independent laws this is `(D - m) - (D - K) = K - m`. -/
theorem finrank_inf_orthogonal [FiniteDimensional ℝ E] (hH : ∀ i, IsLawFor F U (H i))
    (hθ : θs ∈ U) (hg : LinearIndependent ℝ fun j => ∇ (F j) θs)
    (hk : LinearIndependent ℝ fun i => ∇ (H i) θs) :
    finrank ℝ ((span ℝ (range fun j => ∇ (F j) θs))ᗮ ⊓ (span ℝ (range fun i => ∇ (H i) θs))ᗮ :
      Submodule ℝ E) + m + n = finrank ℝ E :=
  finrank_inf_orthogonal_of_orth hg hk (IsLawFor.orth_at hH hθ)

end gradients

/-! ### Differentials -/

/-- The map `v ↦ (⟨g_j, v⟩)_j`. -/
noncomputable def gradL {ι : Type*} [Fintype ι] (g : ι → E) : E →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j => innerSL ℝ (g j)

@[simp] theorem gradL_apply {ι : Type*} [Fintype ι] (g : ι → E) (v : E) (j : ι) :
    gradL g v j = ⟪g j, v⟫ := rfl

theorem gradL_eq_zero_iff {ι : Type*} [Fintype ι] (g : ι → E) (v : E) :
    gradL g v = 0 ↔ v ∈ (span ℝ (range g))ᗮ := by
  rw [mem_orthogonal_span_range, funext_iff]
  rfl

theorem hasStrictFDerivAt_of_contDiffOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {θ : E} (hθ : θ ∈ U) :
    HasStrictFDerivAt f (innerSL ℝ (∇ f θ)) θ := by
  have hc := hf.contDiffAt (hU.mem_nhds hθ)
  have hd : HasFDerivAt f (innerSL ℝ (∇ f θ)) θ :=
    (hc.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  exact hc.hasStrictFDerivAt hd one_ne_zero

theorem hasStrictFDerivAt_vec {ι : Type*} [Fintype ι] {F : ι → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) {θ : E} (hθ : θ ∈ U) :
    HasStrictFDerivAt (fun q => fun j => F j q) (gradL fun j => ∇ (F j) θ) θ :=
  hasStrictFDerivAt_pi.mpr fun j => hasStrictFDerivAt_of_contDiffOn hU (hF j) hθ

/-- An injective continuous linear map between spaces of the same finite dimension, as a
continuous linear equivalence. -/
theorem exists_equiv_of_injective {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hinj : Function.Injective L) (hdim : finrank ℝ E₁ = finrank ℝ E₂) :
    ∃ e : E₁ ≃L[ℝ] E₂, (e : E₁ →L[ℝ] E₂) = L :=
  ⟨(LinearMap.linearEquivOfInjective (L : E₁ →ₗ[ℝ] E₂) hinj hdim).toContinuousLinearEquiv, by
    ext v; rfl⟩

/-! ### The level sets of `(F, H)`: "locally a manifold of dimension `K - m`" -/

section chart

variable [FiniteDimensional ℝ E] {F : Fin m → E → ℝ} {U : Set E} {H : Fin n → E → ℝ} {θs : E}

/-- **The set `{q ∈ ℳ : H(q) = c}` is locally a manifold of dimension `D - m - n`** (Theorem
`thm:gap`; `D - m - n = K - m` for `n = D - K`). There is a chart `φ` of `E` at `θ_*` with values
in `(ℝ^m × ℝ^n) × ker L`, whose first component is `q ↦ (F(q), H(q))`, where `L = D(F,H)(θ_*)`
and `dim ker L = D - m - n`. So for every `c` the set `{q : F(q) = y, H(q) = c}` is, in the domain
of the chart, the slice `{(y, c)} × ker L`. -/
theorem exists_chart (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hθ : θs ∈ U)
    (hg : LinearIndependent ℝ fun j => ∇ (F j) θs) (hH : ∀ i, IsLawFor F U (H i))
    (hk : LinearIndependent ℝ fun i => ∇ (H i) θs) :
    ∃ (L : E →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ))
      (φ : OpenPartialHomeomorph E (((Fin m → ℝ) × (Fin n → ℝ)) × L.ker)),
      finrank ℝ L.ker + m + n = finrank ℝ E ∧ θs ∈ φ.source ∧
        φ θs = ((fun j => F j θs, fun i => H i θs), 0) ∧
        ∀ q, (φ q).1 = (fun j => F j q, fun i => H i q) := by
  set g : Fin m → E := fun j => ∇ (F j) θs with hgdef
  set k : Fin n → E := fun i => ∇ (H i) θs with hkdef
  set L : E →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ) := (gradL g).prod (gradL k) with hL
  have hΦ : HasStrictFDerivAt (fun q => ((fun j => F j q : Fin m → ℝ), (fun i => H i q : Fin n → ℝ)))
      L θs :=
    (hasStrictFDerivAt_vec hU hF hθ).prodMk
      (hasStrictFDerivAt_vec hU (fun i => (hH i).contDiffOn) hθ)
  have hker : (L.ker : Submodule ℝ E) = (span ℝ (range g))ᗮ ⊓ (span ℝ (range k))ᗮ := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_inf, ← gradL_eq_zero_iff, ← gradL_eq_zero_iff]
    exact Prod.mk_eq_zero
  have hdim : finrank ℝ L.ker + m + n = finrank ℝ E := by
    rw [hker]
    exact finrank_inf_orthogonal hH hθ hg hk
  have hrange : L.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ))
    have h2 : finrank ℝ ((Fin m → ℝ) × (Fin n → ℝ)) = m + n := by simp
    rw [h2]
    have h3 : finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ))) + m + n
        = finrank ℝ E := hdim
    have h4 : finrank ℝ (LinearMap.range (L : E →ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ)))
        = finrank ℝ L.range := rfl
    omega
  exact ⟨L, hΦ.implicitToOpenPartialHomeomorph _ L hrange, hdim,
    hΦ.mem_implicitToOpenPartialHomeomorph_source hrange,
    hΦ.implicitToOpenPartialHomeomorph_self hrange,
    fun q => hΦ.implicitToOpenPartialHomeomorph_fst hrange q⟩

end chart

/-! ### The attainable limits -/

section attainable

variable [FiniteDimensional ℝ E] {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E}
  {Pi : E → E} {θs : E}

/-- `T = (span ∇F_j(θ_*))ᗮ = ker DF(θ_*)`, the tangent space of `ℳ` at `θ_*`. -/
noncomputable abbrev tangent (F : Fin m → E → ℝ) (θs : E) : Submodule ℝ E :=
  (span ℝ (range fun j => ∇ (F j) θs))ᗮ

theorem finrank_tangent (hg : LinearIndependent ℝ fun j => ∇ (F j) θs) :
    finrank ℝ E = finrank ℝ ((Fin m → ℝ) × tangent F θs) := by
  have h1 := finrank_span_eq_card hg
  have h2 := (span ℝ (range fun j => ∇ (F j) θs)).finrank_add_finrank_orthogonal
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_fin] at h1 ⊢
  unfold tangent
  omega

/-- The map `θ ↦ (F(θ), P θ)`, with `P` the orthogonal projection to `T_{θ_*}ℳ`, has an
invertible strict derivative at `θ_*`. -/
theorem exists_equiv_chart (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hθ : θs ∈ U)
    (hg : LinearIndependent ℝ fun j => ∇ (F j) θs) :
    ∃ e : E ≃L[ℝ] (Fin m → ℝ) × tangent F θs,
      (∀ v, e v = (gradL (fun j => ∇ (F j) θs) v, (tangent F θs).orthogonalProjectionOnto v)) ∧
      HasStrictFDerivAt
        (fun q => ((fun j => F j q : Fin m → ℝ), (tangent F θs).orthogonalProjectionOnto q))
        (e : E →L[ℝ] (Fin m → ℝ) × tangent F θs) θs := by
  set L : E →L[ℝ] (Fin m → ℝ) × tangent F θs :=
    (gradL fun j => ∇ (F j) θs).prod (tangent F θs).orthogonalProjectionOnto with hL
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : gradL (fun j => ∇ (F j) θs) v = 0 := congrArg Prod.fst hv
    have h2 : (tangent F θs).orthogonalProjectionOnto v = 0 := congrArg Prod.snd hv
    have hvT : v ∈ tangent F θs := (gradL_eq_zero_iff _ v).mp h1
    have h3 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v, hvT⟩ : tangent F θs)
    have h4 : (⟨v, hvT⟩ : tangent F θs) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  obtain ⟨e, he⟩ := exists_equiv_of_injective L hinj (finrank_tangent hg)
  refine ⟨e, fun v => ?_, ?_⟩
  · have := congrArg (fun M : E →L[ℝ] (Fin m → ℝ) × tangent F θs => M v) he
    exact this
  · rw [he]
    exact (hasStrictFDerivAt_vec hU hF hθ).prodMk
      (tangent F θs).orthogonalProjectionOnto.hasStrictFDerivAt

/-- **`DΠ_λ(θ_*)` is the identity on `T_{θ_*}ℳ = ker DF(θ_*)`** (proof of Theorem `thm:gap`).
The proof parametrizes `ℳ` near `θ_*` by the inverse function theorem for `θ ↦ (F(θ), P θ)`. -/
theorem fderiv_limitMap_eq_self (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y) (hg : LinearIndependent ℝ fun j => ∇ (F j) θs)
    (hPi : IsLimitMap F y lam U 1 Pi) {v : E} (hv : v ∈ tangent F θs) :
    fderiv ℝ Pi θs v = v := by
  obtain ⟨e, he, hΘ⟩ := exists_equiv_chart hU hF hθ hg
  set P₀ := (tangent F θs).orthogonalProjectionOnto with hP₀
  set Θ : E → (Fin m → ℝ) × tangent F θs := fun q => ((fun j => F j q : Fin m → ℝ), P₀ q)
    with hΘdef
  set Θh := hΘ.toOpenPartialHomeomorph Θ with hΘh
  have hsrc : θs ∈ Θh.source := hΘ.mem_toOpenPartialHomeomorph_source
  have hΘθ : Θ θs = (y, P₀ θs) := by
    simp only [hΘdef, Prod.mk.injEq, and_true]
    exact funext hy
  -- the parametrization of `ℳ`
  set ι : tangent F θs → (Fin m → ℝ) × tangent F θs := fun w => (y, P₀ θs + w) with hι
  have hι0 : ι 0 = Θ θs := by simp [hι, hΘθ]
  have hιd : HasFDerivAt ι
      ((0 : tangent F θs →L[ℝ] (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (tangent F θs))) 0 :=
    (hasFDerivAt_const y (0 : tangent F θs)).prodMk
      ((hasFDerivAt_id (0 : tangent F θs)).const_add (P₀ θs))
  have hinv : HasFDerivAt Θh.symm (e.symm : (Fin m → ℝ) × tangent F θs →L[ℝ] E) (ι 0) := by
    rw [hι0]
    exact hΘ.to_localInverse.hasFDerivAt
  set ψ : tangent F θs → E := fun w => Θh.symm (ι w) with hψ
  have hψd : HasFDerivAt ψ ((e.symm : (Fin m → ℝ) × tangent F θs →L[ℝ] E).comp
      ((0 : tangent F θs →L[ℝ] (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (tangent F θs)))) 0 :=
    hinv.comp 0 hιd
  have hψ0 : ψ 0 = θs := by
    simp only [hψ, hι0]
    exact Θh.left_inv hsrc
  have hψ' : ∀ w : tangent F θs, ((e.symm : (Fin m → ℝ) × tangent F θs →L[ℝ] E).comp
      ((0 : tangent F θs →L[ℝ] (Fin m → ℝ)).prod (ContinuousLinearMap.id ℝ (tangent F θs)))) w
        = (w : E) := by
    intro w
    have h1 : e (w : E) = (0, w) := by
      rw [he]
      refine Prod.ext ((gradL_eq_zero_iff _ _).mpr w.2) ?_
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    have h0 : ((0 : tangent F θs →L[ℝ] (Fin m → ℝ)).prod
        (ContinuousLinearMap.id ℝ (tangent F θs))) w = (0, w) := rfl
    rw [ContinuousLinearMap.comp_apply, h0, ← h1]
    exact e.symm_apply_apply _
  -- `Π ∘ ψ = ψ` near `0`
  have hev1 : ∀ᶠ w in 𝓝 (0 : tangent F θs), ψ w ∈ U :=
    hψd.continuousAt.eventually (by rw [hψ0]; exact hU.mem_nhds hθ)
  have hιc : ContinuousAt ι 0 := hιd.continuousAt
  have hev2 : ∀ᶠ w in 𝓝 (0 : tangent F θs), ι w ∈ Θh.target :=
    hιc.eventually (Θh.open_target.mem_nhds (by rw [hι0]; exact Θh.map_source hsrc))
  have hev : (fun w => Pi (ψ w)) =ᶠ[𝓝 (0 : tangent F θs)] ψ := by
    filter_upwards [hev1, hev2] with w hw1 hw2
    refine hPi.fix _ ⟨hw1, fun j => ?_⟩
    have h1 : Θ (ψ w) = ι w := Θh.right_inv hw2
    exact congrFun (congrArg Prod.fst h1) j
  have hPid : HasFDerivAt Pi (fderiv ℝ Pi θs) (ψ 0) := by
    rw [hψ0]
    exact ((hPi.contDiffOn.contDiffAt (hU.mem_nhds hθ)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hPid.comp 0 hψd
  have huniq := (hψd.congr_of_eventuallyEq hev).unique hcomp
  have := congrArg (fun M : tangent F θs →L[ℝ] E => M ⟨v, hv⟩) huniq
  simp only [ContinuousLinearMap.comp_apply] at this
  have h2 := hψ' ⟨v, hv⟩
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [h2] at this
  exact this.symm

/-- **Theorem `thm:gap`: the attainable limits.** Let `F` be `C¹` near `θ_* ∈ ℳ` with
independent gradients at `θ_*`, let `Π` be a `C¹` limit map on `U`, and let `H_1, …, H_n` be laws
for `F` on `U`. Then there are neighborhoods `V`, `U' ⊆ U` of `θ_*` and `W` of `y` such that for
every `a ∈ W` and every `c`, the limits in `V` of the initializations `θ_0 ∈ U'` with
`F(θ_0) = a` and `H(θ_0) = c` are exactly the points `q ∈ ℳ ∩ V` with `H(q) = c`. (By
`exists_chart` this set is locally a manifold of dimension `D - m - n`, if the gradients of the
`H_i` are independent at `θ_*`.) -/
theorem attainable (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hθ : θs ∈ U)
    (hy : θs ∈ interp F y) (hg : LinearIndependent ℝ fun j => ∇ (F j) θs)
    (hPi : IsLimitMap F y lam U 1 Pi) {H : Fin n → E → ℝ} (hH : ∀ i, IsLawFor F U (H i)) :
    ∃ (V U' : Set E) (W : Set (Fin m → ℝ)), IsOpen V ∧ θs ∈ V ∧ IsOpen U' ∧ θs ∈ U' ∧ U' ⊆ U ∧
      IsOpen W ∧ y ∈ W ∧ ∀ a ∈ W, ∀ c : Fin n → ℝ,
        {x | ∃ θ₀ ∈ U', (∀ j, F j θ₀ = a j) ∧ (∀ i, H i θ₀ = c i) ∧ Pi θ₀ = x} ∩ V
          = {q | q ∈ interp F y ∧ q ∈ V ∧ ∀ i, H i q = c i} := by
  obtain ⟨e, he, hΘ⟩ := exists_equiv_chart hU hF hθ hg
  set P₀ := (tangent F θs).orthogonalProjectionOnto with hP₀
  set Θ : E → (Fin m → ℝ) × tangent F θs := fun q => ((fun j => F j q : Fin m → ℝ), P₀ q)
    with hΘdef
  set Θh := hΘ.toOpenPartialHomeomorph Θ with hΘh
  have hsrc : θs ∈ Θh.source := hΘ.mem_toOpenPartialHomeomorph_source
  have hfix : Pi θs = θs := hPi.fix θs ⟨hθ, hy⟩
  -- the map `θ ↦ (F θ, P (Π θ))`
  have hPiS : HasStrictFDerivAt Pi (fderiv ℝ Pi θs) θs := by
    have hc := hPi.contDiffOn.contDiffAt (hU.mem_nhds hθ)
    exact hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  set L2 : E →L[ℝ] (Fin m → ℝ) × tangent F θs :=
    (gradL fun j => ∇ (F j) θs).prod (P₀.comp (fderiv ℝ Pi θs)) with hL2
  have hinj : Function.Injective L2 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : gradL (fun j => ∇ (F j) θs) v = 0 := congrArg Prod.fst hv
    have h2 : P₀ (fderiv ℝ Pi θs v) = 0 := congrArg Prod.snd hv
    have hvT : v ∈ tangent F θs := (gradL_eq_zero_iff _ v).mp h1
    rw [fderiv_limitMap_eq_self hU hF hθ hy hg hPi hvT] at h2
    have h3 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨v, hvT⟩ : tangent F θs)
    have h4 : (⟨v, hvT⟩ : tangent F θs) = 0 := h3.symm.trans h2
    exact congrArg Subtype.val h4
  obtain ⟨e2, he2⟩ := exists_equiv_of_injective L2 hinj (finrank_tangent hg)
  set Ψ : E → (Fin m → ℝ) × tangent F θs := fun q => ((fun j => F j q : Fin m → ℝ), P₀ (Pi q))
    with hΨdef
  have hΨ : HasStrictFDerivAt Ψ (e2 : E →L[ℝ] (Fin m → ℝ) × tangent F θs) θs := by
    rw [he2]
    refine (hasStrictFDerivAt_vec hU hF hθ).prodMk ?_
    have hP : HasStrictFDerivAt P₀ P₀ (Pi θs) := P₀.hasStrictFDerivAt
    exact hP.comp θs hPiS
  set Ψh := hΨ.toOpenPartialHomeomorph Ψ with hΨh
  have hsrc2 : θs ∈ Ψh.source := hΨ.mem_toOpenPartialHomeomorph_source
  -- the neighborhoods
  set U' : Set E := (U ∩ Pi ⁻¹' Θh.source) ∩ Ψh.source with hU'
  have hU'o : IsOpen U' :=
    (hPi.contDiffOn.continuousOn.isOpen_inter_preimage hU Θh.open_source).inter Ψh.open_source
  have hθU' : θs ∈ U' := ⟨⟨hθ, by rw [mem_preimage, hfix]; exact hsrc⟩, hsrc2⟩
  have hO : IsOpen (Ψh '' U') := Ψh.isOpen_image_of_subset_source hU'o inter_subset_right
  have hΨθ : Ψ θs = (y, P₀ θs) := by
    simp only [hΨdef, hfix, Prod.mk.injEq, and_true]
    exact funext hy
  have hmemO : (y, P₀ θs) ∈ Ψh '' U' := ⟨θs, hθU', hΨθ⟩
  obtain ⟨W, N, hWo, hNo, hyW, hN, hWN⟩ := isOpen_prod_iff.mp hO y (P₀ θs) hmemO
  refine ⟨Θh.source ∩ P₀ ⁻¹' N, U', W, Θh.open_source.inter (hNo.preimage P₀.continuous),
    ⟨hsrc, hN⟩, hU'o, hθU', fun x hx => hx.1.1, hWo, hyW, fun a ha c => ?_⟩
  ext x
  constructor
  · rintro ⟨⟨θ₀, hθ₀, -, hHc, rfl⟩, hV⟩
    exact ⟨(hPi.mem θ₀ hθ₀.1.1).2, hV, fun i =>
      ((hH i).comp_limitMap hU hPi hθ₀.1.1).trans (hHc i)⟩
  · rintro ⟨hq, hqV, hHq⟩
    obtain ⟨θ₀, hθ₀, hΨθ₀⟩ := hWN (mk_mem_prod ha hqV.2)
    have hΨθ₀' : Ψ θ₀ = (a, P₀ x) := hΨθ₀
    have hFa : (fun j => F j θ₀ : Fin m → ℝ) = a := congrArg Prod.fst hΨθ₀'
    have hPP : P₀ (Pi θ₀) = P₀ x := congrArg Prod.snd hΨθ₀'
    have hPiM : Pi θ₀ ∈ interp F y := (hPi.mem θ₀ hθ₀.1.1).2
    have hΘeq : Θ (Pi θ₀) = Θ x := by
      simp only [hΘdef, Prod.mk.injEq]
      exact ⟨(funext hPiM).trans (funext hq).symm, hPP⟩
    have hPx : Pi θ₀ = x := Θh.injOn hθ₀.1.2 hqV.1 hΘeq
    refine ⟨⟨θ₀, hθ₀, fun j => congrFun hFa j, fun i => ?_, hPx⟩, hqV⟩
    rw [← (hH i).comp_limitMap hU hPi hθ₀.1.1, hPx]
    exact hHq i

end attainable

end Selection

end ConservationLaws
