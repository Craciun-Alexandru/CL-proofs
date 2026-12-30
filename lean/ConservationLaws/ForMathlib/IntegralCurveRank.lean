import ConservationLaws.ForMathlib.PolyFieldEval
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The rank of a polynomial Lie algebra along integral curves

Let `𝒳` be a family of polynomial vector fields on `ℝ^σ` and `Y` an element of the Lie algebra
`Lie(𝒳)` it generates. Along an integral curve `c : [a, b] → ℝ^σ` of `Y`, the dimension of the
evaluation `ev_{c(t)} Lie(𝒳)` does not depend on `t`.

The proof does not use the flow of `Y`. The module over the polynomial ring spanned by the
polynomial fields of `Lie(𝒳)` is finitely generated, say by `Z₁, …, Zₙ ∈ Lie(𝒳)`, and
`[Y, Zᵢ] = ∑ⱼ cᵢⱼ Zⱼ` with polynomial coefficients `cᵢⱼ`. If a linear form `ξ(t)` solves the
adjoint equation `ξ' = -ξ ∘ DY(c(t))`, then `gᵢ(t) = ξ(t)(Zᵢ(c(t)))` solves the linear equation
`gᵢ' = ∑ⱼ cᵢⱼ(c(t)) gⱼ`; hence if `ξ(t₀)` vanishes on `ev_{c(t₀)} Lie(𝒳)`, then `ξ(t)` vanishes
on `ev_{c(t)} Lie(𝒳)`. Since the solution map of the adjoint equation is injective, the
annihilator of `ev_{c(t)} Lie(𝒳)` is at least as large as that of `ev_{c(t₀)} Lie(𝒳)`. The
adjoint equation is solved on intervals of a uniform length by the Picard–Lindelöf theorem, which
shows that the dimension is locally constant, hence constant on `[a, b]`.

## Main results

* `eq_zero_of_norm_deriv_le_mul_norm`: a function on `[a, b]` with `‖u'‖ ≤ K ‖u‖` vanishing at
  one point vanishes everywhere.
* `Submodule.exists_linearIndependent_forall_mem_eq_zero`,
  `Submodule.finrank_add_card_le_of_linearIndependent`: the annihilator of a subspace, through
  continuous linear forms.
* `MvPolynomial.lieDim_polyEval_integralCurve`: the main statement.
-/

open Set Metric Filter Topology Module
open scoped NNReal

section Gronwall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function on `[a, b]` vanishing at `a` with `‖u'‖ ≤ K ‖u‖` vanishes on `[a, b]`. -/
theorem eq_zero_of_norm_deriv_le_mul_norm_right {u u' : ℝ → F} {a b K : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ‖u' t‖ ≤ K * ‖u t‖) (ha : u a = 0) : ∀ t ∈ Icc a b, u t = 0 :=
  eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht ↦ (hu t ht).continuousWithinAt)
    (fun t ht ↦ (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    ha (fun t ht ↦ hK t (Ico_subset_Icc_self ht))

/-- A function on `[a, b]` vanishing at one point `t₀ ∈ [a, b]` with `‖u'‖ ≤ K ‖u‖` vanishes on
`[a, b]`. -/
theorem eq_zero_of_norm_deriv_le_mul_norm {u u' : ℝ → F} {a b K t₀ : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ‖u' t‖ ≤ K * ‖u t‖) (ht₀ : t₀ ∈ Icc a b) (h0 : u t₀ = 0) :
    ∀ t ∈ Icc a b, u t = 0 := by
  intro t ht
  rcases le_total t₀ t with h | h
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc ht₀.1 le_rfl
    exact eq_zero_of_norm_deriv_le_mul_norm_right
      (fun s hs ↦ (hu s (hsub hs)).mono hsub) (fun s hs ↦ hK s (hsub hs)) h0 t ⟨h, ht.2⟩
  · have hmaps : MapsTo Neg.neg (Icc (-t₀) (-a)) (Icc a b) := fun s hs ↦
      ⟨le_neg.mp hs.2, (neg_le.mp hs.1).trans ht₀.2⟩
    have := eq_zero_of_norm_deriv_le_mul_norm_right (u := u ∘ Neg.neg)
      (u' := fun s ↦ (-1 : ℝ) • u' (-s)) (a := -t₀) (b := -a) (K := K)
      (fun s hs ↦ (hu (-s) (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps)
      (fun s hs ↦ by rw [norm_smul]; simpa using hK (-s) (hmaps hs)) (by simp [h0])
      (-t) ⟨neg_le_neg h, neg_le_neg ht.1⟩
    simpa using this

end Gronwall

section Annihilator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A subspace `W` of a finite-dimensional space `E` is annihilated by
`finrank E - finrank W` linearly independent continuous linear forms. -/
theorem Submodule.exists_linearIndependent_forall_mem_eq_zero (W : Submodule ℝ E) :
    ∃ (k : ℕ) (ℓ : Fin k → E →L[ℝ] ℝ), LinearIndependent ℝ ℓ ∧ (∀ i, ∀ w ∈ W, ℓ i w = 0) ∧
      k + finrank ℝ W = finrank ℝ E := by
  let e := (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] E →L[ℝ] ℝ)
  let b₀ := Basis.ofVectorSpace ℝ W.dualAnnihilator
  have : Finite (Basis.ofVectorSpaceIndex ℝ W.dualAnnihilator) := Module.Finite.finite_basis b₀
  obtain ⟨k, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Basis.ofVectorSpaceIndex ℝ W.dualAnnihilator)
  let b := b₀.reindex eqv
  have h1 := b.linearIndependent.map' W.dualAnnihilator.subtype (Submodule.ker_subtype _)
  refine ⟨k, _, h1.map' e.toLinearMap e.ker, fun i w hw ↦ ?_, ?_⟩
  · exact (Submodule.mem_dualAnnihilator _).1 (b i).2 w hw
  · have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    have hk : finrank ℝ W.dualAnnihilator = k := by simpa using Module.finrank_eq_card_basis b
    omega

/-- If `ι` indexes linearly independent continuous linear forms vanishing on a subspace `W`, then
`finrank W + card ι ≤ finrank E`. -/
theorem Submodule.finrank_add_card_le_of_linearIndependent (W : Submodule ℝ E) {ι : Type*}
    [Fintype ι] {ℓ : ι → E →L[ℝ] ℝ} (hℓ : LinearIndependent ℝ ℓ)
    (hW : ∀ i, ∀ w ∈ W, ℓ i w = 0) : finrank ℝ W + Fintype.card ι ≤ finrank ℝ E := by
  let e := (LinearMap.toContinuousLinearMap : Module.Dual ℝ E ≃ₗ[ℝ] E →L[ℝ] ℝ)
  have h1 : LinearIndependent ℝ (fun i ↦ e.symm (ℓ i)) :=
    hℓ.map' e.symm.toLinearMap e.symm.ker
  have h2 : Submodule.span ℝ (range fun i ↦ e.symm (ℓ i)) ≤ W.dualAnnihilator := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 (hW i)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_eq_card h1] at h3
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  exact (Nat.add_le_add_left h3 _).trans this.le

end Annihilator

namespace MvPolynomial

open ConservationLaws

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
theorem polyEval_sum_smul (s : Finset (σ → MvPolynomial σ ℝ))
    (f : (σ → MvPolynomial σ ℝ) → MvPolynomial σ ℝ) (x : σ → ℝ) :
    polyEval (∑ W ∈ s, f W • W) x = ∑ W ∈ s, eval x (f W) • polyEval W x := by
  ext i
  simp [Finset.sum_apply, map_sum]

variable {J : Type*} (P : J → σ → MvPolynomial σ ℝ)

/-- The module over the polynomial ring spanned by the polynomial fields whose evaluations lie in
the Lie algebra generated by the evaluated fields `polyEval (P k)` is spanned by finitely many of
them. -/
theorem exists_finset_lieSpan :
    ∃ s : Finset (σ → MvPolynomial σ ℝ), (∀ W ∈ s, LieSpan (fun k ↦ polyEval (P k)) (polyEval W)) ∧
      ∀ Q, LieSpan (fun k ↦ polyEval (P k)) (polyEval Q) →
        Q ∈ Submodule.span (MvPolynomial σ ℝ) (s : Set (σ → MvPolynomial σ ℝ)) := by
  set L := {Q : σ → MvPolynomial σ ℝ | LieSpan (fun k ↦ polyEval (P k)) (polyEval Q)}
  have hfg : (Submodule.span (MvPolynomial σ ℝ) L).FG := IsNoetherian.noetherian _
  obtain ⟨s, hsL, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset L).1 hfg
  exact ⟨s, fun W hW ↦ hsL hW, fun Q hQ ↦ hspan ▸ Submodule.subset_span hQ⟩

/-- The evaluation of the Lie algebra at `x` is spanned by the values at `x` of a finite family of
polynomial fields generating the polynomial module of the Lie algebra. -/
theorem lieEval_le_span_image {s : Finset (σ → MvPolynomial σ ℝ)}
    (hs : ∀ Q, LieSpan (fun k ↦ polyEval (P k)) (polyEval Q) →
      Q ∈ Submodule.span (MvPolynomial σ ℝ) (s : Set (σ → MvPolynomial σ ℝ))) (x : σ → ℝ) :
    lieEval (fun k ↦ polyEval (P k)) x ≤
      Submodule.span ℝ ((fun W ↦ polyEval W x) '' (s : Set (σ → MvPolynomial σ ℝ))) := by
  rw [lieEval, Submodule.span_le]
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨Q, rfl, -⟩ := MvPolynomial.LieSpan.exists_poly hY
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 (hs Q hY)
  rw [← hf, polyEval_sum_smul]
  exact Submodule.sum_mem _ fun W hW ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨W, hW, rfl⟩)

/-- **Constancy of the rank along integral curves.** Let `Y` be an element of the Lie algebra
generated by the polynomial vector fields `polyEval (P k)`, and `c` an integral curve of `Y` on
`[a, b]`. Then the dimension of the evaluation of the Lie algebra at `c t` does not depend on
`t ∈ [a, b]`. -/
theorem lieDim_polyEval_integralCurve {Y : (σ → ℝ) → (σ → ℝ)}
    (hY : LieSpan (fun k ↦ polyEval (P k)) Y) {a b : ℝ} {c : ℝ → σ → ℝ}
    (hc : ∀ t ∈ Icc a b, HasDerivWithinAt c (Y (c t)) (Icc a b) t)
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    lieDim (fun k ↦ polyEval (P k)) (c t) = lieDim (fun k ↦ polyEval (P k)) (c t') := by
  obtain ⟨Q₀, rfl, -⟩ := MvPolynomial.LieSpan.exists_poly hY
  obtain ⟨s, hsL, hs⟩ := exists_finset_lieSpan P
  -- the brackets `[Y, W]`, `W ∈ s`, are combinations of the `V ∈ s` with polynomial coefficients
  have hcoef : ∀ W : s, ∃ f : (σ → MvPolynomial σ ℝ) → MvPolynomial σ ℝ,
      ∑ V ∈ s, f V • V = polyBracket Q₀ W := fun W ↦ by
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 (hs _ (by
      rw [← lieBracket_polyEval]; exact hY.bracket (hsL W W.2)))
    exact ⟨f, hf⟩
  choose coef hcoef using hcoef
  have hbr : ∀ (W : s) (x : σ → ℝ), VectorField.lieBracket ℝ (polyEval Q₀) (polyEval W) x =
      ∑ V : s, eval x (coef W V) • polyEval V x := fun W x ↦ by
    rw [lieBracket_polyEval, ← hcoef W, polyEval_sum_smul, ← Finset.sum_coe_sort s]
  -- a linear form vanishing on the values of the `W ∈ s` vanishes on the evaluation
  have hspan : ∀ (x : σ → ℝ) (ξ : (σ → ℝ) →L[ℝ] ℝ), (∀ V : s, ξ (polyEval V x) = 0) →
      ∀ w ∈ lieEval (fun k ↦ polyEval (P k)) x, ξ w = 0 := by
    intro x ξ hξ w hw
    have : Submodule.span ℝ ((fun W ↦ polyEval W x) '' (s : Set (σ → MvPolynomial σ ℝ))) ≤
        LinearMap.ker (ξ : (σ → ℝ) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨V, hV, rfl⟩
      exact hξ ⟨V, hV⟩
    exact this (lieEval_le_span_image P hs x hw)
  -- bounds on `[a, b]`
  have hcc : ContinuousOn c (Icc a b) := fun t ht ↦ (hc t ht).continuousWithinAt
  set A : ℝ → (σ → ℝ) →L[ℝ] (σ → ℝ) := fun t ↦ fderiv ℝ (polyEval Q₀) (c t) with hA_def
  have hA : ContinuousOn A (Icc a b) :=
    ((contDiff_polyEval Q₀ (n := 1)).continuous_fderiv one_ne_zero).comp_continuousOn hcc
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set K := max K₁ 0 with hK_def
  have hK0 : 0 ≤ K := le_max_right _ _
  have hAK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K := fun t ht ↦ (hK₁ t ht).trans (le_max_left _ _)
  obtain ⟨K₂', hK₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t ↦ ∑ W : s, ∑ V : s, |eval (c t) (coef W V)|)
    (continuousOn_finsetSum _ fun W _ ↦ continuousOn_finsetSum _ fun V _ ↦
      ((MvPolynomial.continuous_eval (coef W V)).comp_continuousOn hcc).abs)
  set K₂ := max K₂' 0 with hK₂_def
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  have hK₂ : ∀ t ∈ Icc a b, ∀ W : s, ∑ V : s, |eval (c t) (coef W V)| ≤ K₂ := by
    intro t ht W
    have h1 := hK₂' t ht
    rw [Real.norm_eq_abs] at h1
    refine le_trans ?_ ((le_abs_self _).trans (h1.trans (le_max_left _ _)))
    exact Finset.single_le_sum (f := fun W ↦ ∑ V : s, |eval (c t) (coef W V)|)
      (fun W _ ↦ Finset.sum_nonneg fun V _ ↦ abs_nonneg _) (Finset.mem_univ W)
  -- a uniform time step
  set h : ℝ := 1 / (2 * K + 1) with hh_def
  have hh : 0 < h := by positivity
  have hKh : 2 * K * h ≤ 1 := by
    rw [hh_def, mul_one_div, div_le_one (by positivity)]
    linarith
  -- the adjoint equation `ξ' = -ξ ∘ DY(c t)`
  set f : ℝ → ((σ → ℝ) →L[ℝ] ℝ) → ((σ → ℝ) →L[ℝ] ℝ) := fun t ξ ↦ -(ξ.comp (A t)) with hf_def
  have hfK : ∀ t ∈ Icc a b, ∀ ξ, ‖f t ξ‖ ≤ K * ‖ξ‖ := by
    intro t ht ξ
    simp only [hf_def, norm_neg]
    calc ‖ξ.comp (A t)‖ ≤ ‖ξ‖ * ‖A t‖ := ξ.opNorm_comp_le (A t)
      _ ≤ ‖ξ‖ * K := by gcongr; exact hAK t ht
      _ = K * ‖ξ‖ := mul_comm _ _
  have hflin : ∀ t ξ η, f t ξ - f t η = f t (ξ - η) := by
    intro t ξ η
    simp only [hf_def, ContinuousLinearMap.sub_comp]
    abel
  have key : ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b, |t - t₀| ≤ h →
      lieDim (fun k ↦ polyEval (P k)) (c t) ≤ lieDim (fun k ↦ polyEval (P k)) (c t₀) := by
    intro t₀ ht₀ t ht htt₀
    set I := Icc (max a (t₀ - h)) (min b (t₀ + h)) with hI
    have hIsub : I ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have ht₀I : t₀ ∈ I := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
    have htI : t ∈ I := by
      obtain ⟨h1, h2⟩ := abs_le.1 htt₀
      exact ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    -- solutions of the adjoint equation on `I`
    have hex : ∀ ξ₀ : (σ → ℝ) →L[ℝ] ℝ, ∃ ξ : ℝ → ((σ → ℝ) →L[ℝ] ℝ), ξ t₀ = ξ₀ ∧
        ∀ r ∈ I, HasDerivWithinAt ξ (f r (ξ r)) I r := by
      intro ξ₀
      have hpl : IsPicardLindelof f (tmin := max a (t₀ - h)) (tmax := min b (t₀ + h))
          ⟨t₀, ht₀I⟩ 0 (2 * ‖ξ₀‖₊) ‖ξ₀‖₊ (K.toNNReal * (2 * ‖ξ₀‖₊)) K.toNNReal := by
        refine ⟨fun r hr ↦ ?_, fun ξ _ ↦ ?_, fun r hr ξ hξ ↦ ?_, ?_⟩
        · refine (LipschitzWith.of_dist_le_mul fun ξ η ↦ ?_).lipschitzOnWith
          rw [dist_eq_norm, dist_eq_norm, hflin, Real.coe_toNNReal _ hK0]
          exact hfK r (hIsub hr) _
        · simp only [hf_def]
          exact (continuousOn_const.clm_comp (hA.mono hIsub)).neg
        · rw [mem_closedBall_zero_iff] at hξ
          push_cast at hξ ⊢
          rw [Real.coe_toNNReal _ hK0]
          exact (hfK r (hIsub hr) ξ).trans (by gcongr)
        · push_cast
          rw [Real.coe_toNNReal _ hK0]
          have hm : max (min b (t₀ + h) - t₀) (t₀ - max a (t₀ - h)) ≤ h :=
            max_le (by linarith [min_le_right b (t₀ + h)]) (by linarith [le_max_right a (t₀ - h)])
          have hn : 0 ≤ ‖ξ₀‖ := norm_nonneg _
          calc K * (2 * ‖ξ₀‖) * max (min b (t₀ + h) - t₀) (t₀ - max a (t₀ - h))
              ≤ K * (2 * ‖ξ₀‖) * h := mul_le_mul_of_nonneg_left hm (by positivity)
            _ = ‖ξ₀‖ * (2 * K * h) := by ring
            _ ≤ ‖ξ₀‖ * 1 := mul_le_mul_of_nonneg_left hKh hn
            _ = 2 * ‖ξ₀‖ - ‖ξ₀‖ := by ring
      obtain ⟨ξ, hξ0, hξ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := ξ₀) (by simp)
      exact ⟨ξ, hξ0, hξ⟩
    -- a solution vanishing on the evaluation at `c t₀` vanishes on the evaluation at `c t`
    have hprop : ∀ ξ : ℝ → ((σ → ℝ) →L[ℝ] ℝ), (∀ r ∈ I, HasDerivWithinAt ξ (f r (ξ r)) I r) →
        (∀ w ∈ lieEval (fun k ↦ polyEval (P k)) (c t₀), ξ t₀ w = 0) →
        ∀ w ∈ lieEval (fun k ↦ polyEval (P k)) (c t), ξ t w = 0 := by
      intro ξ hξ hξ0
      set g : ℝ → (s → ℝ) := fun r V ↦ ξ r (polyEval V (c r)) with hg_def
      have hg : ∀ r ∈ I, HasDerivWithinAt g
          (fun V ↦ ∑ V' : s, eval (c r) (coef V V') * g r V') I r := by
        intro r hr
        refine hasDerivWithinAt_pi.2 fun V ↦ ?_
        have h1 := (hξ r hr).clm_apply
          ((((contDiff_polyEval (V : σ → MvPolynomial σ ℝ) (n := 1)).differentiable one_ne_zero
            (c r)).hasFDerivAt).comp_hasDerivWithinAt r ((hc r (hIsub hr)).mono hIsub))
        refine h1.congr_deriv ?_
        have e1 : f r (ξ r) (polyEval V (c r)) +
            ξ r (fderiv ℝ (polyEval V) (c r) (polyEval Q₀ (c r))) =
            ξ r (VectorField.lieBracket ℝ (polyEval Q₀) (polyEval V) (c r)) := by
          simp only [hf_def, hA_def, VectorField.lieBracket, map_sub]
          simp
          ring
        simp only [Function.comp_apply] at e1 ⊢
        rw [e1, hbr, map_sum]
        simp [hg_def, map_smul, smul_eq_mul]
      have hgK : ∀ r ∈ I, ‖(fun V ↦ ∑ V' : s, eval (c r) (coef V V') * g r V')‖ ≤
          K₂ * ‖g r‖ := by
        intro r hr
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun V ↦ ?_
        calc ‖∑ V' : s, eval (c r) (coef V V') * g r V'‖
            ≤ ∑ V' : s, ‖eval (c r) (coef V V') * g r V'‖ := norm_sum_le _ _
          _ ≤ ∑ V' : s, |eval (c r) (coef V V')| * ‖g r‖ := by
            refine Finset.sum_le_sum fun V' _ ↦ ?_
            rw [norm_mul, Real.norm_eq_abs]
            gcongr
            exact norm_le_pi_norm (g r) V'
          _ = (∑ V' : s, |eval (c r) (coef V V')|) * ‖g r‖ := (Finset.sum_mul ..).symm
          _ ≤ K₂ * ‖g r‖ := by gcongr; exact hK₂ r (hIsub hr) V
      have hg0 : g t₀ = 0 := funext fun V ↦ hξ0 _ ((hsL V V.2).mem_lieEval _)
      have hgz := eq_zero_of_norm_deriv_le_mul_norm hg hgK ht₀I hg0
      exact hspan (c t) (ξ t) fun V ↦ congrFun (hgz t htI) V
    -- linearly independent annihilating forms at `c t₀` are transported to `c t`
    obtain ⟨m, ℓ, hℓ, hℓW, hm⟩ :=
      Submodule.exists_linearIndependent_forall_mem_eq_zero (lieEval (fun k ↦ polyEval (P k)) (c t₀))
    choose ξ hξ0 hξ using fun i ↦ hex (ℓ i)
    have hind : LinearIndependent ℝ fun i ↦ ξ i t := by
      rw [Fintype.linearIndependent_iff]
      intro γ hγ i
      set η : ℝ → ((σ → ℝ) →L[ℝ] ℝ) := fun r ↦ ∑ j, γ j • ξ j r with hη_def
      have hη : ∀ r ∈ I, HasDerivWithinAt η (f r (η r)) I r := by
        intro r hr
        refine (HasDerivWithinAt.fun_sum (u := Finset.univ)
          fun j _ ↦ (hξ j r hr).const_smul (γ j)).congr_deriv ?_
        ext v
        simp [hf_def, hη_def, Finset.sum_neg_distrib]
      have hηK : ∀ r ∈ I, ‖f r (η r)‖ ≤ K * ‖η r‖ := fun r hr ↦ hfK r (hIsub hr) _
      have hη0 := eq_zero_of_norm_deriv_le_mul_norm hη hηK htI hγ t₀ ht₀I
      simp only [hη_def, hξ0] at hη0
      exact Fintype.linearIndependent_iff.1 hℓ γ hη0 i
    have hann : ∀ i, ∀ w ∈ lieEval (fun k ↦ polyEval (P k)) (c t), ξ i t w = 0 :=
      fun i ↦ hprop (ξ i) (hξ i) (by rw [hξ0 i]; exact hℓW i)
    have := Submodule.finrank_add_card_le_of_linearIndependent _ hind hann
    rw [Fintype.card_fin] at this
    simp only [lieDim]
    omega
  have heq : ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b, |t - t₀| ≤ h →
      lieDim (fun k ↦ polyEval (P k)) (c t) = lieDim (fun k ↦ polyEval (P k)) (c t₀) :=
    fun t₀ ht₀ t ht htt₀ ↦
      le_antisymm (key t₀ ht₀ t ht htt₀) (key t ht t₀ ht₀ (by rwa [abs_sub_comm]))
  have hcont : ContinuousOn (fun r ↦ lieDim (fun k ↦ polyEval (P k)) (c r)) (Icc a b) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, nhds_discrete ℕ, Filter.tendsto_pure]
    filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds t₀ hh)] with r hr
    obtain ⟨hr1, hr2⟩ := hr
    rw [mem_ball, Real.dist_eq] at hr2
    exact heq t₀ ht₀ r hr1 hr2.le
  exact isPreconnected_Icc.constant hcont ht ht'

end MvPolynomial
