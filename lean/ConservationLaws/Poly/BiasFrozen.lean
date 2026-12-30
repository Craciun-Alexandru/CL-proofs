/-
The augmented two-scale system of the proof of Theorem `app-bias-thm` (Appendix E, the case
`c ≠ 0`): Lemma `app-bias-lem:freeze` for the fields `app-bias-eq:s`.

In the rescaled coordinates `w' = ε v`, `x = t / ε`, `τ = ε τ̃` the fields `app-bias-eq:s`
are `ε^{-2}` times the two-scale fields `(P_t, ε² Q^a_t)` with the same fast part
`P_t(v, y) = t g(t v, y)` as the network `F'` and the slow part
`Q^a_t(v, (y, τ̃)) = (q(t v, y), κ ⟨v, g(t v, y)⟩)`, `κ = -n c`. This file is about the frozen
system of these fields, for general smooth `g, q`:

* it projects onto the frozen system of `(P, Q)` (`map_lieEval_auxA`), so the fast directions
  are still reached (`fast_auxA`);
* the bracket of the frozen fields at `t = 1` and `t = 0` at `v = 0` is
  `κ |g(0, y)|² ∂_τ̃` (`lieBracket_auxA`), so `∂_τ̃` is vertical when `g(0, y) ≠ 0`
  (this is the bracket `[T_1, (0, Q_0)]` which gives `(0, 1) ∈ E'`);
* hence the vertical space is `E × ℝ` (`vertSp_auxA`);
* the fields `T_j` with values in `E`, together with `∂_τ̃`, generate one more dimension
  (`lieDim_TfA`).
-/
import ConservationLaws.Poly.BiasAug
import ConservationLaws.Poly.BiasPure

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolyFrame Finset Module Set Filter VectorField
open scoped Classical Topology ContDiff

section aug

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (κ : ℝ)

/-- The fast part of the augmented system: that of `F'`. -/
def Pa (t : ℝ) (p : (Fin m → ℝ) × (Y × ℝ)) : Fin m → ℝ := Pf g t (p.1, p.2.1)

/-- The slow part of the augmented system: `Q^a_t(v, (y, τ̃)) = (q(t v, y), κ ⟨v, g(t v, y)⟩)`. -/
def Qa (t : ℝ) (p : (Fin m → ℝ) × (Y × ℝ)) : Y × ℝ :=
  (Qf q t (p.1, p.2.1), κ * ∑ i, p.1 i * g (t • p.1, p.2.1) i)

variable {g q}

theorem contDiff_Pa (hg : ContDiff ℝ ∞ g) (t : ℝ) : ContDiff ℝ ∞ (Pa g t (Y := Y)) := by
  have hc : ContDiff ℝ ∞ fun p : (Fin m → ℝ) × (Y × ℝ) => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (contDiff_Pf hg t).comp hc

theorem contDiff_Qa (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (t : ℝ) :
    ContDiff ℝ ∞ (Qa g q κ t) := by
  have hc : ContDiff ℝ ∞ fun p : (Fin m → ℝ) × (Y × ℝ) => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hc2 : ContDiff ℝ ∞ fun p : (Fin m → ℝ) × (Y × ℝ) => (t • p.1, p.2.1) :=
    (contDiff_fst.const_smul t).prodMk (contDiff_fst.comp contDiff_snd)
  refine ((contDiff_Qf hq t).comp hc).prodMk (contDiff_const.mul (ContDiff.sum fun i _ => ?_))
  exact (contDiff_pi.mp contDiff_fst i).mul (contDiff_pi.mp (hg.comp hc2) i)

/-- The projection `(v, (y, τ̃)) ↦ (v, y)`. -/
noncomputable def πa : (Fin m → ℝ) × (Y × ℝ) →L[ℝ] (Fin m → ℝ) × Y :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ Y ℝ).comp (ContinuousLinearMap.snd ℝ _ _))

theorem πa_apply (p : (Fin m → ℝ) × (Y × ℝ)) : πa p = (p.1, p.2.1) := rfl

/-- **The frozen augmented system projects onto the frozen system of `F'`.** -/
theorem map_lieEval_auxA (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (y : Y) (τ : ℝ) :
    (lieEval (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ)) (0, 0)).map
        ((πa : (Fin m → ℝ) × (Y × ℝ) →L[ℝ] (Fin m → ℝ) × Y) :
          (Fin m → ℝ) × (Y × ℝ) →ₗ[ℝ] (Fin m → ℝ) × Y)
      = lieEval (TwoScale.auxField (Pf g) (Qf q) y) (0, 0) := by
  have h := map_lieEval_of_related (πa (m := m) (Y := Y)) 0
    (B := TwoScale.auxField (Pa g) (Qa g q κ) (y, τ))
    (B' := TwoScale.auxField (Pf g) (Qf q) y)
    (TwoScale.contDiff_auxField (contDiff_Pa hg) (contDiff_Qa κ hg hq) _)
    (TwoScale.contDiff_auxField (contDiff_Pf hg) (contDiff_Qf hq) _)
    (fun k p => by simp [TwoScale.auxField, Pa, Qa, πa_apply]) (0, 0)
  rw [h]
  simp [πa_apply]

theorem fast_auxA (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (y : Y) (τ : ℝ)
    (hfast : ∀ a, ∃ η, (a, η) ∈ lieEval (TwoScale.auxField (Pf g) (Qf q) y) (0, 0)) (a : Fin m → ℝ) :
    ∃ η, (a, η) ∈ lieEval (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ)) (0, 0) := by
  obtain ⟨η, hη⟩ := hfast a
  rw [← map_lieEval_auxA κ hg hq y τ] at hη
  obtain ⟨z, hz, hz'⟩ := hη
  refine ⟨z.2, ?_⟩
  have : z.1 = a := congrArg Prod.fst hz'
  rw [← this]
  exact hz

/-- The linear part of the frozen field at `t = 0`. -/
noncomputable def Λa (g0 : Fin m → ℝ) :
    (Fin m → ℝ) × (Y × ℝ) →L[ℝ] (Fin m → ℝ) × (Y × ℝ) :=
  (0 : (Fin m → ℝ) × (Y × ℝ) →L[ℝ] (Fin m → ℝ)).prod
    ((0 : (Fin m → ℝ) × (Y × ℝ) →L[ℝ] Y).prod
      ((κ • ∑ i, g0 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ _)))

theorem Λa_apply (g0 : Fin m → ℝ) (p : (Fin m → ℝ) × (Y × ℝ)) :
    Λa κ g0 p = (0, (0, κ * ∑ i, p.1 i * g0 i)) := by
  simp [Λa, Finset.mul_sum, mul_comm]

theorem auxA_zero_eq (y : Y) (τ : ℝ) :
    TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 0
      = fun p => Λa κ (g (0, y)) p + (0, (q (0, y), 0)) := by
  funext p
  rw [Λa_apply]
  simp [TwoScale.auxField, Pa, Qa, Pf, Qf]

theorem auxA_one_eq (y : Y) (τ : ℝ) :
    TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 1
      = (fun v => (g (v, y), (q (v, y), κ * ∑ i, v i * g (v, y) i))) ∘ Prod.fst := by
  funext p
  simp [TwoScale.auxField, Pa, Qa, Pf, Qf]

/-- **The bracket `[A_1, A_0](0) = κ |g(0, y)|² ∂_τ̃`.** -/
theorem lieBracket_auxA (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (y : Y) (τ : ℝ) :
    lieBracket ℝ (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 1)
        (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 0) (0, 0)
      = (0, (0, κ * ∑ i, g (0, y) i * g (0, y) i)) := by
  set f1 : (Fin m → ℝ) → (Fin m → ℝ) × (Y × ℝ) :=
    fun v => (g (v, y), (q (v, y), κ * ∑ i, v i * g (v, y) i)) with hf1
  have hf1d : Differentiable ℝ f1 := by
    have hc : ContDiff ℝ ∞ fun v : Fin m → ℝ => (v, y) := contDiff_id.prodMk contDiff_const
    have : ContDiff ℝ ∞ f1 := by
      refine (hg.comp hc).prodMk ((hq.comp hc).prodMk (contDiff_const.mul
        (ContDiff.sum fun i _ => ?_)))
      exact (contDiff_pi.mp contDiff_id i).mul (contDiff_pi.mp (hg.comp hc) i)
    exact this.differentiable (by simp)
  have hA1 : ∀ p : (Fin m → ℝ) × (Y × ℝ), fderiv ℝ (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 1) p
      = (fderiv ℝ f1 p.1).comp (ContinuousLinearMap.fst ℝ _ _) := by
    intro p
    rw [auxA_one_eq]
    exact ((hf1d p.1).hasFDerivAt.comp p (hasFDerivAt_fst)).fderiv
  have hA0 : ∀ p : (Fin m → ℝ) × (Y × ℝ),
      fderiv ℝ (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 0) p = Λa κ (g (0, y)) := by
    intro p
    rw [auxA_zero_eq]
    exact ((Λa (Y := Y) κ (g (0, y))).hasFDerivAt.add_const _).fderiv
  rw [lieBracket_eq]
  beta_reduce
  rw [hA1, hA0]
  have e1 : TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 0 (0, 0) = (0, (q (0, y), 0)) := by
    rw [auxA_zero_eq]; simp [Λa_apply]
  have e2 : TwoScale.auxField (Pa g) (Qa g q κ) (y, τ) 1 (0, 0)
      = (g (0, y), (q (0, y), 0)) := by
    rw [auxA_one_eq]; simp [hf1]
  rw [e1, e2, Λa_apply]
  simp

variable {κ}

theorem sum_mul_self_ne_zero {g0 : Fin m → ℝ} (hg0 : g0 ≠ 0) : ∑ i, g0 i * g0 i ≠ 0 := by
  intro hs
  apply hg0
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (g0 j))).mp hs i
    (Finset.mem_univ _)
  simpa using this

/-- **`∂_τ̃` is vertical** when `g(0, y) ≠ 0`. -/
theorem mem_lieEval_auxA_tau (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (hκ : κ ≠ 0) (y : Y)
    (τ : ℝ) (hg0 : g (0, y) ≠ 0) :
    ((0 : Fin m → ℝ), ((0 : Y), (1 : ℝ)))
      ∈ lieEval (TwoScale.auxField (Pa g) (Qa g q κ) (y, τ)) (0, 0) := by
  have hbr := (LieSpan.bracket (LieSpan.gen (B := TwoScale.auxField (Pa g) (Qa g q κ) (y, τ)) 1)
    (LieSpan.gen 0)).mem_lieEval (0, 0)
  rw [lieBracket_auxA κ hg hq y τ] at hbr
  have hne : κ * ∑ i, g (0, y) i * g (0, y) i ≠ 0 := mul_ne_zero hκ (sum_mul_self_ne_zero hg0)
  have := Submodule.smul_mem _ (κ * ∑ i, g (0, y) i * g (0, y) i)⁻¹ hbr
  convert this using 1
  simp only [Prod.smul_mk, smul_zero, smul_eq_mul]
  rw [inv_mul_cancel₀ hne]

/-- **The vertical space of the augmented system is `E × ℝ`.** -/
theorem vertSp_auxA (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (hκ : κ ≠ 0) (y : Y) (τ : ℝ)
    (hg0 : g (0, y) ≠ 0) :
    TwoScale.vertSp (Pa g) (Qa g q κ) 0 (y, τ)
      = (TwoScale.vertSp (Pf g) (Qf q) 0 y).prod ⊤ := by
  ext ⟨η, s⟩
  simp only [TwoScale.vertSp, Submodule.mem_comap, LinearMap.coe_inr, Submodule.mem_prod,
    Submodule.mem_top, and_true]
  constructor
  · intro hη
    rw [← map_lieEval_auxA κ hg hq y τ]
    exact ⟨_, hη, by simp [πa_apply]⟩
  · intro hη
    rw [← map_lieEval_auxA κ hg hq y τ] at hη
    obtain ⟨z, hz, hz'⟩ := hη
    have h1 : z.1 = 0 := congrArg Prod.fst hz'
    have h2 : z.2.1 = η := congrArg Prod.snd hz'
    have hτ := mem_lieEval_auxA_tau hg hq hκ y τ hg0
    have := Submodule.add_mem _ hz (Submodule.smul_mem _ (s - z.2.2) hτ)
    convert this using 1
    ext <;> simp [h1, h2]

end aug

/-! ### The fields `T_j` with `∂_τ̃` -/

section tf

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {J : Type*} (Tf : J → Y → Y)

/-- The fields `(T_j, 0)` and `∂_τ̃`. -/
def TfA : Option J → Y × ℝ → Y × ℝ
  | none => fun _ => (0, 1)
  | some j => fun p => (Tf j p.1, 0)

theorem contDiff_TfA {Tf : J → Y → Y} (hT : ∀ j, ContDiff ℝ ∞ (Tf j)) (k : Option J) :
    ContDiff ℝ ∞ (TfA Tf k) := by
  cases k with
  | none => exact contDiff_const
  | some j => exact ((hT j).comp contDiff_fst).prodMk contDiff_const

/-- **`∂_τ̃` adds one dimension.** -/
theorem lieDim_TfA {Tf : J → Y → Y} (hT : ∀ j, ContDiff ℝ ∞ (Tf j)) (y : Y) (τ : ℝ) :
    lieDim Tf y + 1 ≤ lieDim (TfA Tf) (y, τ) := by
  set W := lieEval (TfA Tf) (y, τ)
  set T' : Option J → Y → Y := fun k => Option.elim k 0 Tf with hT'
  have hT'c : ∀ k, ContDiff ℝ ∞ (T' k) := fun k => by
    cases k with
    | none => exact contDiff_const
    | some j => exact hT j
  have hmap := map_lieEval_of_related (ContinuousLinearMap.fst ℝ Y ℝ) 0 (B := TfA Tf) (B' := T')
    (contDiff_TfA hT) hT'c (fun k p => by cases k <;> simp [TfA, T']) (y, τ)
  simp only [ContinuousLinearMap.coe_fst', add_zero] at hmap
  have hle : lieEval Tf y ≤ W.map (LinearMap.fst ℝ Y ℝ) := by
    have : W.map (LinearMap.fst ℝ Y ℝ) = lieEval T' y := hmap
    rw [this]
    exact lieEval_mono (fun j => LieSpan.gen (B := T') (some j)) y
  have hτ : ((0 : Y), (1 : ℝ)) ∈ W := (LieSpan.gen (B := TfA Tf) none).mem_lieEval (y, τ)
  set f : W →ₗ[ℝ] Y := (LinearMap.fst ℝ Y ℝ).comp W.subtype with hf
  have hrange : LinearMap.range f = W.map (LinearMap.fst ℝ Y ℝ) := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hker : 1 ≤ finrank ℝ (LinearMap.ker f) := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have hmem : (⟨((0 : Y), (1 : ℝ)), hτ⟩ : W) ∈ LinearMap.ker f := by
      simp [hf]
    rw [h0, Submodule.mem_bot] at hmem
    have := congrArg (fun z : W => (z : Y × ℝ).2) hmem
    simp at this
  have h1 : lieDim Tf y ≤ finrank ℝ (LinearMap.range f) := by
    rw [hrange]; exact Submodule.finrank_mono hle
  unfold lieDim at h1
  show finrank ℝ (lieEval Tf y) + 1 ≤ finrank ℝ W
  omega

end tf

end PolyBias

end ConservationLaws
