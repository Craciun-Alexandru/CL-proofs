/-
Adding new neurons to a homogeneous layer: small weights, first order in the coupling and the end
of the proof of Proposition `app-m-prop:main` (Appendix D).

Let `𝔞` be a feature system of width `n` and `r ≥ 2`. The network with one neuron
`o ⟨w, a(x)⟩^r` has the parameters `θ = (θ', w, o)` indexed by `(ι ⊕ Fin 1 × Fin n) ⊕ Fin 1`, and
its coefficient fields `X = coeffFam N (𝔞.layer r 1).readout`. The network with `m` further
neurons, `∑_{i ≤ m} o_i ⟨w_i, a(x)⟩^r`, has the parameters indexed by
`(ι ⊕ Fin (m+1) × Fin n) ⊕ Fin (m+1)`; neuron `0` is the old one.

* **Small weights.** In the coordinates `w_i = ε v_i`, `o_i = ε^{2-r} κ_i` (`i ≥ 1`) the network
  is `G_ε = o u^r + ε² ∑_i κ_i ⟨v_i, a⟩^r`, and its coefficient fields are, in these coordinates,
  the fields `W_ε` (`newField`): on the old coordinates `∇(o u^r) + ε² ∑_i κ_i ∇_{θ'}⟨v_i,a⟩^r`,
  on `v_i` the field `κ_i ∇_{v_i}⟨v_i, a⟩^r`, on `κ_i` the field `ε^{2r-2} ⟨v_i, a⟩^r`
  (`map_newField`). They are polynomial in `ε`; at `ε = 0` they are the fields
  `(X(θ), (κ_i ∇_{v_i}⟨v_i, a⟩^r)_i, 0)` of equation `app-m-eq:limit`.
* **The `κ_i` do not move.** On the slice `κ_i = κ t_i` the fields of `app-m-eq:limit` are the
  coupled fields `(X(θ), κ L_y ψ(θ))` of `ConservationLaws.LiftTL.coupled`, where `ψ(θ)` is the
  form `⟨·, a(x)⟩^r` (coefficient `j` in `δ`, `FeatSys.formLift`) and
  `L_y φ = (t_i ∇φ(y_i))_i` (`formGradField`).
* **First order in the coupling** (`app-m-eq:first`) with the forms `φ_j` of
  `ConservationLaws.Unified.formPhi`, whose fields `y ↦ L_y φ_j` have rank `m n`, gives
  `exists_add_le_lieDim_layer_succ`: the `m` new neurons add `m n` to the rank, provided every
  vertical vector `(0, φ)` is near `θ₀` a smooth combination of elements of the Lie algebra of
  the translation lift `(X(θ), ψ(θ))` (the hypothesis `hspan`).
-/
import ConservationLaws.Unified.Forms
import ConservationLaws.Unified.FeatSys
import ConservationLaws.Lift.Coupling

set_option linter.unusedSectionVars false

namespace ConservationLaws.Unified

open MvPolynomial Finset LiftTL
open scoped ContDiff Topology

/-! ### Evaluating power series at a parameter -/

/-- Evaluation at the parameter `q`: a polynomial in `δ` with real coefficients. -/
noncomputable def PS.evalAt {σ : Type*} (q : σ → ℝ) : PS σ →+* Polynomial ℝ :=
  Polynomial.mapRingHom (eval q)

namespace PS

variable {σ τ : Type*}

theorem eval_coeff (q : σ → ℝ) (g : PS σ) (j : ℕ) : eval q (g.coeff j) = (evalAt q g).coeff j := by
  simp [evalAt, Polynomial.coeff_map]

@[simp] theorem evalAt_var (q : σ → ℝ) (i : σ) : evalAt q (PS.var i) = Polynomial.C (q i) := by
  simp [evalAt, PS.var]

@[simp] theorem evalAt_lift (q : τ → ℝ) (e : σ → τ) (g : PS σ) :
    evalAt q (PS.lift e g) = evalAt (q ∘ e) g := by
  simp only [evalAt, PS.lift, Polynomial.coe_mapRingHom, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => by
    change eval q (rename e p) = _
    rw [eval_rename]

end PS

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] {n : ℕ}

/-- The network with a homogeneous layer of width `M` and one linear output, evaluated at `q`:
`∑_i o_i (∑_k w_{i,k} a_{x,k}(θ'))^r`. -/
theorem evalAt_readout_layer (𝔞 : FeatSys ι 𝒳 n) (r M : ℕ) (x : 𝒳)
    (q : (ι ⊕ Fin M × Fin n) ⊕ Fin M → ℝ) :
    PS.evalAt q ((𝔞.layer r M).readout x)
      = ∑ i, Polynomial.C (q (Sum.inr i)) * (∑ k, Polynomial.C (q (Sum.inl (Sum.inr (i, k))))
          * PS.evalAt (fun t => q (Sum.inl (Sum.inl t))) (𝔞.a x k)) ^ r := by
  simp only [readout, layer, pre, map_sum, map_mul, map_pow, PS.evalAt_var, PS.evalAt_lift]
  rfl

/-- **The forms `ψ_{x,j}(θ)`**: the coefficient of `δ^j` of the form `⟨·, a(x)⟩^r`, at the
parameter `θ = (θ', w, o)` of the network with one neuron. -/
noncomputable def formLift (𝔞 : FeatSys ι 𝒳 n) (r N : ℕ) :
    𝒳 × Fin N → ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) → Forms r n :=
  fun k θ s => (Nat.multinomial univ (s : Fin n → ℕ) : ℝ) *
    eval (fun t => θ (Sum.inl (Sum.inl t))) ((∏ k', 𝔞.a k.1 k' ^ (s : Fin n → ℕ) k').coeff k.2)

theorem formLift_apply (𝔞 : FeatSys ι 𝒳 n) (r N : ℕ) (k : 𝒳 × Fin N)
    (θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) (s : FormIdx r n) :
    𝔞.formLift r N k θ s = (Nat.multinomial univ (s : Fin n → ℕ) : ℝ) *
      (∏ k', PS.evalAt (fun t => θ (Sum.inl (Sum.inl t))) (𝔞.a k.1 k') ^ (s : Fin n → ℕ) k').coeff
        k.2 := by
  simp only [formLift, PS.eval_coeff, map_prod, map_pow]

/-- The coefficient `δ^0` of `ψ_x` is the power `⟨·, a_x(θ')⟩^r` of the constant terms. -/
theorem formLift_zero (𝔞 : FeatSys ι 𝒳 n) (r N : ℕ) (x : 𝒳) (hN : 0 < N)
    (θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) :
    𝔞.formLift r N (x, ⟨0, hN⟩) θ
      = powerForm fun k => eval (fun t => θ (Sum.inl (Sum.inl t))) ((𝔞.a x k).coeff 0) := by
  funext s
  simp only [formLift, powerForm, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
    Polynomial.eval_pow, map_prod, map_pow]

theorem contDiff_formLift (𝔞 : FeatSys ι 𝒳 n) (r N : ℕ) (k : 𝒳 × Fin N) :
    ContDiff ℝ ∞ (𝔞.formLift r N k) := by
  refine contDiff_pi.mpr fun s => contDiff_const.mul ((contDiff_eval _).comp ?_)
  exact contDiff_pi.mpr fun t => contDiff_apply ℝ (fun _ => ℝ) _

end FeatSys

/-- **The multinomial theorem for the form `⟨·, α⟩^r`** with coefficients in `ℝ[δ]`: the
coefficient of `δ^j` of `⟨v, α⟩^r` is the value at `v` of the form with the coefficients
`multinomial(s) [δ^j] α^s`. -/
theorem coeff_sum_C_mul_pow {r n : ℕ} (α : Fin n → Polynomial ℝ) (v : Fin n → ℝ) (j : ℕ) :
    ((∑ k, Polynomial.C (v k) * α k) ^ r).coeff j
      = formEval (r := r) (fun s => (Nat.multinomial univ (s : Fin n → ℕ) : ℝ) *
          (∏ k, α k ^ (s : Fin n → ℕ) k).coeff j) v := by
  rw [formEval_eq, sum_pow_eq_sum_piAntidiag univ _ r, Polynomial.finsetSum_coeff,
    ← Finset.sum_coe_sort (piAntidiag univ r)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∏ k, (Polynomial.C (v k) * α k) ^ (s : Fin n → ℕ) k
      = Polynomial.C (∏ k, v k ^ (s : Fin n → ℕ) k) * ∏ k, α k ^ (s : Fin n → ℕ) k := by
    rw [map_prod]
    simp only [mul_pow, prod_mul_distrib, map_pow]
  rw [e, ← mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, Polynomial.coeff_C_mul]
  ring

/-! ### Linear algebra on `S → ℝ` -/

section linear

variable {S T : Type*} [Fintype S] [Fintype T]

/-- The restriction `p ↦ p ∘ f`, as a continuous linear map. -/
noncomputable def restrictL (f : T → S) : (S → ℝ) →L[ℝ] (T → ℝ) :=
  ContinuousLinearMap.pi fun τ => ContinuousLinearMap.proj (f τ)

@[simp] theorem restrictL_apply (f : T → S) (p : S → ℝ) (τ : T) : restrictL f p τ = p (f τ) :=
  rfl

/-- The diagonal map `p ↦ (s_σ p_σ)_σ`, invertible if no `s_σ` vanishes. -/
noncomputable def diagEquiv (s : S → ℝ) (hs : ∀ σ, s σ ≠ 0) : (S → ℝ) ≃L[ℝ] (S → ℝ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.pi fun σ => s σ • ContinuousLinearMap.proj σ)
    (ContinuousLinearMap.pi fun σ => (s σ)⁻¹ • ContinuousLinearMap.proj σ)
    (ContinuousLinearMap.ext fun p => funext fun σ => by simp [hs σ])
    (ContinuousLinearMap.ext fun p => funext fun σ => by simp [hs σ])

theorem diagEquiv_apply (s : S → ℝ) (hs : ∀ σ, s σ ≠ 0) (p : S → ℝ) (σ : S) :
    diagEquiv s hs p σ = s σ * p σ := rfl

variable [DecidableEq S]

/-- The partial derivatives of a polynomial function are the evaluated partial derivatives. -/
theorem eval_pderiv_eq_fderiv (P : MvPolynomial S ℝ) (q : S → ℝ) (σ : S) :
    eval q (pderiv σ P) = fderiv ℝ (fun y => eval y P) q (Pi.single σ 1) := by
  rw [fderiv_eval, evalFDeriv_apply]
  simp [Pi.single_apply]

/-- The partial derivative of `p ↦ f((s_σ p_σ)_σ)`. -/
theorem fderiv_comp_diag {f : (S → ℝ) → ℝ} (hf : Differentiable ℝ f) (s p : S → ℝ) (σ : S) :
    fderiv ℝ (fun p => f fun τ => s τ * p τ) p (Pi.single σ 1)
      = s σ * fderiv ℝ f (fun τ => s τ * p τ) (Pi.single σ 1) := by
  let D : (S → ℝ) →L[ℝ] (S → ℝ) :=
    ContinuousLinearMap.pi fun τ => s τ • ContinuousLinearMap.proj τ
  have hD : ∀ p, D p = fun τ => s τ * p τ := fun p => rfl
  have h : HasFDerivAt (fun p => f (D p)) ((fderiv ℝ f (D p)).comp D) p :=
    (hf (D p)).hasFDerivAt.comp p D.hasFDerivAt
  have hDe : D (Pi.single σ 1) = s σ • Pi.single σ 1 := by
    funext τ
    simp only [hD, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hτ
    · subst hτ; rfl
    · simp
  simp only [hD] at h
  rw [h.fderiv, ContinuousLinearMap.comp_apply, hDe, map_smul, smul_eq_mul]

end linear

/-- A linear map which is injective and relates two families of fields does not decrease the
rank. -/
theorem lieDim_le_of_related_injective {E E' I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (π : E →L[ℝ] E')
    (hπ : Function.Injective π) (c : E') {B : I → E → E} {B' : I → E' → E'}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hB' : ∀ k, ContDiff ℝ ∞ (B' k))
    (h : ∀ k p, π (B k p) = B' k (π p + c)) (p : E) :
    lieDim B p ≤ lieDim B' (π p + c) := by
  unfold lieDim
  rw [← map_lieEval_of_related π c hB hB' h p]
  have hinj : Function.Injective ((π : E →L[ℝ] E') : E →ₗ[ℝ] E') := hπ
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).le

/-! ### The coordinates of the network with `m` new neurons -/

section coords

variable {ι : Type*} {n m : ℕ}

/-- The old coordinates among the new ones: `θ'`, the incoming weights `w_0` and the output weight
`o_0` of neuron `0`. -/
def oldIdx : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)
  | Sum.inl (Sum.inl t) => Sum.inl (Sum.inl t)
  | Sum.inl (Sum.inr (_, k)) => Sum.inl (Sum.inr (0, k))
  | Sum.inr _ => Sum.inr 0

/-- The incoming weights `w_{i+1}` of the new neuron `i + 1`. -/
def vIdx (i : Fin m) (k : Fin n) : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) :=
  Sum.inl (Sum.inr (i.succ, k))

theorem oldIdx_injective : Function.Injective (oldIdx (ι := ι) (n := n) (m := m)) := by
  rintro ((t | ⟨i, k⟩) | i) ((t' | ⟨i', k'⟩) | i') h <;>
    simp only [oldIdx, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [Subsingleton.elim i i', h.2]
  · rw [Subsingleton.elim i i']

theorem oldIdx_ne_vIdx (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) (i : Fin m) (k : Fin n) :
    oldIdx τ ≠ vIdx i k := by
  rcases τ with (t | ⟨i', k'⟩) | i' <;> simp [oldIdx, vIdx, (Fin.succ_ne_zero i).symm]

theorem oldIdx_ne_inr_succ (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) (i : Fin m) :
    oldIdx τ ≠ Sum.inr i.succ := by
  rcases τ with (t | ⟨i', k'⟩) | i' <;> simp [oldIdx, (Fin.succ_ne_zero i).symm]

variable (r : ℕ)

/-- The exponent of `ε` in the coordinate change `w_i = ε v_i`, `o_i = ε^{2-r} κ_i` (`i ≥ 1`). -/
def scaleExp : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℤ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr (i, _)) => Fin.cases 0 (fun _ => 1) i
  | Sum.inr i => Fin.cases 0 (fun _ => 2 - r) i

/-- The exponent of `ε` in the field `W_ε`: `2` on the old coordinates, `0` on the `v_i` and
`2r - 2` on the `κ_i`. -/
def fieldExp : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℕ
  | Sum.inl (Sum.inl _) => 2
  | Sum.inl (Sum.inr (i, _)) => Fin.cases 2 (fun _ => 0) i
  | Sum.inr i => Fin.cases 2 (fun _ => 2 * r - 2) i

theorem two_mul_scaleExp_add_fieldExp (hr : 1 ≤ r) (σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)) :
    2 * scaleExp r σ + fieldExp r σ = 2 := by
  rcases σ with (t | ⟨i, k⟩) | i
  · rfl
  · cases i using Fin.cases <;> simp [scaleExp, fieldExp]
  · cases i using Fin.cases
    · simp [scaleExp, fieldExp]
    · simp only [scaleExp, fieldExp, Fin.cases_succ]
      omega

theorem scaleExp_eq_zero_or (σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)) :
    scaleExp r σ = 0 ∨ ∀ τ, oldIdx τ ≠ σ := by
  rcases σ with (t | ⟨i, k⟩) | i
  · exact Or.inl rfl
  · cases i using Fin.cases
    · exact Or.inl rfl
    · exact Or.inr fun τ => oldIdx_ne_vIdx τ _ k
  · cases i using Fin.cases
    · exact Or.inl rfl
    · exact Or.inr fun τ => oldIdx_ne_inr_succ τ _

theorem fieldExp_oldIdx (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) :
    fieldExp (m := m) r (oldIdx τ) = 2 := by
  rcases τ with (t | ⟨i, k⟩) | i <;> rfl

/-- The scaling factors `ε^{scaleExp}` (all equal to `1` for `ε = 0`). -/
noncomputable def scale (ε : ℝ) (σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)) : ℝ :=
  if ε = 0 then 1 else ε ^ scaleExp r σ

theorem scale_ne_zero (ε : ℝ) (σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)) :
    scale r ε σ ≠ 0 := by
  unfold scale
  split_ifs with h
  · exact one_ne_zero
  · exact zpow_ne_zero _ h

end coords

/-! ### Small weights -/

namespace FeatSys

section small

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (𝔞 : FeatSys ι 𝒳 n) (r m N : ℕ)

/-- The coefficient `c_{x,j}` of `δ^j` of the network with one neuron. -/
noncomputable def oldCoeff (k : 𝒳 × Fin N) (θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) : ℝ :=
  eval θ (((𝔞.layer r 1).readout k.1).coeff k.2)

/-- The coefficient of `δ^j` of the network with `m` new neurons. -/
noncomputable def newCoeff (k : 𝒳 × Fin N) (q : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    ℝ :=
  eval q (((𝔞.layer r (m + 1)).readout k.1).coeff k.2)

/-- The old network `o u^r`, as a function of the new coordinates. -/
noncomputable def oldPart (k : 𝒳 × Fin N) (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    ℝ :=
  𝔞.oldCoeff r N k (restrictL oldIdx p)

/-- The new neurons `∑_i κ_i ⟨v_i, a⟩^r` (coefficient of `δ^j`). -/
noncomputable def newPart (k : 𝒳 × Fin N) (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    ℝ :=
  ∑ i : Fin m, p (Sum.inr i.succ) *
    formEval (𝔞.formLift r N k (restrictL oldIdx p)) (restrictL (vIdx i) p)

/-- **The coefficient fields of the network with `m` new neurons in the coordinates
`w_i = ε v_i`, `o_i = ε^{2-r} κ_i`**: `W_ε = ∇A + ε^{fieldExp} ∇B`, where `A` is the old network
and `B = ∑_i κ_i ⟨v_i, a⟩^r`. -/
noncomputable def newField (ε : ℝ) (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ :=
  fun σ => fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1)
    + ε ^ fieldExp r σ * fderiv ℝ (𝔞.newPart r m N k) p (Pi.single σ 1)

theorem formEval_formLift (k : 𝒳 × Fin N) (θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ)
    (v : Fin n → ℝ) :
    formEval (𝔞.formLift r N k θ) v = ((∑ k', Polynomial.C (v k')
      * PS.evalAt (fun t => θ (Sum.inl (Sum.inl t))) (𝔞.a k.1 k')) ^ r).coeff k.2 := by
  rw [coeff_sum_C_mul_pow]
  congr 1
  funext s
  rw [formLift_apply]

theorem zpow_two_sub_mul_pow {ε : ℝ} (hε : ε ≠ 0) :
    ε ^ ((2 : ℤ) - r) * ε ^ r = ε ^ 2 := by
  rw [← zpow_natCast, ← zpow_add₀ hε]
  norm_num

/-- **Small weights**: in the coordinates `w_i = ε v_i`, `o_i = ε^{2-r} κ_i` the network is
`G_ε = o u^r + ε² ∑_i κ_i ⟨v_i, a⟩^r`. -/
theorem newCoeff_scale {ε : ℝ} (hε : ε ≠ 0) (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    𝔞.newCoeff r m N k (fun σ => ε ^ scaleExp r σ * p σ)
      = 𝔞.oldPart r m N k p + ε ^ 2 * 𝔞.newPart r m N k p := by
  rw [newCoeff, PS.eval_coeff, evalAt_readout_layer, Fin.sum_univ_succ, oldPart, oldCoeff,
    PS.eval_coeff, evalAt_readout_layer, Fin.sum_univ_one, newPart, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, Finset.mul_sum]
  simp only [formEval_formLift, scaleExp, Fin.cases_zero, Fin.cases_succ, zpow_zero, one_mul,
    zpow_one, restrictL_apply, oldIdx, vIdx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ (c : ℝ) (v : Fin n → ℝ) (α : Fin n → Polynomial ℝ),
      Polynomial.C (ε ^ ((2 : ℤ) - r) * c) * (∑ k', Polynomial.C (ε * v k') * α k') ^ r
        = Polynomial.C (ε ^ 2 * c) * (∑ k', Polynomial.C (v k') * α k') ^ r := by
    intro c v α
    have : ∑ k', Polynomial.C (ε * v k') * α k'
        = Polynomial.C ε * ∑ k', Polynomial.C (v k') * α k' := by
      rw [Finset.mul_sum]
      simp only [Polynomial.C_mul, mul_assoc]
    rw [this, mul_pow, ← mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_mul]
    congr 2
    rw [mul_right_comm, zpow_two_sub_mul_pow r hε]
  rw [e, Polynomial.coeff_C_mul]
  ring

/-! ### Derivatives -/

theorem contDiff_oldCoeff (k : 𝒳 × Fin N) : ContDiff ℝ ∞ (𝔞.oldCoeff r N k) :=
  contDiff_eval _

theorem contDiff_newCoeff (k : 𝒳 × Fin N) : ContDiff ℝ ∞ (𝔞.newCoeff r m N k) :=
  contDiff_eval _

theorem contDiff_oldPart (k : 𝒳 × Fin N) : ContDiff ℝ ∞ (𝔞.oldPart r m N k) :=
  (contDiff_eval _).comp (restrictL (oldIdx (ι := ι) (n := n) (m := m))).contDiff

/-- The function `(θ, y) ↦ ψ(θ)(y)`. -/
theorem contDiff_formEval_formLift (k : 𝒳 × Fin N) :
    ContDiff ℝ ∞ fun z : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin n → ℝ) =>
      formEval (𝔞.formLift r N k z.1) z.2 :=
  contDiff_formEval_comp ((𝔞.contDiff_formLift r N k).comp contDiff_fst) contDiff_snd

theorem contDiff_newPart (k : 𝒳 × Fin N) : ContDiff ℝ ∞ (𝔞.newPart r m N k) := by
  refine ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) _).mul ?_
  exact contDiff_formEval_comp ((𝔞.contDiff_formLift r N k).comp
    (restrictL (oldIdx (ι := ι) (n := n) (m := m))).contDiff)
    (restrictL (vIdx (ι := ι) (n := n) i)).contDiff

/-- The coefficient fields are the gradients of the coefficients. -/
theorem coeffFam_eq_fderiv {σ : Type*} [Fintype σ] [DecidableEq σ] (g : 𝒳 → PS σ)
    (k : 𝒳 × Fin N) (q : σ → ℝ) (τ : σ) :
    coeffFam N g k q τ = fderiv ℝ (fun y => eval y ((g k.1).coeff k.2)) q (Pi.single τ 1) := by
  rw [coeffFam, polyEval_apply, gradCoeff, eval_pderiv_eq_fderiv]

theorem fderiv_oldPart (k : 𝒳 × Fin N) (p v : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    fderiv ℝ (𝔞.oldPart r m N k) p v
      = fderiv ℝ (𝔞.oldCoeff r N k) (restrictL oldIdx p) (restrictL oldIdx v) := by
  have h : HasFDerivAt (𝔞.oldPart r m N k)
      ((fderiv ℝ (𝔞.oldCoeff r N k) (restrictL oldIdx p)).comp (restrictL oldIdx)) p :=
    ((𝔞.contDiff_oldCoeff r N k).differentiable_top _).hasFDerivAt.comp p
      (restrictL oldIdx).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem fderiv_oldPart_oldIdx (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) :
    fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single (oldIdx τ) 1)
      = coeffFam N (𝔞.layer r 1).readout k (restrictL oldIdx p) τ := by
  rw [fderiv_oldPart, coeffFam_eq_fderiv]
  congr 1
  funext τ'
  simp only [restrictL_apply, Pi.single_apply, oldIdx_injective.eq_iff]

theorem fderiv_oldPart_of_forall_ne (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) {σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1)}
    (hσ : ∀ τ, oldIdx τ ≠ σ) :
    fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1) = 0 := by
  rw [fderiv_oldPart]
  have : restrictL oldIdx (Pi.single σ (1 : ℝ)) = 0 := by
    funext τ
    simp [hσ τ]
  rw [this, map_zero]

/-- The partial derivative of `(θ, y) ↦ ψ(θ)(y)` in `y` is the gradient of the form. -/
theorem fderiv_formEval_formLift_inr (k : 𝒳 × Fin N)
    (z : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin n → ℝ)) (k' : Fin n) :
    fderiv ℝ (fun z : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin n → ℝ) =>
        formEval (𝔞.formLift r N k z.1) z.2) z (0, Pi.single k' 1)
      = formGrad (𝔞.formLift r N k z.1) z.2 k' := by
  have hd := (𝔞.contDiff_formEval_formLift r N k).differentiable_top z
  have h := hd.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have h1 : fderiv ℝ (formEval (𝔞.formLift r N k z.1)) z.2 = _ := h.fderiv
  have h2 := fderiv_formEval_apply (𝔞.formLift r N k z.1) z.2 (Pi.single k' 1)
  rw [h1] at h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h2
  rw [h2]
  simp [Pi.single_apply]

/-- The partial derivative of `B = ∑_i κ_i ⟨v_i, a⟩^r` in `v_{i,k}` is `κ_i ∂_k ⟨v_i, a⟩^r`. -/
theorem fderiv_newPart_vIdx (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) (i : Fin m) (k' : Fin n) :
    fderiv ℝ (𝔞.newPart r m N k) p (Pi.single (vIdx i k') 1)
      = p (Sum.inr i.succ) *
          formGrad (𝔞.formLift r N k (restrictL oldIdx p)) (restrictL (vIdx i) p) k' := by
  set G := fun z : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin n → ℝ) =>
    formEval (𝔞.formLift r N k z.1) z.2
  have hG := 𝔞.contDiff_formEval_formLift r N k
  let Φ : Fin m → ((ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) →L[ℝ]
      ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin n → ℝ) :=
    fun i => (restrictL oldIdx).prod (restrictL (vIdx i))
  let a : Fin m → ((ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.proj (Sum.inr i.succ)
  have hB : 𝔞.newPart r m N k = fun p => ∑ i, a i p * G (Φ i p) := rfl
  have h : HasFDerivAt (𝔞.newPart r m N k)
      (∑ i, (a i p • (fderiv ℝ G (Φ i p)).comp (Φ i) + G (Φ i p) • a i)) p := by
    rw [hB]
    exact HasFDerivAt.fun_sum fun i _ =>
      (a i).hasFDerivAt.mul ((hG.differentiable_top _).hasFDerivAt.comp p (Φ i).hasFDerivAt)
  rw [h.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  have ha : ∀ i', a i' (Pi.single (vIdx i k') 1) = 0 := fun i' => by
    simp [a, vIdx]
  have hΦ : ∀ i', Φ i' (Pi.single (vIdx i k') 1)
      = (0, if i' = i then Pi.single k' 1 else 0) := by
    intro i'
    refine Prod.ext ?_ ?_
    · funext τ
      simp [Φ, oldIdx_ne_vIdx τ i k']
    · funext k''
      by_cases hi : i' = i
      · subst hi
        simp [Φ, vIdx, Pi.single_apply]
      · simp [Φ, vIdx, hi]
  simp only [ha, hΦ, mul_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, fderiv_formEval_formLift_inr]
    rfl
  · intro i' _ hi'
    rw [ite_eq_right hi', Prod.mk_zero_zero, map_zero, mul_zero]
  · simp

/-! ### The fields `W_ε` -/

theorem contDiff_newField (k : 𝒳 × Fin N) :
    ContDiff ℝ ∞ fun q : ℝ × ((ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) =>
      𝔞.newField r m N q.1 k q.2 := by
  refine contDiff_pi.mpr fun σ => ?_
  have hA : ContDiff ℝ ∞ fun p => fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1) :=
    ((𝔞.contDiff_oldPart r m N k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hB : ContDiff ℝ ∞ fun p => fderiv ℝ (𝔞.newPart r m N k) p (Pi.single σ 1) :=
    ((𝔞.contDiff_newPart r m N k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hA.comp contDiff_snd).add ((contDiff_fst.pow _).mul (hB.comp contDiff_snd))

/-- The coefficient fields of the network with `m` new neurons. -/
theorem contDiff_coeffFam_layer (k : 𝒳 × Fin N) :
    ContDiff ℝ ∞ (coeffFam N (𝔞.layer r (m + 1)).readout k) :=
  contDiff_polyEval _

/-- **Small weights: the fields `W_ε` are the coefficient fields of the network with `m` new
neurons in the coordinates `w_i = ε v_i`, `o_i = ε^{2-r} κ_i`** (`ε ≠ 0`). -/
theorem map_newField (hr : 1 ≤ r) {ε : ℝ} (hε : ε ≠ 0) (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :
    diagEquiv (scale r ε) (scale_ne_zero r ε) (𝔞.newField r m N ε k p)
      = coeffFam N (𝔞.layer r (m + 1)).readout k
          (diagEquiv (scale r ε) (scale_ne_zero r ε) p + 0) := by
  have hs : scale (ι := ι) (n := n) (m := m) r ε = fun σ => ε ^ scaleExp r σ := by
    funext σ
    simp [scale, hε]
  funext σ
  rw [add_zero, diagEquiv_apply, coeffFam_eq_fderiv]
  have hdiag : diagEquiv (scale r ε) (scale_ne_zero r ε) p = fun τ => scale r ε τ * p τ := rfl
  rw [hdiag]
  simp only [hs]
  set s := fun σ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) => ε ^ scaleExp r σ
  have hsσ : s σ ≠ 0 := zpow_ne_zero _ hε
  -- differentiate `G_ε = A + ε² B`
  have hG : (fun p => 𝔞.newCoeff r m N k fun τ => s τ * p τ)
      = fun p => 𝔞.oldPart r m N k p + ε ^ 2 * 𝔞.newPart r m N k p :=
    funext fun p => 𝔞.newCoeff_scale r m N hε k p
  have hchain := fderiv_comp_diag ((𝔞.contDiff_newCoeff r m N k).differentiable_top) s p σ
  rw [hG] at hchain
  have hdA := (𝔞.contDiff_oldPart r m N k).differentiable_top p
  have hdB := (𝔞.contDiff_newPart r m N k).differentiable_top p
  have hsum : fderiv ℝ (fun p => 𝔞.oldPart r m N k p + ε ^ 2 * 𝔞.newPart r m N k p) p
      (Pi.single σ 1) = fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1)
        + ε ^ 2 * fderiv ℝ (𝔞.newPart r m N k) p (Pi.single σ 1) := by
    rw [fderiv_fun_add hdA (hdB.const_mul _), fderiv_const_mul hdB]
    rfl
  rw [hsum] at hchain
  change s σ * (fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1)
      + ε ^ fieldExp r σ * fderiv ℝ (𝔞.newPart r m N k) p (Pi.single σ 1))
    = fderiv ℝ (𝔞.newCoeff r m N k) (fun τ => s τ * p τ) (Pi.single σ 1)
  set a := fderiv ℝ (𝔞.oldPart r m N k) p (Pi.single σ 1)
  set b := fderiv ℝ (𝔞.newPart r m N k) p (Pi.single σ 1)
  have h2 : s σ ^ 2 * ε ^ fieldExp r σ = ε ^ 2 := by
    simp only [s]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hε, mul_comm]
    have := two_mul_scaleExp_add_fieldExp (ι := ι) (n := n) (m := m) r hr σ
    rw [show ((2 : ℕ) : ℤ) * scaleExp r σ + (fieldExp r σ : ℤ) = 2 by exact_mod_cast this]
    norm_num
  have ha : s σ ^ 2 * a = a := by
    rcases scaleExp_eq_zero_or r σ with h0 | hne
    · simp [s, h0]
    · simp [a, 𝔞.fderiv_oldPart_of_forall_ne r m N k p hne]
  apply mul_left_cancel₀ hsσ
  rw [← hchain]
  linear_combination ha + b * h2

/-! ### The limit `ε = 0`: equation `app-m-eq:limit` -/

theorem newField_zero_oldIdx (k : 𝒳 × Fin N) (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ)
    (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) :
    𝔞.newField r m N 0 k p (oldIdx τ)
      = coeffFam N (𝔞.layer r 1).readout k (restrictL oldIdx p) τ := by
  rw [newField, fieldExp_oldIdx, zero_pow two_ne_zero, zero_mul, add_zero,
    fderiv_oldPart_oldIdx]

theorem newField_zero_vIdx (k : 𝒳 × Fin N) (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ)
    (i : Fin m) (k' : Fin n) :
    𝔞.newField r m N 0 k p (vIdx i k')
      = p (Sum.inr i.succ) *
          formGrad (𝔞.formLift r N k (restrictL oldIdx p)) (restrictL (vIdx i) p) k' := by
  rw [newField, fderiv_oldPart_of_forall_ne _ _ _ _ _ _ fun τ => oldIdx_ne_vIdx τ i k',
    fderiv_newPart_vIdx]
  simp [fieldExp, vIdx]

theorem newField_zero_inr_succ (hr : 2 ≤ r) (k : 𝒳 × Fin N)
    (p : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) (i : Fin m) :
    𝔞.newField r m N 0 k p (Sum.inr i.succ) = 0 := by
  rw [newField, fderiv_oldPart_of_forall_ne _ _ _ _ _ _ fun τ => oldIdx_ne_inr_succ τ i]
  simp only [fieldExp, Fin.cases_succ]
  rw [zero_pow (by omega)]
  ring

end small

end FeatSys

/-! ### The slice `κ_i = κ t_i` -/

section slice

variable {ι : Type*} [Fintype ι] {n m : ℕ}

/-- The components of the embedding `(θ, y) ↦ (θ, v = y, κ = 0)` of the slice. -/
noncomputable def sliceComp : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) →
    (((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) →L[ℝ] ℝ
  | Sum.inl (Sum.inl t) =>
      (ContinuousLinearMap.proj (Sum.inl (Sum.inl t))).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inl (Sum.inr (i, k)) =>
      Fin.cases ((ContinuousLinearMap.proj (Sum.inl (Sum.inr (0, k)))).comp
          (ContinuousLinearMap.fst ℝ _ _))
        (fun i' => ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj i' : (Fin m → Fin n → ℝ) →L[ℝ] (Fin n → ℝ))).comp
          (ContinuousLinearMap.snd ℝ _ _)) i
  | Sum.inr i =>
      Fin.cases ((ContinuousLinearMap.proj (Sum.inr 0)).comp (ContinuousLinearMap.fst ℝ _ _))
        (fun _ => 0) i

/-- The linear part of the embedding of the slice. -/
noncomputable def sliceL :
    (((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) →L[ℝ]
      ((ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi sliceComp

/-- The constant part of the embedding of the slice: `κ_i = κ t_i`. -/
def sliceConst (κ : ℝ) (t : Fin m → ℝ) : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ
  | Sum.inl _ => 0
  | Sum.inr i => Fin.cases 0 (fun i' => κ * t i') i

theorem sliceL_oldIdx (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ))
    (τ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) : sliceL q (oldIdx τ) = q.1 τ := by
  rcases τ with (t | ⟨i, k⟩) | i
  · rfl
  · rw [Subsingleton.elim i 0]; rfl
  · rw [Subsingleton.elim i 0]; rfl

theorem sliceL_vIdx (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ))
    (i : Fin m) (k : Fin n) : sliceL q (vIdx i k) = q.2 i k := rfl

theorem sliceL_inr_succ (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ))
    (i : Fin m) : sliceL q (Sum.inr i.succ) = 0 := rfl

theorem restrictL_oldIdx_slice (κ : ℝ) (t : Fin m → ℝ)
    (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) :
    restrictL oldIdx (sliceL q + sliceConst κ t) = q.1 := by
  funext τ
  rw [restrictL_apply, Pi.add_apply, sliceL_oldIdx]
  rcases τ with (t | ⟨i, k⟩) | i <;> simp [oldIdx, sliceConst]

theorem restrictL_vIdx_slice (κ : ℝ) (t : Fin m → ℝ)
    (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) (i : Fin m) :
    restrictL (vIdx i) (sliceL q + sliceConst κ t) = q.2 i := by
  funext k
  rw [restrictL_apply, Pi.add_apply, sliceL_vIdx]
  simp [vIdx, sliceConst]

theorem slice_inr_succ (κ : ℝ) (t : Fin m → ℝ)
    (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) (i : Fin m) :
    (sliceL q + sliceConst κ t : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ) (Sum.inr i.succ)
      = κ * t i := by
  rw [Pi.add_apply, sliceL_inr_succ]
  simp [sliceConst]

theorem sliceL_injective : Function.Injective (sliceL (ι := ι) (n := n) (m := m)) := by
  intro q q' h
  refine Prod.ext (funext fun τ => ?_) (funext fun i => funext fun k => ?_)
  · rw [← sliceL_oldIdx q τ, ← sliceL_oldIdx q' τ, h]
  · rw [← sliceL_vIdx q i k, ← sliceL_vIdx q' i k, h]

end slice

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] {n : ℕ}

/-- **The `κ_i` do not move**: on the slice `κ_i = κ t_i` the limit fields `W_0` of equation
`app-m-eq:limit` are the coupled fields `(X(θ), κ L_y ψ(θ))`, `L_y φ = (t_i ∇φ(y_i))_i`. -/
theorem sliceL_coupled [DecidableEq ι] (𝔞 : FeatSys ι 𝒳 n) {r : ℕ} (hr : 2 ≤ r) (m N : ℕ)
    (κ : ℝ) (t : Fin m → ℝ) (k : 𝒳 × Fin N)
    (q : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × (Fin m → Fin n → ℝ)) :
    sliceL (coupled (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) (formGradField t) κ k q)
      = 𝔞.newField r m N 0 k (sliceL q + sliceConst κ t) := by
  funext σ
  rcases σ with (t' | ⟨i, k'⟩) | i
  · rw [show (Sum.inl (Sum.inl t') : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1))
        = oldIdx (Sum.inl (Sum.inl t')) from rfl, sliceL_oldIdx, newField_zero_oldIdx,
      restrictL_oldIdx_slice]
    simp only [coupled]
  · cases i using Fin.cases with
    | zero =>
      rw [show (Sum.inl (Sum.inr (0, k')) : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1))
          = oldIdx (Sum.inl (Sum.inr ((0 : Fin 1), k'))) from rfl, sliceL_oldIdx,
        newField_zero_oldIdx, restrictL_oldIdx_slice]
      simp only [coupled]
    | succ i =>
      rw [show (Sum.inl (Sum.inr (i.succ, k')) : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1))
          = vIdx i k' from rfl, sliceL_vIdx, newField_zero_vIdx, restrictL_oldIdx_slice,
        restrictL_vIdx_slice, slice_inr_succ]
      simp only [coupled, Pi.smul_apply, formGradField_apply, smul_eq_mul]
      ring
  · cases i using Fin.cases with
    | zero =>
      rw [show (Sum.inr 0 : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1))
          = oldIdx (Sum.inr (0 : Fin 1)) from rfl, sliceL_oldIdx, newField_zero_oldIdx,
        restrictL_oldIdx_slice]
      simp only [coupled]
    | succ i =>
      rw [sliceL_inr_succ (ι := ι) (n := n) (m := m), newField_zero_inr_succ _ _ _ _ hr]

/-- **Proposition `app-m-prop:main`, the step adding `m` neurons** (Appendix D, small weights,
first order in the coupling and the end of the proof). Let `X` be the coefficient fields of the
network `o ⟨w, a(x)⟩^r` with one neuron, `r ≥ 2`, `n ≥ 2`, and let `ψ = 𝔞.formLift r N` be its
forms `⟨·, a(x)⟩^r`. If every vertical vector `(0, φ)` is, near `θ₀` and along `τ = 0`, a
combination with smooth coefficients of elements of the Lie algebra of the translation lift
`(X(θ), ψ(θ))`, then the network with `m` further neurons has, at some parameter, rank at least
`dim ev_{θ₀} Lie{X} + m n`. -/
theorem exists_add_le_lieDim_layer_succ [Nonempty 𝒳] (𝔞 : FeatSys ι 𝒳 n) {r N : ℕ}
    (hN : 0 < N) (hr : 2 ≤ r) (hn : 2 ≤ n) (m : ℕ) (θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ)
    (hspan : ∀ φ : Forms r n, ∃ (M : ℕ)
        (W : Fin M → ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × Forms r n →
          ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) × Forms r n)
        (U : Set ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ))
        (c : Fin M → ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) → ℝ),
      (∀ a, LieSpan (transLift (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N)) (W a)) ∧
        IsOpen U ∧ θ₀ ∈ U ∧ (∀ a, ContDiffOn ℝ ∞ (c a) U) ∧
        ∀ θ ∈ U, ∑ a, c a θ • W a (θ, 0) = (0, φ)) :
    ∃ θ : (ι ⊕ Fin (m + 1) × Fin n) ⊕ Fin (m + 1) → ℝ,
      lieDim (coeffFam N (𝔞.layer r 1).readout) θ₀ + m * n
        ≤ lieDim (coeffFam N (𝔞.layer r (m + 1)).readout) θ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hX : ∀ k, ContDiff ℝ ∞ (coeffFam N (𝔞.layer r 1).readout k) :=
    fun k => contDiff_polyEval _
  have hψ : ∀ k, ContDiff ℝ ∞ (𝔞.formLift r N k) := 𝔞.contDiff_formLift r N
  let t : Fin m → ℝ := fun i => (i : ℝ) + 1
  have ht : Function.Injective t := fun i i' h => by
    have h' : (i : ℝ) = i' := by simpa [t] using h
    exact Fin.ext (by exact_mod_cast h')
  have ht0 : ∀ i, 0 < t i := fun i => by positivity
  let i₀ : Fin n := ⟨0, by omega⟩
  -- first order in the coupling
  obtain ⟨κ, -, h1⟩ := exists_ne_add_le_lieDim_coupled hX hψ (contDiff_formGradField t)
    (formPhi r i₀) θ₀ (fun _ => Pi.single i₀ 1) fun j => hspan (formPhi r i₀ j)
  rw [lieDim_formGradField_formPhi r hr hn ht ht0 i₀] at h1
  -- the coupled fields are the limit fields on the slice
  have h2 := lieDim_le_of_related_injective sliceL sliceL_injective (sliceConst κ t)
    (contDiff_coupled hX hψ (contDiff_formGradField t) κ)
    (contDiff_param (𝔞.contDiff_newField r m N) 0)
    (fun k q => 𝔞.sliceL_coupled hr m N κ t k q) (θ₀, fun _ => Pi.single i₀ 1)
  -- small weights: the limit `ε → 0`
  obtain ⟨ε, -, h3⟩ := exists_ne_le_lieDim_of_limit (𝔞.contDiff_newField r m N)
    (𝔞.contDiff_coeffFam_layer r m N)
    (fun ε => diagEquiv (scale r ε) (scale_ne_zero r ε)) (fun _ => 0)
    (fun ε hε k p => 𝔞.map_newField r m N (by omega) hε k p)
    (sliceL (θ₀, fun _ => Pi.single i₀ 1) + sliceConst κ t)
  exact ⟨_, h1.trans (h2.trans h3)⟩

end FeatSys

end ConservationLaws.Unified
