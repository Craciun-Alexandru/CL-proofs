/-
Moving the constant coefficients of the activations, constructive form of Lemma `app-m-lem:free`.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

`d B θ v` denotes the derivative of the polynomial `B` at `θ` in the direction `v` (`evalFDeriv`).
`𝔞.Free x θ` says that there are directions `v` along which all the balances below the last layer
are stationary, the halves `ρ_t` move with arbitrary prescribed speeds `γ_t`, and the constant
coefficients `a_{x,k}(θ)_0` of the activations move with arbitrary prescribed speeds `α_k`;
`𝔞.Free0 x θ` asks this for `α = 0` only.

* `Free0.layer`: if `Free0 𝔞 x θ` holds, `r ≥ 1`, every row `v_i` of the new weights is linearly
  independent of the vector `a_x(θ)_0` of the constant coefficients, and the pre-activations
  `⟨v_i, a_x(θ)_0⟩` do not vanish, then `Free (𝔞.layer r m) x (θ, v)` holds.
* `Free.readout`: if `Free 𝔞 x θ` holds and the output weights `w` are linearly independent of
  `a_x(θ)_0`, the constant coefficient of the output moves with an arbitrary speed along a
  direction which keeps all the balances of the network with one linear output stationary, which
  moves the constant coefficients of the activations with arbitrary prescribed speeds, and whose
  output weight component is orthogonal to `w`.
-/
import ConservationLaws.Unified.TwoTerms

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

/-- If the vectors `f b` are linearly independent, the linear forms `v ↦ ⟨v, f b⟩` take
arbitrary prescribed values simultaneously. -/
theorem exists_sum_mul_eq {β σ : Type*} [Fintype β] [Fintype σ] {f : β → σ → ℝ}
    (hf : LinearIndependent ℝ f) (c : β → ℝ) : ∃ v : σ → ℝ, ∀ b, ∑ i, v i * f b i = c b := by
  obtain ⟨v, hv⟩ := LinearIndependent.mulVec_surjective (M := Matrix.of f) hf c
  refine ⟨v, fun b => ?_⟩
  rw [← hv]
  simp [Matrix.mulVec, dotProduct, mul_comm]

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The constant coefficients `a_{x,k}(θ)_0` of the activations at the parameter `θ`. -/
noncomputable def A0 (𝔞 : FeatSys ι 𝒳 n) (x : 𝒳) (θ : ι → ℝ) : Fin n → ℝ :=
  fun k => eval θ ((𝔞.a x k).coeff 0)

/-- The coefficients `a_{x,k}(θ)_e` of `δ^e` of the activations at the parameter `θ`. -/
noncomputable def Ae (𝔞 : FeatSys ι 𝒳 n) (e : ℕ) (x : 𝒳) (θ : ι → ℝ) : Fin n → ℝ :=
  fun k => eval θ ((𝔞.a x k).coeff e)

/-- The constant coefficients of the activations can be moved freely, keeping the balances below
the last layer stationary and moving the halves `ρ_t` with prescribed speeds. -/
def Free (𝔞 : FeatSys ι 𝒳 n) (x : 𝒳) (θ : ι → ℝ) : Prop :=
  ∀ (α : Fin n → ℝ) (γ : 𝔞.τ → ℝ), ∃ v : ι → ℝ,
    (∀ ν, evalFDeriv (𝔞.lower ν) θ v = 0) ∧ (∀ t, evalFDeriv (𝔞.rho t) θ v = γ t) ∧
      ∀ k, evalFDeriv ((𝔞.a x k).coeff 0) θ v = α k

/-- `Free` for the speed `α = 0` of the constant coefficients only. -/
def Free0 (𝔞 : FeatSys ι 𝒳 n) (x : 𝒳) (θ : ι → ℝ) : Prop :=
  ∀ γ : 𝔞.τ → ℝ, ∃ v : ι → ℝ,
    (∀ ν, evalFDeriv (𝔞.lower ν) θ v = 0) ∧ (∀ t, evalFDeriv (𝔞.rho t) θ v = γ t) ∧
      ∀ k, evalFDeriv ((𝔞.a x k).coeff 0) θ v = 0

variable {𝔞 : FeatSys ι 𝒳 n} {x : 𝒳} {θ : ι → ℝ}

theorem layer_lower_inl (r m : ℕ) (ν : 𝔞.κ) :
    (𝔞.layer r m).lower (Sum.inl ν) = rename Sum.inl (𝔞.lower ν) := rfl

theorem layer_lower_inr (r m : ℕ) (t : 𝔞.τ) :
    (𝔞.layer r m).lower (Sum.inr t) = rename Sum.inl (𝔞.rho t)
        - C ((r : ℝ) / 2) * ∑ i : Fin m, X (Sum.inr (i, 𝔞.nb t)) ^ 2 := rfl

theorem layer_rho (r m : ℕ) (i : Fin m) :
    (𝔞.layer r m).rho i = C (1 / 2 : ℝ) * ∑ k : Fin n, X (Sum.inr (i, k)) ^ 2 := rfl

theorem layer_nb (r m : ℕ) (i : Fin m) : (𝔞.layer r m).nb i = i := rfl

theorem Free.free0 (h : 𝔞.Free x θ) : 𝔞.Free0 x θ := fun γ => h 0 γ

/-- Without neurons of the last layer with a balance, `Free0` holds trivially. -/
theorem free0_of_isEmpty [IsEmpty 𝔞.τ] : 𝔞.Free0 x θ :=
  fun _ => ⟨0, fun _ => map_zero _, isEmptyElim, fun _ => map_zero _⟩

theorem eval_coeff_pre (m : ℕ) (i : Fin m) (j : ℕ) (V : Fin m × Fin n → ℝ) :
    eval (Sum.elim θ V) ((𝔞.pre m x i).coeff j) =
      ∑ k, V (i, k) * eval θ ((𝔞.a x k).coeff j) := by
  simp [coeff_pre, eval_rename_inl]

theorem evalFDeriv_coeff_pre (m : ℕ) (i : Fin m) (j : ℕ) (V T : Fin m × Fin n → ℝ)
    (v : ι → ℝ) :
    evalFDeriv ((𝔞.pre m x i).coeff j) (Sum.elim θ V) (Sum.elim v T) =
      ∑ k, (T (i, k) * eval θ ((𝔞.a x k).coeff j) +
        V (i, k) * evalFDeriv ((𝔞.a x k).coeff j) θ v) := by
  simp [coeff_pre, evalFDeriv_sum, evalFDeriv_mul, evalFDeriv_rename_inl, eval_rename_inl]

theorem eval_coeff_readout (j : ℕ) (w : Fin n → ℝ) :
    eval (Sum.elim θ w) ((𝔞.readout x).coeff j) = ∑ k, w k * eval θ ((𝔞.a x k).coeff j) := by
  simp [coeff_readout, eval_rename_inl]

theorem evalFDeriv_coeff_readout (j : ℕ) (w ω : Fin n → ℝ) (v : ι → ℝ) :
    evalFDeriv ((𝔞.readout x).coeff j) (Sum.elim θ w) (Sum.elim v ω) =
      ∑ k, (ω k * eval θ ((𝔞.a x k).coeff j) + w k * evalFDeriv ((𝔞.a x k).coeff j) θ v) := by
  simp [coeff_readout, evalFDeriv_sum, evalFDeriv_mul, evalFDeriv_rename_inl, eval_rename_inl]

/-- **Moving the pre-activations** (Lemma `app-m-lem:free`, constructive form): `Free0` for `𝔞`
gives `Free` for `𝔞.layer r m` at the parameter `(θ, V)` when every row of `V` is linearly
independent of the constant coefficients of the activations and no pre-activation vanishes. -/
theorem Free0.layer {r m : ℕ} (h : 𝔞.Free0 x θ) (hr : 1 ≤ r) {V : Fin m × Fin n → ℝ}
    (hV : ∀ i, LinearIndependent ℝ ![fun k => V (i, k), 𝔞.A0 x θ])
    (hu : ∀ i, eval (Sum.elim θ V) ((𝔞.pre m x i).coeff 0) ≠ 0) :
    (𝔞.layer r m).Free x (Sum.elim θ V) := by
  intro α γ
  set u : Fin m → ℝ := fun i => eval (Sum.elim θ V) ((𝔞.pre m x i).coeff 0) with hu_def
  choose T hT using fun i =>
    exists_sum_mul_eq (hV i) ![γ i, α i / ((r : ℝ) * u i ^ (r - 1))]
  let Tf : Fin m × Fin n → ℝ := fun p => T p.1 p.2
  obtain ⟨v, hv1, hv2, hv3⟩ :=
    h fun t => (r : ℝ) * ∑ i, V (i, 𝔞.nb t) * Tf (i, 𝔞.nb t)
  refine ⟨Sum.elim v Tf, ?_, ?_, ?_⟩
  · rintro (ν | t)
    · rw [layer_lower_inl]; exact (evalFDeriv_rename_inl _ _ _ _ _).trans (hv1 ν)
    · rw [layer_lower_inr, evalFDeriv_sub, evalFDeriv_rename_inl, hv2, evalFDeriv_C_mul, evalFDeriv_sum,
        sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [evalFDeriv_pow, Tf]
      ring
  · intro i
    rw [layer_rho (𝔞 := 𝔞) r m i]
    have := hT i 0
    simp only [Matrix.cons_val_zero] at this
    rw [evalFDeriv_C_mul, evalFDeriv_sum, ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [evalFDeriv_pow, Tf]
    ring
  · intro i
    show evalFDeriv ((𝔞.pre m x i ^ r).coeff 0) _ _ = α i
    have h1 := hT i 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [coeff_zero_pow', evalFDeriv_pow, evalFDeriv_coeff_pre]
    simp only [hv3, mul_zero, add_zero]
    change (r : ℝ) * u i ^ (r - 1) * ∑ k, T i k * 𝔞.A0 x θ k = α i
    rw [h1]
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hui : u i ≠ 0 := hu i
    field_simp

/-- **Moving the output** (Lemma `app-m-lem:free`, the network with one linear output). -/
theorem Free.readout (h : 𝔞.Free x θ) (r : ℕ) {w : Fin n → ℝ}
    (hw : LinearIndependent ℝ ![w, 𝔞.A0 x θ]) (α : Fin n → ℝ) (p : ℝ) :
    ∃ (v : ι → ℝ) (ω : Fin n → ℝ), ∑ k, w k * ω k = 0 ∧
      (∀ b, evalFDeriv (𝔞.readoutBal r b) (Sum.elim θ w) (Sum.elim v ω) = 0) ∧
      (∀ k, evalFDeriv ((𝔞.a x k).coeff 0) θ v = α k) ∧
      evalFDeriv ((𝔞.readout x).coeff 0) (Sum.elim θ w) (Sum.elim v ω) = p := by
  obtain ⟨ω, hω⟩ := exists_sum_mul_eq hw ![0, p - ∑ k, w k * α k]
  have h0 := hω 0
  have h1 := hω 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  obtain ⟨v, hv1, hv2, hv3⟩ := h α fun t => (r : ℝ) * w (𝔞.nb t) * ω (𝔞.nb t)
  refine ⟨v, ω, by rw [← h0]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _, ?_, hv3, ?_⟩
  · rintro (ν | t)
    · exact (evalFDeriv_rename_inl _ _ _ _ _).trans (hv1 ν)
    · simp only [readoutBal]
      rw [evalFDeriv_sub, evalFDeriv_rename_inl, hv2, evalFDeriv_C_mul]
      simp [evalFDeriv_pow]
      ring
  · rw [evalFDeriv_coeff_readout]
    simp only [hv3, Finset.sum_add_distrib]
    change ∑ k, ω k * 𝔞.A0 x θ k + _ = p
    rw [h1]
    ring

end FeatSys

end Unified

end ConservationLaws
