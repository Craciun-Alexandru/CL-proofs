/-
Forms of degree `r` on `ℝ^n` and the fields `y ↦ (t_i ∇φ(y_i))_i` on `(ℝ^n)^m`.
Paper: Appendix D, the proof of Proposition `app-m-prop:main` ("First order in the coupling" and
the end of the proof).

A form of degree `r` in `n` variables is represented by its coefficients on the monomials
`y^s = ∏_k y_k^{s_k}`, `s ∈ ℕ^n`, `|s| = r` (`Forms r n`).

* `powerForm a` is the form `⟨·, a⟩^r`; its coefficient on `y^s` is `multinomial(s) a^s`.
* `formEval φ y` and `formGrad φ y` are the value and the gradient of the form `φ` at `y`.
* `formGradField t y φ = (t_i ∇φ(y_i))_i`, a continuous linear map of `φ` depending smoothly on
  `y` (`contDiff_formGradField`).
* `formPhi r i₀ j` are the forms `φ_{i₀} = y^r / r` and `φ_j = y^{r-1} z_j` (`y = y_{i₀}`,
  `z_j = y_j`); the fields `y ↦ (t_i ∇φ_j(y_i))_i` are the fields `F_j` of the end of the proof
  of Lemma `app-m-lem:words` (`formGradField_formPhi`), so their Lie algebra has rank `m n` at
  `y_* = (v_*, …, v_*)` (`lieDim_formGradField_formPhi`).
* `eq_zero_of_powerForm`: **the powers `⟨·, a⟩^r`, `a` in a nonempty open set, span the forms.**
-/
import ConservationLaws.Unified.Vandermonde
import ConservationLaws.ForMathlib.PolyFieldEval
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

set_option linter.unusedSectionVars false

namespace ConservationLaws.Unified

open MvPolynomial Finset
open scoped ContDiff

/-! ### Forms -/

/-- The exponents `s ∈ ℕ^n` with `|s| = r` of the monomials of degree `r` in `n` variables. -/
abbrev FormIdx (r n : ℕ) : Type := ↥(piAntidiag (univ : Finset (Fin n)) r)

/-- **The forms of degree `r` on `ℝ^n`**, by their coefficients on the monomials. -/
abbrev Forms (r n : ℕ) : Type := FormIdx r n → ℝ

variable {r n : ℕ}

/-- The monomial `y^s`. -/
noncomputable def formMono (s : FormIdx r n) : MvPolynomial (Fin n) ℝ :=
  monomial (Finsupp.equivFunOnFinite.symm (s : Fin n → ℕ)) 1

/-- The polynomial `∑_s φ_s y^s` of a form. -/
noncomputable def formPoly : Forms r n →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ s, (LinearMap.proj s : Forms r n →ₗ[ℝ] ℝ).smulRight (formMono s)

theorem formPoly_apply (φ : Forms r n) : formPoly φ = ∑ s, φ s • formMono s := by
  simp [formPoly]

theorem eval_formMono (s : FormIdx r n) (y : Fin n → ℝ) :
    eval y (formMono s) = ∏ k, y k ^ (s : Fin n → ℕ) k := by
  rw [formMono, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem formMono_eq (s : FormIdx r n) : formMono s = ∏ k, X k ^ (s : Fin n → ℕ) k := by
  rw [formMono, monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

theorem coeff_formPoly (φ : Forms r n) (s : FormIdx r n) :
    (formPoly φ).coeff (Finsupp.equivFunOnFinite.symm (s : Fin n → ℕ)) = φ s := by
  rw [formPoly_apply, coeff_sum]
  rw [Finset.sum_eq_single s]
  · simp [formMono, coeff_monomial]
  · intro s' _ hs'
    simp [formMono, coeff_monomial, hs'.symm]
  · simp

/-- The value `φ(y) = ∑_s φ_s y^s` of a form. -/
noncomputable def formEval (φ : Forms r n) (y : Fin n → ℝ) : ℝ := eval y (formPoly φ)

theorem formEval_eq (φ : Forms r n) (y : Fin n → ℝ) :
    formEval φ y = ∑ s, φ s * ∏ k, y k ^ (s : Fin n → ℕ) k := by
  simp [formEval, formPoly_apply, smul_eval, eval_formMono]

/-- The gradient `∇φ(y)` of a form. -/
noncomputable def formGrad (φ : Forms r n) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun k => eval y (pderiv k (formPoly φ))

theorem hasFDerivAt_formEval (φ : Forms r n) (y : Fin n → ℝ) :
    HasFDerivAt (formEval φ) (evalFDeriv (formPoly φ) y) y :=
  hasFDerivAt_eval _ y

theorem fderiv_formEval_apply (φ : Forms r n) (y w : Fin n → ℝ) :
    fderiv ℝ (formEval φ) y w = ∑ k, w k * formGrad φ y k := by
  rw [(hasFDerivAt_formEval φ y).fderiv, evalFDeriv_apply]
  rfl

theorem contDiff_formEval : ContDiff ℝ ∞ fun q : Forms r n × (Fin n → ℝ) => formEval q.1 q.2 := by
  simp only [formEval_eq]
  refine ContDiff.sum fun s _ => ?_
  exact ((contDiff_apply ℝ (fun _ => ℝ) s).comp contDiff_fst).mul
    (contDiff_prod fun k _ => ((contDiff_apply ℝ (fun _ => ℝ) k).comp contDiff_snd).pow _)

theorem contDiff_formEval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Forms r n} {g : E → Fin n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => formEval (f x) (g x) := by
  simp only [formEval_eq]
  refine ContDiff.sum fun s _ => ?_
  exact ((contDiff_apply ℝ (fun _ => ℝ) s).comp hf).mul
    (contDiff_prod fun k _ => ((contDiff_apply ℝ (fun _ => ℝ) k).comp hg).pow _)

/-- **The power `⟨·, a⟩^r`**: its coefficient on `y^s` is `multinomial(s) a^s`. -/
noncomputable def powerForm (a : Fin n → ℝ) : Forms r n :=
  fun s => (Nat.multinomial univ (s : Fin n → ℕ) : ℝ) * ∏ k, a k ^ (s : Fin n → ℕ) k

theorem formEval_powerForm (a y : Fin n → ℝ) :
    formEval (powerForm (r := r) a) y = (∑ k, y k * a k) ^ r := by
  rw [formEval_eq, sum_pow_eq_sum_piAntidiag univ (fun k => y k * a k) r,
    ← Finset.sum_coe_sort (piAntidiag univ r)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [powerForm, mul_pow, Finset.prod_mul_distrib]
  ring

/-! ### The fields `y ↦ (t_i ∇φ(y_i))_i` -/

variable {m : ℕ}

/-- The linear map `φ ↦ (t_i ∇φ(y_i))_i`. -/
noncomputable def formGradLin (t : Fin m → ℝ) (y : Fin m → Fin n → ℝ) :
    Forms r n →ₗ[ℝ] (Fin m → Fin n → ℝ) where
  toFun φ := fun i => t i • formGrad φ (y i)
  map_add' φ ψ := by
    funext i k
    simp [formGrad, map_add, mul_add]
  map_smul' c φ := by
    funext i k
    simp [formGrad, map_smul, smul_eval]
    ring

/-- **The fields `y ↦ L_y φ = (t_i ∇φ(y_i))_i`** on `(ℝ^n)^m`, as a continuous linear map of the
form `φ`. -/
noncomputable def formGradField (t : Fin m → ℝ) (y : Fin m → Fin n → ℝ) :
    Forms r n →L[ℝ] (Fin m → Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (formGradLin t y)

@[simp] theorem formGradField_apply (t : Fin m → ℝ) (y : Fin m → Fin n → ℝ) (φ : Forms r n) :
    formGradField t y φ = fun i => t i • formGrad φ (y i) := rfl

theorem contDiff_formGradField (t : Fin m → ℝ) :
    ContDiff ℝ ∞ (formGradField (r := r) (n := n) t) := by
  refine contDiff_clm_apply_iff.mpr fun φ => ?_
  simp only [formGradField_apply]
  refine contDiff_pi.mpr fun i => ContDiff.const_smul (t i) (contDiff_pi.mpr fun k => ?_)
  exact (contDiff_eval _).comp (contDiff_apply ℝ (fun _ => Fin n → ℝ) i)

/-! ### The forms `φ_{i₀} = y^r / r` and `φ_j = y^{r-1} z_j` -/

section phi

variable (r)

/-- The exponent of `y^r` (`j = i₀`) and of `y^{r-1} z_j` (`j ≠ i₀`), with `y = y_{i₀}`. -/
def phiExp (i₀ j : Fin n) : Fin n → ℕ :=
  if j = i₀ then Pi.single i₀ r else Pi.single i₀ (r - 1) + Pi.single j 1

theorem phiExp_mem (hr : 1 ≤ r) (i₀ j : Fin n) :
    phiExp r i₀ j ∈ piAntidiag (univ : Finset (Fin n)) r := by
  rw [mem_piAntidiag]
  refine ⟨?_, fun _ _ => mem_univ _⟩
  unfold phiExp
  split_ifs
  · simp
  · simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
    omega

/-- The coefficient `1 / r` of `φ_{i₀}` and `1` of `φ_j`. -/
noncomputable def phiCoeff (i₀ j : Fin n) : ℝ := if j = i₀ then 1 / r else 1

/-- **The forms** `φ_{i₀} = y^r / r` and `φ_j = y^{r-1} z_j` (`j ≠ i₀`), with `y = y_{i₀}`,
`z_j = y_j`. -/
noncomputable def formPhi (i₀ j : Fin n) : Forms r n :=
  fun s => if (s : Fin n → ℕ) = phiExp r i₀ j then phiCoeff r i₀ j else 0

theorem formPoly_formPhi (hr : 1 ≤ r) (i₀ j : Fin n) :
    formPoly (formPhi r i₀ j) = phiCoeff r i₀ j • ∏ k, X k ^ phiExp r i₀ j k := by
  rw [formPoly_apply, Finset.sum_eq_single ⟨phiExp r i₀ j, phiExp_mem r hr i₀ j⟩]
  · simp [formPhi, formMono_eq]
  · intro s _ hs
    have : (s : Fin n → ℕ) ≠ phiExp r i₀ j := fun h => hs (Subtype.ext h)
    simp [formPhi, this]
  · simp

theorem formGrad_formPhi (hr : 2 ≤ r) (i₀ j : Fin n) (v : Fin n → ℝ) :
    formGrad (formPhi r i₀ j) v = formG r i₀ j v := by
  funext k
  rw [formGrad, formPoly_formPhi r (by omega)]
  by_cases hj : j = i₀
  · subst hj
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have e : ∏ k, (X k : MvPolynomial (Fin n) ℝ) ^ phiExp r j j k = X j ^ r := by
      simp [phiExp, Pi.single_apply, pow_ite, Finset.prod_ite_eq']
    rw [e, formG_self, formG1]
    by_cases hk : k = j
    · subst hk
      simp [phiCoeff, smul_eval]
      field_simp
    · simp [phiCoeff, hk, Ne.symm hk]
  · have e : ∏ k, (X k : MvPolynomial (Fin n) ℝ) ^ phiExp r i₀ j k = X i₀ ^ (r - 1) * X j := by
      simp only [phiExp, hj, ite_false, Pi.add_apply, pow_add, prod_mul_distrib]
      congr 1
      · simp [Pi.single_apply, pow_ite, Finset.prod_ite_eq']
      · simp [Pi.single_apply, pow_ite, Finset.prod_ite_eq']
    rw [e, formG_of_ne (Ne.symm hj), formGj]
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hr2 : r - 1 - 1 = r - 2 := by omega
    simp only [phiCoeff, hj, ite_false, one_smul, pderiv_mul, pderiv_pow, map_add, map_mul,
      map_pow, eval_X, map_natCast, pderiv_X, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, hr1, hr2]
    by_cases hk : k = i₀
    · subst hk
      simp [hj, Ne.symm hj]
    · by_cases hkj : k = j
      · subst hkj
        simp [hk, Ne.symm hk]
      · simp [hk, hkj, Ne.symm hk, Ne.symm hkj]

theorem formGradField_formPhi (hr : 2 ≤ r) {m : ℕ} (t : Fin m → ℝ) (i₀ j : Fin n)
    (y : Fin m → Fin n → ℝ) : formGradField t y (formPhi r i₀ j) = formF r i₀ t j y := by
  funext i
  simp [formF, formGrad_formPhi r hr]

/-- **The rank of the fields `y ↦ (t_i ∇φ_j(y_i))_i`** at `y_* = (v_*, …, v_*)`,
`v_* = (y = 1, z = 0)`, is `m n` (end of the proof of Lemma `app-m-lem:words`). -/
theorem lieDim_formGradField_formPhi (hr : 2 ≤ r) (hn : 2 ≤ n) {m : ℕ} {t : Fin m → ℝ}
    (ht : Function.Injective t) (ht0 : ∀ i, 0 < t i) (i₀ : Fin n) :
    lieDim (fun j y => formGradField t y (formPhi r i₀ j)) (fun _ => Pi.single i₀ 1) = m * n := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have e : (fun j y => formGradField t y (formPhi r i₀ j)) = formF r i₀ t := by
    funext j y
    exact formGradField_formPhi r hr t i₀ j y
  rw [e, lieDim, lieEval_formF_eq_top hr (exists_ne i₀) ht ht0, finrank_top,
    Module.finrank_pi_fintype]
  simp

end phi

/-! ### The powers `⟨·, a⟩^r` span the forms -/

/-- A polynomial function on `ℝ^n` which vanishes on a nonempty open set is zero. -/
theorem eq_zero_of_forall_eval_eq_zero_of_isOpen {P : MvPolynomial (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ a ∈ U, eval a P = 0) :
    P = 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU a ha
  set D := P.totalDegree + 1
  have hD : (0 : ℝ) < D := by positivity
  set c : ℝ := δ / (2 * D)
  have hc : 0 < c := by positivity
  let S : Fin n → Finset ℝ := fun i => (range D).image fun j : ℕ => a i + c * j
  have hcard : ∀ i, #(S i) = D := by
    intro i
    rw [card_image_of_injective, card_range]
    intro j j' hjj'
    have : c * j = c * j' := by simpa using hjj'
    exact_mod_cast mul_left_cancel₀ hc.ne' this
  refine eq_zero_of_eval_zero_at_prod_finset P S (fun i => ?_) fun x hx => h x (hball ?_)
  · rw [hcard]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree P i)
  · rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    obtain ⟨j, hj, hxj⟩ := mem_image.mp (hx i)
    rw [← hxj, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hj' : (j : ℝ) < D := by exact_mod_cast mem_range.mp hj
    calc c * j ≤ c * D := by gcongr
      _ = δ / 2 := by simp only [c]; field_simp
      _ < δ := by linarith

/-- **The powers `⟨·, a⟩^r`, `a` in a nonempty open set, span the forms of degree `r`**: a linear
form on `Forms r n` vanishing on all of them is zero. -/
theorem eq_zero_of_powerForm {l : Forms r n →ₗ[ℝ] ℝ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) (h : ∀ a ∈ U, l (powerForm a) = 0) : l = 0 := by
  have single_eq_smul : ∀ s (x : ℝ), (Pi.single s x : Forms r n) = x • Pi.single s 1 :=
    fun s x => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  set c : Forms r n := fun s => l (Pi.single s 1) * Nat.multinomial univ (s : Fin n → ℕ)
  have hl : ∀ φ : Forms r n, l φ = ∑ s, φ s * l (Pi.single s 1) := by
    intro φ
    conv_lhs => rw [← Finset.univ_sum_single φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul, map_smul, smul_eq_mul]
  have heval : ∀ a, eval a (formPoly c) = l (powerForm a) := by
    intro a
    rw [← formEval, formEval_eq, hl]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [c, powerForm]
    ring
  have hP : formPoly c = 0 :=
    eq_zero_of_forall_eval_eq_zero_of_isOpen hU hne fun a ha => (heval a).trans (h a ha)
  refine LinearMap.pi_ext fun s x => ?_
  have hcs : c s = 0 := by rw [← coeff_formPoly c s, hP]; rfl
  have hm : (Nat.multinomial univ (s : Fin n → ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos _ _).ne'
  have h1 : l (Pi.single s 1) = 0 := (mul_eq_zero.mp hcs).resolve_right hm
  rw [single_eq_smul, map_smul, h1, smul_zero, LinearMap.zero_apply]

end ConservationLaws.Unified
