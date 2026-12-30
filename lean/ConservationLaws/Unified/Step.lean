/-
The induction step of Proposition `app-m-prop:main` and Lemma `app-m-lem:forms`.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

Let `𝔞` be a feature system of width `n ≥ 2`, `r ≥ 2`, and consider the network `o · u^r`,
`u = ∑_k w_k a_{x,k}`, with the parameters `θ = (θ', w, o)` indexed by
`(ι ⊕ Fin 1 × Fin n) ⊕ Fin 1`, its coefficient fields `X = coeffFam N (𝔞.layer r 1).readout` and
its forms `ψ = 𝔞.formLift r N` (the coefficients of `⟨·, a(x)⟩^r`).

* `coeffFam_layer_one_zero`: where `u_0 = 0` the coefficient field of `δ^0` vanishes, so the
  value `(0, ψ_{x,0}(θ)) = (0, ⟨·, a_x(θ')_0⟩^r)` of the translation lift is vertical
  (equation `app-m-eq:zero`).
* `evalFDeriv_pre_coeffFam_layer_one`: where `u_0 = 0` and the coefficients `u_j`, `0 < j < e`,
  vanish, the derivative of `u_0` along the coefficient field of `δ^{(r-1)e}` is
  `r o u_e^{r-1} |∇u_0|²`.
* `vertL_formLift_eq_top`: **Lemma `app-m-lem:forms`**: at a point where the ranks are constant,
  the balances form a submersion whose kernel is the evaluation of the Lie algebra, and the
  constant coefficients `a_x(θ')_0` cover an open set (`FeatSys.Cov`), the vertical space of the
  translation lift is the space of all forms.
* `complete_layer_succ`: **the induction step of Proposition `app-m-prop:main`** (equation
  `app-m-eq:count`): adding a homogeneous layer of any width to `𝔞` gives a complete system.
-/
import ConservationLaws.Unified.NewNeurons
import ConservationLaws.Unified.Cover
import ConservationLaws.Unified.Factor
import ConservationLaws.Lift.Select

set_option linter.unusedSectionVars false

namespace ConservationLaws.Unified

open MvPolynomial Filter LiftTL Module
open scoped Topology ContDiff

/-! ### Coefficients of products of power series -/

section coeff

open Polynomial

theorem PS.evalAt_C {σ : Type*} (q : σ → ℝ) (c : MvPolynomial σ ℝ) :
    PS.evalAt q (Polynomial.C c) = Polynomial.C (MvPolynomial.eval q c) := by
  simp [PS.evalAt]

/-- If the coefficients of `A` below `j` vanish, the coefficient of `δ^j` of `A B` is
`A_j B_0`. -/
theorem coeff_mul_of_coeff_eq_zero {R : Type*} [CommRing R] {A B : R[X]} {j : ℕ}
    (hA : ∀ a < j, A.coeff a = 0) : (A * B).coeff j = A.coeff j * B.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (j, 0)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (by simp only [add_zero] at hab; rw [hab])
    simp [hA a (by omega)]
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (add_zero j)) h

/-- The coefficient of `δ^{(r-1)e}` of `a r U^{r-1} D` when `U = δ^e (U_e + …)`. -/
theorem coeff_C_mul_natCast_mul_pow_mul {a : ℝ} {r e : ℕ} {U D : ℝ[X]}
    (hU : ∀ j, 0 < j → j < e → U.coeff j = 0) (hU0 : U.coeff 0 = 0) :
    (Polynomial.C a * ((r : ℝ[X]) * U ^ (r - 1) * D)).coeff ((r - 1) * e) =
      a * r * U.coeff e ^ (r - 1) * D.coeff 0 := by
  rw [show Polynomial.C a * ((r : ℝ[X]) * U ^ (r - 1) * D) =
      U ^ (r - 1) * (Polynomial.C (a * r) * D) by
    rw [Polynomial.C_mul, map_natCast]; ring]
  rw [coeff_mul_of_coeff_eq_zero (fun j hj => coeff_pow_of_coeff_zero hU hU0 _ hj),
    coeff_pow_mul_of_coeff_zero hU hU0, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]
  ring

end coeff

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-! ### The coefficient fields of the network `o · u^r` where `u_0 = 0` -/

/-- The coefficient of `δ^0` of the network `o · u^r` is `o u_0^r`. -/
theorem coeff_zero_layer_one_readout (r : ℕ) (x : 𝒳) :
    ((𝔞.layer r 1).readout x).coeff 0 =
      rename Sum.inr (X 0 : MvPolynomial (Fin 1) ℝ) *
        rename Sum.inl ((𝔞.pre 1 x 0).coeff 0) ^ r := by
  rw [layer_one_readout, Polynomial.coeff_C_mul, PS.coeff_zero_pow, PS.lift_coeff]

/-- **Where `u_0 = 0`, the coefficient field of `δ^0` vanishes** (`r ≥ 2`; equation
`app-m-eq:zero`). -/
theorem coeffFam_layer_one_zero {r N : ℕ} (hr : 2 ≤ r) (hN : 0 < N) (x : 𝒳)
    {θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ}
    (hu : eval (θ ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff 0) = 0) :
    coeffFam N (𝔞.layer r 1).readout (x, ⟨0, hN⟩) θ = 0 := by
  have hu' : eval θ (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) = 0 := by
    rw [eval_rename]; exact hu
  funext i
  simp only [coeffFam, polyEval_apply, gradCoeff, Pi.zero_apply]
  rw [coeff_zero_layer_one_readout, Derivation.leibniz, Derivation.leibniz_pow]
  simp [hu', zero_pow (show r ≠ 0 by omega), zero_pow (show r - 1 ≠ 0 by omega)]

/-- **The derivative of `u_0` along the coefficient field of `δ^{(r-1)e}`**, where `u_0 = 0`
and the coefficients `u_j`, `0 < j < e`, vanish: `r o u_e^{r-1} |∇u_0|²`. -/
theorem evalFDeriv_pre_coeffFam_layer_one {r e N : ℕ} (hz : 𝔞.ZeroBelow e) (x : 𝒳)
    (hN : (r - 1) * e < N) {θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ}
    (hu : eval (θ ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff 0) = 0) :
    evalFDeriv (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) θ
        (coeffFam N (𝔞.layer r 1).readout (x, ⟨(r - 1) * e, hN⟩) θ) =
      θ (Sum.inr 0) * r * eval (θ ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff e) ^ (r - 1) *
        eval (θ ∘ Sum.inl) (dot ((𝔞.pre 1 x 0).coeff 0) ((𝔞.pre 1 x 0).coeff 0)) := by
  rw [evalFDeriv_coeffFam]
  dsimp only
  rw [← coeff_dotPS, layer_one_readout, dotPS_mul, dotPS_C, dotPS_pow, dotPS_lift_inl]
  have h0 : dot (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0))
      (rename Sum.inr (X 0 : MvPolynomial (Fin 1) ℝ)) = 0 := by
    rw [dot_comm]
    exact dot_rename_inl_eq_zero _
      (fun a => pderiv_rename_of_notMem Sum.inr (fun _ => Sum.inr_ne_inl) _) _
  rw [h0, map_zero, zero_mul, zero_add, PS.eval_coeff]
  simp only [map_mul, map_pow, map_natCast, PS.evalAt_lift, PS.evalAt_C]
  rw [coeff_C_mul_natCast_mul_pow_mul (e := e)]
  · simp only [← PS.eval_coeff, coeff_dotPS, eval_rename, eval_X, Function.comp_apply]
  · intro j hj0 hj
    rw [← PS.eval_coeff, hz.pre 1 x 0 j hj0 hj, map_zero]
  · rw [← PS.eval_coeff, hu]

/-- `|∇u_0|² ≠ 0` where some constant coefficient of the activations does not vanish. -/
theorem eval_dot_coeff_pre_ne_zero (x : 𝒳) {θ : ι ⊕ Fin 1 × Fin n → ℝ} {k : Fin n}
    (hk : 𝔞.A0 x (θ ∘ Sum.inl) k ≠ 0) :
    eval θ (dot ((𝔞.pre 1 x 0).coeff 0) ((𝔞.pre 1 x 0).coeff 0)) ≠ 0 := by
  have h : eval θ (pderiv (Sum.inr ((0 : Fin 1), k)) ((𝔞.pre 1 x 0).coeff 0)) =
      𝔞.A0 x (θ ∘ Sum.inl) k := by
    rw [pre_eq_linForm, pderiv_coeff_linForm (fun k => ((0 : Fin 1), k))
      (fun _ _ h => (Prod.mk.inj h).2), eval_rename]
    rfl
  simp only [dot, map_sum, map_mul]
  refine ne_of_gt (lt_of_lt_of_le (b := eval θ (pderiv (Sum.inr ((0 : Fin 1), k))
    ((𝔞.pre 1 x 0).coeff 0)) * eval θ (pderiv (Sum.inr ((0 : Fin 1), k))
    ((𝔞.pre 1 x 0).coeff 0))) ?_ ?_)
  · rw [h]; exact mul_self_pos.2 hk
  · exact Finset.single_le_sum (f := fun i => eval θ (pderiv i ((𝔞.pre 1 x 0).coeff 0)) *
      eval θ (pderiv i ((𝔞.pre 1 x 0).coeff 0))) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ _)

/-! ### The forms as polynomial maps -/

/-- The polynomial `multinomial(s) [δ^j] ∏_k a_{x,k}^{s_k}` in the parameters of `o · u^r`: the
coefficient on `y^s` of the form `ψ_{x,j}`. -/
noncomputable def formLiftPoly (𝔞 : FeatSys ι 𝒳 n) (r N : ℕ) (k : 𝒳 × Fin N) (s : FormIdx r n) :
    MvPolynomial ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ℝ :=
  C (Nat.multinomial Finset.univ (s : Fin n → ℕ) : ℝ) *
    rename (Sum.inl ∘ Sum.inl) ((∏ k', 𝔞.a k.1 k' ^ (s : Fin n → ℕ) k').coeff k.2)

theorem formLift_eq_eval (r N : ℕ) :
    𝔞.formLift r N = fun k θ s => eval θ (𝔞.formLiftPoly r N k s) := by
  funext k θ s
  simp only [formLift, formLiftPoly, map_mul, eval_C, eval_rename]
  rfl

/-! ### Lemma `app-m-lem:forms` -/

/-- **Lemma `app-m-lem:forms`.** Let `q` be a parameter of the network `o · u^r` (`r ≥ 2`) and let
`Λ` be a family of polynomials whose level set through `q` contains the level set of the balances
(e.g. the balances themselves). Suppose that near `q` the evaluation of the Lie algebra of the
coefficient fields `X` is the kernel of `dΛ`, that `dΛ(q)` is onto, that the dimension of the
evaluation of the Lie algebra of the translation lift `(X, ψ)` is constant near `q`, and that the
constant coefficients `a_x(θ')_0` at points `θ` near `q` on the level set of the balances with
`u_0 = 0` cover a set with nonempty interior (`FeatSys.Cov`). Then the vertical space of the
translation lift at `q` is the space of all forms of degree `r`: every
`ψ_{x,0}(θ) = ⟨·, a_x(θ')_0⟩^r` with `u_0 = 0` is vertical (equation `app-m-eq:zero`), the
vertical space propagates along the level set, and the powers `⟨·, a⟩^r`, `a` in an open set,
span the forms. -/
theorem vertL_formLift_eq_top [Nonempty 𝒳] {r N s : ℕ} (hr : 2 ≤ r) (hN : 0 < N)
    {q : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ} (hcov : 𝔞.Cov r q)
    (Λ : Fin s → MvPolynomial ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ℝ)
    (hΛ : ∀ θ, (∀ b, eval θ ((𝔞.layer r 1).readoutBal r b) =
      eval q ((𝔞.layer r 1).readoutBal r b)) → ∀ i, eval θ (Λ i) = eval q (Λ i))
    (hsurj : Function.Surjective (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) q))
    (hker : ∀ᶠ b in 𝓝 q, lieEval (coeffFam N (𝔞.layer r 1).readout) b =
      LinearMap.ker (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) b :
        ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) →ₗ[ℝ] (Fin s → ℝ)))
    (hrk' : ∀ᶠ b in 𝓝 q,
      finrank ℝ (liftEval (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) b) =
        finrank ℝ (liftEval (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) q)) :
    vertL (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) q = ⊤ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hX : ∀ k, ContDiff ℝ ∞ (coeffFam N (𝔞.layer r 1).readout k) :=
    fun k => contDiff_polyEval _
  have hψ : ∀ k, ContDiff ℝ ∞ (𝔞.formLift r N k) := 𝔞.contDiff_formLift r N
  have hΛc : ContDiff ℝ ∞ fun θ (i : Fin s) => eval θ (Λ i) :=
    contDiff_pi.2 fun i => contDiff_eval _
  by_contra htop
  obtain ⟨l, hl0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
  have hev := eventually_forall_vertL_eq_zero hX hψ hΛc hsurj hker hrk'
    (LinearMap.toContinuousLinearMap l) fun φ hφ => LinearMap.mem_ker.1 (hle hφ)
  obtain ⟨a₀, ha₀⟩ := hcov _ hev
  refine hl0 (eq_zero_of_powerForm isOpen_interior ⟨a₀, ha₀⟩ fun a ha => ?_)
  obtain ⟨x', θ, hθ, hbal, hu, rfl⟩ := interior_subset ha
  have hmem : 𝔞.formLift r N (x', ⟨0, hN⟩) θ ∈
      vertL (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) θ := by
    have h := (LieSpan.gen (B := transLift (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N))
      (x', ⟨0, hN⟩)).mem_lieEval (θ, 0)
    simp only [transLift, coeffFam_layer_one_zero hr hN x' hu] at h
    exact h
  rw [formLift_zero] at hmem
  exact hθ (funext fun i => hΛ θ hbal i) _ hmem

/-! ### The induction step -/

/-- **The induction step of Proposition `app-m-prop:main`** (Appendix D, equation
`app-m-eq:count`). Let `𝔞` be a feature system of width `n ≥ 2` whose balances are conservation
laws, whose activations have vanishing coefficients of `δ^j`, `0 < j < e`, and nonzero constant
coefficients, whose neurons with a balance are distinct, and which is complete for the truncation
order `N > (r - 1) e`. Suppose that for the input `x` the first two terms `a_x(θ)_0`, `a_x(θ)_e`
are linearly independent and the gradients of the balances are linearly independent at some
parameter, and that the constant coefficients cover an open set (`FeatSys.Cov`) at every
parameter of `o · u^r` with `u_0 = 0` satisfying the open conditions of `cov_of_free` outside the
zero set of a nonzero polynomial. Then adding a homogeneous layer of any positive width `m + 1`
gives a complete system. -/
theorem complete_layer_succ {r e N : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hN : (r - 1) * e < N)
    {x : 𝒳} (hlaws : 𝔞.Laws r) (hz : 𝔞.ZeroBelow e) (hnz : ∀ x k, (𝔞.a x k).coeff 0 ≠ 0)
    (hnb : Function.Injective 𝔞.nb) (hc : 𝔞.Complete N)
    (htt : ∃ θ, LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ]) (hli : ∃ θ, 𝔞.LowerIndep θ)
    (hcov : ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ,
      eval (θ₀ ∘ Sum.inl ∘ Sum.inl) P ≠ 0 →
      LinearIndependent ℝ ![fun k => θ₀ (Sum.inl (Sum.inr (0, k))),
        𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl)] →
      ∑ k, θ₀ (Sum.inl (Sum.inr (0, k))) * 𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl) k = 0 →
      (∀ t, θ₀ (Sum.inl (Sum.inr (0, 𝔞.nb t))) ≠ 0) → θ₀ (Sum.inr 0) ≠ 0 → 𝔞.Cov r θ₀)
    (m : ℕ) : (𝔞.layer r (m + 1)).Complete N := by
  classical
  have : Nonempty 𝒳 := ⟨x⟩
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  have hn0 : 0 < n := by omega
  -- the coefficient fields and the forms as polynomial maps
  let P : 𝒳 × Fin N → ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) →
      MvPolynomial ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ℝ :=
    fun k => gradCoeff ((𝔞.layer r 1).readout k.1) k.2
  let Q := 𝔞.formLiftPoly r N
  have hψe : 𝔞.formLift r N = fun k θ s => eval θ (Q k s) := formLift_eq_eval r N
  -- the balances of `o · u^r`, numbered
  let eB := Fintype.equivFin ((𝔞.layer r 1).κ ⊕ (𝔞.layer r 1).τ)
  let s := Fintype.card ((𝔞.layer r 1).κ ⊕ (𝔞.layer r 1).τ)
  let Λ : Fin s → MvPolynomial ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ℝ :=
    fun i => (𝔞.layer r 1).readoutBal r (eB.symm i)
  have hΛ : ∀ θ, lieEval (fun k => polyEval (P k)) θ ≤
      ⨅ i, LinearMap.ker (evalFDeriv (Λ i) θ : _ →ₗ[ℝ] ℝ) :=
    lieEval_le_iInf_ker N (𝔞.layer r 1).readout Λ
      fun i x' j => (hlaws.layer 1).readoutBal _ x' j
  -- completeness of `o · u^r` (Lemma `app-m-lem:factor`)
  have hc1 : (𝔞.layer r 1).Complete N :=
    hc.layer_one (by omega) fun x' => coeff_zero_readout_ne_zero ⟨⟨0, hn0⟩, hnz x' _⟩
  have hs : s = Fintype.card (𝔞.layer r 1).κ + Fintype.card (𝔞.layer r 1).τ := Fintype.card_sum
  have hO : Fintype.card ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) =
      Fintype.card (ι ⊕ Fin 1 × Fin n) + 1 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hmax : ∃ θ₁, Fintype.card ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ≤
      lieDim (fun k => polyEval (P k)) θ₁ + s := by
    obtain ⟨θ₁, h⟩ := hc1
    refine ⟨θ₁, ?_⟩
    show _ ≤ lieDim (coeffFam N (𝔞.layer r 1).readout) θ₁ + s
    rw [hO, hs]
    omega
  -- the parameter `θ'` of `𝔞`, outside the zero sets of the relevant polynomials
  obtain ⟨θa, hθa⟩ := htt
  obtain ⟨P1, hP1, hP1'⟩ := exists_poly_linearIndependent_A0_Ae hθa
  obtain ⟨θb, hθb⟩ := hli
  obtain ⟨P2, hP2, hP2'⟩ := hθb.exists_poly
  obtain ⟨Pc, hPc, hcov'⟩ := hcov
  have hPn : (∏ k, (𝔞.a x k).coeff 0) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hnz x k
  obtain ⟨θ', hθ'⟩ :=
    exists_eval_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hPc hP1) hP2) hPn)
  simp only [map_mul, mul_ne_zero_iff] at hθ'
  obtain ⟨⟨⟨hθc, hθ1⟩, hθ2⟩, hθn⟩ := hθ'
  have hA0 : ∀ k, 𝔞.A0 x θ' k ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff] at hθn
    exact fun k => hθn k (Finset.mem_univ k)
  -- the weights `w` with `u_0 = ⟨w, a_x(θ')_0⟩ = 0 ≠ u_e = ⟨w, a_x(θ')_e⟩`, and `o = 1`
  obtain ⟨w, hw0, hwe, hwk, hwli⟩ := exists_orth_linearIndependent (hP1' θ' hθ1) hA0
  let W : Fin 1 × Fin n → ℝ := fun q => w q.2
  let o : Fin 1 → ℝ := fun _ => 1
  let p : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ := Sum.elim (Sum.elim θ' W) o
  -- the gradients of the balances are independent at `p`
  have hp : LinearIndependent ℝ fun i => grad (Λ i) p :=
    (((hP2' θ' hθ2).layer (r := r) hnb (by omega) (V := W) fun t => ⟨0, hwk _⟩).readoutBal
      (r := r) (fun _ _ h => h) (by omega) (w := o) fun _ => one_ne_zero).comp
      eB.symm eB.symm.injective
  -- `u_0(p) = 0`, and `u_0` moves along the coefficient field of `δ^{(r-1)e}`
  have hρ : eval p (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) = 0 := by
    rw [eval_rename]
    show eval (Sum.elim θ' W) ((𝔞.pre 1 x 0).coeff 0) = 0
    rw [eval_coeff_pre]
    exact hw0
  have hk₀ : evalFDeriv (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) p
      (polyEval (P (x, ⟨(r - 1) * e, hN⟩)) p) ≠ 0 := by
    have hu : eval (p ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff 0) = 0 := by
      rw [← eval_rename]; exact hρ
    refine (evalFDeriv_pre_coeffFam_layer_one (r := r) hz x hN hu).trans_ne ?_
    have h1 : eval (p ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff e) ≠ 0 := by
      show eval (Sum.elim θ' W) _ ≠ 0
      rw [eval_coeff_pre]
      exact hwe
    have h2 := eval_dot_coeff_pre_ne_zero (𝔞 := 𝔞) x (θ := p ∘ Sum.inl) (k := ⟨0, hn0⟩)
      (hA0 _)
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero one_ne_zero hr0) (pow_ne_zero _ h1)) h2
  -- the open conditions of `hcov` near `p`
  have hcont : Continuous fun θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ => θ ∘ Sum.inl ∘ Sum.inl :=
    continuous_pi fun _ => continuous_apply _
  have hV : {θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ | eval (θ ∘ Sum.inl ∘ Sum.inl) Pc ≠ 0 ∧
      LinearIndependent ℝ ![fun k => θ (Sum.inl (Sum.inr (0, k))),
        𝔞.A0 x (θ ∘ Sum.inl ∘ Sum.inl)] ∧
      (∀ t, θ (Sum.inl (Sum.inr (0, 𝔞.nb t))) ≠ 0) ∧ θ (Sum.inr 0) ≠ 0} ∈ 𝓝 p := by
    have ha : ∀ᶠ θ in 𝓝 p, eval (θ ∘ Sum.inl ∘ Sum.inl) Pc ≠ 0 :=
      ((MvPolynomial.continuous_eval Pc).comp hcont).continuousAt.eventually_ne hθc
    have hA : Continuous fun θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ =>
        𝔞.A0 x (θ ∘ Sum.inl ∘ Sum.inl) :=
      continuous_pi fun k => (MvPolynomial.continuous_eval _).comp hcont
    have hf : Continuous fun θ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ =>
        ![fun k => θ (Sum.inl (Sum.inr (0, k))), 𝔞.A0 x (θ ∘ Sum.inl ∘ Sum.inl)] :=
      (continuous_pi fun k => continuous_apply _).matrixVecCons
        (hA.matrixVecCons continuous_const)
    have hwp : LinearIndependent ℝ ![fun k => p (Sum.inl (Sum.inr (0, k))),
        𝔞.A0 x (p ∘ Sum.inl ∘ Sum.inl)] := hwli
    have hb : ∀ᶠ θ in 𝓝 p, LinearIndependent ℝ ![fun k => θ (Sum.inl (Sum.inr (0, k))),
        𝔞.A0 x (θ ∘ Sum.inl ∘ Sum.inl)] :=
      hf.continuousAt.eventually hwp.eventually
    have hc' : ∀ᶠ θ in 𝓝 p, ∀ t, θ (Sum.inl (Sum.inr (0, 𝔞.nb t))) ≠ 0 :=
      eventually_all.2 fun t => (continuous_apply _).continuousAt.eventually_ne (hwk _)
    have hd : ∀ᶠ θ in 𝓝 p, θ (Sum.inr 0) ≠ 0 :=
      (continuous_apply _).continuousAt.eventually_ne one_ne_zero
    exact ha.and (hb.and (hc'.and hd))
  -- the base point `q`
  obtain ⟨q, hqV, hqρ, hker, hsurj, hrk', hrk, hqdim⟩ :=
    exists_mem_zero_lieEval_eq_ker P Q Λ hΛ hmax hp hρ hk₀ hV
  have hcovq : 𝔞.Cov r q := by
    have hu0q : eval (q ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff 0) = 0 := by
      rw [← eval_rename]; exact hqρ
    refine hcov' q hqV.1 hqV.2.1 ?_ hqV.2.2.1 hqV.2.2.2
    rw [← Sum.elim_comp_inl_inr (q ∘ Sum.inl), eval_coeff_pre] at hu0q
    exact hu0q
  -- Lemma `app-m-lem:forms`
  have hrk'' : ∀ᶠ b in 𝓝 q,
      finrank ℝ (liftEval (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) b) =
        finrank ℝ (liftEval (coeffFam N (𝔞.layer r 1).readout) (𝔞.formLift r N) q) := by
    rw [hψe]; exact hrk'
  have htop := vertL_formLift_eq_top hr hN0 hcovq Λ (fun θ h i => h _) hsurj hker hrk''
  -- every vertical vector is a smooth combination of elements of the lifted Lie algebra
  obtain ⟨θ, hθ⟩ := exists_add_le_lieDim_layer_succ 𝔞 hN0 hr hn m q fun φ =>
    exists_forall_eq_sum_smul (X := coeffFam N (𝔞.layer r 1).readout) (ψ := 𝔞.formLift r N)
      (fun k => contDiff_polyEval _) (𝔞.contDiff_formLift r N) hrk hrk'' htop φ
  -- the count (equation `app-m-eq:count`)
  refine ⟨θ, ?_⟩
  have hq : lieDim (coeffFam N (𝔞.layer r 1).readout) q + s =
      Fintype.card ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) := hqdim
  have hκ : ∀ M, Fintype.card (𝔞.layer r M).κ = Fintype.card 𝔞.κ + Fintype.card 𝔞.τ :=
    fun M => Fintype.card_sum
  have hτ : ∀ M, Fintype.card (𝔞.layer r M).τ = M := fun M => Fintype.card_fin M
  have hcard : ∀ M, Fintype.card (ι ⊕ Fin M × Fin n) = Fintype.card ι + M * n := fun M => by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hO, hcard, hs, hκ, hτ] at hq
  rw [hcard, hκ, hτ, add_one_mul]
  generalize m * n = M at hθ ⊢
  omega

end FeatSys

end ConservationLaws.Unified
