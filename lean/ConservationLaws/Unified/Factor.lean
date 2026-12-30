/-
Lemma `app-m-lem:factor` (Appendix D, sections/appendix/d-monomial.tex, "Layers of width one"):
the rank of the coefficient fields of the functions `T(s) g(ϑ)^μ` of `(ϑ, s)` is at least the
rank of the coefficient fields of the functions `g`, if the constant coefficients `g_0` are
nonzero polynomials, `T ≠ 0` and `μ ≥ 1`.

* `PS.cderiv a A`: the derivative `∂/∂θ_a` applied to every coefficient of `A`; it satisfies
  the Leibniz rule (`PS.cderiv_mul`, `PS.cderiv_pow`), so that in `ϑ` the derivative of
  `T g^{n+1}` is `(n + 1) T g^n ∇_ϑ g` (`pderiv_coeff_factor`, coefficientwise as a Cauchy
  product).
* `exists_locSpan_triangular`: where the leading coefficient `(n + 1) T g_0^n` does not vanish,
  the triangular system can be solved: the field `∇_ϑ g_j`, extended to `(ϑ, s)`, is a
  combination of the coefficient fields `∇(T g^μ)_i`, `i ≤ j`, with coefficient functions which
  are smooth there (`LocSpan`).
* `word_related_on`: Lemma `app-lem:rankfacts` (iv) on an open set; the components in `ϑ` of
  the words in these fields are the same words in the coefficient fields of the `g`.
* `exists_lieDim_coeffFam_le_factor`: the lemma; `lieDim_coeffFam_lift`: the rank does not
  change under a renaming of the parameters.
* `FeatSys.Complete.layer_one`: adding a homogeneous layer of width one preserves completeness.
-/
import ConservationLaws.Unified.FeatSys
import ConservationLaws.FunctionMultiple
import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

section cderiv

variable {σ : Type*}

/-- The partial derivative `∂/∂θ_a`, applied to every coefficient of a power series. -/
noncomputable def PS.cderiv (a : σ) (A : PS σ) : PS σ :=
  .ofCoeff (Finsupp.mapRange (pderiv a) (map_zero _) A.coeff)

@[simp] theorem PS.coeff_cderiv (a : σ) (A : PS σ) (n : ℕ) :
    (PS.cderiv a A).coeff n = pderiv a (A.coeff n) := by
  simp [PS.cderiv]

theorem PS.cderiv_mul (a : σ) (A B : PS σ) :
    PS.cderiv a (A * B) = PS.cderiv a A * B + A * PS.cderiv a B := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  simp only [PS.coeff_cderiv, Polynomial.coeff_mul, Polynomial.coeff_add, map_sum,
    Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem PS.cderiv_C (a : σ) (c : MvPolynomial σ ℝ) :
    PS.cderiv a (Polynomial.C c) = Polynomial.C (pderiv a c) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  simp only [PS.coeff_cderiv, Polynomial.coeff_C]
  split_ifs <;> simp

theorem PS.cderiv_pow (a : σ) (A : PS σ) (n : ℕ) :
    PS.cderiv a (A ^ (n + 1)) = Polynomial.C (C ((n + 1 : ℕ) : ℝ)) * A ^ n * PS.cderiv a A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, PS.cderiv_mul, ih]
    simp only [map_natCast]
    push_cast
    ring

/-- Renaming the variables along an injective map commutes with the derivatives. -/
theorem PS.cderiv_lift {τ : Type*} {f : σ → τ} (hf : Function.Injective f) (a : σ) (A : PS σ) :
    PS.cderiv (f a) (PS.lift f A) = PS.lift f (PS.cderiv a A) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  simp [PS.lift, Polynomial.coeff_map, pderiv_rename hf]

/-- A polynomial in other variables has derivative zero. -/
theorem pderiv_rename_of_notMem {τ : Type*} (f : σ → τ) {b : τ} (hb : ∀ a, f a ≠ b)
    (p : MvPolynomial σ ℝ) : pderiv b (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    simp [hp, pderiv_X, hb a]

theorem PS.coeff_zero_pow (A : PS σ) (n : ℕ) : (A ^ n).coeff 0 = A.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih, pow_succ]

end cderiv

end Unified

/-! ### Combinations with smooth coefficients, and fields related on an open set -/

section onOpen

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J K : Type*}

namespace LocSpan

variable {B : J → E → E} {U : Set E}

theorem congr_on {Y Y' : E → E} (hY : LocSpan B U Y) (h : ∀ θ ∈ U, Y' θ = Y θ) :
    LocSpan B U Y' := by
  cases hY with
  | of hψ hZ h' => exact .of hψ hZ fun θ hθ => (h θ hθ).trans (h' θ hθ)
  | add h₁ h₂ h' => exact .add h₁ h₂ fun θ hθ => (h θ hθ).trans (h' θ hθ)

/-- Multiplication by a function which is smooth on `U`. -/
theorem fun_smul {ψ : E → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) {Y : E → E} (hY : LocSpan B U Y) :
    LocSpan B U fun θ => ψ θ • Y θ := by
  induction hY with
  | of hφ hZ h => exact .of (hψ.mul hφ) hZ fun θ hθ => by rw [h θ hθ, smul_smul]
  | add _ _ h ih₁ ih₂ => exact .add ih₁ ih₂ fun θ hθ => by rw [h θ hθ, smul_add]

theorem sum {Y₀ : E → E} (h₀ : LocSpan B U Y₀) (s : Finset K) {Y : K → E → E}
    (hY : ∀ k ∈ s, LocSpan B U (Y k)) : LocSpan B U (∑ k ∈ s, Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (h₀.const_smul 0).congr_on fun θ _ => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (hY a (by simp)) (ih fun k hk => hY k (by simp [hk])) fun _ _ => rfl

/-- The words in fields which are combinations of elements of `Lie{B k}` with coefficient
functions smooth on `U` are again such combinations. -/
theorem _root_.ConservationLaws.locSpan_word (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hU : IsOpen U)
    {C : K → E → E} (hC : ∀ k, LocSpan B U (C k)) {w : List K} (hw : w ≠ []) :
    LocSpan B U (word C w) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons k w ih =>
    cases w with
    | nil => exact hC k
    | cons k' w => exact (hC k).bracket hB hU (ih (by simp))

end LocSpan

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- If `π ∘ V = V' ∘ π` and `π ∘ W = W' ∘ π` on an open set `U`, then
`π ∘ [V, W] = [V', W'] ∘ π` on `U`. -/
theorem lieBracket_related_on (π : E →L[ℝ] E') {U : Set E} (hU : IsOpen U) {V W : E → E}
    {V' W' : E' → E'} (hV : ContDiffOn ℝ ∞ V U) (hW : ContDiffOn ℝ ∞ W U)
    (hV' : Differentiable ℝ V') (hW' : Differentiable ℝ W')
    (hVV' : ∀ p ∈ U, π (V p) = V' (π p)) (hWW' : ∀ p ∈ U, π (W p) = W' (π p)) {p : E}
    (hp : p ∈ U) : π (lieBracket ℝ V W p) = lieBracket ℝ V' W' (π p) := by
  have key : ∀ {Q : E → E} {Q' : E' → E'}, ContDiffOn ℝ ∞ Q U → Differentiable ℝ Q' →
      (∀ p ∈ U, π (Q p) = Q' (π p)) → ∀ v, π (fderiv ℝ Q p v) = fderiv ℝ Q' (π p) (π v) := by
    intro Q Q' hQ hQ' hQQ' v
    have dQ : DifferentiableAt ℝ Q p :=
      (hQ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun p => π (Q p)) (π.comp (fderiv ℝ Q p)) p :=
      π.hasFDerivAt.comp p dQ.hasFDerivAt
    have h2 : HasFDerivAt (fun p => Q' (π p)) ((fderiv ℝ Q' (π p)).comp π) p :=
      (hQ' _).hasFDerivAt.comp p π.hasFDerivAt
    have e : (fun p => Q' (π p)) =ᶠ[𝓝 p] fun p => π (Q p) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => (hQQ' q hq).symm
    exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq e).unique h2) v
  rw [lieBracket_eq, lieBracket_eq, map_sub, key hW hW' hWW', key hV hV' hVV', hVV' p hp,
    hWW' p hp]

/-- **Lemma `app-lem:rankfacts` (iv) on an open set**: if `π ∘ B k = B' k ∘ π` on the open set
`U`, for fields `B k` which are smooth on `U`, then the same holds for all words. -/
theorem word_related_on (π : E →L[ℝ] E') {U : Set E} (hU : IsOpen U) {B : J → E → E}
    {B' : J → E' → E'} (hB : ∀ k, ContDiffOn ℝ ∞ (B k) U) (hB' : ∀ k, ContDiff ℝ ∞ (B' k))
    (h : ∀ k, ∀ p ∈ U, π (B k p) = B' k (π p)) (w : List J) :
    ContDiffOn ℝ ∞ (word B w) U ∧ ∀ p ∈ U, π (word B w p) = word B' w (π p) := by
  induction w with
  | nil => exact ⟨contDiffOn_const, fun p _ => by simp⟩
  | cons k w ih =>
    cases w with
    | nil => exact ⟨hB k, h k⟩
    | cons k' w =>
      simp only [word_cons_cons]
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · exact (((hB k).contDiffAt (hU.mem_nhds hp)).lieBracket_vectorField
          (ih.1.contDiffAt (hU.mem_nhds hp)) (by simp)).contDiffWithinAt
      · exact lieBracket_related_on π hU (hB k) ih.1 (hB' k).differentiable_top
          (contDiff_word hB' _).differentiable_top (h k) ih.2 hp

/-- **Solving a triangular system with smooth coefficients.** Let `Φ_l`, `l < N`, be
combinations of elements of `Lie{B k}` with coefficient functions smooth on the open set `U`,
and suppose that `π (Φ_l) = ∑_{m ≤ l} h_{l-m} D_m` on `U`, where `h_0` does not vanish on `U`.
Then every `D_l`, `l < N`, is `π (Y_l)` on `U` for such a combination `Y_l`. -/
theorem exists_locSpan_triangular {F' : Type*} [AddCommGroup F'] [Module ℝ F'] (π : E →ₗ[ℝ] F')
    {B : J → E → E} {U : Set E} {N : ℕ} (Φ : ℕ → E → E) (hΦ : ∀ l < N, LocSpan B U (Φ l)) (h : ℕ → E → ℝ)
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (h0 : ∀ θ ∈ U, h 0 θ ≠ 0) (D : ℕ → E → F')
    (hD : ∀ l < N, ∀ θ ∈ U, π (Φ l θ) = ∑ m ∈ Finset.range (l + 1), h (l - m) θ • D m θ) :
    ∃ Y : ℕ → E → E, ∀ l < N, LocSpan B U (Y l) ∧ ∀ θ ∈ U, π (Y l θ) = D l θ := by
  have key : ∀ l ≤ N, ∃ Y : ℕ → E → E,
      ∀ m < l, LocSpan B U (Y m) ∧ ∀ θ ∈ U, π (Y m θ) = D m θ := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨Y, hY⟩ := ih (by omega)
      set Ynew : E → E := fun θ =>
        (h 0 θ)⁻¹ • (Φ l θ - ∑ m ∈ Finset.range l, h (l - m) θ • Y m θ) with hYnew
      refine ⟨fun m => if m = l then Ynew else Y m, fun m hm => ?_⟩
      by_cases hml : m = l
      · subst hml
        simp only [ite_true]
        constructor
        · have hs : LocSpan B U (∑ m' ∈ Finset.range m, fun θ => h (m - m') θ • Y m' θ) :=
            LocSpan.sum (hΦ 0 (by omega)) _ fun m' hm' =>
              (hY m' (Finset.mem_range.mp hm')).1.fun_smul (hh _).contDiffOn
          have hd : LocSpan B U fun θ => Φ m θ - ∑ m' ∈ Finset.range m, h (m - m') θ • Y m' θ :=
            .add (hΦ m (by omega)) (hs.const_smul (-1)) fun θ _ => by
              simp [Finset.sum_apply, sub_eq_add_neg]
          exact hd.fun_smul ((hh 0).contDiffOn.inv h0)
        · intro θ hθ
          have e1 : ∑ m' ∈ Finset.range m, h (m - m') θ • π (Y m' θ)
              = ∑ m' ∈ Finset.range m, h (m - m') θ • D m' θ :=
            Finset.sum_congr rfl fun m' hm' => by
              rw [(hY m' (Finset.mem_range.mp hm')).2 θ hθ]
          simp only [hYnew, map_smul, map_sub, map_sum, e1, hD m (by omega) θ hθ,
            Finset.sum_range_succ, Nat.sub_self, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ (h0 θ hθ), one_smul]
      · simp only [hml, ite_false]
        exact hY m (by omega)
  obtain ⟨Y, hY⟩ := key N le_rfl
  exact ⟨Y, hY⟩

end onOpen

namespace Unified

open MvPolynomial Set Module VectorField Filter
open scoped Topology ContDiff

theorem analyticOnNhd_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun x : σ → ℝ => eval x p) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ).analyticOnNhd _)

/-- **Renaming the parameters**: along an equivalence `e`, the rank of the coefficient fields
is transported (used for Lemma `app-m-lem:factor`). -/
theorem lieDim_coeffFam_lift {σ σ' 𝒳 : Type*} [Fintype σ] [Fintype σ'] (e : σ ≃ σ') (N : ℕ)
    (g : 𝒳 → PS σ) (θ' : σ' → ℝ) :
    lieDim (coeffFam N fun x => PS.lift e (g x)) θ' = lieDim (coeffFam N g) (θ' ∘ e) := by
  let π : (σ' → ℝ) ≃L[ℝ] (σ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e).toContinuousLinearEquiv
  have h := lieDim_eq_of_equiv π 0 (B := coeffFam N fun x => PS.lift e (g x))
    (B' := coeffFam N g) (fun k => contDiff_polyEval _) (fun k => contDiff_polyEval _) ?_ θ'
  · simp only [π, add_zero] at h
    exact h.symm
  · intro k p
    funext i
    simp [π, coeffFam, gradCoeff, PS.lift, Polynomial.coeff_map, pderiv_rename e.injective,
      eval_rename]
    rfl

section factor

variable {σ S 𝒳 : Type*} [Fintype σ] [Fintype S]

/-- The projection `θ ↦ θ ∘ Sum.inl` onto the first block of parameters. -/
noncomputable def projInl : (σ ⊕ S → ℝ) →L[ℝ] (σ → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)

@[simp] theorem projInl_apply (θ : σ ⊕ S → ℝ) (i : σ) : projInl θ i = θ (Sum.inl i) := rfl

/-- The factor `μ T g^{μ-1}` (with `μ = n + 1`) of the derivative of `T g^μ` in `ϑ`. -/
noncomputable def factorCoeff (T : MvPolynomial S ℝ) (g : PS σ) (n : ℕ) : PS (σ ⊕ S) :=
  Polynomial.C (rename Sum.inr T) *
    (Polynomial.C (C ((n + 1 : ℕ) : ℝ)) * PS.lift Sum.inl g ^ n)

theorem factorCoeff_coeff_zero (T : MvPolynomial S ℝ) (g : PS σ) (n : ℕ) :
    (factorCoeff T g n).coeff 0 =
      rename Sum.inr T * (C ((n + 1 : ℕ) : ℝ) * rename Sum.inl (g.coeff 0) ^ n) := by
  simp [factorCoeff, PS.coeff_zero_pow, PS.lift, Polynomial.coeff_map]

/-- The derivative in `ϑ_i` of the coefficient `l` of `T g^{n+1}` is the Cauchy product of the
coefficients of `∂g/∂ϑ_i` and of `(n + 1) T g^n`. -/
theorem pderiv_coeff_factor (T : MvPolynomial S ℝ) (g : PS σ) (n : ℕ) (i : σ) (l : ℕ) :
    pderiv (Sum.inl i) ((Polynomial.C (rename Sum.inr T) * PS.lift Sum.inl g ^ (n + 1)).coeff l)
      = ∑ m ∈ Finset.range (l + 1),
          rename Sum.inl (pderiv i (g.coeff m)) * (factorCoeff T g n).coeff (l - m) := by
  rw [← PS.coeff_cderiv, PS.cderiv_mul, PS.cderiv_C,
    pderiv_rename_of_notMem Sum.inr (fun _ => Sum.inr_ne_inl), PS.cderiv_pow,
    PS.cderiv_lift Sum.inl_injective]
  have e : Polynomial.C 0 * PS.lift Sum.inl g ^ (n + 1) + Polynomial.C (rename Sum.inr T) *
      (Polynomial.C (C ((n + 1 : ℕ) : ℝ)) * PS.lift Sum.inl g ^ n *
        PS.lift Sum.inl (PS.cderiv i g)) = PS.lift Sum.inl (PS.cderiv i g) * factorCoeff T g n := by
    simp only [factorCoeff, map_zero, zero_mul, zero_add]
    ring
  rw [e, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (PS.lift Sum.inl (PS.cderiv i g)).coeff a * (factorCoeff T g n).coeff b)]
  simp [PS.lift, Polynomial.coeff_map]

/-- **Lemma `app-m-lem:factor`** (Appendix D, "Layers of width one"). Let `g x`, `x ∈ 𝒳`, be
functions of `ϑ ∈ ℝ^σ` with values in power series whose constant coefficients are nonzero
polynomials, let `T` be a nonzero polynomial in `s ∈ ℝ^S` and `μ ≥ 1`. The rank of the
coefficient fields of the functions `T(s) g_x(ϑ)^μ` of `(ϑ, s)` at some point is at least the
rank of the coefficient fields of the `g_x` at `ϑ`. -/
theorem exists_lieDim_coeffFam_le_factor (N : ℕ) (g : 𝒳 → PS σ) {T : MvPolynomial S ℝ}
    (hT : T ≠ 0) {μ : ℕ} (hμ : 1 ≤ μ) (hg : ∀ x, (g x).coeff 0 ≠ 0) (ϑ : σ → ℝ) :
    ∃ θ : σ ⊕ S → ℝ, lieDim (coeffFam N g) ϑ ≤
      lieDim (coeffFam N fun x =>
        Polynomial.C (rename Sum.inr T) * PS.lift Sum.inl (g x) ^ μ) θ := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, μ = n + 1 := ⟨μ - 1, by omega⟩
  set F : 𝒳 → PS (σ ⊕ S) := fun x =>
    Polynomial.C (rename Sum.inr T) * PS.lift Sum.inl (g x) ^ (n + 1) with hF
  set B := coeffFam N F with hBdef
  have hBs : ∀ k, ContDiff ℝ ∞ (B k) := fun k => contDiff_polyEval _
  have hAs : ∀ k, ContDiff ℝ ∞ (coeffFam N g k) := fun k => contDiff_polyEval _
  -- (a) finitely many coefficient fields suffice
  obtain ⟨s, hs⟩ := exists_finset_lieEval_eq hAs ϑ
  set A : s → (σ → ℝ) → σ → ℝ := fun k => coeffFam N g k with hAdef
  set X0 : Finset 𝒳 := s.image Prod.fst with hX0
  -- (b) a point near `ϑ` where the rank is not smaller and no `(g x)_0`, `x ∈ X0`, vanishes
  set P : MvPolynomial σ ℝ := ∏ x ∈ X0, (g x).coeff 0 with hPdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => hg x
  have hev : ∀ᶠ p in 𝓝 ϑ, lieDim A ϑ ≤ lieDim A p := by
    have h := eventually_lieDim_le' (Λ := ℝ) (W := fun _ => A)
      (fun k => (hAs k).comp contDiff_snd) 0 ϑ
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually h
  have hdense : Dense {p : σ → ℝ | eval p P ≠ 0} := by
    obtain ⟨p₀, hp₀⟩ : ∃ p₀ : σ → ℝ, eval p₀ P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hP (MvPolynomial.funext fun x => by simp [hc x])
    exact dense_setOf_ne_zero_of_analytic (analyticOnNhd_eval P) hp₀
  obtain ⟨ϑ', hϑ'1, hϑ'2⟩ := mem_closure_iff_nhds.mp (hdense ϑ) _ hev
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S → ℝ, eval s₀ T ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hT (MvPolynomial.funext fun x => by simp [hc x])
  set θ : σ ⊕ S → ℝ := Sum.elim ϑ' s₀ with hθdef
  set U : Set (σ ⊕ S → ℝ) := {p | eval (p ∘ Sum.inr) T ≠ 0} ∩
    ⋂ x ∈ X0, {p | eval (p ∘ Sum.inl) ((g x).coeff 0) ≠ 0} with hUdef
  have hcont : ∀ (q : MvPolynomial σ ℝ), Continuous fun p : σ ⊕ S → ℝ => eval (p ∘ Sum.inl) q :=
    fun q => (contDiff_eval (n := 0) q).continuous.comp (continuous_pi fun i => continuous_apply _)
  have hU : IsOpen U := by
    refine (isOpen_ne_fun ((contDiff_eval (n := 0) T).continuous.comp
      (continuous_pi fun i => continuous_apply _)) continuous_const).inter
      (isOpen_biInter_finset fun x _ => isOpen_ne_fun (hcont _) continuous_const)
  have hθU : θ ∈ U := by
    refine ⟨hs₀, mem_iInter₂.mpr fun x hx => ?_⟩
    have h2 : eval ϑ' P ≠ 0 := hϑ'2
    rw [hPdef, map_prod] at h2
    exact Finset.prod_ne_zero_iff.mp h2 x hx
  have hπθ : projInl θ = ϑ' := rfl
  -- (c) the fields `∇_ϑ (g x)_j`, extended to `(ϑ, s)`, are combinations of the coefficient
  -- fields of the `T g_x^μ` with coefficient functions smooth on `U`
  have hY : ∀ k : s, ∃ Y : (σ ⊕ S → ℝ) → σ ⊕ S → ℝ,
      LocSpan B U Y ∧ ∀ p ∈ U, projInl (Y p) = A k (projInl p) := by
    rintro ⟨⟨x, j⟩, hk⟩
    have hx : x ∈ X0 := Finset.mem_image_of_mem Prod.fst hk
    have h0 : ∀ p ∈ U, eval p ((factorCoeff T (g x) n).coeff 0) ≠ 0 := by
      intro p hp
      rw [factorCoeff_coeff_zero]
      simp only [map_mul, map_pow, eval_rename, eval_C]
      exact mul_ne_zero hp.1 (mul_ne_zero (by positivity)
        (pow_ne_zero _ (mem_iInter₂.mp hp.2 x hx)))
    have hD : ∀ l < N, ∀ p ∈ U, (projInl : (σ ⊕ S → ℝ) →L[ℝ] σ → ℝ).toLinearMap
        (polyEval (gradCoeff (F x) l) p) = ∑ m ∈ Finset.range (l + 1),
          eval p ((factorCoeff T (g x) n).coeff (l - m)) •
            polyEval (gradCoeff (g x) m) (projInl p) := by
      intro l _ p _
      funext i
      simp only [ContinuousLinearMap.coe_coe, projInl_apply, polyEval_apply, gradCoeff, hF,
        pderiv_coeff_factor, map_sum, map_mul, eval_rename, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    obtain ⟨Y, hYl⟩ := exists_locSpan_triangular
      (projInl : (σ ⊕ S → ℝ) →L[ℝ] σ → ℝ).toLinearMap (B := B) (U := U) (N := N)
      (fun l => polyEval (gradCoeff (F x) l))
      (fun l hl => .of (ψ := fun _ => 1) contDiffOn_const (LieSpan.gen (x, ⟨l, hl⟩))
        fun p _ => by simp [hBdef, coeffFam])
      (fun k p => eval p ((factorCoeff T (g x) n).coeff k)) (fun k => contDiff_eval _) h0
      (fun m p => polyEval (gradCoeff (g x) m) (projInl p)) hD
    exact ⟨Y j, (hYl j j.2).1, (hYl j j.2).2⟩
  choose Y hYl hYrel using hY
  -- (d) the words in the `A k` at `ϑ'` are projections of elements of `ev_θ Lie{B}`
  have hle : lieEval A ϑ' ≤
      (lieEval B θ).map (projInl : (σ ⊕ S → ℝ) →L[ℝ] σ → ℝ).toLinearMap := by
    rw [lieEval_eq_span_word (B := A) (fun k => hAs k)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hr := (word_related_on projInl hU (fun k => (hYl k).contDiffOn hBs)
      (fun k => hAs k) hYrel w).2 θ hθU
    rw [hπθ] at hr
    exact Submodule.mem_map.mpr ⟨_, (locSpan_word hBs hU hYl hw).mem_lieEval hθU, hr⟩
  refine ⟨θ, ?_⟩
  calc lieDim (coeffFam N g) ϑ = lieDim A ϑ := by unfold lieDim; rw [hs]
    _ ≤ lieDim A ϑ' := hϑ'1
    _ ≤ finrank ℝ ((lieEval B θ).map
        (projInl : (σ ⊕ S → ℝ) →L[ℝ] σ → ℝ).toLinearMap) := Submodule.finrank_mono hle
    _ ≤ lieDim B θ := Submodule.finrank_map_le _ _

end factor

/-! ### Layers of width one -/

section lift

variable {σ τ υ : Type*}

theorem PS.lift_coeff (f : σ → τ) (A : PS σ) (k : ℕ) :
    (PS.lift f A).coeff k = rename f (A.coeff k) := by
  simp [PS.lift, Polynomial.coeff_map]

theorem PS.lift_eq_mapRingHom (f : σ → τ) (A : PS σ) :
    PS.lift f A = Polynomial.mapRingHom (rename f : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom A := rfl

theorem PS.lift_lift (f : σ → τ) (f' : τ → υ) (A : PS σ) :
    PS.lift f' (PS.lift f A) = PS.lift (f' ∘ f) A := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  simp only [PS.lift_coeff, rename_rename]

theorem PS.lift_var (f : σ → τ) (i : σ) : PS.lift f (PS.var i) = PS.var (f i) := by
  simp [PS.lift, PS.var]

end lift

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] {n : ℕ}

/-- The renaming `ι ⊕ Fin n ≃ ι ⊕ Fin 1 × Fin n` of the parameters which sends the output
weight `w_k` to the weight `v_{0,k}` of a layer of width one. -/
def layerOneEquiv (ι : Type*) (n : ℕ) : ι ⊕ Fin n ≃ ι ⊕ Fin 1 × Fin n :=
  Equiv.sumCongr (Equiv.refl ι)
    { toFun := fun k => (0, k)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }

/-- The pre-activation of a layer of width one is the readout, with renamed parameters. -/
theorem pre_one_eq_lift (𝔞 : FeatSys ι 𝒳 n) (x : 𝒳) :
    𝔞.pre 1 x 0 = PS.lift (layerOneEquiv ι n) (𝔞.readout x) := by
  rw [readout, PS.lift_eq_mapRingHom, map_sum, pre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← PS.lift_eq_mapRingHom, ← PS.lift_eq_mapRingHom, PS.lift_var, PS.lift_lift]
  rfl

/-- The readout of a layer of width one: `v_0 · (∑_k w_{0,k} a_{x,k})^r`. -/
theorem layer_one_readout (𝔞 : FeatSys ι 𝒳 n) (r : ℕ) (x : 𝒳) :
    (𝔞.layer r 1).readout x =
      Polynomial.C (rename Sum.inr (X 0)) * PS.lift Sum.inl (𝔞.pre 1 x 0) ^ r := by
  rw [readout, Fin.sum_univ_one]
  change PS.var _ * PS.lift Sum.inl (𝔞.pre 1 x 0 ^ r) = _
  rw [PS.lift_eq_mapRingHom, map_pow, ← PS.lift_eq_mapRingHom]
  simp [PS.var]

/-- **Lemma `app-m-lem:factor` for feature systems**: adding a homogeneous layer of width one
preserves completeness, provided the constant coefficients of the readouts are nonzero. -/
theorem Complete.layer_one {𝔞 : FeatSys ι 𝒳 n} {N r : ℕ} (hr : 1 ≤ r) (h : 𝔞.Complete N)
    (hnz : ∀ x, (𝔞.readout x).coeff 0 ≠ 0) : (𝔞.layer r 1).Complete N := by
  obtain ⟨θ₀, hθ₀⟩ := h
  let e := layerOneEquiv ι n
  have hg : ∀ x, (𝔞.pre 1 x 0).coeff 0 ≠ 0 := fun x => by
    rw [pre_one_eq_lift, PS.lift_coeff]
    exact (map_ne_zero_iff _ (rename_injective _ e.injective)).mpr (hnz x)
  obtain ⟨θ, hθ⟩ := exists_lieDim_coeffFam_le_factor (S := Fin 1) N (fun x => 𝔞.pre 1 x 0)
    (X_ne_zero 0) hr hg (θ₀ ∘ e.symm)
  have h1 : lieDim (coeffFam N fun x => 𝔞.pre 1 x 0) (θ₀ ∘ e.symm)
      = lieDim (coeffFam N 𝔞.readout) θ₀ := by
    have e1 : (fun x => 𝔞.pre 1 x 0) = fun x => PS.lift e (𝔞.readout x) :=
      funext fun x => pre_one_eq_lift 𝔞 x
    rw [e1, lieDim_coeffFam_lift e N 𝔞.readout (θ₀ ∘ e.symm)]
    congr 1
    funext i
    simp
  have h2 : (𝔞.layer r 1).readout =
      fun x => Polynomial.C (rename Sum.inr (X 0)) * PS.lift Sum.inl (𝔞.pre 1 x 0) ^ r :=
    funext (layer_one_readout 𝔞 r)
  refine ⟨θ, ?_⟩
  rw [h2]
  show Fintype.card (ι ⊕ Fin 1 × Fin n) + 1 ≤ _ + Fintype.card (𝔞.κ ⊕ 𝔞.τ) + Fintype.card (Fin 1)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end FeatSys

end Unified

end ConservationLaws
