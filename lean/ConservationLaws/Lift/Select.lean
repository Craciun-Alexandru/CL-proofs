/-
**Choice of the base point** in the proof of Lemma `app-m-lem:forms` (Appendix D,
`sections/appendix/d-monomial.tex`).

Let `X k = polyEval (P k)` be polynomial vector fields on `σ → ℝ`, `ψ k` polynomial maps to
`β → ℝ`, and `Λ_1, …, Λ_s` polynomial first integrals of the Lie algebra of the `X k` with
`dim ev_θ Lie{X} + s = |σ|` at some point. Near a point `p` where the gradients of the `Λ_i`
are independent and where a polynomial `ρ` vanishes with `Dρ(p) X_{k₀}(p) ≠ 0`, there is a
point `q` of the level set `{ρ = 0}` at which `ev Lie{X} = ker dΛ` near `q`, `dΛ(q)` is onto,
and the dimensions of `ev Lie{X}` and of the lifted space `S(b) = liftEval X ψ b` are constant
near `q`. These are the hypotheses of `LiftTL.eventually_forall_vertL_eq_zero`.

* `exists_analytic_forall_lieDim_le`: for analytic fields on a finite-dimensional space the
  maximal value of `lieDim` is attained wherever a certain analytic function, not identically
  zero, does not vanish;
* `eventually_lieDim_ge`: lower semicontinuity of `lieDim`;
* `LiftTL.finrank_liftEval_eq_lieDim`: `dim S(b)` is the rank of a polynomial family on
  `σ ⊕ β → ℝ` at any point over `b`;
* `LiftTL.finrank_liftEval_integralCurve`: `dim S(b)` is constant along integral curves of `X k`;
* `LiftTL.exists_mem_zero_lieEval_eq_ker`: the choice of the base point.
-/
import ConservationLaws.Generic
import ConservationLaws.Lift.Propagate
import ConservationLaws.ForMathlib.IntegralCurveRank
import ConservationLaws.ForMathlib.IntegralCurveCrossing
import ConservationLaws.Unified.Invariants

set_option linter.unusedSectionVars false

namespace MvPolynomial

open Set

variable {σ : Type*} [Fintype σ]

/-- Polynomial functions are analytic. -/
theorem analyticOnNhd_eval (f : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun x : σ → ℝ => eval x f) univ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : σ → ℝ => a) univ)
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    simpa using hp.mul ((ContinuousLinearMap.proj i : (σ → ℝ) →L[ℝ] ℝ).analyticOnNhd univ)

/-- Polynomial vector fields are analytic. -/
theorem analyticOnNhd_polyEval (P : σ → MvPolynomial σ ℝ) : AnalyticOnNhd ℝ (polyEval P) univ :=
  AnalyticOnNhd.pi fun i => analyticOnNhd_eval (P i)

end MvPolynomial

namespace ConservationLaws

open Set Module Filter MvPolynomial
open scoped Topology ContDiff

section generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}

variable [FiniteDimensional ℝ E]

/-- The dimension `lieDim B` attains its maximal value. -/
theorem exists_forall_lieDim_le (B : I → E → E) : ∃ p₀, ∀ p, lieDim B p ≤ lieDim B p₀ := by
  have hbdd : BddAbove (range (lieDim B)) :=
    ⟨finrank ℝ E, by rintro _ ⟨p, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨p₀, hp₀⟩ := Nat.sSup_mem (range_nonempty (lieDim B)) hbdd
  exact ⟨p₀, fun p => hp₀ ▸ le_csSup hbdd ⟨p, rfl⟩⟩

/-- **The maximal value of the rank is generic.** For analytic fields there is an analytic
function `g`, not identically zero, such that `lieDim B` takes its maximal value wherever
`g ≠ 0`. -/
theorem exists_analytic_forall_lieDim_le {B : I → E → E} (hB : ∀ k, AnalyticOnNhd ℝ (B k) univ) :
    ∃ (g : E → ℝ) (p₀ : E), AnalyticOnNhd ℝ g univ ∧ g p₀ ≠ 0 ∧
      ∀ p, g p ≠ 0 → ∀ p', lieDim B p' ≤ lieDim B p := by
  obtain ⟨p₀, hp₀⟩ := exists_forall_lieDim_le B
  obtain ⟨g, hg, hg0, hle⟩ := exists_analytic_le_lieDim_of_finiteDimensional hB p₀
  exact ⟨g, p₀, hg, hg0, fun p hp p' => (hp₀ p').trans (hle p hp)⟩

/-- **Lower semicontinuity of the rank** in the point. -/
theorem eventually_lieDim_ge {B : I → E → E} (hB : ∀ k, ContDiff ℝ ∞ (B k)) (p₀ : E) :
    ∀ᶠ p in 𝓝 p₀, lieDim B p₀ ≤ lieDim B p := by
  have h := eventually_lieDim_le' (W := fun (_ : ℝ) => B) (fun k => (hB k).comp contDiff_snd)
    (0 : ℝ) p₀
  have hc : Tendsto (fun p : E => ((0 : ℝ), p)) (𝓝 p₀) (𝓝 (0, p₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact hc.eventually h

/-- At a point where the rank is maximal it is locally constant. -/
theorem eventually_lieDim_eq_of_forall_le {B : I → E → E} (hB : ∀ k, ContDiff ℝ ∞ (B k))
    {p₀ : E} (hp₀ : ∀ p, lieDim B p ≤ lieDim B p₀) : ∀ᶠ p in 𝓝 p₀, lieDim B p = lieDim B p₀ :=
  (eventually_lieDim_ge hB p₀).mono fun p hp => le_antisymm (hp₀ p) hp

end generic


namespace LiftTL

section lift

variable {I : Type*}

/-- The elements of `Lie{X̃}` do not depend on the second coordinate, so neither does their
evaluation: `ev_{(b, f)} Lie{X̃} = S(b)` for every `f`. -/
theorem lieEval_transLift_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : I → E → E} {φ : I → E → F}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (b : E) (f : F) :
    lieEval (transLift X φ) (b, f) = liftEval X φ b := by
  unfold liftEval lieEval
  congr 1
  ext v
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, (hY.lift_props hX hφ).2.1 (b, 0) f⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, hY, (hY.lift_props hX hφ).2.1 (b, f) 0⟩

variable {σ β : Type*} [Fintype σ] [Fintype β]

/-- The coordinates of `(σ → ℝ) × (β → ℝ)` as functions on `σ ⊕ β`. -/
noncomputable def sumCoord (σ β : Type*) [Fintype σ] [Fintype β] :
    ((σ → ℝ) × (β → ℝ)) ≃L[ℝ] (σ ⊕ β → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow σ β ℝ ℝ).symm.toContinuousLinearEquiv

@[simp] theorem sumCoord_inl (x : σ → ℝ) (f : β → ℝ) (i : σ) :
    sumCoord σ β (x, f) (Sum.inl i) = x i := rfl

@[simp] theorem sumCoord_inr (x : σ → ℝ) (f : β → ℝ) (j : β) :
    sumCoord σ β (x, f) (Sum.inr j) = f j := rfl

/-- The translation lift of the polynomial fields `X k = polyEval (P k)` by the polynomial maps
`θ ↦ (Q k j (θ))_j`, as a polynomial vector field on `σ ⊕ β → ℝ`. -/
noncomputable def liftPoly (P : I → σ → MvPolynomial σ ℝ) (Q : I → β → MvPolynomial σ ℝ) (k : I) :
    σ ⊕ β → MvPolynomial (σ ⊕ β) ℝ :=
  Sum.elim (fun i => rename Sum.inl (P k i)) (fun j => rename Sum.inl (Q k j))

variable (P : I → σ → MvPolynomial σ ℝ) (Q : I → β → MvPolynomial σ ℝ)

theorem contDiff_polyMap (k : I) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun (θ : σ → ℝ) (j : β) => eval θ (Q k j) :=
  contDiff_pi.2 fun j => contDiff_eval (Q k j)

theorem sumCoord_transLift (k : I) (q : (σ → ℝ) × (β → ℝ)) :
    sumCoord σ β (transLift (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) k q) =
      polyEval (liftPoly P Q k) (sumCoord σ β q + 0) := by
  have hc : (sumCoord σ β q) ∘ Sum.inl = q.1 := by
    funext i; obtain ⟨x, f⟩ := q; rfl
  rw [add_zero]
  funext j
  rcases j with i | j
  · obtain ⟨x, f⟩ := q
    simp only [transLift, sumCoord_inl, polyEval_apply, liftPoly, Sum.elim_inl, eval_rename, hc]
  · obtain ⟨x, f⟩ := q
    simp only [transLift, sumCoord_inr, polyEval_apply, liftPoly, Sum.elim_inr, eval_rename, hc]

/-- **`dim S(b)` as the rank of a polynomial family**: for every `f`, the dimension of
`S(b) = liftEval X ψ b` is the dimension of the evaluation at `(b, f)` of the Lie algebra of the
polynomial fields `liftPoly P Q k` on `σ ⊕ β → ℝ`. -/
theorem finrank_liftEval_eq_lieDim (θ : σ → ℝ) (f : β → ℝ) :
    finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) θ) =
      lieDim (fun k => polyEval (liftPoly P Q k)) (sumCoord σ β (θ, f)) := by
  rw [← lieEval_transLift_eq (fun k => contDiff_polyEval (P k)) (fun k => contDiff_polyMap Q k)
    θ f]
  have h := lieDim_eq_of_equiv (sumCoord σ β) 0
    (fun k => contDiff_transLift (fun k => contDiff_polyEval (P k))
      (fun k => contDiff_polyMap Q k) k)
    (fun k => contDiff_polyEval (liftPoly P Q k)) (sumCoord_transLift P Q) (θ, f)
  rw [add_zero] at h
  exact h.symm

/-- **`dim S(b)` is constant along integral curves of `X k₀`** (proof of Lemma
`app-m-lem:forms`): if `c` is an integral curve of `X k₀` on `[a, b]` and
`f(t) = ∫_a^t ψ_{k₀}(c(τ)) dτ`, then `(c, f)` is an integral curve of the lifted field, whose
rank is constant along it. -/
theorem finrank_liftEval_integralCurve (k₀ : I) {a b : ℝ} {c : ℝ → σ → ℝ}
    (hc : ∀ t ∈ Icc a b, HasDerivWithinAt c (polyEval (P k₀) (c t)) (Icc a b) t)
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) (c t)) =
      finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) (c t')) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hcont : ContinuousOn c (Icc a b) := fun t ht => (hc t ht).continuousWithinAt
  -- a continuous extension of `c` to `ℝ`
  obtain ⟨c', hc'c, hc'eq⟩ : ∃ c' : ℝ → σ → ℝ, Continuous c' ∧ ∀ t ∈ Icc a b, c' t = c t :=
    ⟨IccExtend hab ((Icc a b).domRestrict c), continuous_IccExtend_iff.2 hcont.domRestrict,
      fun t ht => IccExtend_of_mem hab _ ht⟩
  have hg : Continuous fun (τ : ℝ) (j : β) => eval (c' τ) (Q k₀ j) :=
    continuous_pi fun j => (MvPolynomial.continuous_eval _).comp hc'c
  -- the second component of the lifted integral curve
  obtain ⟨F, hF⟩ : ∃ F : ℝ → β → ℝ,
      ∀ t ∈ Icc a b, HasDerivAt F (fun j => eval (c t) (Q k₀ j)) t := by
    refine ⟨fun t => ∫ τ in a..t, fun j => eval (c' τ) (Q k₀ j), fun t ht => ?_⟩
    have h := (hg.integral_hasStrictDerivAt a t).hasDerivAt
    simpa only [hc'eq t ht] using h
  have hC : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => sumCoord σ β (c t, F t))
      (polyEval (liftPoly P Q k₀) (sumCoord σ β (c t, F t))) (Icc a b) t := by
    intro t ht
    have h := (sumCoord σ β).hasFDerivAt.comp_hasDerivWithinAt t
      ((hc t ht).prodMk (hF t ht).hasDerivWithinAt)
    have e := sumCoord_transLift P Q k₀ (c t, F t)
    rw [add_zero] at e
    rw [← e]
    exact h
  rw [finrank_liftEval_eq_lieDim P Q (c t) (F t), finrank_liftEval_eq_lieDim P Q (c t') (F t')]
  exact MvPolynomial.lieDim_polyEval_integralCurve (liftPoly P Q) (LieSpan.gen k₀) hC ht ht'

/-- **Choice of the base point** in the proof of Lemma `app-m-lem:forms`. Let `X k = polyEval (P k)`,
`ψ k θ = (Q k j (θ))_j`, and let `Λ_1, …, Λ_s` be polynomials whose differentials vanish on
`ev_θ Lie{X}` at every `θ`, with `dim ev_{θ₁} Lie{X} + s ≥ |σ|` at some `θ₁`. Let the gradients of
the `Λ_i` be independent at `p`, and let `ρ` be a polynomial with `ρ(p) = 0` and
`Dρ(p) X_{k₀}(p) ≠ 0`. Then every neighbourhood of `p` contains a point `q` with `ρ(q) = 0` such
that, with `Λ = (Λ_1, …, Λ_s)`: `ev_b Lie{X} = ker dΛ(b)` for all `b` near `q`, `dΛ(q)` is onto,
`dim S(b)` and `dim ev_b Lie{X}` are constant near `q`, and `dim ev_q Lie{X} + s = |σ|`. -/
theorem exists_mem_zero_lieEval_eq_ker {s : ℕ} (Λ : Fin s → MvPolynomial σ ℝ)
    (hΛ : ∀ θ, lieEval (fun k => polyEval (P k)) θ ≤
      ⨅ i, LinearMap.ker (evalFDeriv (Λ i) θ : (σ → ℝ) →ₗ[ℝ] ℝ))
    (hmax : ∃ θ₁, Fintype.card σ ≤ lieDim (fun k => polyEval (P k)) θ₁ + s)
    {p : σ → ℝ} (hp : LinearIndependent ℝ fun i => Unified.grad (Λ i) p)
    {ρ : MvPolynomial σ ℝ} (hρ : eval p ρ = 0) {k₀ : I}
    (hk₀ : evalFDeriv ρ p (polyEval (P k₀) p) ≠ 0) {V : Set (σ → ℝ)} (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, eval q ρ = 0 ∧
      (∀ᶠ b in 𝓝 q, lieEval (fun k => polyEval (P k)) b =
        LinearMap.ker (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) b :
          (σ → ℝ) →ₗ[ℝ] (Fin s → ℝ))) ∧
      Function.Surjective (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) q) ∧
      (∀ᶠ b in 𝓝 q,
        finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) b) =
          finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) q)) ∧
      (∀ᶠ b in 𝓝 q, lieDim (fun k => polyEval (P k)) b = lieDim (fun k => polyEval (P k)) q) ∧
      lieDim (fun k => polyEval (P k)) q + s = Fintype.card σ := by
  classical
  have hX : ∀ k, ContDiff ℝ ∞ (polyEval (P k)) := fun k => contDiff_polyEval (P k)
  have hT : ∀ k, ContDiff ℝ ∞ (polyEval (liftPoly P Q k)) :=
    fun k => contDiff_polyEval (liftPoly P Q k)
  -- the differential of `Λ`
  have hdΛ : ∀ θ v, fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) θ v =
      fun i => evalFDeriv (Λ i) θ v := by
    intro θ v
    have h : HasFDerivAt (fun θ (i : Fin s) => eval θ (Λ i))
        (ContinuousLinearMap.pi fun i => evalFDeriv (Λ i) θ) θ :=
      hasFDerivAt_pi.2 fun i => hasFDerivAt_eval (Λ i) θ
    rw [h.fderiv]
    rfl
  -- `dΛ(θ)` is onto where the gradients are independent
  have hsurj : ∀ θ, (LinearIndependent ℝ fun i => Unified.grad (Λ i) θ) →
      Function.Surjective (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) θ) := by
    intro θ hli
    let M : Matrix (Fin s) σ ℝ := Matrix.of fun i j => Unified.grad (Λ i) θ j
    have hM : ∀ v, fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) θ v = M.mulVec v := by
      intro v
      rw [hdΛ]
      funext i
      simp [evalFDeriv_apply, Matrix.mulVec, dotProduct, M, Unified.grad, mul_comm]
    have hrank : M.rank = s := by
      rw [← Matrix.finrank_span_range_row]
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin s)
    have htop : LinearMap.range M.mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin]
      exact hrank
    intro w
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 htop w
    exact ⟨v, by rw [hM]; exact hv⟩
  -- `ev_θ Lie{X} ≤ ker dΛ(θ)`
  have hle : ∀ θ, lieEval (fun k => polyEval (P k)) θ ≤
      LinearMap.ker (fderiv ℝ (fun θ (i : Fin s) => eval θ (Λ i)) θ :
        (σ → ℝ) →ₗ[ℝ] (Fin s → ℝ)) := by
    intro θ v hv
    have hv' := Submodule.mem_iInf _ |>.1 (hΛ θ hv)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdΛ]
    funext i
    exact hv' i
  -- independence of the gradients is an open condition
  have hgradc : Continuous fun θ (i : Fin s) => Unified.grad (Λ i) θ :=
    continuous_pi fun i => continuous_pi fun j => MvPolynomial.continuous_eval _
  have hind : ∀ θ, (LinearIndependent ℝ fun i => Unified.grad (Λ i) θ) →
      ∀ᶠ b in 𝓝 θ, LinearIndependent ℝ fun i => Unified.grad (Λ i) b :=
    fun θ hθ => hgradc.continuousAt.eventually (LinearIndependent.eventually hθ)
  -- the set `S` of points where both ranks are maximal
  set S : Set (σ → ℝ) := {θ | (∀ θ', lieDim (fun k => polyEval (P k)) θ' ≤
      lieDim (fun k => polyEval (P k)) θ) ∧
    ∀ θ', finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) θ') ≤
      finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) θ)} with hSdef
  -- `S` is dense
  have hSdense : Dense S := by
    obtain ⟨g₁, θ₁', hg₁, hg₁0, hg₁max⟩ :=
      exists_analytic_forall_lieDim_le (fun k => analyticOnNhd_polyEval (P k))
    obtain ⟨g₂, y₀, hg₂, hg₂0, hg₂max⟩ :=
      exists_analytic_forall_lieDim_le (fun k => analyticOnNhd_polyEval (liftPoly P Q k))
    set f₀ := ((sumCoord σ β).symm y₀).2
    let h₂ : (σ → ℝ) → ℝ := fun θ => g₂ (sumCoord σ β (θ, f₀))
    have hh₂ : AnalyticOnNhd ℝ h₂ univ := by
      intro θ _
      have hpair : AnalyticAt ℝ (fun θ : σ → ℝ => (θ, f₀)) θ :=
        analyticAt_id.prod analyticAt_const
      have hlin : AnalyticAt ℝ ((sumCoord σ β : _ →L[ℝ] (σ ⊕ β → ℝ)) ∘ fun θ : σ → ℝ => (θ, f₀))
          θ := ((sumCoord σ β : _ →L[ℝ] (σ ⊕ β → ℝ)).analyticAt _).comp hpair
      exact (hg₂ _ (mem_univ _)).comp hlin
    have hh₂0 : h₂ ((sumCoord σ β).symm y₀).1 ≠ 0 := by
      simpa [h₂, f₀] using hg₂0
    refine Dense.mono ?_ ((dense_setOf_ne_zero_of_analytic hg₁ hg₁0).inter_of_isOpen_left
      (dense_setOf_ne_zero_of_analytic hh₂ hh₂0) (isOpen_ne_fun hg₁.continuous continuous_const))
    rintro θ ⟨hθ₁, hθ₂⟩
    refine ⟨hg₁max θ hθ₁, fun θ' => ?_⟩
    rw [finrank_liftEval_eq_lieDim P Q θ' 0, finrank_liftEval_eq_lieDim P Q θ f₀]
    exact hg₂max _ hθ₂ _
  -- `S` is invariant along integral curves of `X k₀`
  have hinv : ∀ (a b : ℝ) (c : ℝ → σ → ℝ),
      (∀ t ∈ Icc a b, HasDerivWithinAt c (polyEval (P k₀) (c t)) (Icc a b) t) →
      ∀ t ∈ Icc a b, c t ∈ S → ∀ t' ∈ Icc a b, c t' ∈ S := by
    intro a b c hc t ht hS t' ht'
    have h1 := MvPolynomial.lieDim_polyEval_integralCurve P (LieSpan.gen k₀) hc ht ht'
    have h2 := finrank_liftEval_integralCurve P Q k₀ hc ht ht'
    exact ⟨fun θ' => h1 ▸ hS.1 θ', fun θ' => h2 ▸ hS.2 θ'⟩
  -- the crossing point
  obtain ⟨q, ⟨hqV, hqind⟩, hqS, hqρ⟩ := exists_mem_zero_of_invariant
    (contDiff_polyEval (P k₀)) (contDiff_eval ρ) hρ (by rwa [fderiv_eval])
    (hSdense.closure_eq ▸ mem_univ p) hinv (inter_mem hV (hind p hp))
  -- the properties at `q`
  have hrk : ∀ᶠ b in 𝓝 q, lieDim (fun k => polyEval (P k)) b =
      lieDim (fun k => polyEval (P k)) q := eventually_lieDim_eq_of_forall_le hX hqS.1
  have hrk' : ∀ᶠ b in 𝓝 q,
      finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) b) =
        finrank ℝ (liftEval (fun k => polyEval (P k)) (fun k θ j => eval θ (Q k j)) q) := by
    have hc : Tendsto (fun b => sumCoord σ β (b, 0)) (𝓝 q) (𝓝 (sumCoord σ β (q, 0))) :=
      ((sumCoord σ β).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    filter_upwards [hc.eventually (eventually_lieDim_ge hT (sumCoord σ β (q, 0)))] with b hb
    refine le_antisymm (hqS.2 b) ?_
    rw [finrank_liftEval_eq_lieDim P Q b 0, finrank_liftEval_eq_lieDim P Q q 0]
    exact hb
  have hcard : finrank ℝ (σ → ℝ) = Fintype.card σ := Module.finrank_fintype_fun_eq_card ℝ
  obtain ⟨θ₁, hθ₁⟩ := hmax
  have hq1 := hqS.1 θ₁
  have hqdim : lieDim (fun k => polyEval (P k)) q + s = Fintype.card σ := by
    have h1 := finrank_ker_of_surjective (hsurj q hqind)
    have h2 := Submodule.finrank_mono (hle q)
    unfold lieDim at hq1 hθ₁ ⊢
    omega
  refine ⟨q, hqV, hqρ, ?_, hsurj q hqind, hrk', hrk, hqdim⟩
  filter_upwards [hrk, hind q hqind] with b hb1 hb2
  refine Submodule.eq_of_le_of_finrank_le (hle b) ?_
  have h1 := finrank_ker_of_surjective (hsurj b hb2)
  unfold lieDim at hb1 hqdim
  omega

end lift

end LiftTL

end ConservationLaws
