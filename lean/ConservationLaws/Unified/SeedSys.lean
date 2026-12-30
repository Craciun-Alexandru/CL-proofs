/-
The first layer of case (S) and the start of the induction.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, equation
`app-m-eq:first-layer`, Lemma `app-m-lem:start`.

Let `σ(z) = ∑_{i ≤ r} σ_i z^i` be a polynomial of degree `r` which is not a monomial, and let
`p < r` be the second largest exponent with `σ_p ≠ 0`, so that `σ_i = 0` for `p < i < r`; put
`e = r - p`. The activations of the first layer are `a_k = ∑_{i ≤ r} σ_i δ^{r-i} w_k^i`; there is
no input and there are no balances (`seedSys`).

* `seedSys_coeff_zero`, `seedSys_coeff_e`, `seedSys_zeroBelow`: the coefficients of `δ^0` and
  `δ^e` of `a_k` are `σ_r w_k^r` and `σ_p w_k^p`, and those of `δ^j`, `0 < j < e`, vanish
  (equation `app-m-eq:two-terms` for the first layer).
* `seedSys_laws`, `seedSys_lowerIndep`, `seedSys_nb_injective`, `seedSys_twoTerms`,
  `seedSys_free`: the remaining hypotheses of the induction step hold for the first layer.
* `seedSys_complete`: **Lemma `app-m-lem:start`** for the network with one linear output on top
  of the first layer: the coefficient fields have rank `2 d_1`.
-/
import ConservationLaws.Unified.Independence
import ConservationLaws.Unified.Start

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial
open scoped ContDiff

/-- **The first layer of case (S)** (equation `app-m-eq:first-layer`):
`a_k = ∑_{i ≤ r} σ_i δ^{r-i} w_k^i`, where `σ = s` has degree `r`. There is no input and there
are no balances. -/
noncomputable def seedSys (s : Polynomial ℝ) (n : ℕ) : FeatSys (Fin n) Unit n where
  a _ k := ∑ i ∈ Finset.range (s.natDegree + 1),
    Polynomial.monomial (s.natDegree - i) (C (s.coeff i) * X k ^ i)
  κ := Empty
  lower := Empty.elim
  τ := Empty
  nb := Empty.elim
  rho := Empty.elim

variable {s : Polynomial ℝ} {n : ℕ}

instance : IsEmpty (seedSys s n).κ := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (seedSys s n).τ := inferInstanceAs (IsEmpty Empty)

/-- The coefficient of `δ^j`, `j ≤ r`, of the activations of the first layer is
`σ_{r-j} w_k^{r-j}`. -/
theorem seedSys_coeff (x : Unit) (k : Fin n) {j : ℕ} (hj : j ≤ s.natDegree) :
    ((seedSys s n).a x k).coeff j = C (s.coeff (s.natDegree - j)) * X k ^ (s.natDegree - j) := by
  show (∑ i ∈ Finset.range (s.natDegree + 1),
    Polynomial.monomial (s.natDegree - i) (C (s.coeff i) * X k ^ i)).coeff j = _
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem (s.natDegree - j)
    (Finset.mem_range.2 (by omega))]
  · rw [Polynomial.coeff_monomial, Nat.sub_sub_self hj, Finsupp.single_eq_same]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    omega

/-- The constant coefficient of the activations of the first layer is `σ_r w_k^r`. -/
theorem seedSys_coeff_zero (x : Unit) (k : Fin n) :
    ((seedSys s n).a x k).coeff 0 = C (s.coeff s.natDegree) * X k ^ s.natDegree := by
  rw [seedSys_coeff x k (Nat.zero_le _), Nat.sub_zero]

/-- The coefficient of `δ^e`, `e = r - p`, of the activations of the first layer is
`σ_p w_k^p`. -/
theorem seedSys_coeff_e {p : ℕ} (hp : p < s.natDegree) (x : Unit) (k : Fin n) :
    ((seedSys s n).a x k).coeff (s.natDegree - p) = C (s.coeff p) * X k ^ p := by
  rw [seedSys_coeff x k (Nat.sub_le _ _), Nat.sub_sub_self hp.le]

/-- The coefficients of `δ^j`, `0 < j < e`, of the activations of the first layer vanish. -/
theorem seedSys_zeroBelow {p : ℕ} (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    (seedSys s n).ZeroBelow (s.natDegree - p) := by
  intro x k j hj0 hj
  rw [seedSys_coeff x k (by omega), hgap _ (by omega) (by omega), map_zero, zero_mul]

/-- The leading coefficient `σ_r` does not vanish when `σ` is not constant. -/
theorem coeff_natDegree_ne_zero_of_lt {p : ℕ} (hp : p < s.natDegree) :
    s.coeff s.natDegree ≠ 0 := by
  refine Polynomial.leadingCoeff_ne_zero.2 fun h0 => ?_
  rw [h0, Polynomial.natDegree_zero] at hp
  exact Nat.not_lt_zero _ hp

/-! ### The hypotheses of the induction step -/

/-- There are no balances, so the balance conditions hold trivially. -/
theorem seedSys_laws (r : ℕ) : (seedSys s n).Laws r :=
  ⟨fun ν => Empty.elim ν, fun t => Empty.elim t⟩

theorem seedSys_nb_injective : Function.Injective (seedSys s n).nb :=
  fun t => Empty.elim t

theorem seedSys_lowerIndep (θ : Fin n → ℝ) : (seedSys s n).LowerIndep θ :=
  linearIndependent_empty_type

/-- The constant coefficients of the activations of the first layer do not vanish. -/
theorem seedSys_coeff_zero_ne_zero {p : ℕ} (hp : p < s.natDegree) (x : Unit) (k : Fin n) :
    ((seedSys s n).a x k).coeff 0 ≠ 0 := by
  rw [seedSys_coeff_zero]
  exact mul_ne_zero (by rw [Ne, C_eq_zero]; exact coeff_natDegree_ne_zero_of_lt hp)
    (pow_ne_zero _ (X_ne_zero k))

theorem seedSys_A0 (θ : Fin n → ℝ) (k : Fin n) :
    (seedSys s n).A0 () θ k = s.coeff s.natDegree * θ k ^ s.natDegree := by
  simp [FeatSys.A0, seedSys_coeff_zero]

theorem seedSys_Ae {p : ℕ} (hp : p < s.natDegree) (θ : Fin n → ℝ) (k : Fin n) :
    (seedSys s n).Ae (s.natDegree - p) () θ k = s.coeff p * θ k ^ p := by
  simp [FeatSys.Ae, seedSys_coeff_e hp]

/-- **Independence of the first two terms** of the first layer, for a width `n ≥ 2`: at a
parameter with two entries `1` and `2`, the vectors `(σ_r w_k^r)_k` and `(σ_p w_k^p)_k` are
linearly independent. -/
theorem seedSys_twoTerms {p : ℕ} (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0) (hn : 2 ≤ n) :
    ∃ θ : Fin n → ℝ, LinearIndependent ℝ
      ![(seedSys s n).A0 () θ, (seedSys s n).Ae (s.natDegree - p) () θ] := by
  have hsr := coeff_natDegree_ne_zero_of_lt hp
  refine ⟨fun k => (k : ℝ) + 1, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e0 := congrFun hab ⟨0, by omega⟩
  have e1 := congrFun hab ⟨1, by omega⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, seedSys_A0,
    seedSys_Ae hp] at e0 e1
  norm_num at e0 e1
  have h2 : (2 : ℝ) ^ p < 2 ^ s.natDegree := pow_lt_pow_right₀ (by norm_num) hp
  have hb : b * s.coeff p * (2 ^ p - 2 ^ s.natDegree) = 0 := by
    linear_combination e1 - 2 ^ s.natDegree * e0
  have hb' : b = 0 := by
    rcases mul_eq_zero.1 hb with h | h
    · exact (mul_eq_zero.1 h).resolve_right hsp
    · exact absurd h (by linarith)
  subst hb'
  refine ⟨?_, rfl⟩
  simp only [zero_mul, add_zero, mul_eq_zero] at e0
  exact e0.resolve_right hsr

/-- **The constant coefficients of the first layer can be moved freely** at every parameter
where no weight vanishes: the derivative of `σ_r w_k^r` in the direction `v` is
`r σ_r w_k^{r-1} v_k`. There are no balances. -/
theorem seedSys_free {p : ℕ} (hp : p < s.natDegree) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 → (seedSys s n).Free () θ := by
  have hsr := coeff_natDegree_ne_zero_of_lt hp
  refine ⟨∏ k, X k, Finset.prod_ne_zero_iff.2 fun k _ => X_ne_zero k, fun θ hθ => ?_⟩
  have hθk : ∀ k, θ k ≠ 0 := by
    intro k
    rw [map_prod] at hθ
    simpa using Finset.prod_ne_zero_iff.1 hθ k (Finset.mem_univ k)
  have hr : (s.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : s.natDegree ≠ 0)
  intro α γ
  refine ⟨fun k => α k / (s.coeff s.natDegree * s.natDegree * θ k ^ (s.natDegree - 1)),
    fun ν => Empty.elim ν, fun t => Empty.elim t, fun k => ?_⟩
  rw [seedSys_coeff_zero, evalFDeriv_C_mul, evalFDeriv_pow, evalFDeriv_X, eval_X]
  have := hθk k
  field_simp

theorem seedSys_free0 {p : ℕ} (hp : p < s.natDegree) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 → (seedSys s n).Free0 () θ := by
  obtain ⟨P, hP, h⟩ := seedSys_free (n := n) hp
  exact ⟨P, hP, fun θ hθ => (h θ hθ).free0⟩

/-! ### Lemma `app-m-lem:start` -/

/-- The coordinates `(w, v)` on the parameters `Fin n ⊕ Fin n` of the network with one linear
output: the weights `w` of the first layer and the output weights `v`. -/
noncomputable def seedCoord (n : ℕ) : (Fin n ⊕ Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inr i))

theorem seedCoord_apply (θ : Fin n ⊕ Fin n → ℝ) :
    seedCoord n θ = (fun i => θ (Sum.inl i), fun i => θ (Sum.inr i)) := rfl

/-- The coefficients of the output: `∑_k v_k σ_{r-j} w_k^{r-j}`. -/
theorem seedSys_readout_coeff {j : ℕ} (hj : j ≤ s.natDegree) :
    ((seedSys s n).readout ()).coeff j = ∑ k, X (Sum.inr k) *
      (C (s.coeff (s.natDegree - j)) * X (Sum.inl k) ^ (s.natDegree - j)) := by
  rw [FeatSys.coeff_readout]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [seedSys_coeff () k hj]
  simp

/-- In the coordinates `(w, v)`, the gradient of `∑_k v_k c w_k^m` is `c • startField n m`. -/
theorem seedCoord_polyEval (c : ℝ) (m : ℕ) (θ : Fin n ⊕ Fin n → ℝ) :
    seedCoord n (polyEval (fun i => pderiv i
      (∑ k, X (Sum.inr k) * (C c * X (Sum.inl k) ^ m) : MvPolynomial (Fin n ⊕ Fin n) ℝ)) θ)
      = c • startField n m (seedCoord n θ) := by
  classical
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [seedCoord_apply, startField, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply]
    ring
  · simp [seedCoord_apply, startField, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      Pi.single_apply]

/-- **Lemma `app-m-lem:start`** for the first layer of case (S): with `r ≥ 2`, the coefficient
fields of the output `∑_k v_k a_k` with the indices `0` and `e = r - p` are `σ_r ∇(∑_k v_k w_k^r)`
and `σ_p ∇(∑_k v_k w_k^p)` in the coordinates `(w, v)`; they already generate a Lie algebra of
rank `2n` at some point. Hence the network with one linear output on top of the first layer is
complete for every number `N > e` of coefficients. -/
theorem seedSys_complete {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) {N : ℕ} (hN : s.natDegree - p < N) : (seedSys s n).Complete N := by
  have hsr := coeff_natDegree_ne_zero_of_lt hp
  obtain ⟨q, hq⟩ := start_rank (d := n) hr hp hsr hsp
  let B : Fin 2 → (Fin n ⊕ Fin n → ℝ) → Fin n ⊕ Fin n → ℝ :=
    ![coeffFam N (seedSys s n).readout ((), ⟨0, by omega⟩),
      coeffFam N (seedSys s n).readout ((), ⟨s.natDegree - p, hN⟩)]
  have hB : ∀ k, ContDiff ℝ ∞ (B k) := by
    intro k; fin_cases k <;> exact contDiff_polyEval _
  have hB' : ∀ k, ContDiff ℝ ∞
      (![s.coeff s.natDegree • startField n s.natDegree, s.coeff p • startField n p] k) := by
    intro k; fin_cases k
    · exact (contDiff_startField n s.natDegree).const_smul (s.coeff s.natDegree)
    · exact (contDiff_startField n p).const_smul (s.coeff p)
  have hrel : ∀ k θ, seedCoord n (B k θ) =
      ![s.coeff s.natDegree • startField n s.natDegree, s.coeff p • startField n p] k
        (seedCoord n θ + 0) := by
    intro k θ
    rw [add_zero]
    fin_cases k
    · show seedCoord n (polyEval (fun i => pderiv i (((seedSys s n).readout ()).coeff 0)) θ) = _
      rw [seedSys_readout_coeff (Nat.zero_le _), Nat.sub_zero]
      exact seedCoord_polyEval _ _ θ
    · show seedCoord n (polyEval (fun i => pderiv i
        (((seedSys s n).readout ()).coeff (s.natDegree - p))) θ) = _
      rw [seedSys_readout_coeff (Nat.sub_le _ _), Nat.sub_sub_self hp.le]
      exact seedCoord_polyEval _ _ θ
  refine ⟨Sum.elim q.1 q.2, ?_⟩
  have h1 := lieDim_le_of_related (seedCoord n) 0 hB hB' hrel (Sum.elim q.1 q.2)
  have hq' : seedCoord n (Sum.elim q.1 q.2) + 0 = q := by rw [add_zero]; rfl
  rw [hq'] at h1
  have h2 : lieDim ![s.coeff s.natDegree • startField n s.natDegree,
      s.coeff p • startField n p] q = n + n := by
    unfold lieDim
    rw [hq, finrank_top, Module.finrank_prod, Module.finrank_fin_fun]
  have h3 : lieDim B (Sum.elim q.1 q.2) ≤
      lieDim (coeffFam N (seedSys s n).readout) (Sum.elim q.1 q.2) :=
    Submodule.finrank_mono (lieEval_mono (fun k => by fin_cases k <;> exact LieSpan.gen _) _)
  rw [Fintype.card_eq_zero (α := (seedSys s n).κ), Fintype.card_eq_zero (α := (seedSys s n).τ),
    Fintype.card_fin]
  omega

end Unified

end ConservationLaws
