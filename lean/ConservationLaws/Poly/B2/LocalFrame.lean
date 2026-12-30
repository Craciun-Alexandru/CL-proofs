/-
WP-B3 of the blueprint `polynomial-b2` (§2.4, Lemma LOC), "the diagonal fields lie in
`𝔐_π`": at a slow point `y*` where the fast generator is
`g_i(v, y*) = σ'(v_i) a_i K(Σ_j a_j σ(v_j))` (the chain point, `specY_g_ystar`),
* `pt_eq`: the frozen fast field `P_t = Σ_k t^k (gen k)(·, y*)` factors as `h_t Q̂_t`,
  `Q̂_{t,i} = t a_i σ'(t v_i)`;
* `Qk_mem`: every coefficient field `Q̂^{(k)} = k σ_k Σ_i a_i v_i^{k−1} ∂_i` lies in `𝔐_π`
  (the `O_π`-span of the specialized fast words), for every prime `π` that does not divide some
  `f_{k₀}` with `σ_{k₀} ≠ 0`, `k₀ ≥ 1`;
* `diag_mem`: hence `U = Σ a_i v_i^{r−1} ∂_i`, `V = Σ a_i v_i^{s−1} ∂_i` and all their iterated
  brackets lie in `𝔐_π`.
-/
import ConservationLaws.Poly.B2.LocalSpan

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The specialized fast words at the slow point `yc`. -/
def Sstar (g : Fin n → A n ι) (q : ι → A n ι) (yc : ι → ℝ) : Set (Fin n → MvPolynomial (Fin n) ℝ) :=
  {f | ∃ W, IsWord g q W ∧ f = fun i => specY yc (W.1 i)}

theorem fbr_mem_Sstar {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} :
    ∀ X ∈ Sstar g q yc, ∀ Y ∈ Sstar g q yc, fbr X Y ∈ Sstar g q yc := by
  rintro _ ⟨W₁, h₁, rfl⟩ _ ⟨W₂, h₂, rfl⟩
  exact ⟨_, h₁.bracket h₂, (specY_bracket_fst yc W₁ W₂).symm⟩

theorem gen_mem_Sstar (g : Fin n → A n ι) (q : ι → A n ι) (yc : ι → ℝ) (k : ℕ) :
    (fun i => specY yc ((gen g q k).1 i)) ∈ Sstar g q yc := ⟨_, IsWord.gen k, rfl⟩

/-- `Q̂_{t,i} = t a_i σ'(t v_i)`. -/
noncomputable def Qhat (n : ℕ) (P : Polynomial ℝ) (t : ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => C (t * ast i) * Polynomial.aeval (C t * X i) (Polynomial.derivative P)

/-- `Q̂^{(k)} = k σ_k Σ_i a_i v_i^{k−1} ∂_i`. -/
noncomputable def Qk (n : ℕ) (P : Polynomial ℝ) (k : ℕ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => C (ast i * ((k : ℝ) * P.coeff k)) * X i ^ (k - 1)

theorem Qhat_eq (P : Polynomial ℝ) (t : ℝ) :
    Qhat n P t = ∑ k : Fin (P.natDegree + 1), t ^ (k : ℕ) • Qk n P k := by
  funext i
  refine MvPolynomial.funext fun v => ?_
  by_cases h0 : P.natDegree = 0
  · simp only [Qhat, Qk, Polynomial.derivative_of_natDegree_zero h0, map_zero, mul_zero,
      eval_zero, Finset.sum_apply, Pi.smul_apply, map_sum, MvPolynomial.smul_eval, map_mul,
      eval_C, map_pow, eval_X, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k * (ast i * ((k : ℝ) * P.coeff k) * v i ^ (k - 1)))
      (P.natDegree + 1), h0]
    simp
  simp only [Qhat, Qk, Finset.sum_apply, Pi.smul_apply, map_sum, map_mul, eval_C,
    eval_polyAeval', eval_X, MvPolynomial.smul_eval, map_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k * (ast i * ((k : ℝ) * P.coeff k) * v i ^ (k - 1)))
    (P.natDegree + 1), Finset.sum_range_succ', Polynomial.eval_eq_sum_range' (n := P.natDegree)]
  · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Polynomial.coeff_derivative,
      Nat.add_sub_cancel, mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · exact Polynomial.natDegree_derivative_lt h0

/-- The frozen fast field at the slow point, summed over the coefficient fields. -/
noncomputable def Pt (g : Fin n → A n ι) (q : ι → A n ι) (yc : ι → ℝ) (D : ℕ) (t : ℝ) :
    Fin n → MvPolynomial (Fin n) ℝ :=
  ∑ k : Fin (D + 2), t ^ (k : ℕ) • fun i => specY yc ((gen g q k).1 i)

theorem Pt_mem_span (g : Fin n → A n ι) (q : ι → A n ι) (yc : ι → ℝ) (D : ℕ) (t : ℝ) :
    Pt g q yc D t ∈ Submodule.span (MvPolynomial (Fin n) ℝ) (Sstar g q yc) :=
  Submodule.sum_mem _ fun k _ =>
    Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (gen_mem_Sstar g q yc k))

/-- **The factorization `P_t = h_t Q̂_t`** at the chain point (blueprint §2.2). -/
theorem pt_eq {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {P K : Polynomial ℝ} {D : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ D)
    (hstar : ∀ i, specY yc (g i) = Polynomial.aeval (X i) (Polynomial.derivative P) * C (ast i)
      * Polynomial.aeval (∑ j : Fin n, C (ast j) * Polynomial.aeval (X j) P) K) (t : ℝ) :
    Pt g q yc D t = ht n P K t • Qhat n P t := by
  funext i
  refine MvPolynomial.funext fun v => ?_
  have h1 : eval v (Pt g q yc D t i) = t * eval (vy (t • v) yc) (g i) := by
    simp only [Pt, Finset.sum_apply, Pi.smul_apply, map_sum, MvPolynomial.smul_eval, eval_specY,
      gen, smul_eq_mul]
    rw [scale_eval (hg i), Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k => t ^ k * eval (vy v yc) (hc ((k : ℤ) - 1) (g i))) (D + 2),
      Finset.sum_range_succ' _ (D + 1)]
    have h0 : hc (((0 : ℕ) : ℤ) - 1) (g i) = 0 := hc_eq_zero_of_lt (Or.inr (by norm_num))
    rw [h0, map_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [add_sub_cancel_right]
    ring
  rw [h1, ← eval_specY, hstar]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ht, ut, Qhat, eval_polyAeval', eval_X, eval_C,
    map_sum, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The coefficient fields `Q̂^{(k)}` lie in `𝔐_π`** (blueprint §2.4). -/
theorem Qk_mem {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {P K : Polynomial ℝ} {D : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ D)
    (hstar : ∀ i, specY yc (g i) = Polynomial.aeval (X i) (Polynomial.derivative P) * C (ast i)
      * Polynomial.aeval (∑ j : Fin n, C (ast j) * Polynomial.aeval (X j) P) K)
    (hK : K ≠ 0) {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hσ : P.coeff k₀ ≠ 0) (hf : ¬ π ∣ fpow n k₀) (k : ℕ) :
    Qk n P k ∈ Mpi π hπ (Sstar g q yc) := by
  have hbad := finite_bad (n := n) P K hK hπ hk₀ hσ hf
  have hinf : Set.Infinite {t : ℝ | ∑ k : Fin (P.natDegree + 1), t ^ (k : ℕ) • Qk n P k ∈
      (Mpi π hπ (Sstar g q yc)).restrictScalars ℝ} := by
    refine (hbad.infinite_compl).mono fun t ht' => ?_
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at ht'
    simp only [Set.mem_setOf_eq, Submodule.restrictScalars_mem, ← Qhat_eq]
    exact ⟨ht n P K t, ht', by rw [← pt_eq hg hstar]; exact Pt_mem_span g q yc D t⟩
  by_cases hk : k < P.natDegree + 1
  · exact coeff_mem_of_infinite _ (fun k : Fin (P.natDegree + 1) => Qk n P k) hinf ⟨k, hk⟩
  · have : Qk n P k = 0 := by
      funext i
      simp [Qk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]
    rw [this]; exact zero_mem _

/-- **The diagonal fields lie in `𝔐_π`**: `Σ_i a_i v_i^{k−1} ∂_i` for `σ_k ≠ 0`, `k ≥ 1`. -/
theorem diag_mem {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {P K : Polynomial ℝ} {D : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ D)
    (hstar : ∀ i, specY yc (g i) = Polynomial.aeval (X i) (Polynomial.derivative P) * C (ast i)
      * Polynomial.aeval (∑ j : Fin n, C (ast j) * Polynomial.aeval (X j) P) K)
    (hK : K ≠ 0) {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hσ : P.coeff k₀ ≠ 0) (hf : ¬ π ∣ fpow n k₀) {k : ℕ} (hk : 1 ≤ k) (hσk : P.coeff k ≠ 0) :
    diag ast (k - 1) ∈ Mpi π hπ (Sstar g q yc) := by
  have h := Submodule.smul_mem _ (C ((k : ℝ) * P.coeff k)⁻¹)
    (Qk_mem (q := q) hg hstar hK hπ hk₀ hσ hf k)
  convert h using 1
  funext i
  have hc : (k : ℝ) * P.coeff k ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) hσk
  simp only [diag, Qk, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← C_mul]
  congr 2
  field_simp

/-- Iterated brackets of elements of `𝔐_π` stay in `𝔐_π`. -/
theorem iter_fbr_mem {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ}
    {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π) {U V : Fin n → MvPolynomial (Fin n) ℝ}
    (hU : U ∈ Mpi π hπ (Sstar g q yc)) (hV : V ∈ Mpi π hπ (Sstar g q yc)) (j : ℕ) :
    (fbr U)^[j] V ∈ Mpi π hπ (Sstar g q yc) := by
  induction j with
  | zero => exact hV
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact fbr_mem_Mpi hπ fbr_mem_Sstar hU ih

end PolyB2

end ConservationLaws
