/-
WP-B3 of the blueprint `polynomial-b2` (§2.4, Lemma LOC), "one of them has a unit
determinant" and "Conclusion": normalized determinants and the multilinearity argument (MINOR).

* `nrm a f`: row `i` of `f` divided by `v_i^a`; `nDet a Φ`: the normalized determinant.
* `dvd_nDet_of_mem_Mpi`: if `π` divides the normalized determinant of every `n`-tuple from a set
  `S` of row-divisible fields, it divides that of every row-divisible `n`-tuple in `𝔐_π(S)`.
  This uses the Cauchy–Binet ideal form `MinorHyp` (Lemma MINOR; proved elsewhere as
  `minor_mem_span`, here a hypothesis).
* `loc` (**Lemma LOC**): at the chain point, for every irreducible `π ∈ ℝ[v]` some `n`-tuple of
  specialized fast words has normalized determinant not divisible by `π`. The coprimality of the
  three diagonal frames (Lemma COP, proved elsewhere) is the hypothesis `hcop`.
-/
import ConservationLaws.Poly.B2.LocalFrame
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ}

/-- Lemma MINOR (Cauchy–Binet, ideal form) over `ℝ[v]`, as a statement. -/
def MinorHyp (n : ℕ) : Prop :=
  ∀ (N : ℕ) (S : Matrix (Fin n) (Fin N) (MvPolynomial (Fin n) ℝ))
    (B : Matrix (Fin N) (Fin n) (MvPolynomial (Fin n) ℝ)),
    (S * B).det ∈ Ideal.span (Set.range fun c : Fin n ↪ Fin N => (S.submatrix id c).det)

/-- Row divisibility: `v_i^a ∣ f_i` for all `i`. -/
def RowDiv (a : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ) : Prop := ∀ i, X i ^ a ∣ f i

/-- The normalized field: row `i` divided by `v_i^a`. -/
noncomputable def nrm (a : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => (f i).divMonomial (Finsupp.single i a)

/-- The normalized determinant of an `n`-tuple of fields. -/
noncomputable def nDet (a : ℕ) (Φ : Fin n → Fin n → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (Matrix.of fun i b => nrm a (Φ b) i).det

theorem nrm_eq_of {a : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} {i : Fin n}
    {u : MvPolynomial (Fin n) ℝ} (h : X i ^ a * u = f i) : nrm a f i = u := by
  rw [nrm, ← h, X_pow_eq_monomial, divMonomial_monomial_mul]

theorem X_pow_mul_nrm {a : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ} (h : RowDiv a f) (i : Fin n) :
    X i ^ a * nrm a f i = f i := by
  obtain ⟨c, hc⟩ := h i
  rw [nrm_eq_of hc.symm, hc]

theorem rowDiv_diag {a p : ℕ} (hap : a ≤ p) (α : Fin n → ℝ) : RowDiv a (diag α p) := fun i =>
  dvd_mul_of_dvd_right (pow_dvd_pow _ hap) _

/-- **Multilinearity** (blueprint §2.4, "Conclusion"): normalized determinants of row-divisible
`n`-tuples in `𝔐_π(S)` are divisible by `π` if those of all `n`-tuples from `S` are. -/
theorem dvd_nDet_of_mem_Mpi (hminor : MinorHyp n) {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π)
    {S : Set (Fin n → MvPolynomial (Fin n) ℝ)} {a : ℕ} (hSdiv : ∀ f ∈ S, RowDiv a f)
    (hall : ∀ w : Fin n → Fin n → MvPolynomial (Fin n) ℝ, (∀ b, w b ∈ S) → π ∣ nDet a w)
    {Φ : Fin n → Fin n → MvPolynomial (Fin n) ℝ} (hΦ : ∀ b, Φ b ∈ Mpi π hπ S)
    (hΦdiv : ∀ b, RowDiv a (Φ b)) : π ∣ nDet a Φ := by
  classical
  choose β hβ hβΦ using hΦ
  choose T hTS hT using fun b => Submodule.mem_span_finite_of_mem_span (hβΦ b)
  set U : Finset (Fin n → MvPolynomial (Fin n) ℝ) := Finset.univ.biUnion T with hU
  set N := U.card
  set w : Fin N → Fin n → MvPolynomial (Fin n) ℝ := fun k => (U.equivFin.symm k).1 with hw
  have hwS : ∀ k, w k ∈ S := fun k => by
    have : w k ∈ Finset.univ.biUnion T := (U.equivFin.symm k).2
    rw [Finset.mem_biUnion] at this
    obtain ⟨b, -, hb⟩ := this
    exact hTS b hb
  have hrange : (U : Set _) = Set.range w := by
    ext x; constructor
    · intro hx; exact ⟨U.equivFin ⟨x, hx⟩, by simp [hw]⟩
    · rintro ⟨k, rfl⟩; exact (U.equivFin.symm k).2
  have hspan : ∀ b, β b • Φ b ∈ Submodule.span (MvPolynomial (Fin n) ℝ) (Set.range w) := by
    intro b
    rw [← hrange]
    refine Submodule.span_mono (fun x hx => ?_) (hT b)
    rw [Finset.mem_coe, hU, Finset.mem_biUnion]
    exact ⟨b, Finset.mem_univ _, hx⟩
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun _).mp (hspan b)
  set Smat : Matrix (Fin n) (Fin N) (MvPolynomial (Fin n) ℝ) := Matrix.of fun i k => nrm a (w k) i
  set Bmat : Matrix (Fin N) (Fin n) (MvPolynomial (Fin n) ℝ) := Matrix.of fun k b => c b k
  have hprod : Smat * Bmat = (Matrix.of fun i b => nrm a (Φ b) i) * Matrix.diagonal β := by
    refine Matrix.ext fun i b => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Smat, Bmat, Matrix.of_apply]
    apply mul_left_cancel₀ (pow_ne_zero a (X_ne_zero i))
    rw [Finset.mul_sum, ← mul_assoc, X_pow_mul_nrm (hΦdiv b)]
    have h1 := congrFun (hc b) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [mul_comm (Φ b i), ← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, X_pow_mul_nrm (hSdiv _ (hwS k)), mul_comm]
  have hdet : (Smat * Bmat).det = nDet a Φ * ∏ b, β b := by
    rw [hprod, Matrix.det_mul, Matrix.det_diagonal, nDet]
  have hle : Ideal.span (Set.range fun c' : Fin n ↪ Fin N => (Smat.submatrix id c').det)
      ≤ Ideal.span {π} := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨c', rfl⟩
    exact Ideal.mem_span_singleton.mpr (hall (fun b => w (c' b)) fun b => hwS _)
  have h2 := hle (hminor N Smat Bmat)
  rw [hdet, Ideal.mem_span_singleton] at h2
  rcases hπ.dvd_or_dvd h2 with h3 | h3
  · exact h3
  · obtain ⟨b, -, hb⟩ := (Prime.dvd_finsetProd_iff hπ _).mp h3
    exact absurd hb (hβ b)

/-- Contrapositive form: a row-divisible `n`-tuple in `𝔐_π(S)` with normalized determinant not
divisible by `π` yields an `n`-tuple from `S` with the same property. -/
theorem exists_of_mem_Mpi (hminor : MinorHyp n) {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π)
    {S : Set (Fin n → MvPolynomial (Fin n) ℝ)} {a : ℕ} (hSdiv : ∀ f ∈ S, RowDiv a f)
    {Φ : Fin n → Fin n → MvPolynomial (Fin n) ℝ} (hΦ : ∀ b, Φ b ∈ Mpi π hπ S)
    (hΦdiv : ∀ b, RowDiv a (Φ b)) (hnd : ¬ π ∣ nDet a Φ) :
    ∃ w : Fin n → Fin n → MvPolynomial (Fin n) ℝ, (∀ b, w b ∈ S) ∧ ¬ π ∣ nDet a w := by
  by_contra h
  push_neg at h
  exact hnd (dvd_nDet_of_mem_Mpi hminor hπ hSdiv h hΦ hΦdiv)

/-! ### The three diagonal frames (blueprint §2.2, "The frames") -/

/-- `U = Σ a_i v_i^{r−1} ∂_i`. -/
noncomputable def frU (n r : ℕ) : Fin n → MvPolynomial (Fin n) ℝ := diag ast (r - 1)

/-- Frame F1 `= [ad_U^b V]_{b<n}`. -/
noncomputable def frame1 (n r s : ℕ) : Fin n → Fin n → MvPolynomial (Fin n) ℝ :=
  fun b => (fbr (frU n r))^[b] (frU n s)

/-- Frame F2 `= [ad_V^b U]_{b<n}`. -/
noncomputable def frame2 (n r s : ℕ) : Fin n → Fin n → MvPolynomial (Fin n) ℝ :=
  fun b => (fbr (frU n s))^[b] (frU n r)

/-- Frame F3 `= [U, ad_U^0 V, …, ad_U^{n−2} V]`. -/
noncomputable def frame3 (n r s : ℕ) : Fin n → Fin n → MvPolynomial (Fin n) ℝ :=
  fun b => if (b : ℕ) = 0 then frU n r else (fbr (frU n r))^[(b : ℕ) - 1] (frU n s)

theorem rowDiv_iter {r p q : ℕ} (hp : 1 ≤ p) (hq : r - 1 ≤ q) (α β : Fin n → ℝ) (j : ℕ) :
    RowDiv (r - 1) ((fbr (diag α p))^[j] (diag β q)) := by
  rw [iter_fbr_diag α β hp]
  exact rowDiv_diag (le_trans hq (Nat.le_add_right _ _)) _

theorem rowDiv_frame1 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (b : Fin n) :
    RowDiv (r - 1) (frame1 n r s b) :=
  rowDiv_iter (by omega) (by omega) _ _ _

theorem rowDiv_frame2 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (b : Fin n) :
    RowDiv (r - 1) (frame2 n r s b) :=
  rowDiv_iter (by omega) le_rfl _ _ _

theorem rowDiv_frame3 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (b : Fin n) :
    RowDiv (r - 1) (frame3 n r s b) := by
  unfold frame3
  split_ifs
  · exact rowDiv_diag le_rfl _
  · exact rowDiv_iter (by omega) (by omega) _ _ _

variable {ι : Type} [Fintype ι]

theorem rowDiv_Sstar {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i) : ∀ f ∈ Sstar g q yc, RowDiv a f := by
  rintro _ ⟨W, hW, rfl⟩ i
  have h := map_dvd (specY yc) (hW.rowDiv hrow i)
  simpa [specY] using h

/-- **Lemma LOC** (blueprint §2.4), at a slow point `yc` where the fast generator has the chain
form `hstar`. For an irreducible `π ∈ ℝ[v]` that does not divide both `f_r, f_s` (COP(b),
hypothesis `hfrs`) and does not divide all three normalized frame determinants (COP(a) and
`v_i ∤ D3`, hypothesis `hcop`), some `n`-tuple of fast words has specialized normalized
determinant not divisible by `π`. Lemma MINOR is the hypothesis `hminor`. -/
theorem loc (hminor : MinorHyp n) {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ}
    {P K : Polynomial ℝ} {D : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (hstar : ∀ i, specY yc (g i) = Polynomial.aeval (X i) (Polynomial.derivative P) * C (ast i)
      * Polynomial.aeval (∑ j : Fin n, C (ast j) * Polynomial.aeval (X j) P) K)
    (hK : K ≠ 0) {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (hrow : ∀ i, X (Sum.inl i) ^ (r - 1) ∣ g i)
    (hσr : P.coeff r ≠ 0) (hσs : P.coeff s ≠ 0) {π : MvPolynomial (Fin n) ℝ}
    (hπ : Irreducible π) (hfrs : ¬ (π ∣ fpow n r ∧ π ∣ fpow n s))
    (hcop : ¬ (π ∣ nDet (r - 1) (frame1 n r s) ∧ π ∣ nDet (r - 1) (frame2 n r s) ∧
      π ∣ nDet (r - 1) (frame3 n r s))) :
    ∃ W : Fin n → PField n ι, (∀ b, IsWord g q (W b)) ∧
      ¬ π ∣ nDet (r - 1) (fun b i => specY yc ((W b).1 i)) := by
  have hp : Prime π := hπ.prime
  have hmem : ∀ {k₀ : ℕ}, 1 ≤ k₀ → P.coeff k₀ ≠ 0 → ¬ π ∣ fpow n k₀ →
      frU n r ∈ Mpi π hp (Sstar g q yc) ∧ frU n s ∈ Mpi π hp (Sstar g q yc) :=
    fun hk₀ hσ hf => ⟨diag_mem hg hstar hK hp hk₀ hσ hf (by omega) hσr,
      diag_mem hg hstar hK hp hk₀ hσ hf (by omega) hσs⟩
  have hUV : frU n r ∈ Mpi π hp (Sstar g q yc) ∧ frU n s ∈ Mpi π hp (Sstar g q yc) := by
    by_cases h : π ∣ fpow n r
    · exact hmem (by omega) hσs fun h' => hfrs ⟨h, h'⟩
    · exact hmem (by omega) hσr h
  obtain ⟨hU, hV⟩ := hUV
  have hSdiv := rowDiv_Sstar (q := q) (yc := yc) hrow
  have key : ∀ Φ : Fin n → Fin n → MvPolynomial (Fin n) ℝ, (∀ b, Φ b ∈ Mpi π hp (Sstar g q yc)) →
      (∀ b, RowDiv (r - 1) (Φ b)) → ¬ π ∣ nDet (r - 1) Φ →
      ∃ W : Fin n → PField n ι, (∀ b, IsWord g q (W b)) ∧
        ¬ π ∣ nDet (r - 1) (fun b i => specY yc ((W b).1 i)) := by
    intro Φ hΦ hΦdiv hnd
    obtain ⟨w, hw, hnw⟩ := exists_of_mem_Mpi hminor hp hSdiv hΦ hΦdiv hnd
    choose W hW hWe using hw
    refine ⟨W, hW, ?_⟩
    have : w = fun b i => specY yc ((W b).1 i) := funext hWe
    rwa [← this]
  by_cases h1 : π ∣ nDet (r - 1) (frame1 n r s)
  · by_cases h2 : π ∣ nDet (r - 1) (frame2 n r s)
    · refine key _ (fun b => ?_) (rowDiv_frame3 hr hrs) fun h3 => hcop ⟨h1, h2, h3⟩
      unfold frame3
      split_ifs
      · exact hU
      · exact iter_fbr_mem hp hU hV _
    · exact key _ (fun b => iter_fbr_mem hp hV hU _) (rowDiv_frame2 hr hrs) h2
  · exact key _ (fun b => iter_fbr_mem hp hU hV _) (rowDiv_frame1 hr hrs) h1

end PolyB2

end ConservationLaws
