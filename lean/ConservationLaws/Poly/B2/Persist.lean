/-
WP-B4 of the blueprint `polynomial-b2` (§2.5): Lemma PERS (persistence of the local
spanning property to generic slow parameters) and Corollary B2-F (a fast frame with nonzero
normalized determinant).

* `specY_normDet`: specializing the slow variables commutes with the normalized determinant.
* `isWeightedHomogeneous_normDet`: normalized determinants of words are `v`-homogeneous (WD(b)).
* `pers` (**Lemma PERS**): for every irreducible `Π ∈ ℝ[v, y]` of positive `v`-degree some
  `n`-tuple of fast words has normalized determinant not divisible by `Π`.
* `exists_normDet_ne_zero` (**Corollary B2-F**).

Lemma LOC enters as the hypothesis `hloc` (proved as `loc` at the chain point), and
Lemma HOMFAC (factors of weighted-homogeneous polynomials are weighted-homogeneous; proved
elsewhere as `IsWeightedHomogeneous.of_dvd`) as the hypothesis `HomFacHyp`.
-/
import ConservationLaws.Poly.B2.LocalMinor

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial

variable {n : ℕ} {ι : Type}

/-- Lemma HOMFAC for the `v`-grading of `ℝ[v, y]`, as a statement. -/
def HomFacHyp (n : ℕ) (ι : Type) : Prop :=
  ∀ (p r : A n ι) (e : ℤ), IsWeightedHomogeneous vwt p e → p ≠ 0 → r ∣ p →
    ∃ e' : ℤ, IsWeightedHomogeneous vwt r e'

@[simp] theorem specY_X_inl (yc : ι → ℝ) (i : Fin n) : specY yc (X (Sum.inl i)) = X i := by
  simp [specY]

/-- Specializing the slow variables commutes with the normalized determinant. -/
theorem specY_normDet (yc : ι → ℝ) {a : ℕ} {W : Fin n → PField n ι}
    (h : ∀ b i, X (Sum.inl i) ^ a ∣ (W b).1 i) :
    specY yc (normDet a W) = nDet a (fun b i => specY yc ((W b).1 i)) := by
  rw [normDet, AlgHom.map_det, nDet]
  congr 1
  refine Matrix.ext fun i b => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, normMat, Matrix.of_apply]
  refine (nrm_eq_of ?_).symm
  rw [← X_pow_mul_normRow (h b i), map_mul, map_pow, specY_X_inl]

theorem isWeightedHomogeneous_normRow {a : ℕ} {f : Fin n → A n ι} {i : Fin n} {e : ℤ}
    (h : IsWeightedHomogeneous vwt (f i) e) :
    IsWeightedHomogeneous vwt (normRow a f i) (e - a) := by
  intro m hm
  rw [normRow, coeff_divMonomial] at hm
  have h1 := h hm
  have h2 : Finsupp.weight vwt (Finsupp.single (Sum.inl i : Fin n ⊕ ι) a) = a := by
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  rw [map_add, h2] at h1
  linarith

/-- Normalized determinants of words are `v`-homogeneous (WD(b)). -/
theorem isWeightedHomogeneous_normDet {a : ℕ} {W : Fin n → PField n ι} {e : Fin n → ℤ}
    (h : ∀ b i, IsWeightedHomogeneous vwt ((W b).1 i) (e b)) :
    IsWeightedHomogeneous vwt (normDet a W) (∑ b, (e b - a)) := by
  rw [normDet, Matrix.det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have h0 : IsWeightedHomogeneous vwt ((Equiv.Perm.sign σ : ℤ) : A n ι) 0 := by
    rw [← map_intCast (C : ℝ →+* A n ι)]
    exact isWeightedHomogeneous_C _ _
  have h1 := h0.mul (IsWeightedHomogeneous.prod Finset.univ
    (fun b => normMat a W (σ b) b) (fun b => e b - a)
    fun b _ => isWeightedHomogeneous_normRow (h b (σ b)))
  rwa [zero_add] at h1

variable [Fintype ι]

/-- A `v`-homogeneous polynomial of positive degree vanishes at `v = 0`. -/
theorem eval_zero_of_hom {p : A n ι} {k : ℕ} (hk : 1 ≤ k)
    (hp : IsWeightedHomogeneous vwt p k) (yc : ι → ℝ) : eval (vy 0 yc) p = 0 := by
  have h := eval_scale_of_hom hp 0 0 yc
  rw [zero_smul, zero_pow (by omega), zero_mul] at h
  exact h

/-- **Lemma PERS** (blueprint §2.5). Let `Π ∈ ℝ[v, y]` be irreducible with positive `v`-degree.
Then some `n`-tuple of fast words has normalized determinant not divisible by `Π` (irreducibility
of `Π` is not needed: positive `v`-degree suffices). The local
statement (Lemma LOC at the slow point `yc`) is the hypothesis `hloc`; HOMFAC is `hhom`. -/
theorem pers (hhom : HomFacHyp n ι) {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hloc : ∀ π : MvPolynomial (Fin n) ℝ, Irreducible π → ∃ W : Fin n → PField n ι,
      (∀ b, IsWord g q (W b)) ∧ ¬ π ∣ nDet a (fun b i => specY yc ((W b).1 i)))
    (hn : 0 < n) {Fc : A n ι}
    (hv : ∃ m ∈ Fc.support, ∃ i, m (Sum.inl i) ≠ 0) :
    ∃ W : Fin n → PField n ι, (∀ b, IsWord g q (W b)) ∧ ¬ Fc ∣ normDet a W := by
  obtain ⟨W0, hW0, h0⟩ := hloc (X ⟨0, hn⟩) prime_X.irreducible
  have hdiv0 : ∀ b i, X (Sum.inl i) ^ a ∣ (W0 b).1 i := fun b i => (hW0 b).rowDiv hrow i
  by_cases hF0 : Fc ∣ normDet a W0
  swap
  · exact ⟨W0, hW0, hF0⟩
  rw [← specY_normDet yc hdiv0] at h0
  have hD0 : normDet a W0 ≠ 0 := fun h => h0 (by rw [h, map_zero]; exact dvd_zero _)
  choose e he using fun b => (hW0 b).bihom
  obtain ⟨e', he'⟩ := hhom _ _ _ (isWeightedHomogeneous_normDet (a := a) fun b => (he b).1)
    hD0 hF0
  obtain ⟨m, hm, i, hmi⟩ := hv
  have hwm := he' (mem_support_iff.mp hm)
  rw [weight_vwt] at hwm
  have hk : (1 : ℤ) ≤ e' := by
    rw [← hwm]
    calc (1 : ℤ) ≤ (m (Sum.inl i) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmi
      _ ≤ ∑ j, (m (Sum.inl j) : ℤ) :=
        Finset.single_le_sum (f := fun j => (m (Sum.inl j) : ℤ)) (fun _ _ => by positivity)
          (Finset.mem_univ i)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ e')
  have hk1 : 1 ≤ k := by exact_mod_cast hk
  have hS0 : specY yc (normDet a W0) ≠ 0 := fun h => h0 (by rw [h]; exact dvd_zero _)
  have hdvd0 := map_dvd (specY yc) hF0
  have hne : specY yc Fc ≠ 0 := fun h => hS0 (by rw [h, zero_dvd_iff] at hdvd0; exact hdvd0)
  have hnu : ¬ IsUnit (specY yc Fc) := fun hu => by
    have h1 := hu.map (MvPolynomial.eval (0 : Fin n → ℝ))
    rw [eval_specY, eval_zero_of_hom hk1 he' yc] at h1
    exact not_isUnit_zero h1
  obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  obtain ⟨W, hW, hnd⟩ := hloc π hπ
  refine ⟨W, hW, fun hd => hnd ?_⟩
  rw [← specY_normDet yc fun b i => (hW b).rowDiv hrow i]
  exact hπd.trans (map_dvd _ hd)

/-- **Corollary B2-F** (blueprint §2.5): some `n`-tuple of fast words has nonzero normalized
determinant, already after specializing the slow variables at `yc`. -/
theorem exists_normDet_ne_zero {g : Fin n → A n ι} {q : ι → A n ι} {yc : ι → ℝ} {a : ℕ}
    (hrow : ∀ i, X (Sum.inl i) ^ a ∣ g i)
    (hloc : ∀ π : MvPolynomial (Fin n) ℝ, Irreducible π → ∃ W : Fin n → PField n ι,
      (∀ b, IsWord g q (W b)) ∧ ¬ π ∣ nDet a (fun b i => specY yc ((W b).1 i)))
    (hn : 0 < n) :
    ∃ W : Fin n → PField n ι, (∀ b, IsWord g q (W b)) ∧ specY yc (normDet a W) ≠ 0 := by
  obtain ⟨W0, hW0, h0⟩ := hloc (X ⟨0, hn⟩) prime_X.irreducible
  refine ⟨W0, hW0, fun h => h0 ?_⟩
  rw [← specY_normDet yc fun b i => (hW0 b).rowDiv hrow i, h]
  exact dvd_zero _

end PolyB2

end ConservationLaws
