/-
WP-B6 of the blueprint `polynomial-b2` (§6.1, "Application" of Lemma BR): from the algebraic
statement "the targets lie in the span of the words over the fraction field `𝕃 = ℝ(v, y)`" and
a fast frame with nonzero determinant (B2-F) to the pointwise statement on a nonempty open set:
the evaluated fast parts are surjective and every evaluated target `(0, T(y))` lies in
`ev_{(v, 0)} Lie{A^y}`.

* `pv W`: the polynomial field `W` as one vector indexed by `Fin n ⊕ ι`.
* `exists_open_good`: the generic statement, for any `Rep` of a frozen system.
-/
import ConservationLaws.Poly.B2.Eval
import ConservationLaws.ForMathlib.RankBridge

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Submodule PolyFrame

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The fraction field `𝕃 = ℝ(v, y)`. -/
abbrev LL (n : ℕ) (ι : Type) : Type := FractionRing (A n ι)

/-- A polynomial field as one vector indexed by `Fin n ⊕ ι`. -/
def pv (W : PField n ι) : Fin n ⊕ ι → A n ι := Sum.elim W.1 W.2

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ey : Y ≃L[ℝ] (ι → ℝ))

/-- Coordinates back to points: `z ↦ (z ∘ inl, ey⁻¹ (z ∘ inr))`. -/
noncomputable def unco : (Fin n ⊕ ι → ℝ) →ₗ[ℝ] (Fin n → ℝ) × Y where
  toFun z := (fun i => z (Sum.inl i), ey.symm fun j => z (Sum.inr j))
  map_add' z w := Prod.ext rfl (by
    show ey.symm _ = ey.symm _ + ey.symm _
    rw [← map_add]; rfl)
  map_smul' c z := Prod.ext rfl (by
    show ey.symm _ = c • ey.symm _
    rw [← map_smul]; rfl)

theorem unco_pv (W : PField n ι) (v : Fin n → ℝ) (y : Y) :
    unco ey (evalVec (vy v (ey y)) (pv W)) = evW ey W y (v, 0) := rfl

theorem exists_point (p : A n ι) (hp : p ≠ 0) : ∃ x : Fin n ⊕ ι → ℝ, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simpa using h x)

variable {gf : (Fin n → ℝ) × Y → (Fin n → ℝ)} {qf : (Fin n → ℝ) × Y → Y}
  {g : Fin n → A n ι} {q : ι → A n ι}

/-- **Generic reading** (blueprint §6.1): let `W0` be a fast frame of words with nonzero
determinant (B2-F), and let the targets `τ_j` satisfy `(0, τ_j) ∈ 𝕃`-span of the words. Then on
a nonempty open set of points `(v, y)` the evaluated fast parts of the words are surjective, and
every evaluated target `(0, τ_j(v, y))` lies in `ev_{(v, 0)} Lie{A^y}`. -/
theorem exists_open_good (hR : Rep ey gf qf g q) (W0 : Fin n → PField n ι)
    (hW0 : ∀ b, IsWord g q (W0 b)) (hdet : (fastMat W0).det ≠ 0) {J : Type*}
    (τ : J → ι → A n ι)
    (hAG : ∀ j, fracVec (pv ((0 : Fin n → A n ι), τ j)) ∈
      span (LL n ι) (Set.range fun W : {W : PField n ι // IsWord g q W} =>
        fracVec (pv W.1))) :
    ∃ U : Set ((Fin n → ℝ) × Y), IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U,
      (∀ a : Fin n → ℝ, ∃ η, (a, η) ∈
        lieEval (TwoScale.auxField (Pf gf) (Qf qf) p.2) (p.1, 0)) ∧
      ∀ j, ((0 : Fin n → ℝ), ey.symm fun l => eval (vy p.1 (ey p.2)) (τ j l)) ∈
        lieEval (TwoScale.auxField (Pf gf) (Qf qf) p.2) (p.1, 0) := by
  classical
  set F : {W : PField n ι // IsWord g q W} → (Fin n ⊕ ι → LL n ι) :=
    fun W => fracVec (pv W.1) with hF
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' (LL n ι) F
  have : Finite κ := hli.finite
  set u : κ → Fin n ⊕ ι → A n ι := fun c => pv (a c).1 with hu
  have hAG' : ∀ j, fracVec (pv ((0 : Fin n → A n ι), τ j)) ∈
      span (LL n ι) (Set.range fun c => fracVec (u c)) := fun j => by
    have h := hAG j
    rw [← hsp] at h
    exact h
  obtain ⟨Pg, hPg, hPgx⟩ := exists_ne_zero_evRank_eq u
  set Pall := Pg * (fastMat W0).det with hPall
  have hPall0 : Pall ≠ 0 := mul_ne_zero hPg hdet
  set cx : (Fin n → ℝ) × Y → (Fin n ⊕ ι → ℝ) := fun p => vy p.1 (ey p.2) with hcx
  have hcxc : Continuous cx := by
    refine continuous_pi fun z => ?_
    rcases z with i | j
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp (ey.continuous.comp continuous_snd)
  refine ⟨{p | eval (cx p) Pall ≠ 0}, ?_, ?_, ?_⟩
  · exact isOpen_ne_fun ((MvPolynomial.continuous_eval Pall).comp hcxc) continuous_const
  · obtain ⟨x, hx⟩ := exists_point Pall hPall0
    refine ⟨unco ey x, ?_⟩
    have : cx (unco ey x) = x := by
      funext z; rcases z with i | j <;> simp [cx, unco, vy]
    simpa [this] using hx
  intro p hp
  simp only [Set.mem_setOf_eq, hPall, map_mul] at hp
  have hPgp : eval (cx p) Pg ≠ 0 := left_ne_zero_of_mul hp
  have hdetp : eval (cx p) (fastMat W0).det ≠ 0 := right_ne_zero_of_mul hp
  set L := lieEval (TwoScale.auxField (Pf gf) (Qf qf) p.2) (p.1, 0) with hL
  have hword : ∀ W, IsWord g q W → unco ey (evalVec (cx p) (pv W)) ∈ L := fun W hW => by
    rw [hcx, unco_pv]
    exact hR.evW_mem_lieEval p.2 hW p.1
  constructor
  · intro a'
    set Mx : Matrix (Fin n) (Fin n) ℝ := (fastMat W0).map (eval (cx p)) with hMx
    have hMdet : Mx.det ≠ 0 := by
      rw [hMx, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hdetp
    set c := Matrix.mulVec Mx⁻¹ a' with hc
    have hMc : Matrix.mulVec Mx c = a' := by
      rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet),
        Matrix.one_mulVec]
    have hmem : ∑ b, c b • unco ey (evalVec (cx p) (pv (W0 b))) ∈ L :=
      sum_mem fun b _ => smul_mem _ _ (hword _ (hW0 b))
    refine ⟨(∑ b, c b • unco ey (evalVec (cx p) (pv (W0 b)))).2, ?_⟩
    convert hmem using 1
    refine Prod.ext ?_ rfl
    rw [← hMc]
    funext i
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unco,
      LinearMap.coe_mk, AddHom.coe_mk, evalVec, pv, Sum.elim_inl, Matrix.mulVec, dotProduct, hMx,
      Matrix.map_apply, fastMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  · intro j
    have hBR := evalVec_mem_span_of_evRank_eq u _ (hAG' j) (cx p) (hPgx _ hPgp)
    have h2 := Submodule.mem_map_of_mem (f := unco ey) hBR
    rw [Submodule.map_span] at h2
    have hle : span ℝ (unco ey '' Set.range fun c => evalVec (cx p) (u c)) ≤ L := by
      refine span_le.mpr ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact hword _ (a c).2
    have h3 := hle h2
    convert h3 using 1
    refine Prod.ext ?_ rfl
    funext i
    simp [unco, evalVec, pv]

end PolyB2

end ConservationLaws
