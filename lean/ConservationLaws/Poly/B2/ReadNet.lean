/-
WP-B6 of the blueprint `polynomial-b2` (§6.1): `GoodB2Open` from the algebraic statement
that the targets lie in the span of the words over `𝕃 = ℝ(v, y)`.

* `exists_tau`: the target fields `Tf P j` are polynomial in the slow coordinates.
* `TargetsInSpan`: for every polynomial representation `(g, q)` of the frozen system and every
  polynomial representation `τ` of the targets, `(0, τ_j)` lies in the `𝕃`-span of the words
  (Theorem 5.1 together with Lemma 3.1).
* `goodB2Open_of_targets`: `TargetsInSpan` for all networks implies `GoodB2Open`
  (B2-F from `pers_net`, Lemma BR through `exists_open_good`).
-/
import ConservationLaws.Poly.B2.ReadGeneric
import ConservationLaws.Poly.B2.Frames
import ConservationLaws.Poly.B2.MainB2

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial PolySplit PolyFrame PolyNet PolyRead PolyStep Graph AnalyticStatement
open scoped Classical

-- Use the classical `Decidable False` everywhere, as in `NetModel` and `Good` (generic in `wb`).
attribute [-instance] instDecidableFalse

variable {h : ℕ} {d : Fin (h + 2) → ℕ}

/-- The target fields are polynomial in the slow coordinates (and independent of `v`). -/
theorem exists_tau (hd : ∀ ℓ, 0 < d ℓ) (P : Polynomial ℝ) :
    ∃ τ : Jt d False → ιY d False → A (dt d 0) (ιY d False),
      ∀ j (v : Vt d) (y : Yt d False) l, eyL (Tf P j y) l = eval (vy v (eyL y)) (τ j l) := by
  have key : ∀ j l, IsPolyFn (fun p : Vt d × Yt d False => vy p.1 (eyL p.2))
      fun p => eyL (Tf P j p.2) l := by
    rintro (r | ⟨x, k⟩) l
    · exact r.2.elim
    · rcases l with r | e
      · exact r.2.elim
      · have h1 := isPolyFn_field (G := layered (dt d) False) P k e
        have h2 := h1.comp (φ := fun p : Vt d × Yt d False =>
          ((x : (layered (dt d) False).Input → ℝ), p.2.2))
          (c' := fun p : Vt d × Yt d False => vy p.1 (eyL p.2)) (fun z => ?_)
        · convert h2 using 2 with p
          simp [Tf]
        · rcases z with u | e'
          · simpa [xθ] using IsPolyFn.const (fun p : Vt d × Yt d False => vy p.1 (eyL p.2)) (x u)
          · have := IsPolyFn.coord (fun p : Vt d × Yt d False => vy p.1 (eyL p.2))
              (Sum.inr (Sum.inr e'))
            simpa [xθ, vy] using this
  choose τ hτ using key
  exact ⟨τ, fun j v y l => hτ j l (v, y)⟩

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- **The targets lie in the span of the words over `𝕃`** (blueprint §5, Theorem 5.1, with
Lemma 3.1): the algebraic statement behind `GoodB2`. -/
def TargetsInSpan : Prop :=
  ∀ (g : Fin (dt d 0) → A (dt d 0) (ιY d False)) (q : ιY d False → A (dt d 0) (ιY d False)),
    Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q →
    ∀ τ : Jt d False → ιY d False → A (dt d 0) (ιY d False),
      (∀ j (v : Vt d) (y : Yt d False) l, eyL (Tf P j y) l = eval (vy v (eyL y)) (τ j l)) →
      ∀ j, fracVec (pv ((0 : Fin (dt d 0) → A (dt d 0) (ιY d False)), τ j)) ∈
        Submodule.span (LL (dt d 0) (ιY d False))
          (Set.range fun W : {W : PField (dt d 0) (ιY d False) // IsWord g q W} =>
            fracVec (pv W.1))

/-- **`GoodB2` on a nonempty open set** (blueprint §6.1) for one network, from
`TargetsInSpan`. -/
theorem exists_open_goodB2 (hP : TwoPowers P) (hP1 : (Polynomial.derivative P).eval 0 = 0)
    (h2 : 2 ≤ d 1) (hT : TargetsInSpan hd hd0 hh P) :
    ∃ U : Set (Vt d × Yt d False), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U, GoodB2 hd hd0 hh P q := by
  obtain ⟨g, q, hR⟩ := exists_rep hd hd0 hh P (wb := False)
  obtain ⟨τ, hτ⟩ := exists_tau hd P
  obtain ⟨a, hrow, ⟨W0, hW0, hne⟩, -⟩ := pers_net hd hd0 hh P hP hP1 h2 hR
  have hdiv : ∀ b i, X (Sum.inl i) ^ a ∣ (W0 b).1 i := fun b i => (hW0 b).rowDiv hrow i
  have hdet : (fastMat W0).det ≠ 0 := by
    rw [det_eq_prod_mul_normDet hdiv]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero _)) ?_
    intro h0
    exact hne (by rw [h0, map_zero])
  obtain ⟨U, hU, hUne, hgood⟩ := exists_open_good eyL hR W0 hW0 hdet τ (hT g q hR τ hτ)
  refine ⟨U, hU, hUne, fun p hp => ⟨(hgood p hp).1, fun j => ?_⟩⟩
  have h1 := (hgood p hp).2 j
  have e : (eyL.symm fun l => eval (vy p.1 (eyL p.2)) (τ j l)) = Tf P j p.2 := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    funext l
    exact (hτ j p.1 p.2 l).symm
  rw [e] at h1
  exact h1

/-- **`GoodB2Open` from `TargetsInSpan`** (blueprint §6.1). -/
theorem goodB2Open_of_targets
    (hT : ∀ P : Polynomial ℝ, TwoPowers P → (Polynomial.derivative P).eval 0 = 0 →
      ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h),
        d (Fin.last (h + 1)) = 1 → 2 ≤ d 1 → TargetsInSpan hd hd0 hh P) :
    GoodB2Open :=
  fun P hP hP1 h d hd hd0 hh hlast h2 =>
    exists_open_goodB2 hd hd0 hh P hP hP1 h2 (hT P hP hP1 h d hd hd0 hh hlast h2)

end PolyB2

end ConservationLaws
