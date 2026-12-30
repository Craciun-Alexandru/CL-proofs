/-
WP-B6 of the blueprint `polynomial-b2` (§5, Theorem 5.1): the targets lie in the span of the
words over `𝕃 = ℝ(v, y)`, by Lemma R (`Reading.reading`) at a real slow point `y₁`.

The input from §3–§4 (Lemmas 3.1, 3.2, B2-P1', POLY, built elsewhere) is the hypothesis
`ComplementPoly`, with denominators cleared: if `(0, τ_j)` is not in the `𝕃`-span of the words,
there are a symmetric matrix `M` and a covector `λ` with entries in `ℝ[y]` such that
`(M v) · f_W + λ · g_W = 0` for every word `W = (f_W, g_W)` and `λ · τ_j ≠ 0`.

* `identity_full`: the identity for all words gives `(M v) · g + λ · q = 0` for the generator.
* `lam_targets_of_identity`: Lemma R turns this identity at `y₁` into `λ(y₁) · T(y₁) = 0`.
* `targetsInSpan_of_complement`: `TargetsInSpan` from `ComplementPoly`.
* `goodB2Open_of_complement`: `GoodB2Open` from `ComplementPoly`.
-/
import ConservationLaws.Poly.B2.ReadNet
import ConservationLaws.Poly.Chain
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial PolySplit PolyFrame PolyNet PolyRead PolyStep PolyChain Graph
  AnalyticStatement
open scoped Classical

attribute [-instance] instDecidableFalse

/-! ### Generic lemmas -/

/-- A nonzero polynomial does not vanish on a nonempty open set (through a surjective linear
map of coordinates). -/
theorem exists_eval_ne_zero_of_isOpen {E σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype σ] (L : E →ₗ[ℝ] (σ → ℝ)) (hL : Function.Surjective L) {p : MvPolynomial σ ℝ}
    (hp : p ≠ 0) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, eval (L x) p ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨z₀, hz₀⟩ := hne
  have han : AnalyticOnNhd ℝ (fun x => eval (L x) p) Set.univ :=
    AnalyticOnNhd.eval_linearMap L p
  have hev : (fun x => eval (L x) p) =ᶠ[nhds z₀] 0 :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) fun x hx => h x hx
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₀) hev
  exact hp (MvPolynomial.funext fun y => by
    obtain ⟨x, rfl⟩ := hL y
    simpa using hall (Set.mem_univ x))

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The linear expression `(M v) · f + λ · g` of a polynomial field. -/
noncomputable def cexpr (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)) (lam : ι → MvPolynomial ι ℝ)
    (W : PField n ι) : A n ι :=
  ∑ i, (∑ k, rename Sum.inr (M i k) * X (Sum.inl k)) * W.1 i + ∑ l, rename Sum.inr (lam l) * W.2 l

theorem cexpr_sum (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)) (lam : ι → MvPolynomial ι ℝ)
    (s : Finset ℕ) (W : ℕ → PField n ι) :
    cexpr M lam (∑ k ∈ s, W k) = ∑ k ∈ s, cexpr M lam (W k) := by
  simp only [cexpr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_comm

/-- The identity for all words gives the identity for the generator `(g, q)`. -/
theorem identity_full {g : Fin n → A n ι} {q : ι → A n ι}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)) (lam : ι → MvPolynomial ι ℝ)
    (hid : ∀ W, IsWord g q W → cexpr M lam W = 0) : cexpr M lam (g, q) = 0 := by
  obtain ⟨D, hg, hq⟩ := exists_degree_bound g q
  have hsum : (∑ k ∈ Finset.range (D + 2), gen g q k) = (g, q) := by
    refine Prod.ext ?_ ?_
    · funext i
      simp only [Prod.fst_sum, Finset.sum_apply, gen]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_sub,
        hc_eq_zero_of_lt (Or.inr (by norm_num)), add_zero]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact sum_hc (hg i)
    · funext j
      simp only [Prod.snd_sum, Finset.sum_apply, gen]
      rw [Finset.sum_range_succ, hc_eq_zero_of_lt (Or.inl (by
        have := hq j; push_cast; omega)), add_zero]
      exact sum_hc (hq j)
  rw [← hsum, cexpr_sum]
  exact Finset.sum_eq_zero fun k _ => hid _ (IsWord.gen k)

/-- **Complement data with denominators cleared** (Lemmas 3.1, 3.2, B2-P1', POLY and the
separation by a covector `λ ⊥ E_0`, blueprint §3–§4), as a statement: for every target `τ_j`
outside the `𝕃`-span of the words there are `M` symmetric and `λ`, with entries in `ℝ[y]`, with
`(M v) · f_W + λ · g_W = 0` for every word `W` and `λ · τ_j ≠ 0`. -/
def ComplementPoly (g : Fin n → A n ι) (q : ι → A n ι) (τ : ι → A n ι) : Prop :=
  fracVec (pv ((0 : Fin n → A n ι), τ)) ∉ Submodule.span (LL n ι)
      (Set.range fun W : {W : PField n ι // IsWord g q W} => fracVec (pv W.1)) →
    ∃ (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)) (lam : ι → MvPolynomial ι ℝ),
      (∀ i k, M i k = M k i) ∧ (∀ W, IsWord g q W → cexpr M lam W = 0) ∧
      ∑ l, rename Sum.inr (lam l) * τ l ≠ 0

/-! ### Lemma R at a slow point -/

variable {h : ℕ} {d : Fin (h + 2) → ℕ}
variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

theorem lam_fst_zero (lam : Yt d False →L[ℝ] ℝ) (a : FB d False → ℝ)
    (η : (layered (dt d) False).Param) : lam (a, η) = lam (0, η) := by
  congr
  funext r
  exact r.2.elim

/-- **Lemma R at a slow point** (blueprint §5, "Reading"): an identity
`(M v) · g(v, y) + λ(q(v, y)) = 0` with `M` symmetric forces `λ(0, T) = 0` for the tail
gradients `T`. -/
theorem lam_targets_of_identity (hn2 : 2 ≤ P.natDegree)
    (hnot : P ≠ Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C 0) ^ P.natDegree
      + Polynomial.C (P.eval 0))
    (y : Yt d False) (hG : Gne hd P y.2) (M : Matrix (Fin (dt d 0)) (Fin (dt d 0)) ℝ)
    (hsymm : ∀ i k, M i k = M k i) (lam : Yt d False →L[ℝ] ℝ)
    (h1 : ∀ v, ∑ i, (M.mulVec v) i * gN hd hd0 hh (σP P) (v, y) i
      + lam (qN hd hd0 hh (σP P) (v, y)) = 0) :
    ∀ A, lam (0, ((layered (dt d) False).family (σP P) ∅).field y.2 (tin A) (outT hd hh)) = 0 := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  set b := bfull y.1 with hb
  set G : Fin (dt d 0) → (Fin (dt d 0) → ℝ) → ℝ := fun i A => Gi hd (σP P) y.2 (tin A) i with hG'
  set R : (Fin (dt d 0) → ℝ) → ℝ :=
    fun A => lam (0, ((layered (dt d) False).family (σP P) ∅).field y.2 (tin A) (outT hd hh))
    with hR
  have hid : Reading.Ident P b 0 M G R := by
    intro z
    have := h1 z
    rw [gN_eq hd hd0 hh hσ, qN_eq hd hd0 hh hσ, lam_fst_zero] at this
    rw [← this]
    simp only [Polynomial.deriv, hG', hR, hb, Pi.zero_apply, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    rfl
  have hnot' : ∀ i, M i i ≠ 0 → P ≠ Polynomial.C P.leadingCoeff
      * (Polynomial.X - Polynomial.C (b i - (0 : Fin (dt d 0) → ℝ) i / M i i)) ^ P.natDegree
      + Polynomial.C (P.eval (b i - (0 : Fin (dt d 0) → ℝ) i / M i i)) := fun i _ => by
    have hbi : b i = 0 := by simp [hb, bfull]
    simpa [hbi] using hnot
  obtain ⟨-, -, hR0⟩ := Reading.reading rfl hn2
    (fun k => sepPoly_Gi hd P y.2 k)
    (sepPoly_R hd hh P y.2 (lam.comp (ContinuousLinearMap.inr ℝ _ _))) hid hsymm hG.1 hG.2 hnot'
  exact hR0

@[simp] theorem vy_inl' {n : ℕ} {ι : Type} (v : Fin n → ℝ) (yc : ι → ℝ) (k : Fin n) :
    vy v yc (Sum.inl k) = v k := rfl

@[simp] theorem vy_comp_inr {n : ℕ} {ι : Type} (v : Fin n → ℝ) (yc : ι → ℝ) :
    vy v yc ∘ Sum.inr = yc := rfl

include hh in
/-- The nondegeneracy condition of Lemma R holds at the chain point. -/
theorem gne_ystar (hn3 : 3 ≤ P.natDegree) : Gne hd P (ystar (d := d)).2 := by
  refine ⟨fun i => ?_, fun h2 => absurd h2 (by omega)⟩
  have hK := Kc_ne_zero P (by omega) h 0
  obtain ⟨t, ht⟩ : ∃ t, (Kc P h 0).eval t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hK (Polynomial.funext fun x => by simpa using hc x)
  refine ⟨Pi.single ⟨0, dt_pos hd 0⟩ t, ?_⟩
  show Gi hd (fun z => P.eval z) (ϑch 1) (tin _) i ≠ 0
  rw [Gi_chain hd 1 P _ hh i]
  have hS : S (d := d) 1 (Pi.single ⟨0, dt_pos hd 0⟩ t) = t := by
    simp [S, Pi.single_apply]
  rw [hS]
  exact mul_ne_zero (by positivity) ht

/-- `TwoPowers` excludes `P = lc · X^N + P(0)`. -/
theorem not_monomial_of_twoPowers {r s : ℕ} (hr : 0 < r) (hrs : r < s) (hσr : P.coeff r ≠ 0)
    (hσs : P.coeff s ≠ 0) :
    P ≠ Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C 0) ^ P.natDegree
      + Polynomial.C (P.eval 0) := by
  intro hEq
  have hsN := Polynomial.le_natDegree_of_ne_zero hσs
  have h1 := congrArg (fun Q : Polynomial ℝ => Q.coeff r) hEq
  simp only [map_zero, sub_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C] at h1
  rw [if_neg (by omega), if_neg (by omega)] at h1
  simp at h1
  exact hσr h1

/-- **Theorem 5.1** (blueprint §5), with Lemma 3.1: the targets lie in the `𝕃`-span of the
words, given the complement data `ComplementPoly`. -/
theorem targetsInSpan_of_complement (hP : TwoPowers P)
    (hP1 : (Polynomial.derivative P).eval 0 = 0) (hdl : d (Fin.last (h + 1)) = 1)
    (hC : ∀ (g : Fin (dt d 0) → A (dt d 0) (ιY d False)) (q : ιY d False → A (dt d 0) (ιY d False)),
      Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q →
      ∀ τ : Jt d False → ιY d False → A (dt d 0) (ιY d False),
        (∀ j (v : Vt d) (y : Yt d False) l, eyL (Tf P j y) l = eval (vy v (eyL y)) (τ j l)) →
        ∀ j, ComplementPoly g q (τ j)) :
    TargetsInSpan hd hd0 hh P := by
  intro g q hR τ hτ j
  by_contra hnot
  obtain ⟨M, lam, hsym, hid, hΛ⟩ := hC g q hR τ hτ j hnot
  have hfull := identity_full M lam hid
  obtain ⟨r, s, hr, hrs, hσr, hσs, -⟩ := exists_rs hP hP1
  have hsN := Polynomial.le_natDegree_of_ne_zero hσs
  have hnot0 := not_monomial_of_twoPowers P (by omega) hrs hσr hσs
  set O : Set (Vt d × Yt d False) := {p | Gne hd P p.2.2} with hOdef
  have hO : IsOpen O := (isOpen_Gne (wb := False) hd P).preimage continuous_snd
  have hOne : O.Nonempty := ⟨(0, ystar), gne_ystar hd hh P (by omega)⟩
  obtain ⟨p1, hp1, hev⟩ := exists_eval_ne_zero_of_isOpen
    (vyL (d := d) (wb := False)).toLinearMap (vyL (d := d) (wb := False)).surjective hΛ hO hOne
  rw [LinearEquiv.coe_toLinearMap, vyL_apply] at hev
  set y1 := p1.2 with hy1
  set Mr : Matrix (Fin (dt d 0)) (Fin (dt d 0)) ℝ := fun i k => eval (eyL y1) (M i k) with hMr
  set c : ιY d False → ℝ := fun l => eval (eyL y1) (lam l) with hc
  set lamY : Yt d False →L[ℝ] ℝ :=
    (∑ l, c l • ContinuousLinearMap.proj l).comp (eyL (d := d) (wb := False)).toContinuousLinearMap
    with hlamYdef
  have hlamY : ∀ y', lamY y' = ∑ l, c l * eyL y' l := fun y' => by
    simp [hlamYdef]
  have h1 : ∀ v, ∑ i, (Mr.mulVec v) i * gN hd hd0 hh (σP P) (v, y1) i
      + lamY (qN hd hd0 hh (σP P) (v, y1)) = 0 := by
    intro v
    have := congrArg (eval (vy v (eyL y1))) hfull
    simp only [cexpr, map_add, map_sum, map_mul, eval_rename, vy_comp_inr, eval_X, vy_inl',
      map_zero] at this
    rw [hlamY, ← this]
    simp only [hR.fast, hR.slow, Matrix.mulVec, dotProduct, hMr, hc]
  have hRz := lam_targets_of_identity hd hd0 hh P (by omega) hnot0 y1 hp1 Mr
    (fun i k => by simp [hMr, hsym i k]) lamY h1
  apply hev
  have e : eval (vy p1.1 (eyL y1)) (∑ l, rename Sum.inr (lam l) * τ j l) = lamY (Tf P j y1) := by
    simp only [map_sum, map_mul, eval_rename, vy_comp_inr, hlamY]
    exact Finset.sum_congr rfl fun l _ => by rw [hτ j p1.1 y1 l]
  rw [e]
  cases j with
  | inl r => exact r.2.elim
  | inr k =>
    obtain ⟨x, o⟩ := k
    have := hRz (fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).mpr rfl⟩)
    rw [← tin_eq hd, ← out_eq hd hh hdl o] at this
    simpa [Tf] using this

/-- **`GoodB2Open` from the complement data** (blueprint §5–§6): the remaining input is
`ComplementPoly` (Lemmas 3.1, 3.2, B2-P1', POLY and the separation by `λ ⊥ E_0`). -/
theorem goodB2Open_of_complement
    (hC : ∀ P : Polynomial ℝ, TwoPowers P → (Polynomial.derivative P).eval 0 = 0 →
      ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h),
        d (Fin.last (h + 1)) = 1 → 2 ≤ d 1 →
        ∀ (g : Fin (dt d 0) → A (dt d 0) (ιY d False)) (q : ιY d False → A (dt d 0) (ιY d False)),
          Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q →
          ∀ τ : Jt d False → ιY d False → A (dt d 0) (ιY d False),
            (∀ j (v : Vt d) (y : Yt d False) l, eyL (Tf P j y) l = eval (vy v (eyL y)) (τ j l)) →
            ∀ j, ComplementPoly g q (τ j)) :
    GoodB2Open :=
  goodB2Open_of_targets fun P hP hP1 h d hd hd0 hh hlast h2 =>
    targetsInSpan_of_complement hd hd0 hh P hP hP1 hlast (hC P hP hP1 h d hd hd0 hh hlast h2)

/-- **`polyTwoPowersFlat` from the complement data**. -/
theorem polyTwoPowersFlat_of_complement
    (hC : ∀ P : Polynomial ℝ, TwoPowers P → (Polynomial.derivative P).eval 0 = 0 →
      ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h),
        d (Fin.last (h + 1)) = 1 → 2 ≤ d 1 →
        ∀ (g : Fin (dt d 0) → A (dt d 0) (ιY d False)) (q : ιY d False → A (dt d 0) (ιY d False)),
          Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q →
          ∀ τ : Jt d False → ιY d False → A (dt d 0) (ιY d False),
            (∀ j (v : Vt d) (y : Yt d False) l, eyL (Tf P j y) l = eval (vy v (eyL y)) (τ j l)) →
            ∀ j, ComplementPoly g q (τ j)) :
    polyTwoPowersFlat :=
  polyTwoPowersFlat_of_good (goodB2Open_of_complement hC)

end PolyB2

end ConservationLaws
