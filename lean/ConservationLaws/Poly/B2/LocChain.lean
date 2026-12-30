/-
WP-B3/B4 of the blueprint `polynomial-b2` (§2.4, §2.5) for the network: Lemma LOC at the
chain point `y*`, and hence Lemma PERS and Corollary B2-F, for every polynomial representation
of the frozen system of the bias-free network `(1, d_1, …, d_{h+1})`.

* `exists_rs`: the two smallest positive powers `r < s` of `P`, with `r ≥ 2` when `P'(0) = 0`.
* `loc_chain` (**Lemma LOC** for the network).
* `pers_chain` (**Lemma PERS** for the network, with **B2-F**).

The coprimality statements of Lemma COP (blueprint §2.3) are the hypotheses `CopFrsHyp`
(`cop_fr_fs`) and `CopFrameHyp` (COP(a) together with `v_i ∤ D3`); Lemma MINOR is `MinorHyp`,
Lemma HOMFAC is `HomFacHyp`.
-/
import ConservationLaws.Poly.B2.ChainPoint
import ConservationLaws.Poly.B2.Persist
import ConservationLaws.AnalyticCases

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial PolyChain PolySplit PolyFrame PolyNet PolyRead AnalyticStatement
open scoped Classical

-- Use the classical `Decidable False` everywhere, as in `NetModel` and `Good` (generic in `wb`).
attribute [-instance] instDecidableFalse

/-- Lemma COP(b) (`cop_fr_fs`) as a statement: `f_r, f_s` have no common irreducible factor. -/
def CopFrsHyp (n : ℕ) : Prop :=
  ∀ r s : ℕ, 2 ≤ r → r < s → ∀ π : MvPolynomial (Fin n) ℝ, Irreducible π →
    ¬ (π ∣ fpow n r ∧ π ∣ fpow n s)

/-- Lemma COP(a) together with `v_i ∤ D3`, as a statement: no irreducible `π` divides the
normalized determinants of all three diagonal frames. (For `r > 2` it follows from
`gcd(D1, D2) = 1`, for `r = 2` from `gcd(D1, D3) = 1`, and for `π = v_i` from `v_i ∤ D3`.) -/
def CopFrameHyp (n : ℕ) : Prop :=
  ∀ r s : ℕ, 2 ≤ r → r < s → ∀ π : MvPolynomial (Fin n) ℝ, Irreducible π →
    ¬ (π ∣ nDet (r - 1) (frame1 n r s) ∧ π ∣ nDet (r - 1) (frame2 n r s) ∧
      π ∣ nDet (r - 1) (frame3 n r s))

/-- The two smallest positive powers of `P`. -/
theorem exists_rs {P : Polynomial ℝ} (hP : TwoPowers P)
    (hP1 : (Polynomial.derivative P).eval 0 = 0) :
    ∃ r s : ℕ, 2 ≤ r ∧ r < s ∧ P.coeff r ≠ 0 ∧ P.coeff s ≠ 0 ∧
      ∀ k, 0 < k → k < r → P.coeff k = 0 := by
  obtain ⟨i, j, hi, hij, hci, hcj⟩ := hP
  have h1 : P.coeff 1 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hP1
    simpa using hP1
  have hex : ∃ k, 0 < k ∧ P.coeff k ≠ 0 := ⟨i, hi, hci⟩
  have hr0 := Nat.find_spec hex
  have hrmin : ∀ k, 0 < k → k < Nat.find hex → P.coeff k = 0 := fun k hk hkr => by
    by_contra hc
    exact Nat.find_min hex hkr ⟨hk, hc⟩
  have hr2 : 2 ≤ Nat.find hex := by
    by_contra hc
    have : Nat.find hex = 1 := by have := hr0.1; omega
    exact hr0.2 (this ▸ h1)
  have hex' : ∃ k, Nat.find hex < k ∧ P.coeff k ≠ 0 := by
    rcases Nat.lt_or_ge (Nat.find hex) i with h | h
    · exact ⟨i, h, hci⟩
    · exact ⟨j, by have := Nat.find_min' hex ⟨hi, hci⟩; omega, hcj⟩
  obtain ⟨s, hs, hcs⟩ := hex'
  exact ⟨_, s, hr2, hs, hr0.2, hcs, hrmin⟩

variable {h : ℕ} {d : Fin (h + 2) → ℕ}
variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- **Lemma LOC for the network** (blueprint §2.4): for every polynomial representation `(g, q)`
of the frozen system there is `a` (namely `r − 1`) with `v_i^a ∣ g_i`, such that for every
irreducible `π ∈ ℝ[v]` some `d_1`-tuple of fast words has normalized determinant at the chain
point `y*` not divisible by `π`. -/
theorem loc_chain (hP : TwoPowers P) (hP1 : (Polynomial.derivative P).eval 0 = 0)
    (hminor : MinorHyp (dt d 0)) (hfrs : CopFrsHyp (dt d 0)) (hcop : CopFrameHyp (dt d 0))
    {g : Fin (dt d 0) → A (dt d 0) (ιY d False)} {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) :
    ∃ a : ℕ, (∀ i, X (Sum.inl i) ^ a ∣ g i) ∧
      ∀ π : MvPolynomial (Fin (dt d 0)) ℝ, Irreducible π →
        ∃ W : Fin (dt d 0) → PField (dt d 0) (ιY d False), (∀ b, IsWord g q (W b)) ∧
          ¬ π ∣ nDet a (fun b i => specY (eyL (ystar (d := d))) ((W b).1 i)) := by
  obtain ⟨r, s, hr, hrs, hσr, hσs, hrmin⟩ := exists_rs hP hP1
  have hrow := rowDiv_g hd hd0 hh P hrmin hR
  refine ⟨r - 1, hrow, fun π hπ => ?_⟩
  obtain ⟨D, hD, -⟩ := exists_degree_bound g q
  have hdeg : 2 ≤ P.natDegree := le_trans (by omega) (Polynomial.le_natDegree_of_ne_zero hσs)
  exact loc hminor hD (specY_g_ystar hd hd0 hh P hR) (Kc_ne_zero P hdeg h 0) hr hrs.le hrow
    hσr hσs hπ (hfrs r s hr hrs π hπ) (hcop r s hr hrs π hπ)

/-- **Lemma PERS for the network** (blueprint §2.5), with **Corollary B2-F**. -/
theorem pers_chain (hP : TwoPowers P) (hP1 : (Polynomial.derivative P).eval 0 = 0)
    (hminor : MinorHyp (dt d 0)) (hfrs : CopFrsHyp (dt d 0)) (hcop : CopFrameHyp (dt d 0))
    (hhom : HomFacHyp (dt d 0) (ιY d False))
    {g : Fin (dt d 0) → A (dt d 0) (ιY d False)} {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) :
    ∃ a : ℕ, (∀ i, X (Sum.inl i) ^ a ∣ g i) ∧
      (∃ W : Fin (dt d 0) → PField (dt d 0) (ιY d False), (∀ b, IsWord g q (W b)) ∧
        specY (eyL (ystar (d := d))) (normDet a W) ≠ 0) ∧
      ∀ Fc : A (dt d 0) (ιY d False), (∃ m ∈ Fc.support, ∃ i, m (Sum.inl i) ≠ 0) →
        ∃ W : Fin (dt d 0) → PField (dt d 0) (ιY d False), (∀ b, IsWord g q (W b)) ∧
          ¬ Fc ∣ normDet a W := by
  obtain ⟨a, hrow, hloc⟩ := loc_chain hd hd0 hh P hP hP1 hminor hfrs hcop hR
  have hn : 0 < dt d 0 := dt_pos hd 0
  exact ⟨a, hrow, exists_normDet_ne_zero hrow hloc hn,
    fun Fc hv => pers hhom hrow hloc hn hv⟩

end PolyB2

end ConservationLaws
