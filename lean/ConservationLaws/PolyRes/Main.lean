/-
**Proposition `app-prop:polyres`** (sections/appendix/c-no-laws.tex): let `d_0 ≥ 2` and
`σ = σ_1 + ⋯ + σ_s`, `s ≥ 2`, with `σ_i ≠ 0` continuous and positively homogeneous of pairwise
distinct degrees `r_i ≥ 0`. If one `σ_{i₀}` is a monomial `c z^n` with `n ≥ 2`, or a
non-polynomial function of class (P) with `z_0 = 0`, then the network `(d_0, m, 1)` without
biases with activation `σ` has no nonconstant conservation law on any connected open set.

The paper's proof: there is a dense open subset `U'` of `U` on which all `a_k`, `w_k` are nonzero
and every law of the network with activation `σ_{i₀}` on an open subset of `U'` is locally a
function of the balances (Theorem `app-thm:monomial`, resp. `app-thm:two-count`); then
`app-s-prop:nolawres` gives `∇H = 0` on `U'`, hence on `U`.

* `PolyRes.GoodBalanceSet`: a dense open set `D` with all `a_k`, `w_k` nonzero on which every law
  of `σ_{i₀}` on an open subset is locally a function of the balances (`U' = U ∩ D`).
* `PolyRes.polyres_of_goodSet`: the conclusion, given such a set.
* `PolyRes.goodBalanceSet_monomial` (from `layered.monomial_partA`, and `layered.monomial_count`
  with `q = 1` for `m = 1`), `PolyRes.goodBalanceSet_classP` (from
  `TwoCount.isLaw_exists_eq_comp_Lambda`; the good set is `{goodPoly ≠ 0}`).
* `PolyRes.polyres_monomial`, `PolyRes.polyres_classP`, `PolyRes.polyres`: the proposition.

Conservation laws are taken with the kink set `{0}` (orthogonality at the inputs with all
`w_k^T x ≠ 0`), the convention of the two-layer files for activations with a kink at `0`; for a
smooth `σ` this is a weaker requirement on `H` than orthogonality at all inputs, so the theorem
is stronger (`PolyRes.isLaw_zero_of_isLaw_empty`).
-/
import ConservationLaws.PolyRes.NoLawRes
import ConservationLaws.ForMathlib.DenseNeZero
import ConservationLaws.BalanceIff
import ConservationLaws.BottleneckCount
import ConservationLaws.TwoCount.Complete
import ConservationLaws.TwoLayer.Known

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyRes

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Graph Module

variable {d : Fin 3 → ℕ} {s : ℕ}

/-- Laws with the kink set `∅` (orthogonality at every input) are laws with the kink set `{0}`. -/
theorem isLaw_zero_of_isLaw_empty {σ : ℝ → ℝ} {U : Set (layered d False).Param}
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ ∅).IsLaw U H) :
    ((layered d False).family σ {0}).IsLaw U H :=
  ⟨hH.isOpen, hH.contDiffOn, fun θ hθ x _ o => hH.orth θ hθ x (fun _ _ => notMem_empty _) o⟩

/-- A continuous function which is not identically zero does not vanish at some `z ≠ 0`. -/
theorem exists_ne_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (hne : f ≠ 0) :
    ∃ z, z ≠ 0 ∧ f z ≠ 0 := by
  by_contra h
  push Not at h
  exact hne (Continuous.ext_on (dense_compl_singleton 0) hf continuous_const
    fun z hz => h z hz)

/-- **The set `U'` of the proof of `app-prop:polyres`**: a dense open set of parameters on which
all `a_k ≠ 0` and all `w_k ≠ 0`, and such that every conservation law of the network with
activation `σ₀` on an open subset of it is locally a `C¹` function of the balances
`Λ_k = ½‖w_k‖² - (ρ/2) a_k²`. -/
def GoodBalanceSet (hd : ∀ ℓ, 0 < d ℓ) (σ₀ : ℝ → ℝ) (ρ : ℝ) (D : Set (layered d False).Param) :
    Prop :=
  IsOpen D ∧ Dense D ∧
    (∀ θ ∈ D, (∀ k, aw hd θ k ≠ 0) ∧
      ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) ∧
    ∀ U' ⊆ D, IsOpen U' → ∀ H' : (layered d False).Param → ℝ,
      ((layered d False).family σ₀ {0}).IsLaw U' H' →
        (layered d False).LocallyFunOfBalances 1 0 ρ U' H'

/-- **The conclusion of `app-prop:polyres` given the set `U'`** (the paper's proof): if
`σ = ∑ σ_i` off `0` (homogeneous summands of distinct degrees `≥ 0`, each nonzero off `0`) and
some summand `σ_{i₀}`, `s ≥ 2`, has a `GoodBalanceSet`, every law on a connected open set is
constant. -/
theorem polyres_of_goodSet (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i)
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hne : ∀ i, ∃ z, z ≠ 0 ∧ σs i z ≠ 0)
    (hσ : ∀ z, z ≠ 0 → σ z = ∑ i, σs i z) {i₀ : Fin s} (hs : ∃ i, i ≠ i₀)
    {D : Set (layered d False).Param} (hD : GoodBalanceSet hd (σs i₀) (r i₀) D)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨hDo, hDd, hDg, hDb⟩ := hD
  have hU'o : IsOpen (U ∩ D) := hH.isOpen.inter hDo
  have hH' := hH.mono hU'o inter_subset_left
  have h0 : ∀ θ₁ ∈ U ∩ D, ∇ H θ₁ = 0 := fun θ₁ h1 =>
    gradient_eq_zero_of_balances hd hout hr hr0 hhom hne hσ hs (fun θ₂ (h2 : θ₂ ∈ U ∩ D) => hDg θ₂ h2.2)
      (fun H' hH'' => hDb _ inter_subset_right hU'o H' hH'') hH' h1
  refine Family.eq_of_gradient_eq_zero_of_isPreconnected hH.isOpen hconn hH.contDiffOn
    (fun θ₁ h1 => ?_) hθ hθ'
  exact Family.gradient_eq_zero_of_dense hH.isOpen hH.contDiffOn
    (hDd.open_subset_closure_inter hH.isOpen) (fun θ₂ h2 _ => h0 θ₂ h2) h1

/-! ### The monomial case -/

/-- `K + S = D` at some parameter for `σ = z^n`, `n ≥ 2`, `(d_0, m, 1)`, `d_0 ≥ 2`: Theorem
`app-thm:monomial` (A) for `m ≥ 2`, and (B) with `q = 1` for `m = 1`. -/
theorem exists_rank_monomial (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {n : ℕ}
    (hn : 2 ≤ n) :
    ∃ θ, ((layered d False).family (fun z => z ^ n) ∅).lieRank θ
      + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  by_cases hm : 2 ≤ d 1
  · obtain ⟨g, -, ⟨θ, hθ⟩, hK⟩ := layered.monomial_partA hn (h := 2) le_rfl d hout
      (fun ℓ hℓ => by
        rcases (show ℓ = 0 ∨ ℓ = 1 by
          rcases ℓ with ⟨_ | _ | _, _⟩ <;> simp_all) with rfl | rfl
        · exact h0
        · exact hm)
    exact ⟨θ, hK θ hθ⟩
  · have h1 : d 1 = 1 := by have := hd 1; omega
    obtain ⟨g, -, ⟨θ, hθ⟩, hK⟩ := layered.monomial_count hn (h := 2) (by norm_num) d hd hout
      (q := 1) (by norm_num) h1 (fun ℓ hℓ => by
        have : ℓ = 0 := Fin.ext (by simp at hℓ ⊢; omega)
        subst this; exact h0)
    refine ⟨θ, ?_⟩
    have := hK θ hθ
    simp only [Fin.sum_univ_two] at this
    simpa [h1] using this

/-- **The set `U'` for a monomial `c z^n`, `n ≥ 2`, `c ≠ 0`** (Theorem `app-thm:monomial` for
`(d_0, m, 1)`): `U' = {g ≠ 0, no zero coordinate}`. -/
theorem goodBalanceSet_monomial (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {n : ℕ}
    (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ∃ D, GoodBalanceSet hd (fun z => c * z ^ n) n D := by
  obtain ⟨θ₁, hθ₁⟩ := exists_rank_monomial hd hout h0 hn
  obtain ⟨g, hg, hg0, hcomp⟩ :=
    (layered.balances_iff (r := n) (by omega) d).mp ⟨θ₁, hθ₁⟩
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ =>
    (hg θ (mem_univ θ)).continuousAt
  set D : Set (layered d False).Param := {θ | g θ ≠ 0} ∩ {θ | ∀ i, θ i ≠ 0} with hD
  have hco : IsOpen {θ : (layered d False).Param | ∀ i, θ i ≠ 0} := by
    have : {θ : (layered d False).Param | ∀ i, θ i ≠ 0} = ⋂ i, {θ | θ i ≠ 0} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun
      (EuclideanSpace.proj i : (layered d False).Param →L[ℝ] ℝ).continuous continuous_const
  have hcd : Dense {θ : (layered d False).Param | ∀ i, θ i ≠ 0} := by
    have hcd0 := dense_setOf_ne_zero (G := layered d False) (κ := Empty) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    refine hcd0.mono ?_
    intro θ h
    exact h.1
  obtain ⟨θg, hθg⟩ := hg0
  refine ⟨D, (isOpen_ne_fun hgc continuous_const).inter hco,
    (Family.dense_ne_zero_of_analytic hg hθg).inter_of_isOpen_left hcd
      (isOpen_ne_fun hgc continuous_const), fun θ (hθ : θ ∈ D) => ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · exact Graph.weight_ne_zero_of_forall_ne_zero hθ.2 (by simp [layered.adj_iff, outV])
  · exact ⟨⟨0, hd 0⟩, Graph.weight_ne_zero_of_forall_ne_zero hθ.2 (by simp [layered.adj_iff])⟩
  intro U' hU'D hU'o H' hH' θ₀ hθ₀
  -- orthogonality to the fields of `z^n` at every input
  have hderiv : ∀ y : ℝ, deriv (fun z => c * z ^ n) y = c * deriv (fun z : ℝ => z ^ n) y :=
    fun y => deriv_const_mul c (differentiableAt_pow n)
  have horth : ∀ θ ∈ U', ∀ x o,
      ⟪∇ H' θ, ((layered d False).family (fun z => z ^ n) ∅).field θ x o⟫ = 0 := by
    intro θ hθ x o
    have hK0 : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ n) z :=
      fun z _ => differentiableAt_pow n
    have hadm : ∀ y, y ∈ (layered d False).admissible (fun z : ℝ => z ^ n) ∅ θ :=
      fun y _ _ => notMem_empty _
    rw [real_inner_comm, ← real_inner_comm, inner_field_eq hd hout hK0 (hadm x)]
    -- `T` vanishes on the dense set of admissible inputs, and is continuous in `x`
    have hw : ∀ k, wl θ k ≠ 0 := fun k => wl_ne_zero hd
      ⟨⟨0, hd 0⟩, Graph.weight_ne_zero_of_forall_ne_zero (hU'D hθ).2 (by simp [layered.adj_iff])⟩
    have hdense := Module.Dual.dense_setOf_forall_ne_zero hw
    have hcont : Continuous fun y => T hd (fun z : ℝ => z ^ n) θ (∇ H' θ) y := by
      have hl : ∀ (θ' : (layered d False).Param) k, Continuous (wl θ' k) := fun θ' k =>
        LinearMap.continuous_of_finiteDimensional _
      simp only [T, (fun y => (hasDerivAt_pow n y).deriv)]
      have h1 := hl θ
      have h2 := hl (∇ H' θ)
      fun_prop
    refine congrFun (Continuous.ext_on hdense hcont continuous_const fun y hy => ?_) x
    have hya : y ∈ (layered d False).admissible (fun z => c * z ^ n) {0} θ :=
      (mem_admissible_iff hd _ θ y).mpr hy
    have hK1 : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => c * z ^ n) z :=
      fun z _ => (differentiableAt_pow n).const_mul c
    have h := hH'.orth θ hθ y hya o
    rw [inner_field_eq hd hout hK1 hya] at h
    have hTc : T hd (fun z => c * z ^ n) θ (∇ H' θ) y
        = c * T hd (fun z : ℝ => z ^ n) θ (∇ H' θ) y := by
      simp only [T, hderiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hTc] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  obtain ⟨N, hN, W, hW, Ψ, hΨ, hNW⟩ :=
    hcomp θ₀ (hU'D hθ₀).1 (hU'D hθ₀).2 U' hU'o hθ₀ H' hH'.contDiffOn horth
  exact ⟨N, hN, W, hW, Ψ, hΨ, hNW⟩

/-- `c z^n` with `c ≠ 0` positively homogeneous of degree `r` forces `r = n`. -/
theorem degree_eq_of_monomial {c r : ℝ} {n : ℕ} (hc : c ≠ 0)
    (hh : IsPosHomogeneous (fun z => c * z ^ n) r) : r = n := by
  have h := hh 2 two_pos 1
  simp only [mul_one, one_pow] at h
  have h2 : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ r := by
    rw [Real.rpow_natCast]
    have := mul_left_cancel₀ hc (h.trans (mul_comm _ _))
    exact this
  rcases lt_trichotomy r n with hlt | heq | hgt
  · have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hlt
    linarith
  · exact heq
  · have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hgt
    linarith

/-- **Proposition `app-prop:polyres`, monomial case.** Let `d_0 ≥ 2` and
`σ = σ_1 + ⋯ + σ_s` with `s ≥ 2` (some `i ≠ i₀`), where the `σ_i ≠ 0` are continuous and
positively homogeneous of pairwise distinct degrees `r_i ≥ 0`, and `σ_{i₀} = c z^n` with
`n ≥ 2`. Then every conservation law (kink set `{0}`) of the network `(d_0, m, 1)` without biases
with activation `σ` on a connected open set `U` is constant. -/
theorem polyres_monomial (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i)
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hcont : ∀ i, Continuous (σs i))
    (hne : ∀ i, σs i ≠ 0) (hσ : ∀ z, σ z = ∑ i, σs i z) {i₀ : Fin s} (hs : ∃ i, i ≠ i₀)
    {c : ℝ} {n : ℕ} (hn : 2 ≤ n) (hmono : σs i₀ = fun z => c * z ^ n)
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hne i₀ (by rw [hmono]; funext z; simp)
  have hrn : r i₀ = n := degree_eq_of_monomial hc (hmono ▸ hhom i₀)
  obtain ⟨D, hD⟩ := goodBalanceSet_monomial hd hout h0 hn hc
  rw [← hmono, ← hrn] at hD
  exact polyres_of_goodSet hd hout hr hr0 hhom
    (fun i => exists_ne_zero_of_continuous (hcont i) (hne i)) (fun z _ => hσ z) hs hD hconn hH
    hθ hθ'

/-! ### The class (P) case -/

/-- **The set `U'` for a non-polynomial function of class (P) with `z_0 = 0`** (Theorem
`app-thm:two-count` (b)): `U' = {goodPoly ≠ 0}` (all `a_k ≠ 0`, all `w_k ≠ 0`, the `w_k`
pairwise non-parallel), which is open, and dense for `d_0 ≥ 2`. -/
theorem goodBalanceSet_classP (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0)
    {cp cm ρ : ℝ} (hρ : 0 < ρ) (hcls : TwoCount.ClassPNonPoly cp cm ρ) :
    ∃ D, GoodBalanceSet hd (powerAbout cp cm 0 ρ) ρ D := by
  have hgc : Continuous (goodPoly (wb := False) hd) := continuous_iff_continuousAt.2 fun θ =>
    (analytic_goodPoly hd θ (mem_univ θ)).continuousAt
  refine ⟨{θ | goodPoly hd θ ≠ 0}, isOpen_ne_fun hgc continuous_const, dense_goodPoly hd h0,
    fun θ hθ => ⟨(hyp_of_goodPoly hd hθ).1, (hyp_of_goodPoly hd hθ).2.1⟩, ?_⟩
  intro U' hU'D hU'o H' hH' θ₀ hθ₀
  have hgood : ∀ θ ∈ U', TwoCount.TwoCountGood hd 0 θ := by
    intro θ hθ
    obtain ⟨h1, h2, h3⟩ := hyp_of_goodPoly hd (hU'D hθ)
    exact ⟨h1, h2, fun j k hjk s' => Or.inl (h3 j k hjk s')⟩
  obtain ⟨N, hN, W, hW, Ψ, hΨ, hNW⟩ := TwoCount.isLaw_exists_eq_comp_Lambda hd hout hρ hcls
    (Or.inr rfl) hgood hH' hθ₀
  refine ⟨N, hN, W, hW, Ψ, hΨ, fun θ hθ => ?_⟩
  have := hNW θ hθ
  simp only [neg_zero] at this
  exact this

/-- **Proposition `app-prop:polyres`, class (P) case.** Let `d_0 ≥ 2` and
`σ = σ_1 + ⋯ + σ_s` with `s ≥ 2` (some `i ≠ i₀`), where the `σ_i ≠ 0` are continuous and
positively homogeneous of pairwise distinct degrees `r_i ≥ 0`, and
`σ_{i₀} = c_± |z|^{r_{i₀}}` (`powerAbout c₊ c₋ 0 r_{i₀}`) is a non-polynomial function of
class (P) (so `r_{i₀} > 0`). Then every conservation law (kink set `{0}`) of the network
`(d_0, m, 1)` without biases with activation `σ` on a connected open set `U` is constant. -/
theorem polyres_classP (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hr : Function.Injective r) (hr0 : ∀ i, 0 ≤ r i)
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hcont : ∀ i, Continuous (σs i))
    (hne : ∀ i, σs i ≠ 0) (hσ : ∀ z, σ z = ∑ i, σs i z) {i₀ : Fin s} (hs : ∃ i, i ≠ i₀)
    {cp cm : ℝ} (hP : σs i₀ = powerAbout cp cm 0 (r i₀)) (hpos : 0 < r i₀)
    (hcls : TwoCount.ClassPNonPoly cp cm (r i₀))
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨D, hD⟩ := goodBalanceSet_classP hd hout h0 hpos hcls
  rw [← hP] at hD
  exact polyres_of_goodSet hd hout hr hr0 hhom
    (fun i => exists_ne_zero_of_continuous (hcont i) (hne i)) (fun z _ => hσ z) hs hD hconn hH
    hθ hθ'

/-- **Proposition `app-prop:polyres`.** Let `d_0 ≥ 2` and `σ = σ_1 + ⋯ + σ_s` with `s ≥ 2`,
where the `σ_i ≠ 0` are continuous and positively homogeneous of pairwise distinct degrees
`r_i ≥ 0`. Assume that one of the `σ_i` is a monomial `c z^n` with `n ≥ 2`, or a non-polynomial
function of class (P) with `z_0 = 0` (`c_± |z|^{r_i}`, `r_i > 0`). Then the network `(d_0, m, 1)`
without biases with activation `σ` has no nonconstant conservation law on any connected open set
of parameters (laws with the kink set `{0}`; see `isLaw_zero_of_isLaw_empty` for laws tested at
every input). -/
theorem polyres (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (h0 : 2 ≤ d 0) {σ : ℝ → ℝ}
    {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ} (hs : 2 ≤ s) (hr : Function.Injective r)
    (hr0 : ∀ i, 0 ≤ r i) (hhom : ∀ i, IsPosHomogeneous (σs i) (r i))
    (hcont : ∀ i, Continuous (σs i)) (hne : ∀ i, σs i ≠ 0) (hσ : ∀ z, σ z = ∑ i, σs i z)
    (hdist : ∃ i₀, (∃ (c : ℝ) (n : ℕ), 2 ≤ n ∧ σs i₀ = fun z => c * z ^ n) ∨
      (∃ cp cm : ℝ, σs i₀ = powerAbout cp cm 0 (r i₀) ∧ 0 < r i₀ ∧
        TwoCount.ClassPNonPoly cp cm (r i₀)))
    {U : Set (layered d False).Param} (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨i₀, hi₀⟩ := hdist
  have hs' : ∃ i, i ≠ i₀ := by
    by_contra h
    push Not at h
    have h1 := h ⟨0, by omega⟩
    have h2 := h ⟨1, by omega⟩
    have := h1.trans h2.symm
    simp [Fin.ext_iff] at this
  rcases hi₀ with ⟨c, n, hn, hmono⟩ | ⟨cp, cm, hP, hpos, hcls⟩
  · exact polyres_monomial hd hout h0 hr hr0 hhom hcont hne hσ hs' hn hmono hconn hH hθ hθ'
  · exact polyres_classP hd hout h0 hr hr0 hhom hcont hne hσ hs' hP hpos hcls hconn hH hθ hθ'

end PolyRes

end ConservationLaws
