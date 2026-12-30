/-
Theorem `app-thm:analytic` for polynomial activations without biases, by induction on the depth.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, "Proof of Theorem
`app-thm:analytic` for polynomials without biases".

Let `σ = s` be a real polynomial of degree `r ≥ 2` which is not a monomial, and `p < r` the second
largest exponent with `σ_p ≠ 0`. We use induction on `h`, with `d_0 = d_h = 1`
(`layered.gradZero_unified`):

* `h = 1`: `f_θ(x) = W_1 x`, so every law has zero gradient (`layered.gradZero_depth_one`).
* `h ≥ 2` and `d_1, …, d_{h-2} ≥ 2`: "No inner layer of width one" (`gradient_eq_zero_noWidthOne`).
* otherwise the smallest `q ∈ {1, …, h - 2}` with `d_q = 1`: "Splitting at a layer of width one"
  (`layered.gradZero_split`), with the head of depth `q` and the tail of depth `h - q`.

Then every law on a connected open set is constant (`layered.noLawScalarOne_unified`), and by the
reduction to one input and one output of Section `app-sec:laws` the same holds for every
architecture `(d_0, …, d_h)` without biases, `h ≥ 2` (`layered.noLaw_withoutBiases_unified`).

Two statements are hypotheses here, not proved:
* `IsoMotion` (the motion step of Lemma `pt-insert`), for the architectures with `d_0 = d_h = 1`
  and `d_1, …, d_{h-2} ≥ 2`, as in `gradient_eq_zero_noWidthOne`;
* `ShiftedSplitExcluded s` (the case `z₀ ≠ 0`, `q ≥ 2` of the splitting).
-/
import ConservationLaws.Poly.SplitLaw
import ConservationLaws.Poly.NoWidthOne
import ConservationLaws.LawsC1
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set Module
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace layered

/-- **Depth one**: for the network `(1, 1)` the field at the input `1` is `1` at the only edge,
so every law has zero gradient. -/
theorem gradZero_depth_one {e : Fin (1 + 1) → ℕ} (hpos : ∀ ℓ, 0 < e ℓ) (h0 : e 0 = 1)
    (h1 : e (Fin.last 1) = 1) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) : GradZero e σ := by
  intro U hU H hH horth θ hθ
  set a₀ : LayeredVertex e := ⟨0, ⟨0, hpos 0⟩⟩
  set o : LayeredVertex e := ⟨Fin.last 1, ⟨0, hpos _⟩⟩
  have ho : (layered e False).IsOutput o := (isOutput_iff hpos (by omega) o).2 rfl
  have ha : ∀ a : LayeredVertex e, a.1.val = 0 → a = a₀ := fun a ha =>
    eq_of_width_one (by simpa [a₀] using ha) (by rw [show a.1 = 0 from Fin.ext ha]; exact h0)
  have hv : ∀ v : LayeredVertex e, v.1.val = 1 → v = o := fun v hv =>
    eq_of_width_one (by simpa [o] using hv) (by rw [show v.1 = Fin.last 1 from Fin.ext hv]; exact h1)
  have hadj : ∀ a v : LayeredVertex e, (layered e False).adj a v → a = a₀ ∧ v = o := by
    intro a v hav
    have hav' : a.1.val + 1 = v.1.val := hav
    have := v.1.isLt
    exact ⟨ha a (by omega), hv v (by omega)⟩
  set w := ∇ H θ
  have hin := horth θ hθ (inp 1) ⟨o, ho⟩
  rw [Graph.inner_eq] at hin
  have hb : ∑ v, Graph.bias w v
      * Graph.bias (((layered e False).family σ ∅).field θ (inp 1) ⟨o, ho⟩) v = 0 :=
    Finset.sum_eq_zero fun v _ => by rw [Graph.bias_of_not_biased w (fun h => h.1), zero_mul]
  rw [hb, add_zero, Finset.sum_eq_single a₀ (fun a _ ha' => Finset.sum_eq_zero fun v _ => by
      rw [Graph.weight_of_not_adj w (fun hav => ha' (hadj a v hav).1), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single o (fun v _ hv' => by
      rw [Graph.weight_of_not_adj w (fun hav => hv' (hadj a₀ v hav).2), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at hin
  have hao : (layered e False).adj a₀ o := by show (0 : ℕ) + 1 = 1; rfl
  rw [Graph.weight_field hσ, ite_eq_left hao, Graph.back_self,
    act_inp_of_layer_zero hpos σ θ 1 (show a₀.1.val = 0 from rfl), mul_one, mul_one] at hin
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · by_cases hav : (layered e False).adj a v
    · obtain ⟨rfl, rfl⟩ := hadj a v hav
      rw [hin, Graph.weight_zero]
    · rw [Graph.weight_of_not_adj w hav, Graph.weight_zero]
  · rw [Graph.bias_of_not_biased w (fun h => h.1), Graph.bias_zero]

variable {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {p : ℕ} (hp : p < s.natDegree)
  (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
  (hmot : ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), 2 ≤ k → e 0 = 1 → e (Fin.last k) = 1 →
    (∀ ℓ, 0 < e ℓ) → (∀ ℓ : Fin (k + 1), 1 ≤ ℓ.val → ℓ.val + 2 ≤ k → 2 ≤ e ℓ) →
    ∀ o : LayeredVertex e, o.1 = Fin.last k → IsoMotion s p o)
  (hshift : ShiftedSplitExcluded s)
include hr hp hsp hgap hmot hshift

/-- **Theorem `app-thm:analytic` for polynomials without biases, `d_0 = d_h = 1`** (induction on
the depth), assuming the motion step `IsoMotion` of Lemma `pt-insert` and the case `z₀ ≠ 0`,
`q ≥ 2` of the splitting: for every architecture `(1, d_1, …, d_{k-1}, 1)`, `k ≥ 1`, every `C¹`
law on an open set has zero gradient. -/
theorem gradZero_unified : ∀ (k : ℕ) (e : Fin (k + 1) → ℕ), 1 ≤ k → (∀ ℓ, 0 < e ℓ) → e 0 = 1 →
    e (Fin.last k) = 1 → GradZero e fun z => s.eval z := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro e hk hpos h0 hl
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · exact gradZero_depth_one hpos h0 hl (Polynomial.differentiable s)
    by_cases hall : ∀ ℓ : Fin (k + 1), 1 ≤ ℓ.val → ℓ.val + 2 ≤ k → 2 ≤ e ℓ
    · -- no inner layer of width one
      intro U hU H hH horth θ hθ
      exact gradient_eq_zero_noWidthOne hk2 e h0 hl hpos hall hr hp hsp hgap
        (hmot k e hk2 h0 hl hpos hall) hU hH horth hθ
    -- the smallest layer of width one
    have hex : ∃ n, ∃ hn : n < k + 1, 1 ≤ n ∧ n + 2 ≤ k ∧ e ⟨n, hn⟩ < 2 := by
      push Not at hall
      obtain ⟨ℓ, h1, h2, h3⟩ := hall
      exact ⟨ℓ.val, ℓ.isLt, h1, h2, h3⟩
    obtain ⟨hqk, hq1, hq2, hq3⟩ := Nat.find_spec hex
    have hmin : ∀ ℓ : Fin (k + 1), 1 ≤ ℓ.val → ℓ.val < Nat.find hex → 2 ≤ e ℓ := by
      intro ℓ h1 h2
      have := Nat.find_min hex h2
      push Not at this
      exact this ℓ.isLt h1 (by omega)
    have hdq : e ⟨Nat.find hex, hqk⟩ = 1 := le_antisymm (by omega) (hpos _)
    generalize Nat.find hex = q at hqk hq1 hq2 hmin hdq
    set m := k - q with hmdef
    have hqm : q + m = k := by omega
    have hq : q < k := by omega
    have hhead : GradZero (headArch e q hq) fun z => s.eval z :=
      ih q (by omega) (headArch e q hq) hq1 (headArch_pos hpos q hq)
        ((congrArg e (Fin.ext (by simp))).trans h0) hdq
    have htail : GradZero (tailArch e q m hqm) fun z => s.eval z :=
      ih m (by omega) (tailArch e q m hqm) (by omega) (tailArch_pos hqm hpos)
        ((congrArg e (Fin.ext (by simp))).trans hdq) ((tailArch_last hqm (by omega)).trans hl)
    exact gradZero_split hr hp hsp hqm hq1 (by omega) hpos h0 hdq hl hmin hhead htail hshift

/-- **Theorem `app-thm:analytic` for polynomials without biases, `d_0 = d_h = 1`, in the form about
laws** (same hypotheses): every `C¹` law on a connected open set is constant. -/
theorem noLawScalarOne_unified : AnalyticStatement.NoLawScalarOne False fun z => s.eval z :=
  fun k e hk hpos h0 hl U hU hconn H hH horth θ hθ θ' hθ' =>
    Family.eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH
      (gradZero_unified hr hp hsp hgap hmot hshift k e (by omega) hpos h0 hl U hU H hH horth)
      hθ hθ'

/-- **Theorem `app-thm:analytic` for polynomials without biases** (compare
`AnalyticStatement.noLaw_withoutBiases_main`), assuming the motion step `IsoMotion` of Lemma
`pt-insert` and the case `z₀ ≠ 0`, `q ≥ 2` of the splitting (`ShiftedSplitExcluded`): let `σ = s`
have degree `r ≥ 2`, let `p < r` be the second largest exponent with `σ_p ≠ 0`. For every
architecture `(d_0, …, d_h)` without biases with `h ≥ 2`, every `C¹` law on a connected open set
is constant. -/
theorem noLaw_withoutBiases_unified {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param} (hU : IsOpen U)
    (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ} (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hσ : AnalyticOnNhd ℝ (fun z => s.eval z) univ :=
    AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩
  have hfull := (AnalyticStatement.fullRankScalar_iff_noLawScalarOne hσ).mpr
    (noLawScalarOne_unified hr hp hsp hgap hmot hshift)
  obtain ⟨θ₁, h₁⟩ := hfull h (sc d) hh (sc_pos hd) (sc_zero d) (sc_last d)
  obtain ⟨θ₀, h₀⟩ := exists_fullRank_of_scalar d hd (by omega) False hσ θ₁ h₁
  exact (layered d False).eq_of_lieRank_eq_finrank_one hσ h₀ hU hconn hH1 horth hθ hθ'

omit hr hp hsp hgap hmot hshift in
/-- A polynomial of degree `r` which is not a monomial has a second largest exponent `p < r`
with `σ_p ≠ 0`. -/
theorem exists_second_exponent {s : ℝ[X]} (h : ∃ i < s.natDegree, s.coeff i ≠ 0) :
    ∃ p < s.natDegree, s.coeff p ≠ 0 ∧ ∀ i, p < i → i < s.natDegree → s.coeff i = 0 := by
  obtain ⟨i, hi, hci⟩ := h
  refine ⟨Nat.findGreatest (fun j => s.coeff j ≠ 0) (s.natDegree - 1), ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
  · exact Nat.findGreatest_spec (P := fun j => s.coeff j ≠ 0) (by omega : i ≤ s.natDegree - 1) hci
  · intro j hj hjr
    by_contra hne
    exact Nat.findGreatest_is_greatest hj (by omega) hne

end layered

end ConservationLaws
