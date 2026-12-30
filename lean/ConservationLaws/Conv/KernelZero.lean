/-
Theorem `thm:conv` (b) for reading architectures: the kernel `N(θ)` vanishes for generic `θ`,
with and without biases, if the fully connected comparison network has a parameter with zero
biases at which its kernel (as a network with biases) vanishes. This is the case if `1, σ, σ'`
are linearly independent over the polynomials (`Dilation.Indep3`, by the parameter of
Theorem `app-thm:kernel` (a)) and, in `Conv/KernelRat.lean`, if `σ` is rational without real
poles and not a polynomial.

* `kernel_eq_bot_of_special`: the proof of case (b) at a special parameter.
* `mkSpecial`, `special_mkSpecial`: a special parameter for every `ϑ` with zero biases.
* `kernel_eq_bot_generic_of`: genericity (Lemma `app-s-lem:generic`).
* `kernel_eq_bot_generic_indep3`, `IsLaw.eq_of_indep3`.
-/
import ConservationLaws.Conv.Separate
import ConservationLaws.Kernel.Analytic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Module

namespace Arch

variable {N : Arch} {wb : Prop}

/-- A parameter is zero if all its kernel entries and biases vanish. -/
theorem eq_zero_of_kern_bias {θ : N.Param wb} (hk : ∀ n d d' τ, kern θ n d d' τ = 0)
    (hb : ∀ n d, bias θ n d = 0) : θ = 0 := by
  ext i
  rcases i with ⟨n, d, d', τ⟩ | ⟨⟨n, d⟩, h⟩
  · have := hk n.val d d' τ
    simpa [kern, n.isLt] using this
  · have := hb n.val d
    simpa [bias, n.isLt, h] using this

theorem kern_of_lt {θ : N.Param wb} {n : ℕ} (hn : N.L + 1 ≤ n) (d : Fin (N.C (n + 1)))
    (d' : Fin (N.C n)) (τ : N.T n) : kern θ n d d' τ = 0 := by
  simp [kern, show ¬ n < N.L + 1 by omega]

theorem bias_of_lt {θ : N.Param wb} {n : ℕ} (hn : N.L + 1 ≤ n) (d : Fin (N.C (n + 1))) :
    bias θ n d = 0 := by
  simp [bias, show ¬ n < N.L + 1 by omega]

end Arch

namespace ReadArch

variable {R : ReadArch} {wb : Prop} {σ : ℝ → ℝ}

/-- **Theorem `thm:conv` (b), at a special parameter.** If the kernel of the comparison network
`f̂` (with biases) vanishes at `ϑ`, then the kernel of the convolutional network vanishes at
every parameter `θ` which is special for `ϑ`, with or without biases. -/
theorem kernel_eq_bot_of_special (hσ : Differentiable ℝ σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) {θ : R.toArch.Param wb} {ϑ : R.net.Param} (hsp : Special θ ϑ)
    (h0 : (R.net.family σ ∅).kernel ϑ = ⊥) : (R.toArch.family wb σ ∅).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro θ' hθ'
  have hξ : ∀ x, ξ σ θ θ' x = 0 := fun x => by
    have := ξ_mem_kernel hσ hC hR hsp hθ' x
    rwa [h0, Submodule.mem_bot] at this
  have hw : ∀ n (hn : n ≤ R.L) k j, Arch.kern θ' n k j (R.t0 n) = 0 := by
    intro n hn k j
    rw [← weight_ξ (σ := σ) (θ := θ) θ' 0 hn j k, hξ, Graph.weight_zero]
  have hb : ∀ x n (hn : n ≤ R.L) d, β σ θ θ' x n d = 0 := by
    intro x n hn d
    rw [← bias_ξ hC θ' x hn d, hξ, Graph.bias_zero]
  have hind := fun n (hn : n ≤ R.L) => indep_of_kernel_eq_bot hσ hC h0 hn
  have hhid : ∀ m < R.L, (∀ d d' τ, Arch.kern θ' m d d' τ = 0) ∧ ∀ d, Arch.bias θ' m d = 0 := by
    intro m hm
    have hs := fun d => sep_special hR hC hsp hm.le d θ' 0 (hb · m hm.le d)
      (fun x d' τ hτ => by rw [hsp.hid m hm, if_neg hτ, zero_mul]) (hind m hm.le)
    refine ⟨fun d d' τ => ?_, fun d => (hs d).2⟩
    by_cases hτ : τ = R.t0 m
    · subst hτ; exact hw m hm.le d d'
    · exact (hs d).1 d' τ hτ
  have hlast := fun d => sep_special hR hC hsp le_rfl d θ' 0 (hb · R.L le_rfl d)
    (fun x d' τ _ => by rw [dact_eq_zero_of θ θ' x R.L hhid, mul_zero]) (hind R.L le_rfl)
  refine Arch.eq_zero_of_kern_bias (fun n d d' τ => ?_) (fun n d => ?_)
  · rcases lt_trichotomy n R.L with h | rfl | h
    · exact (hhid n h).1 d d' τ
    · by_cases hτ : τ = R.t0 R.L
      · subst hτ; exact hw R.L le_rfl d d'
      · exact (hlast d).1 d' τ hτ
    · exact Arch.kern_of_lt (by show R.L + 1 ≤ n; omega) d d' τ
  · rcases lt_trichotomy n R.L with h | rfl | h
    · exact (hhid n h).2 d
    · exact (hlast d).2
    · exact Arch.bias_of_lt (by show R.L + 1 ≤ n; omega) d

/-! ### A special parameter -/

variable (wb) in
/-- **The parameter of the proof** ("Choice of the parameter"): the kernels at the base offset
are the weight matrices of `ϑ`, the kernels at the other offsets and the biases vanish. -/
noncomputable def mkSpecial (ϑ : R.net.Param) : R.toArch.Param wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl ⟨n, d, d', τ⟩ =>
      if τ = R.t0 n then R.wt ϑ (n := n.val) (Nat.lt_succ_iff.mp n.isLt) d' d else 0
    | Sum.inr _ => 0

theorem kern_mkSpecial (ϑ : R.net.Param) {n : ℕ} (hn : n ≤ R.L) (d : Fin (R.C (n + 1)))
    (d' : Fin (R.C n)) (τ : R.T n) :
    Arch.kern (mkSpecial wb ϑ) n d d' τ = if τ = R.t0 n then R.wt ϑ hn d' d else 0 := by
  simp [Arch.kern, mkSpecial, show n < R.L + 1 by omega]

theorem bias_mkSpecial (ϑ : R.net.Param) (n : ℕ) (d : Fin (R.C (n + 1))) :
    Arch.bias (mkSpecial wb ϑ) n d = 0 := by
  unfold Arch.bias
  split_ifs <;> simp [mkSpecial]

theorem special_mkSpecial {ϑ : R.net.Param} (hϑ : ∀ v, Graph.bias ϑ v = 0) :
    Special (mkSpecial wb ϑ) ϑ where
  hid n hn d d' τ := kern_mkSpecial ϑ (by omega) d d' τ
  last d d' := by rw [kern_mkSpecial ϑ le_rfl]; simp
  bias n _ d := by rw [hϑ, bias_mkSpecial]

/-- **Theorem `thm:conv` (b), one parameter.** -/
theorem exists_kernel_eq_bot (hσ : Differentiable ℝ σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good)
    (hex : ∃ ϑ : R.net.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (R.net.family σ ∅).kernel ϑ = ⊥) :
    ∃ θ : R.toArch.Param wb, (R.toArch.family wb σ ∅).kernel θ = ⊥ := by
  obtain ⟨ϑ, hϑ, h0⟩ := hex
  exact ⟨mkSpecial wb ϑ, kernel_eq_bot_of_special hσ hC hR (special_mkSpecial hϑ) h0⟩

theorem dom_all (θ : R.toArch.Param wb) (x : R.toArch.Input) :
    x ∈ (R.toArch.family wb σ ∅).dom θ := fun _ _ _ _ => Set.notMem_empty _

/-- **Theorem `thm:conv` (b), generic parameters.** For a real-analytic `σ`: if the comparison
network has a parameter with zero biases at which its kernel (with biases) vanishes, then there
is a real-analytic `g ≢ 0` on the parameter space of the convolutional network (with or without
biases) such that `N(θ) = 0` wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_of (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    (hex : ∃ ϑ : R.net.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (R.net.family σ ∅).kernel ϑ = ⊥) :
    ∃ g : R.toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (R.toArch.family wb σ ∅).kernel θ = ⊥ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot (wb := wb) hσd hC hR hex
  have hn : finrank ℝ ((R.toArch.family wb σ ∅).kernel θ₀) ≤ 0 := by rw [h0, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ := (R.toArch.family wb σ ∅).exists_analytic_finrank_kernel_le
    dom_all (analyticOnNhd_field hσ) hn
  exact ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ =>
    Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θ hθ))⟩

/-- Under the hypotheses of `kernel_eq_bot_generic_of`, every conservation law on a connected
open set is constant. -/
theorem IsLaw.eq_of (hσ : AnalyticOnNhd ℝ σ Set.univ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good)
    (hex : ∃ ϑ : R.net.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (R.net.family σ ∅).kernel ϑ = ⊥)
    {U : Set (R.toArch.Param wb)} {H : R.toArch.Param wb → ℝ}
    (hH : (R.toArch.family wb σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {θ θ' : R.toArch.Param wb} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot (wb := wb) hσd hC hR hex
  exact Family.IsLaw.eq_of_kernel_eq_bot_of_analytic hH hconn dom_all
    (analyticOnNhd_field hσ) h0 hθ hθ'

end ReadArch

/-! ### `1, σ, σ'` independent over the polynomials -/

section indep3

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The parameter of Theorem `app-thm:kernel` (a) (`Graph.exists_kernel_eq_bot_of_indep3`) has
zero biases and nonzero weights. -/
theorem graph_exists_zeroBias_kernel_eq_bot_indep3 {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Dilation.Indep3 σ) :
    ∃ ϑ : G.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (∀ a v, G.adj a v → Graph.weight ϑ a v ≠ 0) ∧
      (G.family σ ∅).kernel ϑ = ⊥ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨κ, hκ⟩ := G.exists_isTopNumbering
  have hQ1 : ¬ (fun α y : ℝ → ℝ => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ = 0 ∧ y ξ = 0)
      (fun _ => 1) 0 := fun h => one_ne_zero (h 0 ⟨le_rfl, zero_le_one⟩).1
  obtain ⟨s, hs0, hs⟩ := Graph.exists_scaledParam_sepAt hσ hκ hQ1 (Graph.rowSep_indep3 hσ hind)
  refine ⟨G.scaledParam s, Graph.bias_scaledParam s, fun a v hav => ?_,
    Graph.kernel_eq_bot_of_sepAt hσd hκ (Graph.curveIndep_momentCurve hκ.1)
      (fun a t hat _ => ?_) hs⟩
  · rw [Graph.weight_scaledParam, if_pos hav]; exact hs0 v
  · rw [Graph.weight_scaledParam, if_pos hat]; exact hs0 t

end indep3

namespace ReadArch

variable {R : ReadArch} {wb : Prop} {σ : ℝ → ℝ}

/-- **Theorem `thm:conv` (b), `1, σ, σ'` independent over the polynomials.** For a reading
architecture with the properties `Good` and positive numbers of channels, with or without
biases: there is a real-analytic `g ≢ 0` on the parameter space such that `N(θ) = 0` wherever
`g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (R.toArch.family wb σ ∅).kernel θ = ⊥ := by
  obtain ⟨ϑ, h1, -, h2⟩ := graph_exists_zeroBias_kernel_eq_bot_indep3 (G := R.net) hσ hind
  exact kernel_eq_bot_generic_of hσ hC hR ⟨ϑ, h1, h2⟩

/-- **No conservation laws** for `1, σ, σ'` independent over the polynomials: every conservation
law on a connected open set is constant. -/
theorem IsLaw.eq_of_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Dilation.Indep3 σ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    {U : Set (R.toArch.Param wb)} {H : R.toArch.Param wb → ℝ}
    (hH : (R.toArch.family wb σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {θ θ' : R.toArch.Param wb} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨ϑ, h1, -, h2⟩ := graph_exists_zeroBias_kernel_eq_bot_indep3 (G := R.net) hσ hind
  exact IsLaw.eq_of hσ hC hR ⟨ϑ, h1, h2⟩ hH hconn hθ hθ'

end ReadArch

end Conv

end ConservationLaws
