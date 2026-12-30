/-
Theorem `thm:conv` (b) for a rational activation without real poles which is not a polynomial.

The proof of case (b) needs a parameter of the fully connected comparison network with *zero
biases* at which its kernel, as a network with biases, vanishes (the bias variations `β` of the
proof act as bias variations of the comparison network even if the convolutional network has no
biases). Theorem `app-thm:kernel` (d) (`layered.exists_kernel_eq_bot_rat`) provides some
parameter only: its reduction to scalar input and output chooses a generic parameter of the
whole network. Here the same reduction is carried out inside the subspace of the parameters with
zero biases: the parameter `θ0` of the scalar network has zero biases, and for every input `i`
and output `o` the condition "the kernel of the scalar sub-network `(i, o)` vanishes at the
restriction" is the nonvanishing of an analytic function on the zero-bias subspace which does
not vanish at the extension of `θ0` by zero; finitely many such conditions hold together on a
dense set.

* `layered_exists_zeroBias_kernel_eq_bot_rat`, `ReadArch.kernel_eq_bot_generic_rat`,
  `ReadArch.IsLaw.eq_of_rat`.
-/
import ConservationLaws.Conv.KernelZero
import ConservationLaws.Kernel.Rational

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Graph Graph.Bi

/-- **A zero-bias parameter with vanishing kernel, rational `σ`.** Let `σ` be rational without
real poles and not a polynomial. Every layered network `(d_0, …, d_h)` with positive widths and
`h ≥ 1`, with biases, has a parameter with zero biases at which `N(θ) = 0`. -/
theorem layered_exists_zeroBias_kernel_eq_bot_rat {h : ℕ} {σ : ℝ → ℝ}
    (hr : AnalyticStatement.IsRat σ) (hp : ¬ AnalyticStatement.IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) :
    ∃ ϑ : (layered d True).Param, (∀ v, Graph.bias ϑ v = 0) ∧
      ((layered d True).family σ ∅).kernel ϑ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  have hσ : AnalyticOnNhd ℝ σ Set.univ := D.analytic
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  set G := layered d True with hG
  set G' := layered (layered.sc d) True with hG'
  set θ' : G'.Param := Dilation.θ0 (layered.sc d) True (fun _ => D.sc) with hθ'def
  have hθ' : (G'.family σ ∅).kernel θ' = ⊥ :=
    Dilation.kernel_θ0_ratData D True (layered.sc_pos hd) (layered.sc_zero d) hh
  obtain ⟨g, hg, hg0, hgk⟩ := G'.exists_analytic_kernel_eq_bot hσ hθ'
  set ι : Fin (d 0) × Fin (d (Fin.last h)) → LayeredVertex (layered.sc d) → LayeredVertex d :=
    fun j => layered.embS d j.1 j.2 with hι
  have hs : ∀ j, IsSub G G' (ι j) := fun j => layered.isSub_embS hd hh True j.1 j.2
  set A := G.addZeroBiasesL with hA
  have hopen : ∀ j, IsOpen {W : G.dropBiases.Param | g (restrB (G' := G') (ι j) (A W)) ≠ 0} :=
    fun j => isOpen_ne_fun (hg.continuous.comp
      ((restrBL (G' := G') (ι j)).continuous.comp A.continuous)) continuous_const
  have hdense : ∀ j, Dense {W : G.dropBiases.Param | g (restrB (G' := G') (ι j) (A W)) ≠ 0} := by
    intro j
    have ha : AnalyticOnNhd ℝ (fun W => g (((restrBL (G' := G') (ι j)).comp A) W)) Set.univ :=
      fun W _ => (hg _ (Set.mem_univ _)).comp (((restrBL (G' := G') (ι j)).comp A).analyticAt W)
    set Wj : G.dropBiases.Param :=
      Graph.paramOf (fun a v => Graph.weight (extB (G := G) (ι j) θ') a v) (fun _ => 0) with hWj
    have hAW : A Wj = extB (G := G) (ι j) θ' := by
      refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
      · rw [hA, addZeroBiasesL_apply, weight_addZeroBiases, hWj, weight_paramOf]
        by_cases hav : G.adj a v
        · exact if_pos (show G.dropBiases.adj a v from hav)
        · rw [if_neg (show ¬ G.dropBiases.adj a v from hav), weight_of_not_adj _ hav]
      · rw [hA, addZeroBiasesL_apply, bias_addZeroBiases]
        simp [extB, bias_paramOf, hθ'def, Dilation.bias_θ0]
    refine Family.dense_ne_zero_of_analytic ha (θ₀ := Wj) ?_
    show g (restrB (G' := G') (ι j) (A Wj)) ≠ 0
    rw [hAW, restrB_extB (hs j).inj (hs j).adj (hs j).bi]
    exact hg0
  obtain ⟨W, hW⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨A W, fun v => bias_addZeroBiases G W v, ?_⟩
  exact kernel_eq_bot_of_cover ι hs (layered.cover_edge hd True) (layered.cover_bias hd hh True)
    hσd fun j => hgk _ (Set.mem_iInter.mp hW j)

namespace ReadArch

variable {R : ReadArch} {wb : Prop} {σ : ℝ → ℝ}

/-- **Theorem `thm:conv` (b), `σ` rational without real poles and not a polynomial.** For a
reading architecture with the properties `Good` and positive numbers of channels, with or
without biases: there is a real-analytic `g ≢ 0` on the parameter space such that `N(θ) = 0`
wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.toArch.Param wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (R.toArch.family wb σ ∅).kernel θ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  exact kernel_eq_bot_generic_of D.analytic hC hR
    (layered_exists_zeroBias_kernel_eq_bot_rat hr hp R.dd (hd_of hC) (Nat.succ_pos _))

/-- **No conservation laws** for a rational `σ` without real poles which is not a polynomial:
every conservation law on a connected open set is constant. -/
theorem IsLaw.eq_of_rat (hr : AnalyticStatement.IsRat σ) (hp : ¬ AnalyticStatement.IsPoly σ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    {U : Set (R.toArch.Param wb)} {H : R.toArch.Param wb → ℝ}
    (hH : (R.toArch.family wb σ ∅).IsLaw U H) (hconn : IsPreconnected U)
    {θ θ' : R.toArch.Param wb} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  exact IsLaw.eq_of D.analytic hC hR
    (layered_exists_zeroBias_kernel_eq_bot_rat hr hp R.dd (hd_of hC) (Nat.succ_pos _))
    hH hconn hθ hθ'

end ReadArch

end Conv

end ConservationLaws
