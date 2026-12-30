/-
**Theorem `app-thm:power` (Powers of non-integer degree)** (sections/appendix/g-other.tex).

Let `σ = c_± |z - z₀|^r` be of class (P) (`powerAbout cp cm z₀ r`, `(c₊, c₋) ≠ 0`) with `r > 0`
not an integer. (a) With biases, any layered architecture `d`. (b) Without biases, `z₀ = 0` and
`d₀, …, d_{h-2} ≥ 2`. Then there is a nonempty open set `U` of parameters with
`N(θ) = span {ζ_{ℓ,k}(θ)}` for all `θ ∈ U`; consequently every conservation law on an open
subset of `U` is locally a function of the `S` laws `Λ_{ℓ,k}`, and there are exactly `S`
independent conservation laws on `U`.

* `exists_good`: the existence part of Lemma `app-lem:goodopen`, level by level
  (`level_one`, `level_step`).
* `power_main`: the theorem. The two cases are the hypothesis
  `wb ∨ (z₀ = 0 ∧ ∀ ℓ, ℓ + 2 ≤ h → 2 ≤ d_ℓ)`; with `wb` the network has biases. "Exactly `S`
  independent laws" is stated as: the `S` functions `Λ_v` are laws on the whole parameter space,
  their gradients are linearly independent at every point of `U`, and every law on an open
  `U' ⊆ U` is locally a `C¹` function of them.
-/
import ConservationLaws.Power.LevelStep
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical Gradient
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- **Lemma `app-lem:goodopen`, existence**: in case (a) (`wb`) for every architecture, in
case (b) (`z₀ = 0`) if `d₀, …, d_{h-2} ≥ 2`, there is a good tuple. -/
theorem exists_good (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {cp cm z0 r s cs : ℝ} (hr0 : 0 < r)
    (hsc : Side cp cm s cs) (hcs : cs ≠ 0)
    (hcase : wb ∨ (z0 = 0 ∧ ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)) :
    ∃ θ : (layered d wb).Param, ∃ x0 e : (layered d wb).Input → ℝ, ∃ ω : ℝ,
      ∃ τ : LayeredVertex d → ℝ, IsGood (powerAbout cp cm z0 r) z0 s θ x0 e ω τ := by
  have key : ∀ H, 1 ≤ H → H ≤ h → ∃ θ : (layered d wb).Param, ∃ ω : ℝ,
      ∃ τ : LayeredVertex d → ℝ,
        IsGoodUpTo H (powerAbout cp cm z0 r) z0 s θ (lineX hd) (lineE hd) ω τ := by
    intro H hH1
    induction H, hH1 using Nat.le_induction with
    | base => exact fun _ => ⟨0, 0, fun _ => 0, isGoodUpTo_one _ _ _ _ _ _ _ _⟩
    | succ H hH1 ih =>
      intro hHh
      obtain ⟨θ, ω, τ, hG⟩ := ih (by omega)
      by_cases hH : H = 1
      · subst hH
        exact level_one hd (by omega) hsc.sq
          (hcase.imp id fun h' => ⟨h'.1, h'.2 0 (by simp; omega)⟩) θ
      · exact level_step hd hr0 hsc hcs (by omega) (by omega)
          (hcase.imp id fun h' => ⟨h'.1, fun ℓ hℓ => h'.2 ℓ (by omega)⟩) hG
  obtain ⟨θ, ω, τ, hG⟩ := key h hh le_rfl
  exact ⟨θ, lineX hd, lineE hd, ω, τ, hG⟩

/-- At a good parameter every hidden neuron has a nonzero incoming weight (otherwise its
pre-activation would be constant along the line). -/
theorem exists_weight_ne_zero (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {z0 s : ℝ}
    {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ} {ω : ℝ}
    {τ : LayeredVertex d → ℝ} (hG : IsGood σ z0 s θ x0 e ω τ) (v : LayeredVertex d)
    (hv : (layered d wb).IsHidden v) :
    ∃ a, (layered d wb).adj a v ∧ 1 * Graph.weight θ a v ≠ 0 := by
  obtain ⟨h1, h2⟩ := (layered.isHidden_iff hd v).mp hv
  by_contra hne
  push_neg at hne
  have hconst : (fun t : ℝ => (layered d wb).pre σ θ (x0 + t • e) v) = fun _ => Graph.bias θ v := by
    funext t
    rw [Graph.pre_eq_sum_ite]
    rw [Finset.sum_eq_zero fun a _ => by
      split_ifs with hadj
      · rw [show Graph.weight θ a v = 0 by simpa using hne a hadj, zero_mul]
      · rfl]
    ring
  have := hG.deriv_pos v h1 h2
  rw [hconst, deriv_const, mul_zero] at this
  exact lt_irrefl _ this

/-- **Theorem `app-thm:power`.** Let `σ = c_± |z - z₀|^r` with `(c₊, c₋) ≠ 0` and `r > 0` not
an integer, on the layered network `layered d wb` (`d_ℓ > 0`, `h ≥ 1`), in case (a) with biases
(`wb`) or in case (b) with `z₀ = 0` and `d₀, …, d_{h-2} ≥ 2`. There is a nonempty open set `U`
of parameters such that
* `N(θ) = span {ζ_{ℓ,k}(θ)}` for all `θ ∈ U` (`(p, q, r) = (1, -z₀, r)`);
* the `S` laws `Λ_v` (`v` hidden) are conservation laws with linearly independent gradients at
  every point of `U`;
* every conservation law `H` on an open set `U' ⊆ U` is, near every point of `U'`, a `C¹`
  function of the `Λ_v`. -/
theorem power_main (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {cp cm z0 r : ℝ} (hr0 : 0 < r)
    (hr : ∀ n : ℤ, r ≠ n) (hc : cp ≠ 0 ∨ cm ≠ 0)
    (hcase : wb ∨ (z0 = 0 ∧ ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)) :
    ∃ U : Set (layered d wb).Param, IsOpen U ∧ U.Nonempty ∧
      (∀ θ ∈ U, ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ
        = layered.zetaSpan 1 (-z0) r θ) ∧
      (∀ v : (layered d wb).Hidden,
        ((layered d wb).family (powerAbout cp cm z0 r) {z0}).IsLaw Set.univ
          (Graph.Lambda 1 (-z0) r v.1)) ∧
      (∀ θ ∈ U, LinearIndependent ℝ
        fun v : (layered d wb).Hidden => ∇ (Graph.Lambda 1 (-z0) r v.1) θ) ∧
      ∀ U' ⊆ U, ∀ H : (layered d wb).Param → ℝ,
        ((layered d wb).family (powerAbout cp cm z0 r) {z0}).IsLaw U' H →
        ∀ θ₀ ∈ U', ∃ N ∈ 𝓝 θ₀, ∃ W : Set ((layered d wb).Hidden → ℝ), IsOpen W ∧
          ∃ Ψ : ((layered d wb).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
            ∀ θ ∈ N, (fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ) ∈ W ∧
              H θ = Ψ fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ := by
  -- the active side
  obtain ⟨s, cs, hsc, hcs⟩ : ∃ s cs : ℝ, Side cp cm s cs ∧ cs ≠ 0 := by
    by_cases hcp : cp ≠ 0
    · exact ⟨1, cp, Or.inl ⟨rfl, rfl⟩, hcp⟩
    · exact ⟨-1, cm, Or.inr ⟨rfl, rfl⟩, hc.resolve_left hcp⟩
  have hbias : wb ∨ z0 = 0 := hcase.imp id And.left
  have hσ := propertyH_powerAbout cp cm z0 hr0
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz
  have hbiasv : ∀ v : LayeredVertex d, (layered d wb).IsHidden v →
      (layered d wb).biased v ∨ -z0 = 0 := by
    intro v hv
    rcases hbias with hwb | hz
    · left
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  have hbias' : (∀ v, (layered d wb).IsHidden v → (layered d wb).biased v) ∨ -z0 = 0 := by
    rcases hbias with hwb | hz
    · left
      intro v hv
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  set U := goodSet (d := d) (wb := wb) cp cm z0 r s with hU
  have hnd : ∀ θ ∈ U, ∀ v, (layered d wb).IsHidden v →
      (∃ a, (layered d wb).adj a v ∧ 1 * Graph.weight θ a v ≠ 0) ∨
        ((layered d wb).biased v ∧ 1 * Graph.bias θ v + -z0 ≠ 0) := by
    rintro θ ⟨-, x0, e, ω, τ, hG⟩ v hv
    exact Or.inl (exists_weight_ne_zero hd hG v hv)
  have hker : ∀ θ ∈ U, ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ
      = layered.zetaSpan 1 (-z0) r θ :=
    fun θ hθ => kernel_eq_zetaSpan hd hh hr0 hr hsc hcs hbias hθ
  refine ⟨U, isOpen_goodSet hd hsc.ne_zero,
    goodSet_nonempty hd hsc.ne_zero (exists_good hd hh hr0 hsc hcs hcase), hker,
    fun v => Graph.isLaw_Lambda hσ hK v.2 (hbiasv v.1 v.2),
    fun θ hθ => Graph.linearIndependent_gradient_Lambda 1 (-z0) r θ (hnd θ hθ),
    fun U' hU' H hH θ₀ hθ₀ => ?_⟩
  refine Graph.IsLaw.exists_eq_comp_Lambda hσ hK hbias' (S := U')
    (fun θ hθ => hnd θ (hU' hθ)) subset_closure (fun θ hθ _ => ?_) hH hθ₀
  rw [hker θ (hU' hθ), layered.zetaSpan]
  congr 1
  ext ξ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, Graph.gradient_Lambda _ _ _ _ _⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, Graph.gradient_Lambda _ _ _ _ _⟩

end Power

end ConservationLaws
