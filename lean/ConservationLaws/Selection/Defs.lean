/-
Dependence on initialization: the setting of Section `sec:selection` of the main text
(sections/selection.tex) and of Appendix `sec:app-selection` (sections/appendix/i-selection.tex).

* `Selection.loss`: the weighted loss `L_λ(θ) = ½ ∑_j λ_j (F_j(θ) - y_j)²` (equation
  `eq:weighted`), and `Selection.gradLoss`, its gradient `∑_j λ_j (F_j - y_j) ∇F_j`.
* `Selection.interp`: the set `ℳ = F⁻¹(y)` of interpolating parameters.
* `Selection.IsLawFor`: a conservation law for `F` on an open set (the paragraph before Theorem
  `thm:weights`): a `C¹` function `H` with `⟨∇H, ∇F_j⟩ = 0` for all `j`.
* `Selection.IsLimitMap`: **the limit map `Π_λ` as a hypothesis.** The paper defines
  `Π_λ(θ_0)` as the limit of the gradient flow of `L_λ` started at `θ_0`; its existence near
  `θ_*` is proved in Appendix `sec:app-selection`, and its regularity is quoted from
  Li, Wang, Arora (2022), Lemma B.1. Neither is formalized. The structure lists what the proofs
  of Section `sec:selection` use:
  - `traj`: from every `θ_0 ∈ U` there is a (continuous) trajectory of the gradient flow of `L_λ`
    which stays in `U`, converges to `Π θ_0`, and along which `Π` is constant ("starting the flow a little
    later along the same trajectory does not change its limit");
  - `mem`: `Π θ_0 ∈ U ∩ ℳ` ("after shrinking the neighborhood if necessary");
  - `fix`: `Π θ = θ` on `ℳ` ("each point of `ℳ` is stationary");
  - `contDiffOn`: `Π` is of class `C^n` on `U` (the quoted regularity; the paper uses `n = 1`
    in Section `sec:selection` and `n = 2` in Proposition `prop:bracket`).
-/
import ConservationLaws.Abstract

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter

namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- **The weighted loss** `L_λ(θ) = ½ ∑_j λ_j (F_j(θ) - y_j)²` (equation `eq:weighted`). -/
noncomputable def loss (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (θ : E) : ℝ :=
  (1 / 2) * ∑ j, lam j * (F j θ - y j) ^ 2

/-- The gradient of the weighted loss, `∑_j λ_j (F_j(θ) - y_j) ∇F_j(θ)`. -/
noncomputable def gradLoss (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (θ : E) : E :=
  ∑ j, (lam j * (F j θ - y j)) • ∇ (F j) θ

/-- `gradLoss` is the gradient of `loss` where the `F_j` are differentiable. -/
theorem hasGradientAt_loss {F : Fin m → E → ℝ} (y lam : Fin m → ℝ) {θ : E}
    (hF : ∀ j, DifferentiableAt ℝ (F j) θ) :
    HasGradientAt (loss F y lam) (gradLoss F y lam θ) θ := by
  have h : ∀ j, HasGradientAt (fun θ => lam j * (F j θ - y j) ^ 2)
      ((2 * (lam j * (F j θ - y j))) • ∇ (F j) θ) θ := by
    intro j
    have h1 : HasFDerivAt (F j) (InnerProductSpace.toDual ℝ E (∇ (F j) θ)) θ :=
      (hF j).hasGradientAt.hasFDerivAt
    have h2 := ((h1.sub_const (y j)).pow 2).const_mul (lam j)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h2 using 1
    simp only [map_smul, smul_smul]
    congr 1
    ring
  have hs : HasGradientAt (fun θ => ∑ j, lam j * (F j θ - y j) ^ 2)
      (∑ j, (2 * (lam j * (F j θ - y j))) • ∇ (F j) θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact HasFDerivAt.fun_sum fun j _ => (h j).hasFDerivAt
  have := (hs.hasFDerivAt.const_mul (1 / 2 : ℝ))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert this using 1
  · rfl
  · unfold gradLoss
    rw [← map_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    ring

/-- The set `ℳ = F⁻¹(y)` of interpolating parameters. -/
def interp (F : Fin m → E → ℝ) (y : Fin m → ℝ) : Set E := {θ | ∀ j, F j θ = y j}

/-- **A conservation law for `F`** on `U` (Section `sec:selection`): a `C¹` function `H` on
`U` with `⟨∇H, ∇F_j⟩ = 0` for all `j`. -/
structure IsLawFor (F : Fin m → E → ℝ) (U : Set E) (H : E → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 H U
  orth : ∀ θ ∈ U, ∀ j, ⟪∇ H θ, ∇ (F j) θ⟫ = 0

/-- **The limit map `Π_λ` of the gradient flow of `L_λ` on `U`, of class `C^n`** (a hypothesis;
see the header of this file). -/
structure IsLimitMap (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (U : Set E) (n : ℕ)
    (Pi : E → E) : Prop where
  traj : ∀ θ₀ ∈ U, ∃ γ : ℝ → E, γ 0 = θ₀ ∧ (∀ t, 0 ≤ t → γ t ∈ U) ∧ ContinuousOn γ (Ici 0) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt γ (-gradLoss F y lam (γ t)) (Ici t) t) ∧
    Tendsto γ atTop (𝓝 (Pi θ₀)) ∧ ∀ t, 0 ≤ t → Pi (γ t) = Pi θ₀
  mem : ∀ θ₀ ∈ U, Pi θ₀ ∈ U ∩ interp F y
  fix : ∀ θ ∈ U ∩ interp F y, Pi θ = θ
  contDiffOn : ContDiffOn ℝ n Pi U

end Selection

end ConservationLaws
