/-
Trusted definitions of Section sec:selection: the weighted loss, its gradient, the set ℳ of
interpolating parameters, laws for F, the limit map Π_λ (a HYPOTHESIS of the theorems: its
existence and regularity are quoted in the paper, not proved here), the fields X_k = ∇F_k and
the map P.
Sources: ConservationLaws/Selection/Defs.lean, ConservationLaws/Selection/Bracket.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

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

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff

open Set Filter Asymptotics

namespace Selection

section setting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
  {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E} {θs : E} {Pi : E → E}

/-- The field `X_k = ∇F_k`. -/
noncomputable abbrev X (F : Fin m → E → ℝ) (k : Fin m) : E → E := fun θ => ∇ (F k) θ

/-- The map `P w = w - ∑_k ⟨X_k(θ_*), w⟩ X_k(θ_*)`. If the `X_k(θ_*)` are orthonormal, this is
the orthogonal projection onto `T_{θ_*}ℳ = (span X_k(θ_*))ᗮ` (`projT_mem_tangent`,
`projT_of_mem_tangent`, `projT_X`). -/
noncomputable def projT (F : Fin m → E → ℝ) (θs : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ∑ k, (innerSL ℝ (X F k θs)).smulRight (X F k θs)

variable [FiniteDimensional ℝ E]

end setting

end Selection

end ConservationLaws
