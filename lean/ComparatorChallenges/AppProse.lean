/-
Challenge: statements made in the prose. The network of width 100 of the introduction: for
σ(z) = z² + z and (1, 100, 1) without biases, D = 200, the output is A x² + B x (coefA, coefB,
copied below), dim N(θ) ≥ 198 at every parameter, and every law on a preconnected set is
constant. Softplus σ_β(z) = β⁻¹ log(1 + e^{βz}) (softplusβ, copied below), β ≠ 0, on every DAG:
every law on a preconnected set is constant. Linear networks: for (d_0, d_1, d_2) with positive
widths, biases and σ = id, M_{jl} = Σ_c w_{cj} w_{cl} + b_j b_l - Σ_v w_{jv} w_{lv} (balLaw,
copied below) is a law on the whole parameter space. (2, 6, 7, 1) with σ(z) = z³ (dW, copied
below): D = 61, S = 13, at every parameter the output is a homogeneous polynomial of degree 9,
the evaluation gradients span at most 10 dimensions and dim N(θ) ≥ 51; generically K = 48 and K
exceeds that span by at least 38. One hidden layer, σ = c z^r, c ≠ 0, r ≥ 2, m ≥ 1: (1, m, 1)
has exactly 2m - 1 laws, (2, 1, m, 1) exactly (m + 1) + (m - 1) and (2, m, 1, 1) exactly m + 1, in
the sense of HasExactlyLaws (copied below).
Solutions: ConservationLaws.Appendix.WideIntro.intro_example (ConservationLaws/Appendix/WideIntro.lean),
ConservationLaws.Appendix.SoftplusSharp.IsLaw.eq_softplusβ (ConservationLaws/Appendix/SoftplusSharp.lean),
ConservationLaws.Appendix.LinearBalance.isLaw_balLaw (ConservationLaws/Appendix/LinearBalance.lean),
ConservationLaws.Appendix.CountWide.wide_count (ConservationLaws/Appendix/CountWide.lean),
ConservationLaws.Appendix.MonomialCount.count_one_m_one, count_two_one_m_one, count_two_m_one_one
(ConservationLaws/Appendix/MonomialCountInstances.lean). The theorem isInput_vIn is stated here
because the definition xIn refers to its proof.
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace ConservationLaws

namespace Wide

open Module VectorField Graph

open scoped Classical ContDiff

variable {m : ℕ}

/-- The architecture `(1, m, 1)`. -/
abbrev dims (m : ℕ) : Fin 3 → ℕ := ![1, m, 1]

/-- The network `(1, m, 1)` without biases. -/
abbrev net (m : ℕ) : Graph (LayeredVertex (dims m)) := layered (dims m) False

/-- The input vertex. -/
def vIn : LayeredVertex (dims m) := ⟨0, ⟨0, by simp⟩⟩

/-- The hidden neuron `k`. -/
def vHid (k : Fin m) : LayeredVertex (dims m) := ⟨1, k⟩

/-- The output vertex. -/
def vOut : LayeredVertex (dims m) := ⟨2, ⟨0, by simp⟩⟩

theorem isInput_vIn : (net m).IsInput vIn := sorry

/-- The input of the network, as an element of its input type. -/
def xIn : (net m).Input := ⟨vIn, isInput_vIn⟩

end Wide

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace WideIntro

open scoped RealInnerProductSpace Gradient Classical

open Module Graph ConservationLaws.Wide

variable {m : ℕ}

/-- The coefficient `A = ∑_k a_k w_k²` of `x²`. -/
noncomputable def coefA (θ : (layered ![1, m, 1] False).Param) : ℝ :=
  ∑ k : Fin m, weight θ (vHid k) vOut * weight θ vIn (vHid k) ^ 2

/-- The coefficient `B = ∑_k a_k w_k` of `x`. -/
noncomputable def coefB (θ : (layered ![1, m, 1] False).Param) : ℝ :=
  ∑ k : Fin m, weight θ (vHid k) vOut * weight θ vIn (vHid k)

/-- **The example of the introduction**, `m = 100`: the network `(1, 100, 1)` without biases and
with `σ(z) = z² + z` has `200` weights and computes `A x² + B x`; at every parameter
`dim N(θ) ≥ 198`; and every conservation law on a connected open set is constant. -/
theorem intro_example :
    finrank ℝ (layered ![1, 100, 1] False).Param = 200 ∧
    (∀ θ x o, ((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).f θ x o
      = coefA θ * x xIn ^ 2 + coefB θ * x xIn) ∧
    (∀ θ, 198 ≤
      finrank ℝ (((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ)) ∧
    ∀ (U : Set (layered ![1, 100, 1] False).Param) (H : (layered ![1, 100, 1] False).Param → ℝ),
      ((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).IsLaw U H →
      IsPreconnected U → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' := sorry

end WideIntro

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Drift

open Real

/-- **Softplus with sharpness `β`**: `σ_β(z) = β⁻¹ log(1 + e^{βz})`. -/
noncomputable def softplusβ (β z : ℝ) : ℝ := Real.log (1 + Real.exp (β * z)) / β

end Drift

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace SoftplusSharp

open scoped Topology Classical

open Polynomial Filter

/-- **A softplus network has no exact law** (after Proposition `prop:drift`): for
`σ_β(z) = β⁻¹ log(1 + e^{βz})`, `β ≠ 0`, on every directed acyclic graph with any set of biased
vertices (in particular every fully connected network with and without biases), every
conservation law on a connected open set is constant. -/
theorem IsLaw.eq_softplusβ {V : Type*} [Fintype V] {G : Graph V} {β : ℝ} (hβ : β ≠ 0)
    {U : Set G.Param} {H : G.Param → ℝ} (hH : (G.family (Drift.softplusβ β) ∅).IsLaw U H)
    (hU : IsPreconnected U) {θ θ' : G.Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := sorry

end SoftplusSharp

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace LinearBalance

open scoped Classical Gradient RealInnerProductSpace

open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- `M_{ab}(θ) = ∑_c w_{ca} w_{cb} + b_a b_b - ∑_v w_{av} w_{bv}`; for two hidden neurons of a
network with one hidden layer it is the entry `(a, b)` of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`. -/
noncomputable def balLaw (a b : V) (θ : G.Param) : ℝ :=
  ∑ c, weight θ c a * weight θ c b + bias θ a * bias θ b - ∑ v, weight θ a v * weight θ b v

variable {d : Fin 3 → ℕ}

local notation "𝓛" => layered d True

/-- **A linear network conserves every entry of `W₁W₁ᵀ + b₁b₁ᵀ - W₂ᵀW₂`** (after Theorem
`thm:analytic`): for the network `(d_0, d_1, d_2)` with positive widths, with biases and with
`σ = id`, and two hidden neurons `j, l` (equal or not),
`M_{jl} = ∑_i W₁[j,i] W₁[l,i] + b_j b_l - ∑_o W₂[o,j] W₂[o,l]` is a conservation law on the whole
parameter space. -/
theorem isLaw_balLaw (hd : ∀ ℓ, 0 < d ℓ) (j l : Fin (d 1)) :
    ((𝓛).family id ∅).IsLaw Set.univ (balLaw ⟨1, j⟩ ⟨1, l⟩) := sorry

end LinearBalance

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace CountWide

open scoped Classical

open Module Finset

/-- The architecture `(2, 6, 7, 1)`. -/
def dW : Fin 4 → ℕ := ![2, 6, 7, 1]

local notation "𝓦" => layered dW False

/-- **The architecture `(2, 6, 7, 1)` with `σ(z) = z^3`.** `D = 61` and `S = 13`. At every
parameter the output is a homogeneous polynomial of degree `9` in the two inputs, the evaluation
gradients span at most `10` dimensions, and `dim N(θ) ≥ 51`. Near a generic parameter (outside
the zero set of a real-analytic `g ≢ 0`) the rank is `K(θ) = D - S = 48`, of which at least `38`
directions are not in the span of the evaluation gradients. -/
theorem wide_count :
    finrank ℝ (𝓦).Param = 61 ∧ Fintype.card (𝓦).Hidden = 13 ∧
    (∀ θ : (𝓦).Param,
      (∀ o : (𝓦).Output, ∃ P : MvPolynomial (𝓦).Input ℝ, P.IsHomogeneous 9 ∧
          ∀ x, ((𝓦).family (fun z => z ^ 3) ∅).f θ x o = MvPolynomial.eval x P) ∧
      finrank ℝ (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)) ≤ 10 ∧
      51 ≤ finrank ℝ (((𝓦).family (fun z => z ^ 3) ∅).kernel θ)) ∧
    ∃ g : (𝓦).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((𝓦).family (fun z => z ^ 3) ∅).lieRank θ = 48 ∧
        finrank ℝ (Submodule.span ℝ (((𝓦).family (fun z => z ^ 3) ∅).fields θ)) + 38
          ≤ ((𝓦).family (fun z => z ^ 3) ∅).lieRank θ := sorry

end CountWide

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace MonomialCount

open Set Filter Module Graph ConservationLaws.Wide ConservationLaws.MainText

open scoped RealInnerProductSpace Gradient Topology Classical

variable {m : ℕ}

/-- The statement of the count: `N` independent laws near a generic parameter, complete, and no
more independent laws. -/
def HasExactlyLaws {h : ℕ} (d : Fin (h + 1) → ℕ) (σ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ₀, g θ₀ ≠ 0 →
      (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ Λ : Fin N → (layered d False).Param → ℝ,
        (∀ j, ((layered d False).family σ ∅).IsLaw U (Λ j)) ∧
        (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
        CompleteNear ((layered d False).family σ ∅) Λ θ₀) ∧
      ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
        (H : κ → (layered d False).Param → ℝ),
        (∀ j, ((layered d False).family σ ∅).IsLaw U' (H j)) → θ ∈ U' →
          LinearIndependent ℝ (fun j => ∇ (H j) θ) → Fintype.card κ ≤ N

/-- **`(1, m, 1)`: `2m - 1` laws**, `m - 1` more than the `m` neuron laws. -/
theorem count_one_m_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![1, m, 1] (fun z => c * z ^ r) (2 * m - 1) := sorry

/-- **`(2, 1, m, 1)`: `S + (m - 1)` laws**, with `S = m + 1` hidden neurons. -/
theorem count_two_one_m_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![2, 1, m, 1] (fun z => c * z ^ r) ((m + 1) + (m - 1)) := sorry

/-- **`(2, m, 1, 1)`: exactly the `S = m + 1` neuron laws.** -/
theorem count_two_m_one_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![2, m, 1, 1] (fun z => c * z ^ r) (m + 1) := sorry

end MonomialCount

end Appendix

end ConservationLaws
