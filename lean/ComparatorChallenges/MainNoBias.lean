/-
Challenge: Theorem thm:monomial of the main text (networks without biases), in the paper's
form: σ real-analytic and not affine, the fully connected network (d_0, …, d_h), h ≥ 2, positive
widths, without biases. A nonconstant law on a connected open set exists iff σ = c z^r, c ≠ 0,
r ≥ 2; then, if d_0, …, d_{h-2} ≥ 2, the neuron laws are independent and complete near every θ₀
off the zero set of a real-analytic function which is not identically zero; and for d_h = 1, with
ℓ₁ the first layer of width one, near such θ₀ there are exactly
N = S + ∑_{ℓ > ℓ₁} d_ℓ (d_{ℓ-1} - 1) independent laws.
Solutions: ConservationLaws.MainText.FC.networks_without_biases
(ConservationLaws/MainText/NoBias.lean) and its parts exists_nonconstant_law_iff,
monomial_complete, monomial_count (ConservationLaws/MainText/NoBiasExists.lean,
NoBiasComplete.lean, NoBiasCount.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.MainText
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws.MainText.FC

open Set

open scoped Gradient Classical

/-- **Theorem `thm:monomial`, first sentence.** Let `σ` be real-analytic and not affine, and
consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths, without biases.
A nonconstant conservation law exists on some connected open set if and only if `σ(z) = c z^r` with
`c ≠ 0` and an integer `r ≥ 2`. -/
theorem exists_nonconstant_law_iff {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hd : ∀ ℓ, 0 < d ℓ) :
    (∃ U : Set (layered d False).Param, IsConnected U ∧ ∃ H : (layered d False).Param → ℝ,
        ((layered d False).family σ ∅).IsLaw U H ∧ ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ r : ℕ, 2 ≤ r ∧ σ = fun z => c * z ^ r := sorry

end ConservationLaws.MainText.FC

namespace ConservationLaws.MainText.FC

open Set Filter

open scoped Topology Gradient Classical

/-- **Theorem `thm:monomial`, second sentence.** Let `σ(z) = c z^r` with `c ≠ 0` and an integer
`r ≥ 2`, and consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths,
without biases, with `d_0, …, d_{h-2} ≥ 2`. The neuron laws `Λ_v = ½ ‖w‖² - r/2 ‖a‖²` are
conservation laws, and there is a real-analytic `g ≢ 0` such that at every `θ₀` with `g(θ₀) ≠ 0`
they are independent and complete near `θ₀`. -/
theorem monomial_complete {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) {h : ℕ} (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    (∀ v : (layered d False).Hidden,
      ((layered d False).family (fun z => c * z ^ r) ∅).IsLaw univ (Graph.Lambda 1 0 r v.1)) ∧
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        LinearIndependent ℝ
          (fun v : (layered d False).Hidden => ∇ (Graph.Lambda 1 0 r v.1) θ₀) ∧
        CompleteNear ((layered d False).family (fun z => c * z ^ r) ∅)
          (fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := sorry

end ConservationLaws.MainText.FC

namespace ConservationLaws.MainText.FC

open Set Filter Module

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- **Theorem `thm:monomial`, last sentence.** Let `σ(z) = c z^r` with `c ≠ 0` and an integer
`r ≥ 2`, and consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths,
without biases, with scalar output `d_h = 1`. Let `ℓ₁` be the first layer of width one (the input
and the output layer included). Then near a generic parameter there are exactly
`N = S + ∑_{ℓ=ℓ₁+1}^{h} d_ℓ (d_{ℓ-1} - 1)` independent laws: there is a real-analytic `g ≢ 0`
such that for every `θ₀` with `g(θ₀) ≠ 0` there are `N` laws on an open neighbourhood of `θ₀` with
linearly independent gradients at every point, every law on an open set containing `θ₀` is near
`θ₀` a `C¹` function of them, and near `θ₀` any laws with linearly independent gradients at a point
number at most `N`. (The sum is written over `ℓ : Fin h`, with `ℓ + 1` for the paper's `ℓ`.) -/
theorem monomial_count {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) {h : ℕ} (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (ℓ₁ : Fin (h + 1)) (hℓ₁ : d ℓ₁ = 1) (hfirst : ∀ ℓ : Fin (h + 1), ℓ < ℓ₁ → d ℓ ≠ 1) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        let F := (layered d False).family (fun z => c * z ^ r) ∅
        let N := Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if ℓ₁.val ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
        (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
          ∃ Λ : Fin N → (layered d False).Param → ℝ,
          (∀ j, F.IsLaw U (Λ j)) ∧ (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
          CompleteNear F Λ θ₀) ∧
        ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
          (H : κ → (layered d False).Param → ℝ),
          (∀ j, F.IsLaw U' (H j)) → θ ∈ U' → LinearIndependent ℝ (fun j => ∇ (H j) θ) →
            Fintype.card κ ≤ N := sorry

end ConservationLaws.MainText.FC

namespace ConservationLaws.MainText.FC

open Set Filter

open scoped Gradient Topology Classical

/-- **Theorem `thm:monomial`** (Networks without biases). Let `σ` be real-analytic and not affine,
and consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths, without
biases.
* A nonconstant conservation law exists on some connected open set if and only if `σ(z) = c z^r`
  with `c ≠ 0` and an integer `r ≥ 2`.
* In this case, if `d_0, …, d_{h-2} ≥ 2`, the neuron laws `Λ_v = ½ ‖w‖² - r/2 ‖a‖²` are
  independent and complete near a generic parameter.
* In this case, for scalar output `d_h = 1`, with `ℓ₁` the first layer of width one, near a generic
  parameter there are exactly `S + ∑_{ℓ=ℓ₁+1}^{h} d_ℓ (d_{ℓ-1} - 1)` independent laws (in the sense
  of `monomial_count`). -/
theorem networks_without_biases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) :
    ((∃ U : Set (layered d False).Param, IsConnected U ∧ ∃ H : (layered d False).Param → ℝ,
        ((layered d False).family σ ∅).IsLaw U H ∧ ∃ θ ∈ U, ∃ θ' ∈ U, H θ ≠ H θ') ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∃ r : ℕ, 2 ≤ r ∧ σ = fun z => c * z ^ r) ∧
    ∀ c : ℝ, c ≠ 0 → ∀ r : ℕ, 2 ≤ r → σ = (fun z => c * z ^ r) →
      ((∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) →
        (∀ v : (layered d False).Hidden,
          ((layered d False).family σ ∅).IsLaw univ (Graph.Lambda 1 0 r v.1)) ∧
        ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
          ∀ θ₀, g θ₀ ≠ 0 →
            LinearIndependent ℝ
              (fun v : (layered d False).Hidden => ∇ (Graph.Lambda 1 0 r v.1) θ₀) ∧
            CompleteNear ((layered d False).family σ ∅)
              (fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1) θ₀) ∧
      (d (Fin.last h) = 1 → ∀ ℓ₁ : Fin (h + 1), d ℓ₁ = 1 → (∀ ℓ, ℓ < ℓ₁ → d ℓ ≠ 1) →
        ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
          ∀ θ₀, g θ₀ ≠ 0 →
            let F := (layered d False).family σ ∅
            let N := Fintype.card (layered d False).Hidden
              + ∑ ℓ : Fin h, (if ℓ₁.val ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
            (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
              ∃ Λ : Fin N → (layered d False).Param → ℝ,
              (∀ j, F.IsLaw U (Λ j)) ∧ (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
              CompleteNear F Λ θ₀) ∧
            ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
              (H : κ → (layered d False).Param → ℝ),
              (∀ j, F.IsLaw U' (H j)) → θ ∈ U' → LinearIndependent ℝ (fun j => ∇ (H j) θ) →
                Fintype.card κ ≤ N) := sorry

end ConservationLaws.MainText.FC
