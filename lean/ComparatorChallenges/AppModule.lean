/-
Challenge: Proposition dag-prop:module and the sentence on paths after Definition dag-def:module,
for σ(z) = z^r without biases at the neurons of the modules. (a) For a private module (B, u, t)
with the polynomial T of Lemma dag-lem:T (moduleT, tau, copied below) and
g = T ∏_{b ∈ B} Σ_a w_{ab}² (genericFactor, copied below), real-analytic and not identically
zero: near every θ₀ with g(θ₀) ≠ 0 there are |E(B)| - 1 smooth functions of the weights of E(B),
with gradients orthogonal to ∇T, which are laws, have independent gradients and include the Λ_b
for (1, 0, r), b ∈ B. (b) For private modules with pairwise disjoint edge sets, r ≠ 0:
K ≤ D - S - Σ val(B_i) at every parameter, and near every parameter off the zero set of a
real-analytic function which is not identically zero there are S + Σ val(B_i) smooth laws with
independent gradients. val(B) = 0 iff B is a path u → b_0 → ⋯ → b_L → t (pathEdges, copied
below).
Solutions: ConservationLaws.Appendix.ModBalances.module_laws_with_balances
(ConservationLaws/Appendix/ModBalances.lean), ConservationLaws.Appendix.DagGeneric.module_laws_generic
(ConservationLaws/Appendix/DagGenericCount.lean), ConservationLaws.Appendix.DagPath.val_eq_zero_iff
(ConservationLaws/Appendix/DagPath.lean).
-/
import ComparatorChallenges.Defs.Balance
import ComparatorChallenges.Defs.Module
import Mathlib.Analysis.Analytic.Basic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical

open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- **The polynomials `τ_b`** of Lemma `dag-lem:T`: `τ_b = (∑_{a ∈ ant(b)} w_{ab} τ_a)^r` for
`b ∈ B`, and `τ_v = 1` for `v ∉ B` (in particular for the entry of a module). -/
noncomputable def tau (B : Finset V) (r : ℕ) (θ : G.Param) : V → ℝ :=
  G.acyclic.fix fun v rec =>
    if v ∈ B then (∑ a, if h : G.adj a v then weight θ a v * rec a h else 0) ^ r else 1

variable (G) in
/-- **The polynomial `T`** of Lemma `dag-lem:T`: `T(s) = ∑_{b ∈ B ∩ ant(t)} w_{bt} τ_b(s)`.
(`w_{bt} = 0` if there is no edge `b → t`.) -/
noncomputable def moduleT (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) : ℝ :=
  ∑ b ∈ B, weight θ b t * G.tau B r θ b

end Graph

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace ModBalances

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable {B : Finset V} {u t : V}

/-- The generic condition of `module_laws_with_balances`: `T(θ) ∏_{b ∈ B} ∑_a w_{ab}²`. -/
noncomputable def genericFactor (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) : ℝ :=
  G.moduleT B t r θ * ∏ b ∈ B, ∑ a, weight θ a b ^ 2

/-- **Proposition `dag-prop:module` (a), second sentence.** Let `σ(z) = z^r`, and let `(B, u, t)`
be a private module whose neurons carry no bias, with the polynomial `T` of Lemma `dag-lem:T`.
Put `g(θ) = T(θ) ∏_{b ∈ B} ∑_a w_{ab}²`. Then `g` is real-analytic and not identically zero,
`g(θ) ≠ 0` exactly when `T(θ) ≠ 0` and every `b ∈ B` has a nonzero incoming weight, and at every
`θ₀` with `g(θ₀) ≠ 0`: in every neighbourhood of `θ₀` there is an open neighbourhood `U` of `θ₀`
carrying `|E(B)| - 1` smooth functions `η_j` of `s = (w_e)_{e ∈ E(B)}` with `⟨∇η_j, ∇T⟩ = 0` on
`U`, which are conservation laws of the network on `U` with linearly independent gradients at
every point of `U`, and among which are the balances `Λ_b` of all neurons `b ∈ B`
(`-2Λ_b = δ_b`). -/
theorem module_laws_with_balances (M : G.IsPrivateModule B u t) (r : ℕ)
    (hunb : ∀ b ∈ B, ¬ G.biased b) :
    AnalyticOnNhd ℝ (genericFactor (G := G) B t r) Set.univ ∧
    (∃ θ, genericFactor (G := G) B t r θ ≠ 0) ∧
    (∀ θ, genericFactor (G := G) B t r θ ≠ 0 ↔
      G.moduleT B t r θ ≠ 0 ∧ ∀ b ∈ B, ∃ a, G.adj a b ∧ weight θ a b ≠ 0) ∧
    ∀ θ₀ : G.Param, genericFactor (G := G) B t r θ₀ ≠ 0 →
      ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ η : Fin ((G.moduleEdges B).card - 1) → G.Param → ℝ,
          (∀ b ∈ B, ∃ j, η j = Lambda 1 0 (r : ℝ) b) ∧
          (∀ j, ContDiffOn ℝ ∞ (η j) U) ∧
          (∀ j, ∀ θ ∈ U, ∀ θ' ∈ U,
            (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → η j θ = η j θ') ∧
          (∀ j, ∀ θ ∈ U, ⟪∇ (η j) θ, ∇ (G.moduleT B t r) θ⟫ = 0) ∧
          (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (η j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (η j) θ := sorry

end ModBalances

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace DagGeneric

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

/-- **Proposition `dag-prop:module` (b).** Let `σ(z) = z^r` with `r ≥ 1`, and let
`(B_i, u_i, t_i)` be private modules whose neurons carry no bias, with pairwise disjoint sets
`E(B_i)`. Then `K(θ) ≤ D - S - ∑_i val(B_i)` at every parameter, and there is a real-analytic
function `g ≢ 0` on the parameter space such that near every `θ₀` with `g(θ₀) ≠ 0` there are
`S + ∑_i val(B_i)` independent conservation laws: in every neighbourhood of `θ₀` there is an
open neighbourhood `U` of `θ₀` carrying `S + ∑_i val(B_i)` smooth conservation laws with
linearly independent gradients at every point of `U`. -/
theorem module_laws_generic (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) {r : ℕ} (hr : r ≠ 0)
    (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    (∀ θ, (G.family (fun z => z ^ r) ∅).lieRank θ
        ≤ finrank ℝ G.Param - Fintype.card G.Hidden - ∑ i, G.val (B i)) ∧
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ H : Fin (Fintype.card G.Hidden + ∑ i, G.val (B i)) → G.Param → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (H j) U) ∧ (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (H j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ := sorry

end DagGeneric

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace DagPath

open scoped Classical

open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The edges of the path `u → b_0 → ⋯ → b_L → t`. -/
noncomputable def pathEdges (u t : V) {L : ℕ} (b : Fin (L + 1) → V) : Finset (V × V) :=
  insert (u, b 0) (insert (b (Fin.last L), t) (univ.image fun i : Fin L => (b i.castSucc, b i.succ)))

/-- **`val(B) = 0` exactly when `B` is a path `u → b_1 → ⋯ → b_L → t`** (remark after
Definition `dag-def:module`): `B` is the set of the distinct vertices `b_0, …, b_L` and `E(B)`
consists of the edges `u → b_0`, `b_i → b_{i+1}` and `b_L → t`. -/
theorem val_eq_zero_iff {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t) :
    G.val B = 0 ↔ ∃ (L : ℕ) (b : Fin (L + 1) → V), Function.Injective b ∧
      B = univ.image b ∧ G.moduleEdges B = pathEdges u t b := sorry

end DagPath

end Appendix

end ConservationLaws
