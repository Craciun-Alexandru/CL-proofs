/-
Challenge: Proposition dag-prop:module (b), with the family of laws of its proof. σ(z) = z^r,
r ≥ 1, private modules (B_i, u_i, t_i) whose neurons carry no bias, with pairwise disjoint edge
sets E(B_i), and the polynomials T_i of Lemma dag-lem:T (moduleT, tau, copied below). There is
a real-analytic function g on the parameter space, not identically zero, with g(θ) ≠ 0 exactly
when no coordinate of θ vanishes and T_i(θ) ≠ 0 for all i, such that near every θ₀ with
g(θ₀) ≠ 0, inside every neighbourhood of θ₀, there is an open neighbourhood U of θ₀ on which the
balances Λ_v for (1, 0, r) of all hidden neurons and, for each i, val(B_i) smooth functions
η_{i,k} of the weights of E(B_i) with ⟨∇η_{i,k}, ∇T_i⟩ = 0 on U are laws, with linearly
independent gradients at every point of U.
Solution: ConservationLaws.Appendix.ModFamily.module_family_laws
(ConservationLaws/Appendix/ModFamilyLaws.lean).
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

namespace ModFamily

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

/-- **Proposition `dag-prop:module` (b), the family of laws of its proof.** Let `σ(z) = z^r`
with `r ≥ 1`, and let `(B_i, u_i, t_i)` be private modules whose neurons carry no bias, with
pairwise disjoint sets `E(B_i)`. There is a real-analytic function `g ≢ 0` on the parameter
space (`g(θ) ≠ 0` exactly when no coordinate of `θ` vanishes and `T_i(θ) ≠ 0` for all `i`) such
that near every `θ₀` with `g(θ₀) ≠ 0`: in every neighbourhood of `θ₀` there is an open
neighbourhood `U` of `θ₀` carrying
* the balances `Λ_v` of all hidden neurons `v` (`-2Λ_v = δ_v`), and
* for each `i`, `val(B_i)` smooth functions `η_{i,k}` of `s = (w_e)_{e ∈ E(B_i)}` with
  `⟨∇η_{i,k}, ∇T_i⟩ = 0` on `U` (laws of the module `B_i` of the kind of (a)),
all of which are conservation laws on `U`, with linearly independent gradients at every point
of `U`. -/
theorem module_family_laws (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i)) {r : ℕ} (hr : r ≠ 0)
    (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    ∃ g : G.Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      (∀ θ, g θ ≠ 0 ↔ (∀ k : G.Index, θ k ≠ 0) ∧ ∀ i, G.moduleT (B i) (t i) r θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ η : ∀ i, Fin (G.val (B i)) → G.Param → ℝ,
          (∀ i k, ContDiffOn ℝ ∞ (η i k) U) ∧
          (∀ i k, ∀ θ ∈ U, ∀ θ' ∈ U,
            (∀ a v, a ∈ B i ∨ v ∈ B i → weight θ a v = weight θ' a v) → η i k θ = η i k θ') ∧
          (∀ i k, ∀ θ ∈ U, ⟪∇ (η i k) θ, ∇ (G.moduleT (B i) (t i) r) θ⟫ = 0) ∧
          (∀ v : G.Hidden, (G.family (fun z => z ^ r) ∅).IsLaw U (Lambda 1 0 (r : ℝ) v.1)) ∧
          (∀ i k, (G.family (fun z => z ^ r) ∅).IsLaw U (η i k)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ
            (Sum.elim (fun v : G.Hidden => ∇ (Lambda 1 0 (r : ℝ) v.1) θ)
              (fun p : Σ i, Fin (G.val (B i)) => ∇ (η p.1 p.2) θ)) := sorry

end ModFamily

end Appendix

end ConservationLaws
