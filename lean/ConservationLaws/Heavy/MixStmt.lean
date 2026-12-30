/-
**The statement MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.1, §4.3, §7), in the form consumed
by the one-neuron theorems (`Heavy/OneNeuronFR.lean`, `OneNeuron.fr_one`, hypothesis `hY`).

Data: `σ = a z^n + c` (`a c ≠ 0`, `n ≥ 2`), a **bias-free** layered tail `H` of depth `h ≥ 1`
with widths `(d_1, …, d_{h+1})`, `d_{h+1} = 1` (the network `layered (dt d) False`), and its
polynomial `F(Z; y) = H(σ(Z); y)` (`tailPoly`). The AN-fields of `F` with multipliers `(1, d²)`,
`X_s = s J(D + sB)·∂_B + d² J(D + sB)·∂_D + ∇_y F(D + sB)·∂_y` (`anField F 1 (d²) s`, `s ∈ ℝ`),
are the gradient fields of the scalar-input network `s ↦ H(σ(D + sB); y)` with biases in the
first layer only and metric multipliers `(1, d²)` on the blocks `(B, D)`.

* `TailFullNB d P`: the gradient fields `∇_y H(A; y)` (all inputs `A ∈ ℝ^{d_1}`) of the bias-free
  tail have full rank at some parameter. This is `C^vec(k − 1)` of the blueprint, §7; it is a
  hypothesis of MIX, as in the DAG of §7.
* `MixStmt a c n`: for every such tail with `TailFullNB` and every `d ≠ 0`, the AN-fields have
  full rank (`lieDim = card`) at some real point.
* `MixIdStmt`: the same for the identity tail `F = Z` (`idTail`, `d_2 = 1`, no `y`), the case
  MIX(1) used by the depth-two one-neuron model.

The normalisation `d 0 = 1` is harmless: `d 0` does not enter `tailPoly`; it is used to see the
tail as part of the network `(1, d_1, …, d_{h+1})`.
-/
import ConservationLaws.Heavy.FastBridgeChain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial PolySplit PolyRead Graph Module
open scoped Classical

/-- **`C^vec` for a bias-free tail** (blueprint `polynomial-heavy` §4.1, §7): the gradient fields of the
bias-free tail `layered (dt d) False` with activation `σ = P` have full rank at some parameter. -/
def TailFullNB {h : ℕ} (d : Fin (h + 2) → ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ ϑ : (layered (dt d) False).Param,
    ((layered (dt d) False).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) False).Param

/-- **MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.1, §4.3; paper: Section `an-bias`, "Mixed bias
pattern"), for `σ = a z^n + c` and every bias-free tail of depth `h ≥ 1` (`k = h + 1`) with
scalar output, from `C^vec` of the tail (`TailFullNB`): for every `d ≠ 0` the AN-fields of
`F = tailPoly` with multipliers `(1, d²)` have full rank at some real point. -/
def MixStmt (a c : ℝ) (n : ℕ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ), 0 < h → d 0 = 1 →
    d (Fin.last (h + 1)) = 1 → TailFullNB d (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c) →
    ∀ δ : ℝ, δ ≠ 0 → ∃ b₀ : AnVar (Fin (dt d 0)) (TY d False) → ℝ,
      lieDim (fun s : ℝ => polyEval (anField (tailPoly (wb := False) hd
        (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)) 1 (δ ^ 2) s)) b₀ =
        Fintype.card (AnVar (Fin (dt d 0)) (TY d False))

/-- **MIX(1; 1, d²)** (blueprint `polynomial-heavy` §4.1): for the identity tail `F = Z` the fields
`s ∂_B + d² ∂_D` have rank 2 at some point, for every `d ≠ 0`. -/
def MixIdStmt : Prop :=
  ∀ δ : ℝ, δ ≠ 0 → ∃ b₀ : AnVar (Fin 1) Empty → ℝ,
    lieDim (fun s : ℝ => polyEval (anField idTail 1 (δ ^ 2) s)) b₀ =
      Fintype.card (AnVar (Fin 1) Empty)

end Heavy

end ConservationLaws
