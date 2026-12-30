/-
# The networks of case (M) as a tower of feature systems

For widths `d 0, d 1, …` the feature system `towerM d r ℓ` describes the activations of the layer
`ℓ` of the network with the activation `z ^ r` in all hidden layers, without biases, evaluated at
truncated power series (Subsection `app-sec:cases`, case (M)). Its parameters are the weight
matrices `W_1, …, W_ℓ`. The network `(d 0, …, d ℓ, 1)` is the readout of `towerM d r ℓ`.
-/
import ConservationLaws.Unified.InputSys

namespace ConservationLaws

namespace Unified

/-- The index type of the weight matrices `W_1, …, W_ℓ`. -/
def towerIdx (d : ℕ → ℕ) : ℕ → Type
  | 0 => Empty
  | ℓ + 1 => towerIdx d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)

instance towerIdx.fintype (d : ℕ → ℕ) : ∀ ℓ, Fintype (towerIdx d ℓ)
  | 0 => inferInstanceAs (Fintype Empty)
  | ℓ + 1 =>
    haveI := towerIdx.fintype d ℓ
    inferInstanceAs (Fintype (towerIdx d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))

instance towerIdx.decidableEq (d : ℕ → ℕ) : ∀ ℓ, DecidableEq (towerIdx d ℓ)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | ℓ + 1 =>
    haveI := towerIdx.decidableEq d ℓ
    inferInstanceAs (DecidableEq (towerIdx d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))

/-- The activations of the layer `ℓ` in case (M), as functions of `W_1, …, W_ℓ` and of the
input. -/
noncomputable def towerM (d : ℕ → ℕ) (r : ℕ) : ∀ ℓ, FeatSys (towerIdx d ℓ) (Inputs (d 0)) (d ℓ)
  | 0 => inputSys (d 0)
  | ℓ + 1 => (towerM d r ℓ).layer r (d (ℓ + 1))

@[simp] theorem towerM_zero (d : ℕ → ℕ) (r : ℕ) : towerM d r 0 = inputSys (d 0) := rfl

@[simp] theorem towerM_succ (d : ℕ → ℕ) (r ℓ : ℕ) :
    towerM d r (ℓ + 1) = (towerM d r ℓ).layer r (d (ℓ + 1)) := rfl

theorem card_towerIdx (d : ℕ → ℕ) :
    ∀ ℓ, Fintype.card (towerIdx d ℓ) = ∑ i ∈ Finset.range ℓ, d (i + 1) * d i
  | 0 => by simp [towerIdx]; exact Fintype.card_eq_zero
  | ℓ + 1 => by
    rw [Finset.sum_range_succ, ← card_towerIdx d ℓ]
    show Fintype.card (towerIdx d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)) = _
    simp

end Unified

end ConservationLaws
