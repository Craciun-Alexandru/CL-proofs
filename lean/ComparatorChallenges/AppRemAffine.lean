/-
Challenge: Remark app-rem:affine. σ(z) = z + c (aff, copied below) has (H) for (1, c, 1) and, for
c ≠ 0, not (H₀); for the network (d_0, m, n) without biases with positive widths and u, v ∈ ℝ^m
with Σ u_k = Σ v_k = 0, H_{u,v} = Σ_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩ (lawPaper, copied below) is a
law on the whole parameter space. The definitions balLaw and lawUV are copied because the
definition lawPaper refers to an auxiliary proof created with lawUV.
Solutions: ConservationLaws.Appendix.RemAffine.propertyH_aff, isLaw_lawPaper
(ConservationLaws/Appendix/RemAffine.lean).
-/
import ComparatorChallenges.Defs.Balance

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

end LinearBalance

end Appendix

end ConservationLaws

namespace ConservationLaws

namespace Appendix

namespace RemAffine

open scoped Classical Gradient RealInnerProductSpace

open Finset Graph LinearBalance

variable {d : Fin 3 → ℕ}

local notation "𝓖" => layered d False

/-- The affine activation `z ↦ z + c`. -/
def aff (c : ℝ) (z : ℝ) : ℝ := z + c

/-- **Remark `app-rem:affine`, first sentence.** `σ(z) = z + c` with `c ≠ 0` has property (H)
with `(p, q, r) = (1, c, 1)`, that is `z₀ = -c`, and not property (H₀). -/
theorem propertyH_aff (c : ℝ) : PropertyH (aff c) 1 c 1 ∧
    (c ≠ 0 → ∀ p r, ¬ PropertyH₀ (aff c) p r) := sorry

/-- `∑_{j,l} u_j v_l (a aᵀ - W Wᵀ)_{jl}`, written with the entries `M_{jl}` of `W Wᵀ - a aᵀ`. -/
noncomputable def lawUV (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) : ℝ :=
  ∑ j, ∑ l, -(u j * v l) * balLaw ⟨1, j⟩ ⟨1, l⟩ θ

/-- **The function `H_{u,v}` of Remark `app-rem:affine`**:
`H_{u,v}(θ) = ∑_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩`, where `a_{ok} = w_{⟨1,k⟩ ⟨2,o⟩}` and
`W[k, i] = w_{⟨0,i⟩ ⟨1,k⟩}`. -/
noncomputable def lawPaper (u v : Fin (d 1) → ℝ) (θ : (𝓖).Param) : ℝ :=
  ∑ o : Fin (d 2), (∑ k, u k * weight θ ⟨1, k⟩ ⟨2, o⟩) * (∑ l, v l * weight θ ⟨1, l⟩ ⟨2, o⟩)
    - ∑ i : Fin (d 0), (∑ k, u k * weight θ ⟨0, i⟩ ⟨1, k⟩) * (∑ l, v l * weight θ ⟨0, i⟩ ⟨1, l⟩)

/-- **Remark `app-rem:affine`.** For `σ(z) = z + c` and the network `(d_0, m, n)` with positive
widths and without biases, `H_{u,v}(θ) = ∑_o ⟨u, a_o⟩⟨v, a_o⟩ - ⟨Wᵀu, Wᵀv⟩` is a conservation
law on the whole parameter space for all `u, v ∈ ℝ^m` with `∑_k u_k = ∑_k v_k = 0`. -/
theorem isLaw_lawPaper (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) {u v : Fin (d 1) → ℝ}
    (hu : ∑ k, u k = 0) (hv : ∑ k, v k = 0) :
    ((𝓖).family (aff c) ∅).IsLaw Set.univ (lawPaper u v) := sorry

end RemAffine

end Appendix

end ConservationLaws
