/-
Trusted definitions for Theorem thm:conv of the main text, last layer after pooling: the channel
law LambdaP of a hidden channel of the network with a shared last layer (sidx places a
coordinate of this network among the coordinates of the position-wise network), the map D_κ
which multiplies the weights V of the last layer by κ (scale, with the factors sc), and the
network poolFamily whose last layer follows pooling with the factor κ.
Source: ConservationLaws/MainText/ConvPool.lean.
Copied verbatim from the library by tools/extract_challenge.py; only Mathlib is imported.
-/
import ComparatorChallenges.Defs.ConvBox

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped RealInnerProductSpace Gradient Topology Classical

open Set Finset Module ConservationLaws.Conv ConservationLaws.Conv.ReadArch

variable {R : ReadArch} {wb : Prop}

variable (R wb) in
/-- The coordinate of the position-wise network which a coordinate of the shared network
occupies: the hidden kernels and biases are the same, `V` is the last kernel at the base
offset. -/
def sidx : R.SWIdx ⊕ R.toArch.BIdx wb → R.toArch.Index wb
  | Sum.inl (Sum.inl ⟨n, d, d', τ⟩) => Sum.inl ⟨⟨n.val, Nat.lt_succ_of_lt n.isLt⟩, d, d', τ⟩
  | Sum.inl (Sum.inr (d, d')) => Sum.inl ⟨⟨R.L, Nat.lt_succ_self R.L⟩, d, d', R.t0 R.L⟩
  | Sum.inr b => Sum.inr b

/-- **The channel law** of the hidden channel `h = (m, c)` of the network with a shared last
layer, as a separable quadratic function of the parameters: `p/2 (‖K_m[c,:,:]‖² + b_c²) + q b_c
- r/2 ‖K^out_c‖²`, with `K^out_c = K_{m+1}[:, c, :]` if `m + 1 < L` and `K^out_c = V[:, c]` if
`m + 1 = L` (`LambdaP_eq`). -/
noncomputable def LambdaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) : ℝ :=
  ∑ j, (Arch.wcoef p r h.1.1 h.2 (sidx R wb j) / 2 * θs j ^ 2
    + Arch.bcoef q h.1.1 h.2 (sidx R wb j) * θs j)

/-- The factor of the coordinate `j` in `D_κ`: `κ` at the entries of `V`, `1` elsewhere. -/
def sc (κ : ℝ) : R.SWIdx ⊕ R.toArch.BIdx wb → ℝ
  | Sum.inl (Sum.inr _) => κ
  | _ => 1

variable (R wb) in
/-- **The map `D_κ`**: multiply the weights `V` of the last layer by `κ`. -/
noncomputable def scale (κ : ℝ) : R.SParam wb →L[ℝ] R.SParam wb :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θs => WithLp.toLp 2 fun j => sc κ j * θs j
      map_add' := fun a b => by ext j; simp [mul_add]
      map_smul' := fun c a => by ext j; simp; ring }

variable (R wb) in
/-- **The network with the last layer after pooling with the factor `κ`**:
`f_i = c_i + ∑_c V_{ic} κ ∑_τ a^L_c(φ_L(s, τ))`, that is, the shared network at `D_κ θ`. For a
network without padding whose last window is the box of the level `L`, `κ = 1/N` gives the
linear layer after global average pooling over the `N` positions of the level `L`. -/
noncomputable def poolFamily (σ : ℝ → ℝ) (κ : ℝ) :
    Family (R.SParam wb) R.toArch.Input R.toArch.Output :=
  (sfamily R wb σ).comap (scale R wb κ)

end Cnn

end MainText

end ConservationLaws
