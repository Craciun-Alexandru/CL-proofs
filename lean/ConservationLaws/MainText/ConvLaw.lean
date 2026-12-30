/-
The channel law of the network with a last layer after pooling, written out
(Theorem `thm:conv` (a), sections/results.tex).

`LambdaP_eq`: for the hidden channel `c` of the level `m + 1`,
`LambdaP = p/2 (‖K_m[c,:,:]‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²`, where
`‖K^out_c‖² = ∑_{d'', τ} K_{m+1}[d'', c, τ]²` if `m + 1 < L` and `‖K^out_c‖² = ∑_{d''} V[d'', c]²`
if `m + 1 = L`: the outgoing weights of a channel of the last hidden level are counted once, not
once per offset of the last layer.
-/
import ConservationLaws.MainText.ConvPool

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped Classical
open Set Finset ConservationLaws.Conv ConservationLaws.Conv.ReadArch

variable {R : ReadArch} {wb : Prop}

theorem sidx_injective : Function.Injective (sidx R wb) := by
  intro j j' h
  have h1 := embF_sidx (EuclideanSpace.single j (1 : ℝ)) j
  have h2 := embF_sidx (EuclideanSpace.single j (1 : ℝ)) j'
  rw [← h, h1] at h2
  by_contra hne
  simp [Ne.symm hne] at h2

/-- The coordinates of the position-wise network which the shared network occupies: all but the
last kernel at the offsets other than the base offset. -/
def Base : R.toArch.Index wb → Prop
  | Sum.inl ⟨n, _, _, τ⟩ => n.val < R.L ∨ τ = R.t0 n
  | Sum.inr _ => True

theorem base_sidx (j : R.SWIdx ⊕ R.toArch.BIdx wb) : Base (sidx R wb j) := by
  rcases j with (⟨n, d, d', τ⟩ | ⟨d, d'⟩) | b
  · exact Or.inl n.isLt
  · exact Or.inr rfl
  · trivial

theorem mem_range_sidx {i : R.toArch.Index wb} (hi : Base i) : i ∈ range (sidx R wb) := by
  rcases i with ⟨⟨n, hn⟩, d, d', τ⟩ | b
  · rcases hi with hlt | rfl
    · exact ⟨Sum.inl (Sum.inl ⟨⟨n, hlt⟩, d, d', τ⟩), rfl⟩
    · by_cases hlt : n < R.L
      · exact ⟨Sum.inl (Sum.inl ⟨⟨n, hlt⟩, d, d', _⟩), rfl⟩
      · have hn' : n < R.L + 1 := hn
        obtain rfl : n = R.L := by omega
        exact ⟨Sum.inl (Sum.inr (d, d')), rfl⟩
  · exact ⟨Sum.inr b, rfl⟩

/-- `embF θs` with the last kernel set to `0` at the offsets other than the base offset. -/
noncomputable def embZ (θs : R.SParam wb) : R.toArch.Param wb :=
  WithLp.toLp 2 fun i => if Base i then embF θs i else 0

theorem kern_embZ (θs : R.SParam wb) (n : ℕ) (d : Fin (R.C (n + 1))) (d' : Fin (R.C n))
    (τ : R.T n) :
    Arch.kern (embZ θs) n d d' τ
      = if n < R.L ∨ τ = R.t0 n then Arch.kern (embF θs) n d d' τ else 0 := by
  by_cases hn : n < R.L + 1
  · simp only [Arch.kern, hn, ↓reduceDIte, embZ, WithLp.ofLp_toLp]
    have hB : Base (R := R) (wb := wb) (Sum.inl ⟨⟨n, hn⟩, d, d', τ⟩)
        ↔ (n < R.L ∨ τ = R.t0 n) := Iff.rfl
    by_cases hb : n < R.L ∨ τ = R.t0 n
    · simp only [hb, hB.mpr hb, ↓reduceIte]
    · simp only [hb, mt hB.mp hb, ↓reduceIte]
  · simp [Arch.kern, hn]

theorem bias_embZ (θs : R.SParam wb) (n : ℕ) (d : Fin (R.C (n + 1))) :
    Arch.bias (embZ θs) n d = Arch.bias (embF θs) n d := by
  unfold Arch.bias
  split_ifs <;> simp [embZ, Base]

theorem LambdaP_eq_Lambda_embZ (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    LambdaP p q r h θs = Arch.Lambda p q r h.1.1 h.2 (embZ θs) := by
  rw [Arch.Lambda_eq_sum p q r h.1.2]
  unfold LambdaP
  refine Fintype.sum_of_injective (sidx R wb) sidx_injective _ _ (fun i hi => ?_) (fun j => ?_)
  · have hb : ¬ Base i := fun hb => hi (mem_range_sidx hb)
    simp [embZ, hb]
  · simp [embZ, base_sidx j, embF_sidx]

/-- **The channel law of the pooled network, written out.** For the hidden channel `c` of the
level `m + 1`: `p/2 (∑_{d', τ} K_m[c, d', τ]² + b_c²) + q b_c - r/2 ‖K^out_c‖²`, where
`‖K^out_c‖² = ∑_{d'', τ} K_{m+1}[d'', c, τ]²` if `m + 1 < L`, and `∑_{d''} V[d'', c]²` (the last
kernel at the base offset only) if `m + 1 = L`. -/
theorem LambdaP_eq (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    LambdaP p q r h θs
      = p / 2 * (∑ d', ∑ τ, Arch.kern (embF θs) h.1.1 h.2 d' τ ^ 2
          + Arch.bias (embF θs) h.1.1 h.2 ^ 2) + q * Arch.bias (embF θs) h.1.1 h.2
        - r / 2 * (if h.1.1 + 1 < R.L then
            ∑ d'', ∑ τ, Arch.kern (embF θs) (h.1.1 + 1) d'' h.2 τ ^ 2
          else ∑ d'', Arch.kern (embF θs) (h.1.1 + 1) d'' h.2 (R.t0 (h.1.1 + 1)) ^ 2) := by
  rw [LambdaP_eq_Lambda_embZ, Arch.Lambda]
  have hm : h.1.1 < R.L := h.1.2
  simp only [kern_embZ, bias_embZ, hm, true_or, ↓reduceIte]
  split_ifs with hlt
  · simp [hlt]
  · simp only [hlt, false_or, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- On the last hidden level, the outgoing kernel of the shared network is `V`. -/
theorem kern_embF_eq_lastN (θs : R.SParam wb) {n : ℕ} (hn : n = R.L) (d : Fin (R.C (n + 1)))
    (d' : Fin (R.C n)) (τ : R.T n) : Arch.kern (embF θs) n d d' τ = lastN θs d.1 d'.1 := by
  subst hn
  rw [kern_embF_last]
  simp [lastN]

end Cnn

end MainText

end ConservationLaws
