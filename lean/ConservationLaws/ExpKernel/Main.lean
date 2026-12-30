/-
**Theorem `app-thm:exp` (a), the kernel at one parameter** (sections/appendix/g-other.tex), and
the hypothesis `ExpKernelStatement` of `Complete.lean` proved.

For `σ(z) = c e^{γ z}` (`c, γ ≠ 0`) and any architecture with biases, at the explicit parameter
`θexp` of `ExpKernel/Net.lean` the hypotheses of Lemma `app-lem:peel` hold along the lines
`x_0 + t e` (all `x_0`), so `N(θexp) = span{ζ_{ℓ,k}(θexp)}` (`ExpNet.kernel_eq_zetaSpan`), and
`dim N(θexp) ≤ S` (`expKernelStatement_holds`).

* `ExpNet.peelHyp`: the hypotheses of `app-lem:peel` at `θexp`.
* `ExpNet.kernel_eq_zetaSpan`: `N(θexp) = span{ζ_{ℓ,k}(θexp)}`.
* `expKernelStatement_holds : ExpKernelStatement`.
-/
import ConservationLaws.ExpKernel.Net
import ConservationLaws.Complete

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace ExpNet

open scoped Classical
open Finset Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The lines `x_0 + t e`, one for each base point `x_0` (the same set for every layer). -/
noncomputable def lines (hd : ∀ ℓ, 0 < d ℓ) : ((layered d wb).Input → ℝ) → ℕ → Set ((layered d wb).Input → ℝ) :=
  fun x0 _ => Set.range (line hd x0)

theorem line_zero (hd : ∀ ℓ, 0 < d ℓ) (x0 : (layered d wb).Input → ℝ) : line hd x0 0 = x0 := by
  funext i; simp [line]

/-- The columns of `W_2, …, W_h` of `θexp` are nonzero. -/
theorem col_θexp (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (v : LayeredVertex d) (h0 : 0 < v.1.val) (hh : v.1.val < h) :
    ∃ t, (layered d wb).adj v t ∧ Graph.weight (θexp (wb := wb) c γ) v t ≠ 0 := by
  let t : LayeredVertex d := ⟨⟨v.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩
  have hadj : v.1.val + 1 = t.1.val := rfl
  refine ⟨t, hadj, ?_⟩
  rw [weight_θexp_of c γ hadj]
  simp only [wexp, t]
  have h2 : v.1.val + 1 ≠ 1 := by omega
  by_cases h1 : v.1.val + 1 = h
  · simp [h1]
  · simp only [h1, h2, ↓reduceIte]
    exact div_ne_zero (by positivity) (mul_ne_zero hγ hc)

/-- **The hypotheses of Lemma `app-lem:peel` at `θexp`**, along the lines `x_0 + t e`. -/
theorem peelHyp (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    layered.PeelHyp (σe c γ) 0 1 γ ∅ (θexp (wb := wb) c γ) (lines hd) where
  col := col_θexp hd hc hγ
  kink := fun _ _ _ _ _ _ _ => Set.notMem_empty _
  nonvan := fun _ _ _ => ⟨0, line hd 0 0, ⟨0, rfl⟩, by simp⟩
  step := by
    intro ℓ hℓ0 hℓh ξ l hyp
    let ℓ' : Fin (h + 1) := ⟨ℓ, by omega⟩
    have h0 : ∀ (ℓv : Fin (h + 1)) (k : Fin (d ℓv)), ℓv.val = ℓ + 1 → ∀ t,
        (layered d wb).dpre (σe c γ) (θexp c γ) (line hd l t) ξ ⟨ℓv, k⟩ = 0 :=
      fun ℓv k hv t => hyp _ ⟨t, rfl⟩ ⟨ℓv, k⟩ hv
    refine ⟨fun v hv => ?_, fun x hx a t ha ht => ?_⟩
    · obtain ⟨ℓv, k⟩ := v
      exact (step_line hd hc hγ l ξ (ℓ' := ℓ') (by simp [ℓ']; omega) (by simp [ℓ']; exact hv.symm)
        k 0 (h0 ℓv k hv)).1
    · obtain ⟨t0, rfl⟩ := hx
      obtain ⟨ℓa, i⟩ := a
      obtain ⟨ℓv, k⟩ := t
      have hℓa : ℓa = ℓ' := Fin.ext ha
      subst hℓa
      have := (step_line hd hc hγ l ξ (ℓ' := ℓ') (by simp [ℓ']; omega)
        (by simp [ℓ']; exact ht.symm) k 0 (h0 ℓv k ht)).2 i t0
      rw [zero_mul, zero_add, mul_one]
      linarith
  span := by
    intro c0 b0 _ hyp
    have hx : ∀ x0 : (layered d wb).Input → ℝ, ∑ i, c0 i * x0 i + b0 = 0 := fun x0 =>
      hyp x0 x0 ⟨0, line_zero hd x0⟩
    have hb : b0 = 0 := by simpa using hx 0
    refine ⟨fun i => ?_, hb⟩
    have := hx (Pi.single i 1)
    simpa [hb, Pi.single_apply] using this

/-- **Theorem `app-thm:exp` (a), kernel part, at the explicit parameter `θexp`**: for
`σ(z) = c e^{γ z}` with biases, `N(θexp) = span{ζ_{ℓ,k}(θexp)}`. -/
theorem kernel_eq_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) :
    ((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel (θexp c γ)
      = layered.zetaSpan 0 1 γ (θexp c γ) :=
  layered.kernel_eq_span_zeta hd hh (propertyH_exp c hγ) (hK_σe c γ) (Or.inl trivial)
    (peelHyp hd hc hγ)

/-- `dim span{ζ_{ℓ,k}(θ)} ≤ S`. -/
theorem finrank_zetaSpan_le (p q r : ℝ) (θ : (layered d wb).Param) :
    finrank ℝ (layered.zetaSpan p q r θ) ≤ Fintype.card (layered d wb).Hidden := by
  have hset : {ξ | ∃ v, (layered d wb).IsHidden v ∧ ξ = Graph.zeta p q r v θ}
      = Set.range fun v : (layered d wb).Hidden => Graph.zeta p q r v.1 θ := by
    ext ξ
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨v.1, v.2, rfl⟩
  unfold layered.zetaSpan
  rw [hset]
  exact finrank_range_le_card _

end ExpNet

/-- **`ExpKernelStatement` holds** (a consequence of Theorem `app-thm:exp` (a), proved without the
theorem of Ax): for `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, and every architecture with biases there is a
parameter `θ` with `dim N(θ) ≤ S`; namely `θ = θexp`. -/
theorem expKernelStatement_holds : ExpKernelStatement := by
  intro c γ hc hγ h d hh hd
  refine ⟨ExpNet.θexp c γ, ?_⟩
  rw [ExpNet.kernel_eq_zetaSpan hd hh hc hγ]
  exact ExpNet.finrank_zetaSpan_le _ _ _ _

end ConservationLaws
