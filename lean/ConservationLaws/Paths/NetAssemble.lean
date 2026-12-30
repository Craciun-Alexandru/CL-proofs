/-
**From the descent to the paths** (Section `an-rad`, paragraph "Paths"; blueprint
blueprint `paths`, Part C, C3 and Gap C').

* `Paths.restr_orth_of_good`: at a parameter with nonzero weights, nonconstant
  pre-activations and the step `MultiStep`, the restriction of every tangent-kernel vector to
  every path is in the tangent kernel of the chain (C3, from the labels of `NetDescent.lean`).
* `Paths.exists_dense_good`: the parameters with nonzero weights and nonconstant
  pre-activations contain a dense open set (analyticity in the parameter, checked at the
  parameter with all weights `1`).
* `Paths.MultiSep σ m b c`: **named hypothesis**, C2 (ii) on a dense subset of a nonempty open
  set (with Gap C').
* `Paths.pathDescent_of_multiSep`: `MultiSep` gives `PathDescent`.
-/
import ConservationLaws.Paths.NetDescent
import ConservationLaws.Paths.NetPaths

namespace ConservationLaws

namespace Paths

open PolyExp Mobius Finset Set OnePower layered
open scoped RealInnerProductSpace Gradient Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

theorem inner_field_eq {V : Type*} [Fintype V] (G : Graph V) (θ ξ : G.Param)
    (x : G.Input → ℝ) (o : G.Output) :
    ⟪ξ, (G.family σ ∅).field θ x o⟫ = fderiv ℝ (fun θ' => G.pre σ θ' x o) θ ξ := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

theorem ones_eq (h : ℕ) : ∀ ℓ, ones h ℓ = 1 := fun _ => rfl

/-- **C3 at a good parameter.** -/
theorem restr_orth_of_good (hM : MobiusNormal σ m a b c δ) (hσ : AnalyticOnNhd ℝ σ univ)
    (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 1 ≤ h)
    {θ : (layered d False).Param} (hNz : Nz θ) (hNC : NonConst σ θ)
    (hMS : MultiStep σ m b c θ) {ξ : (layered d False).Param}
    (hξ : ∀ x o, ⟪ξ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    (π : ∀ ℓ, Fin (d ℓ)) (x' : (layered (ones h) False).Input → ℝ)
    (o' : (layered (ones h) False).Output) :
    ⟪Graph.restr (G' := layered (ones h) False) (pathEmb π) ξ,
      ((layered (ones h) False).family σ ∅).field
        (Graph.restr (G' := layered (ones h) False) (pathEmb π) θ) x' o'⟫ = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hd1 := ones_eq (n + 1)
  have hker : ∀ o : LayeredVertex d, o.1.val = n + 1 → ∀ t, dpr σ θ ξ o t = 0 := by
    intro o ho t
    have hout : (layered d False).IsOutput o := (layered.isOutput_iff hd (by omega) o).mpr ho
    have := hξ (fun _ => t) ⟨o, hout⟩
    rwa [inner_field_eq] at this
  rw [inner_field_eq]
  have ho' : (o' : LayeredVertex (ones (n + 1))) = vx hd1 (n + 1) (Nat.lt_succ_self n) := by
    have h1 := (layered.isOutput_iff (hpos hd1) (by omega) o'.1).mp o'.2
    exact (eq_vx hd1 o'.1).trans (vx_congr hd1 h1 _ _)
  rw [ho', fderiv_eq_chainDU hd1 hσd _ _ x' n (Nat.lt_succ_self n)]
  -- the path's vertices
  let P : ∀ k, k ≤ n + 1 → LayeredVertex d := fun k hk => pathEmb π (vx hd1 k hk)
  have hP : ∀ k hk, (P k hk).1.val = k := fun _ _ => rfl
  have hw_eq : ∀ k (hk : k < n + 1), wseq hd1 (Graph.restr (G' := layered (ones (n + 1)) False)
      (pathEmb π) θ) k = Graph.weight θ (P k hk.le) (P (k + 1) hk) := fun k hk => by
    rw [wseq, dif_pos hk, Graph.weight_restr (pathEmb_adj False π)]
  have he_eq : ∀ k (hk : k < n + 1), wdseq hd1 (Graph.restr (G' := layered (ones (n + 1)) False)
      (pathEmb π) ξ) k = Graph.weight ξ (P k hk.le) (P (k + 1) hk) := fun k hk => by
    rw [wdseq, dif_pos hk, Graph.weight_restr (pathEmb_adj False π)]
  let Q : ℕ → Fin 3 → ℝ := fun k =>
    if hk : k + 1 ≤ n + 1 then lab σ m b c θ ξ (P (k + 1) hk) else 0
  have hQk : ∀ k (hk : k + 1 ≤ n + 1), Q k = lab σ m b c θ ξ (P (k + 1) hk) := fun k hk => by
    simp only [Q, dif_pos hk]
  refine chainDU_eq_zero_of_labels hM hσ hσc (Q := Q) (fun k => ?_) ?_ (fun k hk => ?_) ?_ _
  · by_cases hk : k < n + 1
    · rw [hw_eq k hk]
      exact hNz _ _ (show k + 1 = k + 1 from rfl)
    · rw [wseq, dif_neg hk]; exact one_ne_zero
  · rw [hQk 0 (by omega), lab_one hM hσ hσc hd hNz hNC hd0 hMS hker (hP 1 _),
      hw_eq 0 (by omega), he_eq 0 (by omega)]
    have : a0 hd = P 0 (by omega) := (eq_a0 hd hd0 _ rfl).symm
    rw [this]
  · rw [hQk (k + 1) (by omega), hQk k (by omega), hw_eq (k + 1) (by omega),
      he_eq (k + 1) (by omega)]
    exact lab_edge hM hσ hσc hd hNz hNC hMS hker (hP (k + 1) _) (hP (k + 2) _)
  · rw [hQk n le_rfl]
    exact lab_out hM hσ hσc hd hNz hNC hMS hker (hP (n + 1) _) (by omega)

end Paths

end ConservationLaws
