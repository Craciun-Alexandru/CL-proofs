/-
**The chain lemma in the two-dimensional cases** `M` affine (`c = 0`) or `M` fixing `0`
(`b = 0`) (sections/appendix/c2-analytic.tex, Section `an-rad`, lemma "Each scalar chain for
this `M` has full generic Lie rank", paragraph "If `M` fixes zero or infinity"; blueprint B3 and
Part E5).

In these cases all coefficient fields lie in a Borel subalgebra: `coef n s i = (β_i(s), 1, 0)`
(`c = 0`) resp. `(0, 1, β_i(s))` (`b = 0`), so that `Y₁ = G₀ = Σ_i exp(-2 s_i) e_i` and
`Y_t = Σ_i β_i exp(-2 s_i) e_i` (`t = 0` resp. `2`). On the diagonal `s = (σ, …, σ)`,
`β_i = Σ_{j<i} κ ρ^j exp((j+1) μ σ)` with `μ = m` resp. `-m`. The fields `G₀` and
`ad(G₀)^k Y_t`, `k ≤ n - 2`, are linearly independent at `s = 0` (`lieDim_eq_of_borel`): their
coordinates form a falling-product Vandermonde matrix times a triangular matrix.

*Difference from the paper/blueprint:* the paper argues "at any point" with derivatives along the
diagonal, the blueprint with a Wronskian at generic points; here one explicit point (all weights
equal to `1`) is used, which needs neither a Wronskian lemma nor genericity.
-/
import ConservationLaws.Paths.Diagonal
import ConservationLaws.Paths.Bridge

namespace ConservationLaws

namespace Paths

open VectorField Module Mobius
open scoped ContDiff

/-! ### The abstract rank computation -/

theorem word_replicate {n : ℕ} (G : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin 3) (k : ℕ) :
    word G (List.replicate k 1 ++ [t]) = (lieBracket ℝ (G 1))^[k] (G t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, List.replicate_succ, List.cons_append,
      word_cons G 1 (by simp)]

theorem diag_zero {n : ℕ} : (diag 0 : Fin n → ℝ) = 0 := rfl

/-- **Full rank at the origin for Borel-type fields.** -/
theorem lieDim_eq_of_borel {N : ℕ} (G : Fin 3 → (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ))
    (t : Fin 3) (hG1 : G 1 = G0) (β : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ)
    (hβ : ∀ i, ContDiff ℝ ∞ (β i)) (hGt : G t = wf β) {κ ρ μ : ℝ} (hκ : κ ≠ 0) (hρ : ρ ≠ 0)
    (hμ : μ ≠ 0)
    (hdiag : ∀ i, β i ∘ diag = expSum i (fun j => κ * ρ ^ j) (fun j => (j + 1) * μ)) :
    lieDim G 0 = N + 1 := by
  -- the values of the words `ad(G₀)^k G_t` at the origin
  have hval : ∀ (k : ℕ) (i : Fin (N + 1)), word G (List.replicate k 1 ++ [t]) 0 i
      = ∑ j ∈ Finset.range i, κ * ρ ^ j * fall k ((j + 1) * μ) := by
    intro k i
    rw [word_replicate, hG1, hGt, iterate_lieBracket_wf hβ, wf, ← diag_zero,
      ← Function.comp_apply (f := (dirD G0)^[k] (β i)) (g := diag),
      iterate_dirD_diag (hβ i), hdiag, iterate_dop_expSum]
    simp [diag, expSum]
  have hG1v : G 1 0 = fun _ => 1 := by rw [hG1]; funext i; simp [G0]
  set vs : Fin (N + 1) → (Fin (N + 1) → ℝ) :=
    Fin.cons (G 1 0) fun k : Fin N => word G (List.replicate k 1 ++ [t]) 0 with hvs
  have hmem : ∀ l, vs l ∈ lieEval G 0 := by
    intro l
    refine Fin.cases ?_ (fun k => ?_) l
    · exact (LieSpan.gen 1).mem_lieEval 0
    · exact (lieSpan_word G (by simp)).mem_lieEval 0
  have hli : LinearIndependent ℝ vs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc : ∀ i : Fin (N + 1), g 0 + ∑ k : Fin N, g k.succ
        * ∑ j ∈ Finset.range i, κ * ρ ^ j * fall k ((j + 1) * μ) = 0 := by
      intro i
      have := congrFun hg i
      rw [Finset.sum_apply, Fin.sum_univ_succ] at this
      simpa [hvs, hG1v, hval] using this
    have h0 : g 0 = 0 := by simpa using hc 0
    -- differences of consecutive coordinates
    have hd : ∀ i : Fin N, ∑ k : Fin N, fall k ((i + 1) * μ) * g k.succ = 0 := by
      intro i
      have e1 := hc i.succ
      have e2 := hc i.castSucc
      have ed : ∑ k : Fin N, g k.succ * ∑ j ∈ Finset.range (i.succ : ℕ),
            κ * ρ ^ j * fall k ((j + 1) * μ)
          - ∑ k : Fin N, g k.succ * ∑ j ∈ Finset.range (i.castSucc : ℕ),
            κ * ρ ^ j * fall k ((j + 1) * μ)
          = ∑ k : Fin N, g k.succ * (κ * ρ ^ (i : ℕ) * fall k ((i + 1) * μ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
        ring
      have e3 : ∑ k : Fin N, g k.succ * (κ * ρ ^ (i : ℕ) * fall k ((i + 1) * μ)) = 0 := by
        linarith
      have e4 : κ * ρ ^ (i : ℕ) * ∑ k : Fin N, fall k ((i + 1) * μ) * g k.succ = 0 := by
        rw [Finset.mul_sum]; rw [← e3]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      exact (mul_eq_zero.mp e4).resolve_left (mul_ne_zero hκ (pow_ne_zero _ hρ))
    have hinj : Function.Injective fun i : Fin N => ((i : ℝ) + 1) * μ := by
      intro i i' hii
      have := mul_right_cancel₀ hμ hii
      exact Fin.ext (by exact_mod_cast add_right_cancel this)
    have hz := Matrix.eq_zero_of_mulVec_eq_zero (det_fall_ne_zero hinj)
      (v := fun k : Fin N => g k.succ) (by funext i; simpa [Matrix.mulVec, dotProduct] using hd i)
    intro l
    refine Fin.cases h0 (fun k => ?_) l
    exact congrFun hz k
  have htop : lieEval G 0 = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    refine le_antisymm (Submodule.finrank_le _) ?_
    have hle : Submodule.span ℝ (Set.range vs) ≤ lieEval G 0 :=
      Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hmem l)
    have := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli] at this
    simpa using this
  rw [lieDim, htop, finrank_top]
  simp

end Paths

end ConservationLaws
