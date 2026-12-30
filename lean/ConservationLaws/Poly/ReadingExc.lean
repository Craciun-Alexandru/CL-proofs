/-
Lemma R-exc of the blueprint `polynomial-heavy` §4.2: Lemma R (`Reading.reading`) for the
exceptional activation `σ = a X^n + c` (no hypothesis excluding it).

Paper: `sections/appendix/c2-analytic.tex`, Section `an-bias`, "Biased case with c ≠ 0" and
"Mixed bias pattern" (the reading of (8) for `σ = a z^n + c`).

If the identity (8') `∑_i ((M z)_i + β_i) σ'(z_i + b_i) G_i(A) + R(A) = 0` (`A = σ(z + b)`)
holds with `M` symmetric and the nondegeneracy conditions of Lemma R, then `M` is diagonal,
`β_i = M_ii b_i`, and `R(A) + ∑_i n M_ii (A_i − c) G_i(A) = 0` for all `A`
(`reading_exc`). The blueprint assumes `b_i ≠ 0`; it is not needed.
-/
import ConservationLaws.Poly.Reading

namespace ConservationLaws

namespace Reading

open Polynomial Finset Function
open scoped Matrix

variable {d : ℕ}

theorem SepPoly.mul_coord {f : (Fin d → ℝ) → ℝ} (hf : SepPoly f) (i : Fin d) (c : ℝ) :
    SepPoly fun A => (A i - c) * f A := by
  classical
  intro A j
  obtain ⟨p, hp⟩ := hf A j
  by_cases hij : i = j
  · subst hij
    exact ⟨(X - C c) * p, fun x => by simp [hp]⟩
  · exact ⟨C (A i - c) * p, fun x => by simp [hp, update_of_ne hij]⟩

theorem SepPoly.sum {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    (hf : ∀ k ∈ s, SepPoly (f k)) : SepPoly fun A => ∑ k ∈ s, f k A := by
  classical
  intro A j
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x => by simp⟩
  | insert k s hk ih =>
    obtain ⟨p, hp⟩ := hf k (mem_insert_self k s) A j
    obtain ⟨q, hq⟩ := ih fun l hl => hf l (mem_insert_of_mem hl)
    exact ⟨p + q, fun x => by simp [sum_insert hk, hp, hq]⟩

variable {b β : Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
  {G : Fin d → (Fin d → ℝ) → ℝ} {R : (Fin d → ℝ) → ℝ} {n : ℕ}

/-- **Lemma R-exc** (blueprint `polynomial-heavy` §4.2). For `σ = a X^n + c`, `a ≠ 0`,
`n ≥ 2`: the identity (8') with `M` symmetric and the nondegeneracy conditions of Lemma R
forces `M` diagonal, `β_i = M_ii b_i` and `R(A) + ∑_i n M_ii (A_i − c) G_i(A) = 0`. -/
theorem reading_exc {a c : ℝ} (ha : a ≠ 0) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident (C a * X ^ n + C c) b β M G R)
    (hsymm : ∀ i k, M i k = M k i) (hGne : ∀ i, ∃ A, G i A ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, G i A + G k A ≠ 0) :
    (∀ i k, i ≠ k → M i k = 0) ∧ (∀ i, β i = M i i * b i) ∧
      ∀ A, R A + ∑ i, (n : ℝ) * M i i * (A i - c) * G i A = 0 := by
  classical
  set σ : ℝ[X] := C a * X ^ n + C c with hσdef
  have hn : σ.natDegree = n := by
    rw [hσdef, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hlc : σ.leadingCoeff = a := by
    rw [leadingCoeff, hn, hσdef]; simp [coeff_C, show n ≠ 0 by omega]
  have hoff : ∀ i k, i ≠ k → M i k = 0 := fun i k hik =>
    offDiag_eq_zero (i := k) (k := i) hn hn2 hG hR hid hsymm hGne hGne2 hik.symm
  have hβ : ∀ i, β i = M i i * b i := by
    intro i
    have hD := diag hn hn2 hG hR hid hoff hGne i
    by_cases hM : M i i = 0
    · rw [hD.1 hM, hM, zero_mul]
    · set u := b i - β i / M i i with hu
      have e := hD.2 hM
      -- compare the coefficients of `X^{n-1}`
      have h1 := congrArg (fun p => p.coeff (n - 1)) e
      have hl : σ.coeff (n - 1) = 0 := by
        rw [hσdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, if_neg (by omega),
          if_neg (by omega)]
        ring
      have hr : (C σ.leadingCoeff * (X - C u) ^ n + C (σ.eval u)).coeff (n - 1)
          = σ.leadingCoeff * (-(n * u)) := by
        rw [coeff_add, coeff_C, if_neg (by omega), add_zero, coeff_C_mul]
        congr 1
        rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, show n - (n - 1) = 1 by omega, pow_one,
          show n.choose (n - 1) = n by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            simp [Nat.choose_succ_self_right]]
        ring
      rw [hl, hr, hlc] at h1
      have hu0 : u = 0 := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        have : a * (n * u) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ha
        · rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' hn0
          · exact h'
      rw [hu] at hu0
      field_simp at hu0
      linarith
  refine ⟨hoff, hβ, ?_⟩
  have hσ : 0 < σ.natDegree := by omega
  have hS : SepPoly fun A => R A + ∑ i, (n : ℝ) * M i i * (A i - c) * G i A := by
    have h1 : SepPoly fun A => ∑ i, (n : ℝ) * M i i * ((A i - c) * G i A) :=
      SepPoly.sum univ fun i _ => by
        have := ((hG i).mul_coord i c).lin ((hG i).mul_coord i c) ((n : ℝ) * M i i) 0
        simpa using this
    have := hR.lin h1 1 1
    simpa [mul_assoc] using this
  refine eq_zero_of_sepPoly hS (fun l => Set.range fun u => σ.eval (u + b l))
    (fun l => infinite_range_eval hσ _) fun A hA => ?_
  choose z hz using hA
  have hzA : Sv σ b z = A := funext fun l => hz l
  have h := hid z
  rw [hzA] at h
  have hMz : ∀ i, (M *ᵥ z) i = M i i * z i := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [hoff i l (Ne.symm hl), zero_mul])
      (by simp)]
  have hterm : ∀ i, ((M *ᵥ z) i + β i) * (derivative σ).eval (z i + b i) * G i A
      = (n : ℝ) * M i i * (A i - c) * G i A := by
    intro i
    rw [hMz, hβ, ← hz i, hσdef]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [derivative_add, derivative_C_mul_X_pow, derivative_C, add_zero, eval_C,
      eval_mul, eval_pow, eval_X, eval_add]
    push_cast
    ring
  simp only [hterm] at h
  linarith
end Reading

end ConservationLaws
