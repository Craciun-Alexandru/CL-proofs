/-
The second claim of Lemma `app-bias-lem:E` (sections/appendix/e-polynomial.tex, Section
`app-bias-sec`): the case of a shifted power.

If `σ = a X^n + c` with `n ≥ 2`, the identity `app-bias-eq:id`
`∑_i ((M z)_i + β_i) σ'(z_i + b_i) G_i(A) + R(A) = 0` (`Reading.Ident`), with `M` symmetric and
under the nondegeneracy conditions of the first claim, forces `M` to be diagonal with entries
`μ_i`, `β_i = μ_i b_i`, and equation `app-bias-eq:E`:
`n ∑_i μ_i (A_i - c) G_i(A) + R(A) = 0` for all `A` (`Reading.reading_power`). The network form
is `PolyRead.lam_targets_power`, the counterpart of `PolyRead.lam_targets`.
-/
import ConservationLaws.Poly.Read

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace Reading

open Polynomial Finset Function
open scoped Matrix

variable {d : ℕ} {σ : ℝ[X]} {b β : Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
  {G : Fin d → (Fin d → ℝ) → ℝ} {R : (Fin d → ℝ) → ℝ} {n : ℕ}

/-- The left side of equation `app-bias-eq:E` is separately polynomial. -/
theorem sepPoly_powerIdent (hG : ∀ k, SepPoly (G k)) (hR : SepPoly R) (μ : Fin d → ℝ)
    (c : ℝ) : SepPoly fun A => ∑ i, μ i * (A i - c) * G i A + R A := by
  classical
  intro A k
  choose P hP using fun i => hG i A k
  obtain ⟨PR, hPR⟩ := hR A k
  refine ⟨∑ i, C (μ i) * ((if i = k then X - C c else C (A i - c)) * P i) + PR, fun x => ?_⟩
  show ∑ i, μ i * (update A k x i - c) * G i (update A k x) + R (update A k x) = _
  rw [eval_add, eval_finsetSum, ← hPR]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_mul, eval_C, ← hP i]
  by_cases hik : i = k
  · subst hik; simp; ring
  · simp [hik]; ring

/-- If `σ = a X^n + c` with `a ≠ 0`, `n ≥ 2`, and also `σ = a' (X - u₀)^n + c'` with `a' ≠ 0`,
then `u₀ = 0`. -/
theorem shift_eq_zero_of_power (hn2 : 2 ≤ n) {a c a' c' u₀ : ℝ} (ha : a ≠ 0)
    (h1 : σ = C a * X ^ n + C c) (h2 : σ = C a' * (X - C u₀) ^ n + C c') : u₀ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have hd := congrArg (fun p => (derivative p).eval u₀) (h1.symm.trans h2)
  simp [derivative_pow] at hd
  rcases hd with h | h | h
  · exact absurd h ha
  · exact absurd h (by positivity)
  · exact h

/-- **Lemma `app-bias-lem:E`, second claim** (equation `app-bias-eq:E`). If `σ = a X^n + c` with
`n ≥ 2` and the identity `app-bias-eq:id` holds with `M` symmetric, under the nondegeneracy
assumptions `G_i ≢ 0` and (for `n = 2`) `G_i + G_k ≢ 0`, then `M` is diagonal, its diagonal
entries `μ_i = M_ii` satisfy `β_i = μ_i b_i`, and
`n ∑_i μ_i (A_i - c) G_i(A) + R(A) = 0` for all `A ∈ ℝ^d`. -/
theorem reading_power (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) (hsymm : ∀ i k, M i k = M k i)
    (hGne : ∀ i, ∃ A, G i A ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, G i A + G k A ≠ 0) {a c : ℝ}
    (hσ : σ = C a * X ^ n + C c) :
    (∀ i k, i ≠ k → M i k = 0) ∧ (∀ i, β i = M i i * b i) ∧
      ∀ A, ∑ i, (n : ℝ) * M i i * (A i - c) * G i A + R A = 0 := by
  classical
  have hoff : ∀ i k, i ≠ k → M i k = 0 := fun i k hik =>
    offDiag_eq_zero (i := k) (k := i) hn hn2 hG hR hid hsymm hGne hGne2 hik.symm
  have ha : a ≠ 0 := by
    rintro rfl
    rw [hσ] at hn
    simp at hn
    omega
  have hβ : ∀ i, β i = M i i * b i := by
    intro i
    obtain ⟨h0, h1⟩ := diag hn hn2 hG hR hid hoff hGne i
    by_cases hM : M i i = 0
    · rw [h0 hM, hM, zero_mul]
    · have hu := shift_eq_zero_of_power hn2 ha hσ (h1 hM)
      rw [sub_eq_zero, eq_div_iff hM] at hu
      rw [← hu, mul_comm]
  refine ⟨hoff, hβ, ?_⟩
  have hσ0 : 0 < σ.natDegree := by omega
  have hF := sepPoly_powerIdent hG hR (fun i => (n : ℝ) * M i i) c
  refine eq_zero_of_sepPoly hF (fun l => Set.range fun u => σ.eval (u + b l))
    (fun l => infinite_range_eval hσ0 _) fun A hA => ?_
  choose y hy using hA
  have hz : Sv σ b y = A := funext fun l => hy l
  rw [← hz]
  have h := hid y
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hMv : (M *ᵥ y) i = M i i * y i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [hoff i k (Ne.symm hk), zero_mul])
      (fun h => absurd (mem_univ i) h)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hMv, hβ i]
  simp only [Sv, hσ, derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow, eval_add,
    eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
  push_cast
  ring

end Reading

namespace PolyRead

open PolySplit PolyFrame PolyLine PolyNet Graph Graph.Bi Finset Module Polynomial
open scoped Classical Topology ContDiff Matrix

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- **Lemma `app-bias-lem:E`, second claim, on the network** (the counterpart of `lam_targets`
for `σ = a X^n + c`): at a slow point `y` with a constant frame and the nondegeneracy conditions,
a covector `λ = (β, κ)` annihilating the vertical space `E(0, y)` satisfies `β_i = μ_i b_i` for
numbers `μ_i`, and `n ∑_i μ_i (A_i - c) ∂_{A_i} G(A; ϑ) + ⟨κ, ∇_ϑ G(A; ϑ)⟩ = 0` for all `A`
(equation `app-bias-eq:E`). -/
theorem lam_targets_power (hn2 : 2 ≤ P.natDegree) {a c : ℝ}
    (hP : P = C a * X ^ P.natDegree + C c)
    (y : Yt d wb) (hK : Frm hd hd0 hh P y) (hG : Gne hd P y.2) (lam : Yt d wb →L[ℝ] ℝ)
    (hlam : ∀ η ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y,
      lam η = 0) :
    ∃ μ : Fin (dt d 0) → ℝ, (∀ r : FB d wb, lam (Pi.single r 1, 0) = μ r.1 * bfull y.1 r.1) ∧
      ∀ A, ∑ i, (P.natDegree : ℝ) * μ i * (A i - c) * Gi hd (σP P) y.2 (tin A) i
        + lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh)) = 0 := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  obtain ⟨n, c', Ω, hC⟩ := hK
  have : Nonempty (Fin (dt d 0)) := ⟨⟨0, hd 1⟩⟩
  have : Nonempty (Fin n) := c'.index_nonempty
  obtain ⟨B, hBs, hB⟩ := ConstFrame.exists_symm c' Ω (fun t => good_aux hga hqa y t) hC 0 lam hlam
  have h1 : ∀ v, B v (gN hd hd0 hh (σP P) (v, y)) + lam (qN hd hd0 hh (σP P) (v, y)) = 0 :=
    fun v => by simpa [aux, TwoScale.auxField, Pf, Qf] using hB 1 v
  set b := bfull y.1 with hb
  set M : Matrix (Fin (dt d 0)) (Fin (dt d 0)) ℝ :=
    Matrix.of fun i j => B (Pi.single j 1) (Pi.single i 1) with hM
  set β : Fin (dt d 0) → ℝ := fun i => if hw : wb then lam (Pi.single ⟨i, hw⟩ 1, 0) else 0
    with hβ
  set G : Fin (dt d 0) → (Fin (dt d 0) → ℝ) → ℝ := fun i A => Gi hd (σP P) y.2 (tin A) i with hG'
  set R : (Fin (dt d 0) → ℝ) → ℝ :=
    fun A => lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh))
    with hR
  have hid : Reading.Ident P b β M G R := by
    intro z
    have := h1 z
    rw [gN_eq hd hd0 hh hσ, qN_eq hd hd0 hh hσ, lam_split, bilin_eq] at this
    have hs := sum_FB (fun r => lam (Pi.single r 1, 0)) (fun i => deriv (σP P) (z i + bfull y.1 i)
      * Gi hd (σP P) y.2 (tin fun j => σP P (z j + bfull y.1 j)) i)
    rw [hs] at this
    rw [← this]
    simp only [Polynomial.deriv, hG', hR, hM, hβ, hb]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, add_mul, mul_assoc, mul_assoc]
    rfl
  have hsymm : ∀ i k, M i k = M k i := fun i k => by simp [hM, hBs]
  obtain ⟨-, hβ', hE⟩ := Reading.reading_power rfl hn2
    (fun k => sepPoly_Gi hd P y.2 k)
    (sepPoly_R hd hh P y.2 (lam.comp (ContinuousLinearMap.inr ℝ _ _))) hid hsymm hG.1 hG.2 hP
  refine ⟨fun i => M i i, fun r => ?_, hE⟩
  have := hβ' r.1
  simpa [hβ, hb, r.2] using this

end PolyRead

end ConservationLaws
