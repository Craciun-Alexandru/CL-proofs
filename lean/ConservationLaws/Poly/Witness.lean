/-
Step N5 of the blueprint `polynomial`: a slow point `y* = (β, ϑ*)` with the Krylov condition
and the nondegeneracy conditions of Lemma R, for the network with biases (`exists_witness`).
With the chain tail, `g_i(w, y*) = σ'(w_i + β) a_i K(∑_j a_j σ(w_j + β))`, `a_i = i + 1`, so
`L = D_w g(0, y*) = α diag(a) + c₂ a aᵀ` with `α = σ''(β) K(S₀)` and `e = g(0, y*) = σ'(β) K(S₀) a`.
The Krylov space of `(L, e)` is invariant under `diag(a)` and contains `a`, hence everything
(the `a_i` are distinct and nonzero). The bias `β` is chosen off the zeros of
`σ' σ'' K(s σ)`.
-/
import ConservationLaws.Poly.Read
import ConservationLaws.Poly.Chain
import ConservationLaws.ForMathlib.Krylov

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyWitness

open PolySplit PolyFrame PolyNet PolyRead PolyChain Finset Module Polynomial
open scoped Classical Topology ContDiff

/-! ### The network witness -/

theorem hasDerivAt_poly_line (Q : ℝ[X]) (c β : ℝ) :
    HasDerivAt (fun t : ℝ => Q.eval (t * c + β)) ((derivative Q).eval β * c) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => t * c + β) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).add_const β
  have := (Q.hasDerivAt ((0 : ℝ) * c + β)).comp (0 : ℝ) hlin
  rw [zero_mul, zero_add] at this
  exact this

section witness

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
  (hh : 0 < h) (P : ℝ[X]) (c : ℝ) (β : ℝ) (hw : wb ∨ β = 0)

/-- `a_i = (i + 1) c`. -/
noncomputable def av (i : Fin (dt d 0)) : ℝ := (((i : ℕ) : ℝ) + 1) * c

theorem av_injective (hc : c ≠ 0) : Function.Injective (av (d := d) c) := fun i j e => by
  simp only [av, mul_left_inj' hc, add_left_inj, Nat.cast_inj] at e
  exact Fin.ext e

theorem av_ne_zero (hc : c ≠ 0) (i : Fin (dt d 0)) : av c i ≠ 0 := by
  unfold av; exact mul_ne_zero (by positivity) hc

/-- The witness slow point: all first biases `β`, the chain tail with first row scaled by `c`. -/
noncomputable def ystar : Yt d wb := (fun _ => β, ϑch c)

/-- `S₀ = ∑_j a_j σ(β)`. -/
noncomputable def S0 : ℝ := ∑ j : Fin (dt d 0), av c j * P.eval β

include hw in
theorem gstar_eq (w : Vt d) :
    gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β) = fun i =>
      (derivative P).eval (w i + β) * (av c i * (Kc P h 0).eval (∑ j, av c j * P.eval (w j + β))) := by
  rw [gN_eq hd hd0 hh (Polynomial.differentiable P)]
  funext i
  have hb : ∀ j, bfull (ystar (d := d) (wb := wb) c β).1 j = β := fun j => by
    rcases hw with hw | hw
    · simp [bfull, ystar, hw]
    · by_cases h' : wb
      · simp [bfull, ystar, h']
      · simp [bfull, h', hw]
  simp only [hb, Polynomial.deriv]
  rw [show (ystar (d := d) (wb := wb) c β).2 = ϑch c from rfl, Gi_chain hd c P _ hh i]
  rfl

theorem hasDerivAt_poly_line' (Q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Q.eval (t * x + β)) ((derivative Q).eval β * x) 0 :=
  hasDerivAt_poly_line Q x β

include hw in
theorem hasDerivAt_line (x : Vt d) :
    HasDerivAt (fun t : ℝ => gN (wb := wb) hd hd0 hh (σP P) (t • x, ystar c β))
      (fun i => (derivative (derivative P)).eval β * x i * (av c i * (Kc P h 0).eval (S0 (d := d) P c β))
        + (derivative P).eval β * (av c i * ((derivative (Kc P h 0)).eval (S0 (d := d) P c β)
          * ∑ j, av c j * ((derivative P).eval β * x j)))) 0 := by
  have e : (fun t : ℝ => gN (wb := wb) hd hd0 hh (σP P) (t • x, ystar c β)) = fun t i =>
      (derivative P).eval (t * x i + β) * (av c i * (Kc P h 0).eval
        (∑ j, av c j * P.eval (t * x j + β))) := by
    funext t
    rw [gstar_eq hd hd0 hh P c β hw]
    rfl
  rw [e, hasDerivAt_pi]
  intro i
  have h1 := hasDerivAt_poly_line (derivative P) (x i) β
  have hs : HasDerivAt (fun t : ℝ => ∑ j, av c j * P.eval (t * x j + β))
      (∑ j, av c j * ((derivative P).eval β * x j)) 0 :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_poly_line P (x j) β).const_mul (av c j)
  have hK := ((Kc P h 0).hasDerivAt _).comp (0 : ℝ) hs
  have hm := h1.mul (hK.const_mul (av c i))
  simp only [Function.comp_def, zero_mul, zero_add] at hm
  simp only [S0]
  exact hm

include hw in
theorem fderiv_gstar (x : Vt d) :
    (fderiv ℝ (fun w => gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β)) 0) x
      = (fun i => (derivative (derivative P)).eval β * x i * (av c i * (Kc P h 0).eval (S0 (d := d) P c β))
        + (derivative P).eval β * (av c i * ((derivative (Kc P h 0)).eval (S0 (d := d) P c β)
          * ∑ j, av c j * ((derivative P).eval β * x j)))) := by
  have hdiff : Differentiable ℝ (fun w : Vt d => gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β)) :=
    (((analyticOnNhd_gN (wb := wb) hd hd0 hh P).contDiff (n := 1)).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const _))
  have h0 : HasFDerivAt (fun w : Vt d => gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β))
      (fderiv ℝ (fun w => gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β)) 0) ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (hdiff 0).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hc := h0.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt ((fun w : Vt d => gN (wb := wb) hd hd0 hh (σP P) (w, ystar c β)) ∘
      fun t : ℝ => t • x) _ 0 := hasDerivAt_line hd hd0 hh P c β hw x
  exact hc.unique h2

include hw in
theorem kry_ystar (hc : c ≠ 0) (h1 : (derivative P).eval β ≠ 0)
    (h2 : (derivative (derivative P)).eval β ≠ 0) (hK : (Kc P h 0).eval (S0 (d := d) P c β) ≠ 0) :
    Kry hd hd0 hh P (ystar (d := d) (wb := wb) c β) := by
  have he : gN (wb := wb) hd hd0 hh (σP P) (0, ystar c β)
      = ((derivative P).eval β * (Kc P h 0).eval (S0 (d := d) P c β)) • av c := by
    rw [gstar_eq hd hd0 hh P c β hw]
    funext i
    simp [S0]
    ring
  unfold Kry
  rw [he]
  refine krylov_top (av c) (av_injective c hc) (av_ne_zero c hc) _
    ((derivative (derivative P)).eval β * (Kc P h 0).eval (S0 (d := d) P c β))
    ((derivative P).eval β * (derivative (Kc P h 0)).eval (S0 (d := d) P c β) * (derivative P).eval β)
    _ (mul_ne_zero h2 hK) (mul_ne_zero h1 hK) fun x => ?_
  rw [fderiv_gstar hd hd0 hh P c β hw x]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have : ∑ j, av c j * ((derivative P).eval β * x j)
      = (derivative P).eval β * ∑ j, av c j * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

include hh in
/-- The chain tail satisfies the nondegeneracy conditions of Lemma R. -/
theorem gne_chain (hc : 0 < c) (hn2 : 2 ≤ P.natDegree) : Gne hd P (ϑch (wb := wb) c) := by
  obtain ⟨t, ht⟩ : ∃ t, (Kc P h 0).eval t ≠ 0 := by
    by_contra hc'
    simp only [not_exists, not_not] at hc'
    exact Kc_ne_zero P hn2 h 0 (Polynomial.funext fun t => by simp [hc' t])
  set j0 : Fin (dt d 0) := ⟨0, dt_pos hd 0⟩
  have hS : S c (Pi.single j0 (t / c)) = t := by
    rw [S, Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [j0]
    field_simp
  refine ⟨fun i => ⟨Pi.single j0 (t / c), ?_⟩, fun _ i k _ => ⟨Pi.single j0 (t / c), ?_⟩⟩
  · rw [Gi_chain hd c P _ hh i, hS]
    exact mul_ne_zero (av_ne_zero c hc.ne' i) ht
  · rw [Gi_chain hd c P _ hh i, Gi_chain hd c P _ hh k, hS, ← add_mul]
    exact mul_ne_zero (by positivity) ht

include hd in
/-- The choice of the bias `β`: off the zeros of `σ'`, `σ''` and `K(s σ)`. -/
theorem exists_beta (hn2 : 2 ≤ P.natDegree) :
    ∃ β : ℝ, (derivative P).eval β ≠ 0 ∧ (derivative (derivative P)).eval β ≠ 0 ∧
      (Kc P h 0).eval (S0 (d := d) P 1 β) ≠ 0 := by
  set s : ℝ := ∑ j : Fin (dt d 0), av (d := d) 1 j with hsdef
  have hs : s ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun j _ => by unfold av; positivity) ⟨⟨0, dt_pos hd 0⟩, mem_univ _⟩
  have hS0 : ∀ β, S0 (d := d) P 1 β = (C s * P).eval β := fun β => by
    rw [eval_mul, eval_C, hsdef, Finset.sum_mul]; rfl
  have h1 : derivative P ≠ 0 := derivative_ne_zero.mpr (by omega)
  have h2 : derivative (derivative P) ≠ 0 :=
    derivative_ne_zero.mpr (by rw [natDegree_derivative]; omega)
  have h3 : (Kc P h 0).comp (C s * P) ≠ 0 := by
    intro hc
    rcases comp_eq_zero_iff.mp hc with h4 | ⟨-, h4⟩
    · exact Kc_ne_zero P hn2 h 0 h4
    · have := congrArg natDegree h4
      rw [natDegree_C, natDegree_C_mul hs] at this
      omega
  have hR : derivative P * derivative (derivative P) * (Kc P h 0).comp (C s * P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) h3
  obtain ⟨β, hβ⟩ : ∃ β, (derivative P * derivative (derivative P) *
      (Kc P h 0).comp (C s * P)).eval β ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hR (Polynomial.funext fun t => by simp only [hc t, eval_zero])
  rw [eval_mul, eval_mul, eval_comp] at hβ
  refine ⟨β, fun e => hβ (by rw [e]; ring), fun e => hβ (by rw [e]; ring), fun e => hβ ?_⟩
  rw [← hS0, e, mul_zero]

/-- **Step N5: the witness** (network with biases): some slow point satisfies the Krylov
condition and the nondegeneracy conditions of Lemma R. -/
theorem exists_witness (hwb : wb) (hn2 : 2 ≤ P.natDegree) :
    ∃ y : Yt d wb, Kry hd hd0 hh P y ∧ Gne hd P y.2 := by
  obtain ⟨β, h1, h2, h3⟩ := exists_beta hd P hn2
  exact ⟨ystar 1 β, kry_ystar hd hd0 hh P 1 β (Or.inl hwb) one_ne_zero h1 h2 h3,
    gne_chain hd hh P 1 one_pos hn2⟩

end witness

end PolyWitness

end ConservationLaws
