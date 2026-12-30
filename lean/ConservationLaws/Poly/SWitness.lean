/-
Step N5 of the blueprint `polynomial` with the frame of degree `s = n + 2`
(`Poly/SFrame.lean`), at the bias `β = 0`: the witness of P2 for every `σ'(0) ≠ 0`.

Let `s = n + 2 ≥ 2` be the least degree `≥ 2` with `σ_s ≠ 0`. At the chain point
`y* = (0, ϑch c)`, `g_i(w) = σ'(w_i) a_i K(∑ a_j σ(w_j))`, and the coefficient of `t^s` of
`t g(t w, y*)` is `c_s(w)_i = λ_i w_i^{s-1} + μ_i (a·w)^{s-1}` with
`λ_i = a_i s σ_s K(S₀)` (`cs_ystar`). Hence `f = (D_e)^n c_s` is
`f(v)_i = C λ_i e_i^n v_i + C μ_i (a·e)^n (a·v)` (`iterate_dirD_fam`), with `e = σ'(0) K(S₀) a`,
i.e. `f = α diag(a^{s-1}) + a ℓᵀ`, `α ≠ 0`, and the Krylov space of `(f, e)` is everything
(`kry_s`). This gives `GoodOpen wb P` (`goodOpen_s`) and P2 (`sFrameUnbiased_holds`).
-/
import ConservationLaws.Poly.Class
import ConservationLaws.Poly.SFrame
import ConservationLaws.ForMathlib.PolyCoeff
import ConservationLaws.ForMathlib.Krylov

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolySWitness

open PolySplit PolyFrame PolyNet PolyRead PolyChain PolyWitness PolyUnbiased PolySFrame Finset
  Module Polynomial
open scoped Classical Topology ContDiff

/-! ### Enlarging the degree bound -/

theorem hPoly_mono {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : (Fin m → ℝ) × Y → (Fin m → ℝ)} {q : (Fin m → ℝ) × Y → Y} {N N' : ℕ}
    (h : HPoly g q N) (hle : N ≤ N') : HPoly g q N' := by
  intro v y
  obtain ⟨c, hc⟩ := h v y
  set c' : ℕ → (Fin m → ℝ) × Y := fun k => if hk : k < N + 1 then c ⟨k, hk⟩ else 0
  refine ⟨fun k => c' k, fun t => ?_⟩
  rw [hc]
  have e1 : ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k = ∑ k ∈ range (N + 1), t ^ k • c' k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => t ^ k • c' k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c', dif_pos k.2]
  rw [e1, Fin.sum_univ_eq_sum_range (fun k => t ^ k • c' k)]
  refine Finset.sum_subset (range_subset_range.mpr (by omega)) fun k hk hk' => ?_
  simp only [mem_range] at hk'
  simp only [c', dif_neg hk', smul_zero]

/-! ### The family `λ_i w_i^k + μ_i (a·w)^k` -/

section fam

variable {m : ℕ}

/-- `w ↦ (λ_i w_i^k + μ_i (a·w)^k)_i`. -/
noncomputable def fam (a lam mu : Fin m → ℝ) (k : ℕ) (w : Fin m → ℝ) : Fin m → ℝ :=
  fun i => lam i * w i ^ k + mu i * (∑ j, a j * w j) ^ k

theorem dirD_fam (a lam mu e : Fin m → ℝ) (k : ℕ) :
    dirD e (fam a lam mu (k + 1)) = fam a (fun i => lam i * ((k : ℝ) + 1) * e i)
      (fun i => mu i * ((k : ℝ) + 1) * ∑ j, a j * e j) k := by
  funext v
  have hS : HasFDerivAt (fun w : Fin m → ℝ => ∑ j, a j * w j)
      (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) v := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (x := v)
      (A := fun j (w : Fin m → ℝ) => a j * w j)
      (A' := fun j => a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)
      fun j _ => (hasFDerivAt_apply j v).const_mul (a j)
    exact this
  have h : ∀ i, HasFDerivAt (fun w : Fin m → ℝ => lam i * w i ^ (k + 1)
      + mu i * (∑ j, a j * w j) ^ (k + 1)) _ v := fun i =>
    (((hasFDerivAt_apply i v).pow (k + 1)).const_mul (lam i)).add
      ((hS.pow (k + 1)).const_mul (mu i))
  have hf := hasFDerivAt_pi.2 h
  simp only [dirD]
  rw [show fam a lam mu (k + 1) = fun w i => lam i * w i ^ (k + 1)
      + mu i * (∑ j, a j * w j) ^ (k + 1) from rfl, hf.fderiv]
  funext i
  simp [fam]
  ring

theorem iterate_dirD_fam (a e : Fin m → ℝ) (k : ℕ) :
    ∀ (j : ℕ) (lam mu : Fin m → ℝ), ∃ C : ℝ, C ≠ 0 ∧
      (dirD e)^[j] (fam a lam mu (k + 1 + j)) = fam a (fun i => C * lam i * e i ^ j)
        (fun i => C * mu i * (∑ l, a l * e l) ^ j) (k + 1) := by
  intro j
  induction j with
  | zero => intro lam mu; exact ⟨1, one_ne_zero, by simp⟩
  | succ j ih =>
    intro lam mu
    obtain ⟨C, hC, hj⟩ := ih (fun i => lam i * (((k + 1 + j : ℕ) : ℝ) + 1) * e i)
      (fun i => mu i * (((k + 1 + j : ℕ) : ℝ) + 1) * ∑ l, a l * e l)
    refine ⟨C * (((k + 1 + j : ℕ) : ℝ) + 1), mul_ne_zero hC (by positivity), ?_⟩
    rw [Function.iterate_succ_apply, show k + 1 + (j + 1) = (k + 1 + j) + 1 by omega,
      dirD_fam, hj]
    congr 1
    · funext i; ring
    · funext i; ring

end fam

/-! ### The witness -/

section witness

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
  (hh : 0 < h) (P : ℝ[X])

/-- `G(w) = ∑_j a_j σ(w_j X)` as a polynomial in `t`. -/
noncomputable def Gpoly (c : ℝ) (w : Vt d) : ℝ[X] :=
  ∑ j, C (av c j) * P.comp (C (w j) * X)

theorem Gpoly_coeff (c : ℝ) (w : Vt d) (k : ℕ) :
    (Gpoly (d := d) P c w).coeff k = ∑ j, av c j * (w j ^ k * P.coeff k) := by
  simp only [Gpoly, finsetSum_coeff, coeff_C_mul, coeff_comp_C_mul_X]

/-- **The coefficient field `c_{n+2}` at the chain point** (bias `0`). -/
theorem cs_ystar (c : ℝ) (n : ℕ) {N : ℕ} (hN : n + 2 ≤ N)
    (hpoly : HPoly (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) N)
    (hP : ∀ k, 2 ≤ k → k < n + 2 → P.coeff k = 0) (w : Vt d) :
    cs (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) N n hN (ystar c 0) w
      = fam (av c) (fun i => av c i * (P.coeff (n + 2) * ((n + 1 : ℕ) + 1)
          * (Kc P h 0).eval (∑ j, av (d := d) c j * P.coeff 0)))
        (fun i => av c i * (P.coeff 1 * ((hasseDeriv (n + 1) (Kc P h 0)).eval
          (∑ j, av (d := d) c j * P.coeff 0) * P.coeff 1 ^ (n + 1)))) (n + 1) w := by
  obtain ⟨cc, hc⟩ := hpoly w (ystar c 0)
  have hCf := Cf_apply hc 0 ⟨n + 2, by omega⟩
  funext i
  simp only [cs]
  rw [hCf]
  -- the fast component `i` as a polynomial in `t`
  set Q : ℝ[X] := X * (C (av c i) * ((derivative P).comp (C (w i) * X)
    * (Kc P h 0).comp (Gpoly (d := d) P c w))) with hQ
  set R : ℝ[X] := ∑ k : Fin (N + 1), C ((cc k).1 i) * X ^ (k : ℕ) with hR
  have hQR : Q = R := by
    refine Polynomial.funext fun t => ?_
    have e := congrArg (fun z : Vt d × Yt d wb => z.1 i) (hc t)
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Finset.sum_apply] at e
    rw [gstar_eq hd hd0 hh P c 0 (Or.inr rfl)] at e
    simp only [Pi.smul_apply, smul_eq_mul, add_zero] at e
    simp only [hQ, hR, eval_mul, eval_X, eval_C, eval_comp, eval_finsetSum, eval_pow, Gpoly]
    have hc' : ∀ j, w j * t = t * w j := fun j => mul_comm _ _
    simp only [hc']
    rw [show (∑ k : Fin (N + 1), (cc k).1 i * t ^ (k : ℕ)) = ∑ k : Fin (N + 1), t ^ (k : ℕ) * (cc k).1 i
      from Finset.sum_congr rfl fun _ _ => mul_comm _ _, ← e]
    ring
  have hRc : R.coeff (n + 2) = (cc ⟨n + 2, by omega⟩).1 i := by
    rw [hR, finsetSum_coeff, Finset.sum_eq_single ⟨n + 2, by omega⟩]
    · simp
    · intro k _ hk
      rw [coeff_C_mul_X_pow, if_neg]
      intro e; exact hk (Fin.ext e.symm)
    · simp
  rw [← hRc, ← hQR, hQ, coeff_X_mul, coeff_C_mul,
    coeff_derivative_comp_mul_comp P (Kc P h 0) (Gpoly (d := d) P c w) n (w i) hP
      (fun k hk1 hk2 => by rw [Gpoly_coeff]; simp [hP k hk1 hk2])]
  simp only [Gpoly_coeff, pow_zero, one_mul, pow_one, fam]
  have e1 : ∑ j, av c j * (w j * P.coeff 1) = P.coeff 1 * ∑ j, av c j * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, mul_pow]
  ring

theorem e_ystar (c : ℝ) :
    gN (wb := wb) hd hd0 hh (σP P) (0, ystar c 0)
      = ((derivative P).eval 0 * (Kc P h 0).eval (∑ j, av (d := d) c j * P.coeff 0)) • av c := by
  rw [gstar_eq hd hd0 hh P c 0 (Or.inr rfl)]
  funext i
  simp [coeff_zero_eq_eval_zero]
  ring

/-- **The Krylov condition of degree `n + 2` at the chain point.** -/
theorem kry_s (c : ℝ) (hc : 0 < c) (n : ℕ) {N : ℕ} (hN : n + 2 ≤ N)
    (hpoly : HPoly (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) N)
    (hP : ∀ k, 2 ≤ k → k < n + 2 → P.coeff k = 0) (hps : P.coeff (n + 2) ≠ 0)
    (h1 : (derivative P).eval 0 ≠ 0)
    (hK : (Kc P h 0).eval (∑ j, av (d := d) c j * P.coeff 0) ≠ 0) :
    Submodule.span ℝ (Set.range (kvec (fs (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P))
      N n hN (ystar c 0)) (gN (wb := wb) hd hd0 hh (σP P) (0, ystar c 0)))) = ⊤ := by
  set a := av (d := d) c with ha
  set K0 := (Kc P h 0).eval (∑ j, av (d := d) c j * P.coeff 0) with hK0
  set κ := (derivative P).eval 0 * K0 with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero h1 hK
  have he := e_ystar hd hd0 hh P c (wb := wb)
  rw [← hK0, ← hκ] at he
  set e := gN (wb := wb) hd hd0 hh (σP P) (0, ystar c 0) with hedef
  set lam : Fin (dt d 0) → ℝ := fun i => a i * (P.coeff (n + 2) * ((n + 1 : ℕ) + 1) * K0)
  set mu : Fin (dt d 0) → ℝ := fun i => a i * (P.coeff 1 * ((hasseDeriv (n + 1) (Kc P h 0)).eval
    (∑ j, av (d := d) c j * P.coeff 0) * P.coeff 1 ^ (n + 1)))
  have hcs : cs (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) N n hN (ystar c 0)
      = fam a lam mu (0 + 1 + n) := by
    funext w
    rw [cs_ystar hd hd0 hh P c n hN hpoly hP w, show 0 + 1 + n = n + 1 by omega]
  obtain ⟨C0, hC0, hit⟩ := iterate_dirD_fam a e 0 n lam mu
  set f := fs (gN (wb := wb) hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) N n hN (ystar c 0) with hfdef
  have hf : f = fam a (fun i => C0 * lam i * e i ^ n)
      (fun i => C0 * mu i * (∑ l, a l * e l) ^ n) 1 := by
    rw [hfdef, fs, hcs, ← hedef, hit]
  set b : Fin (dt d 0) → ℝ := fun i => a i ^ (n + 1) with hb
  set α := C0 * (P.coeff (n + 2) * ((n + 1 : ℕ) + 1) * K0) * κ ^ n with hα
  have hα0 : α ≠ 0 := mul_ne_zero (mul_ne_zero hC0 (mul_ne_zero (mul_ne_zero hps (by positivity))
    hK)) (pow_ne_zero _ hκ0)
  have key : ∀ w, f w = α • (b * w) + (C0 * (P.coeff 1 * ((hasseDeriv (n + 1) (Kc P h 0)).eval
      (∑ j, av (d := d) c j * P.coeff 0) * P.coeff 1 ^ (n + 1))) * (∑ l, a l * e l) ^ n
        * ∑ j, a j * w j) • a := by
    intro w
    rw [hf]
    funext i
    simp only [fam, he, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, pow_one, hb, hα,
      lam, mu]
    rw [mul_pow]
    ring
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y => by
    rw [hf]
    funext i
    simp only [fam, pow_one, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x := fun r x => by
    rw [hf]
    funext i
    simp only [fam, pow_one, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ j, a j * (r * x j) = r * ∑ j, a j * x j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  set W := Submodule.span ℝ (Set.range (kvec f e)) with hW
  have hfW : ∀ w ∈ W, f w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have : f (kvec f e j) = -kvec f e (j + 1) := by rw [kvec, neg_neg]
      rw [this]
      exact W.neg_mem (Submodule.subset_span ⟨j + 1, rfl⟩)
    | zero =>
      have : f 0 = 0 := by
        have := hsmul 0 0
        rwa [zero_smul, zero_smul] at this
      rw [this]; exact W.zero_mem
    | add x y _ _ hx hy => rw [hadd]; exact W.add_mem hx hy
    | smul r x _ hx => rw [hsmul]; exact W.smul_mem r hx
  have heW : e ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have haW : a ∈ W := by
    have := W.smul_mem κ⁻¹ heW
    rwa [he, smul_smul, inv_mul_cancel₀ hκ0, one_smul] at this
  have hbinj : Function.Injective b := fun i j hij => by
    have hai : 0 ≤ a i := by simp only [ha, av]; positivity
    have haj : 0 ≤ a j := by simp only [ha, av]; positivity
    exact av_injective c hc.ne' ((pow_left_inj₀ hai haj (by omega)).mp hij)
  refine eq_top_of_diag_invariant' b a hbinj (av_ne_zero c hc.ne') W haW fun w hw => ?_
  have e2 : b * w = α⁻¹ • (f w - (C0 * (P.coeff 1 * ((hasseDeriv (n + 1) (Kc P h 0)).eval
      (∑ j, av (d := d) c j * P.coeff 0) * P.coeff 1 ^ (n + 1))) * (∑ l, a l * e l) ^ n
        * ∑ j, a j * w j) • a) := by
    rw [key, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hα0, one_smul]
  rw [e2]
  exact W.smul_mem _ (W.sub_mem (hfW w hw) (W.smul_mem _ haW))

/-- **The good slow points for `σ'(0) ≠ 0`, without biases** (blueprint Steps N2 and N5 with
the first nonlinear degree `s = n + 2`). -/
theorem goodOpen_s (n : ℕ) (hn2 : 2 ≤ P.natDegree) (hP : ∀ k, 2 ≤ k → k < n + 2 → P.coeff k = 0)
    (hps : P.coeff (n + 2) ≠ 0) (h1 : (derivative P).eval 0 ≠ 0) : GoodOpen wb P := by
  intro h d hd hd0 hh
  obtain ⟨N, -, hpoly⟩ := hpoly_net (wb := wb) hd hd0 hh P
  have hpoly' := hPoly_mono hpoly (N' := N + (n + 2)) (by omega)
  have hN : n + 2 ≤ N + (n + 2) := by omega
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  obtain ⟨c, hc, hK⟩ := exists_scale (h := h) (d := d) hd P hn2 h1
  have hK' : (Kc P h 0).eval (∑ j, av (d := d) c j * P.coeff 0) ≠ 0 := by
    simpa [S0, coeff_zero_eq_eval_zero] using hK
  refine ⟨{y | Submodule.span ℝ (Set.range (kvec (fs (gN (wb := wb) hd hd0 hh (σP P))
      (qN hd hd0 hh (σP P)) (N + (n + 2)) n hN y) (gN (wb := wb) hd hd0 hh (σP P) (0, y)))) = ⊤}
      ∩ {y | Gne hd P y.2},
    (isOpen_kvec hga.contDiff hqa.contDiff hpoly' n hN).inter (PolyStep.isOpen_Gne hd P),
    ⟨ystar c 0, kry_s hd hd0 hh P c hc n hN hpoly' hP hps h1 hK', gne_chain hd hh P c hc hn2⟩,
    fun y hy => ⟨exists_frame_s hga.contDiff hqa.contDiff hpoly' n hN y hy.1, hy.2⟩⟩

end witness

/-- **The frame for `s ≥ 3` without biases** (paper: Section `an-fast`, "Bracketing with
`∇F_s` a total of `s − 2` times by `e` gives a symmetric linear field `Lv`"). In fact the
argument works for every `s ≥ 2`. -/
theorem sFrameUnbiased_holds : SFrameUnbiased := by
  intro P hn2 h1 h2
  have hex : ∃ n, P.coeff (n + 2) ≠ 0 := ⟨P.natDegree - 2, by
    rw [show P.natDegree - 2 + 2 = P.natDegree by omega]
    exact leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hn2)⟩
  refine goodOpen_s P (Nat.find hex) hn2 (fun k hk1 hk2 => ?_) (Nat.find_spec hex) h1
  have := Nat.find_min hex (m := k - 2) (by omega)
  rw [show k - 2 + 2 = k by omega] at this
  exact not_not.mp this

end PolySWitness

namespace AnalyticStatement

open Polynomial

/-- **P2** (paper: Section `an-fast`, the polynomial case of the main theorem `an-main` without
biases): every real polynomial of degree `≥ 2` with `σ'(0) ≠ 0` has full Lie rank at some
parameter of every scalar architecture without biases. -/
theorem polyNondegUnbiased_holds : polyNondegUnbiased :=
  polyNondegUnbiased_of_sFrame PolySWitness.sFrameUnbiased_holds

/-- Two distinct positive powers, with P2 proved: only the flat case `σ'(0) = 0` remains. -/
theorem polyTwoPowers_of_flat'' (hf : polyTwoPowersFlat) : polyTwoPowers :=
  polyTwoPowers_of_flat polyNondegUnbiased_holds hf

/-- **Theorem `an-main` without biases**, with P2 proved. -/
theorem withoutBiases_of_mobius_flat'' (hf : polyTwoPowersFlat) (h1 : onePower)
    (hM : algRadMobiusUnbiased) (hN : algRadNormalForm) : withoutBiases :=
  withoutBiases_of_mobius (polyTwoPowers_of_flat'' hf) h1 hM hN

end AnalyticStatement

end ConservationLaws
