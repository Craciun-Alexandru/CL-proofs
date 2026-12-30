/-
**MIX for a bias-free tail, from the lift statement L-mix(H)** (blueprint `polynomial-heavy` §4.3).

For `F = tailPoly` of a bias-free tail `H` (`layered (dt d) False`) and `σ = a z^n + c`:

* `fieldForm_mix`: the frozen fields `gM F`, `qM F ds` have the form of `PipelineExc.FieldForm`
  with the tail functions `G_i = ∂_{A_i} H` (`GiT`) and `∇_ϑ H` (`gradT`), multipliers `(1, ds)`;
* `kry_mix`: the Krylov condition at the witness `(D, ϑ) = (β 1, ϑch 1)` (transported from the
  network with biases, `kry_ystar`), hence the constant frame (Step N2);
* the vertical space contains the lifted tail gradients
  `T_A = ((n ds (A_i − c) H_i(A)/D_i)_i, ∇_ϑ H(A))` (`PipelineExc.lifted_mem_vertSp`, with R-exc);
* **the coordinates `τ`** (`tauM`): `τ_i = D_i² / (2 n ds) − ½ ‖W_{:,i}‖²`; then `T_A` is the
  pullback of the translation lift `T̃_A = (∇_ϑ H(A), −c (H_i(A))_i)` (`HeavyA2.liftF`) by the
  local diffeomorphism `(D, ϑ) ↦ (ϑ, τ)` (`pullback_liftF_mix`), because
  `∑_t W_{t,i} ∂_{W_{t,i}} H = A_i H_i` holds without biases (`HeavyA2.sum_weight_gradT`);
* `mix_of_liftFull`: **MIX(k; 1, ds)** from L-mix(H) in the form `HeavyA2.LiftFull` (wb = False,
  `κ = −c`), by `mix_of_targets`.
-/
import ConservationLaws.Heavy.MixAssemble
import ConservationLaws.Heavy.A2Red
import ConservationLaws.Poly.SWitness

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open VectorField MvPolynomial PolySplit PolyFrame PolyNet PolyRead PolyWitness PolyChain Graph Finset Module
  PipelineExc PolyBiasedNet HeavyA2 Filter Set
open scoped Classical Topology ContDiff

noncomputable section

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h)
  (P : Polynomial ℝ) (ds : ℝ)

/-- The slow space `(D, ϑ)` of the MIX network with the bias-free tail. -/
abbrev YT (d : Fin (h + 2) → ℕ) : Type := Ys (dt d 0) (TY d False)

include hh hd0 in
theorem gM_tail (v : Fin (dt d 0) → ℝ) (y : YT d) :
    gM (tailPoly (wb := False) hd P) (v, y) = Jt hd (σP P) y.2 (v + y.1) := by
  funext i
  rw [Jt_eq_eval hd P hh hd0]
  rfl

include hh hd0 in
/-- **The frozen fields of MIX have the form of the pipeline** (multipliers `(1, ds)`). -/
theorem fieldForm_mix : FieldForm P 1 ds (GiT (wb := False) hd P) (gradT hd hh P)
    (gM (tailPoly (wb := False) hd P)) (qM (tailPoly (wb := False) hd P) ds) := by
  constructor
  · intro v y
    rw [gM_tail hd hd0 hh P]
    funext i
    simp only [Jt, Polynomial.deriv, one_mul, GiT, Pi.add_apply]
    rfl
  · intro v y
    have h1 := congrFun (gM_tail hd hd0 hh P v y)
    refine Prod.ext ?_ ?_
    · funext i
      have := h1 i
      simp only [gM] at this
      simp only [qM, this, Jt, Polynomial.deriv, GiT, Pi.add_apply]
      rw [mul_assoc]
      rfl
    · simp only [qM]
      ext l
      exact tailPoly_pderiv_y hd P hh (v + y.1) y.2 l

include hh hd0 in
/-- At the witness slow point the fast frozen field is the one of the network with biases. -/
theorem gM_ystar (β : ℝ) (w : Fin (dt d 0) → ℝ) :
    gM (tailPoly (wb := False) hd P) (w, ((fun _ => β), ϑch (wb := False) 1)) =
      gN (wb := True) hd hd0 hh (σP P) (w, ystar 1 β) := by
  rw [gM_tail hd hd0 hh P, gN_ystar_eq_Jt (wb := False) hd hd0 hh P 1 β (Or.inl trivial)]
  exact congrArg _ (add_comm _ _)

include hh hd0 in
/-- **The Krylov condition at the witness** `(β 1, ϑch 1)`. -/
theorem kry_mix (β : ℝ) (h1 : (Polynomial.derivative P).eval β ≠ 0)
    (h2 : (Polynomial.derivative (Polynomial.derivative P)).eval β ≠ 0)
    (h3 : (Kc P h 0).eval (S0 (d := d) P 1 β) ≠ 0) :
    Submodule.span ℝ (range fun j : ℕ =>
      ((-fderiv ℝ (fun w => gM (tailPoly (wb := False) hd P) (w, ((fun _ => β),
        ϑch (wb := False) 1))) 0) ^ j)
        (gM (tailPoly (wb := False) hd P) (0, ((fun _ => β), ϑch (wb := False) 1)))) = ⊤ := by
  have hK := kry_ystar (wb := True) hd hd0 hh P 1 β (Or.inl trivial) one_ne_zero h1 h2 h3
  unfold Kry at hK
  have hfun : (fun w => gM (tailPoly (wb := False) hd P) (w, ((fun _ => β),
      ϑch (wb := False) 1))) = fun w => gN (wb := True) hd hd0 hh (σP P) (w, ystar 1 β) :=
    funext fun w => gM_ystar hd hd0 hh P β w
  rw [hfun, gM_ystar hd hd0 hh P β 0]
  exact hK

/-! ### The coordinates `τ` -/

/-- `τ_i = D_i² / (2 κ) − ½ ∑_t W_{t,i}²` (`κ = n ds`). -/
def tauM (κ : ℝ) (y : YT d) : Fin (dt d 0) → ℝ := fun i =>
  y.1 i ^ 2 / (2 * κ) - 1 / 2 * ∑ t, weight y.2 ⟨0, i⟩ t ^ 2

/-- The change of coordinates `(D, ϑ) ↦ (ϑ, τ)`. -/
def psiM (κ : ℝ) (y : YT d) : Lsp d False := (y.2, tauM κ y)

/-- The derivative of `psiM`. -/
def dpsiM (κ : ℝ) (y : YT d) : YT d →L[ℝ] Lsp d False :=
  (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.pi fun i =>
    (y.1 i / κ) • ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin (dt d 0) → ℝ) (Th d False)))
    - ∑ t, weight y.2 ⟨0, i⟩ t • ((weightL (G := layered (dt d) False) ⟨0, i⟩ t).comp
      (ContinuousLinearMap.snd ℝ (Fin (dt d 0) → ℝ) (Th d False))))

theorem dpsiM_apply (κ : ℝ) (y δ : YT d) : dpsiM κ y δ = (δ.2, fun i =>
    y.1 i / κ * δ.1 i - ∑ t, weight y.2 ⟨0, i⟩ t * weight δ.2 ⟨0, i⟩ t) := by
  simp [dpsiM]

theorem hasFDerivAt_psiM (κ : ℝ) (y : YT d) : HasFDerivAt (psiM κ) (dpsiM κ y) y := by
  refine hasFDerivAt_snd.prodMk (hasFDerivAt_pi'' fun i => ?_)
  have h1 := (hasFDerivAt_sq_clm ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (Fin (dt d 0) → ℝ) (Th d False))) y).mul_const ((2 * κ)⁻¹)
  have h2 := (HasFDerivAt.sum (u := Finset.univ) fun t _ => hasFDerivAt_sq_clm
    ((weightL (G := layered (dt d) False) ⟨0, i⟩ t).comp
      (ContinuousLinearMap.snd ℝ (Fin (dt d 0) → ℝ) (Th d False))) y).const_mul (1 / 2)
  convert h1.sub h2 using 1
  · funext z; simp [tauM, weightL_apply, div_eq_mul_inv]
  · ext v
    · simp [weightL_apply]; ring
    · simp [weightL_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring

theorem dpsiM_injective {κ : ℝ} (hκ : κ ≠ 0) (y : YT d) (hb : ∀ r, y.1 r ≠ 0) :
    Function.Injective (dpsiM κ y) := by
  refine (injective_iff_map_eq_zero (dpsiM κ y)).2 fun δ hδ => ?_
  rw [dpsiM_apply, Prod.ext_iff] at hδ
  obtain ⟨h1, h2⟩ := hδ
  simp only [Prod.fst_zero] at h1
  refine Prod.ext (funext fun r => ?_) h1
  have := congrFun h2 r
  have hw : ∀ t, weight (0 : Th d False) ⟨0, r⟩ t = 0 := fun t => by simp [weight]
  have key : y.1 r / κ * δ.1 r = 0 := by simpa [h1, hw] using this
  rcases mul_eq_zero.1 key with h | h
  · rcases div_eq_zero_iff.1 h with h | h
    · exact absurd h (hb r)
    · exact absurd h hκ
  · exact h

theorem finrank_YT_Lsp : finrank ℝ (YT d) = finrank ℝ (Lsp d False) := by
  rw [Module.finrank_prod, Module.finrank_prod, add_comm]

/-- The derivative of `psiM` as an isomorphism (all `D_i ≠ 0`). -/
def dpsiMEquiv {κ : ℝ} (hκ : κ ≠ 0) (y : YT d) (hb : ∀ r, y.1 r ≠ 0) :
    YT d ≃L[ℝ] Lsp d False :=
  (LinearMap.linearEquivOfInjective ((dpsiM κ y : YT d →L[ℝ] Lsp d False) :
    YT d →ₗ[ℝ] Lsp d False) (dpsiM_injective hκ y hb)
    (finrank_YT_Lsp (d := d))).toContinuousLinearEquiv

theorem dpsiMEquiv_eq {κ : ℝ} (hκ : κ ≠ 0) (y : YT d) (hb : ∀ r, y.1 r ≠ 0) :
    (dpsiMEquiv hκ y hb : YT d →L[ℝ] Lsp d False) = fderiv ℝ (psiM κ) y := by
  rw [(hasFDerivAt_psiM κ y).fderiv]
  ext v <;> rfl

theorem contDiff_D (r : Fin (dt d 0)) : ContDiff ℝ ∞ fun x : YT d => x.1 r :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (dt d 0) => ℝ) r).comp
    (ContinuousLinearMap.fst ℝ _ (Th d False))).contDiff

theorem contDiff_psiM (κ : ℝ) : ContDiff ℝ ∞ (psiM (d := d) κ) := by
  refine contDiff_snd.prodMk (contDiff_pi.2 fun i => ?_)
  refine (((contDiff_D i).pow 2).div_const _).sub
    (contDiff_const.mul (ContDiff.sum fun t _ => ?_))
  have hw : ContDiff ℝ ∞ fun θ : Th d False => weight θ ⟨0, i⟩ t := by
    rw [weight_eq_weightL]; exact (weightL (G := layered (dt d) False) _ t).contDiff
  exact (hw.comp contDiff_snd).pow 2

variable (n : ℕ) (c : ℝ)

/-- **The lifted tail gradient is the pullback of the translation lift** (`κ = n ds`). -/
theorem pullback_liftF_mix (hκ : (n : ℝ) * ds ≠ 0) (A : Fin (dt d 0) → ℝ) (y : YT d)
    (hb : ∀ r, y.1 r ≠ 0) :
    pullback ℝ (psiM (n * ds)) (liftF hd hh P (-c) A) y =
      liftedTail n c ds (GiT hd P) (gradT hd hh P) A y := by
  rw [pullback_eq_of_fderiv_eq (dpsiMEquiv_eq hκ y hb), ContinuousLinearEquiv.symm_apply_eq]
  show liftF hd hh P (-c) A (psiM (n * ds) y) = dpsiM (n * ds) y _
  rw [dpsiM_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [liftF, psiM, liftedTail]
  rw [sum_weight_gradT hd hh P A y.2 i]
  have hbi := hb i
  have hn : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hκ
  have hds : ds ≠ 0 := right_ne_zero_of_mul hκ
  field_simp
  ring

/-! ### Smooth targets -/

/-- The smooth targets `(∏_r D_r) T_A`. -/
def TgM (A : Fin (dt d 0) → ℝ) (y : YT d) : YT d :=
  (fun r => (n : ℝ) * ds * (A r - c) * GiT hd P r A y.2 *
      ∏ r' ∈ Finset.univ.erase r, y.1 r', (∏ r', y.1 r') • gradT hd hh P A y.2)

theorem contDiff_TgM (A : Fin (dt d 0) → ℝ) : ContDiff ℝ ∞ (TgM hd hh P ds n c A) := by
  refine (contDiff_pi.2 fun r => ?_).prodMk ?_
  · exact (contDiff_const.mul ((contDiff_GiT hd P A _).comp contDiff_snd)).mul
      (contDiff_prod fun r' _ => contDiff_D r')
  · exact (contDiff_prod fun r' _ => contDiff_D r').smul
      ((contDiff_gradT hd hh P A).comp contDiff_snd)

theorem TgM_eq (A : Fin (dt d 0) → ℝ) (y : YT d) (hb : ∀ r, y.1 r ≠ 0) :
    TgM hd hh P ds n c A y =
      (∏ r', y.1 r') • liftedTail n c ds (GiT hd P) (gradT hd hh P) A y := by
  refine Prod.ext (funext fun r => ?_) rfl
  simp only [TgM, liftedTail, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun r' => y.1 r') (Finset.mem_univ r)]
  field_simp [hb r]

theorem isOpen_Dne : IsOpen {y : YT d | ∀ r, y.1 r ≠ 0} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun r => isOpen_ne_fun (contDiff_D r).continuous continuous_const

/-! ### Assembly: MIX from L-mix(H) -/

variable {n c}

include hd0 in
/-- **MIX(k; 1, ds) from L-mix(H)** (blueprint `polynomial-heavy` §4.3; paper: Section `an-bias`,
"Mixed bias pattern"): for `σ = a X^n + c` (`a c ≠ 0`, `n ≥ 2`), a bias-free tail and `ds ≠ 0`,
the statement L-mix(H) for the tail (`LiftFull` with `wb = False`, `κ = −c`) gives full rank of
the AN-fields of `F = tailPoly` with multipliers `(1, ds)` at some real point. -/
theorem mix_of_liftFull {a : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) (hds : ds ≠ 0)
    (hL : LiftFull (wb := False) hd hh (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)
      (-c)) :
    ∃ b₀ : AnVar (Fin (dt d 0)) (TY d False) → ℝ,
      lieDim (fun s : ℝ => polyEval (anField (tailPoly (wb := False) hd
        (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)) 1 ds s)) b₀ =
        Fintype.card (AnVar (Fin (dt d 0)) (TY d False)) := by
  set P : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ n + Polynomial.C c with hP
  have hdeg : P.natDegree = n := by
    rw [hP, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow n a ha]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hκ : (n : ℝ) * ds ≠ 0 := mul_ne_zero hn0 hds
  set F := tailPoly (wb := False) hd P with hF
  have hg : ContDiff ℝ ∞ (gM F) := (analyticOnNhd_gM F).contDiff
  have hq : ContDiff ℝ ∞ (qM F ds) := (analyticOnNhd_qM F ds).contDiff
  have hpoly : HPoly (gM F) (qM F ds) (max 2 (OneNeuron.sdeg F ds 0)) :=
    PolySWitness.hPoly_mono (hpoly_M F ds 0) (le_max_right _ _)
  set U0 : Set (YT d) := {y | Submodule.span ℝ (range fun j : ℕ =>
      ((-fderiv ℝ (fun w => gM F (w, y)) 0) ^ j) (gM F (0, y))) = ⊤ ∧
      Gne hd P y.2 ∧ ∀ r, y.1 r ≠ 0} with hU0
  have hU0o : IsOpen U0 := by
    refine IsOpen.and (isOpen_krylov hg) (IsOpen.and ?_ (isOpen_Dne (d := d)))
    exact (PolyStep.isOpen_Gne (d := d) (wb := False) hd P).preimage
      (continuous_const (y := (0 : FB d False → ℝ)).prodMk continuous_snd)
  obtain ⟨β, hβ0, h1, h2, h3⟩ := PolyBiasedTwo.exists_beta' (d := d) hd P (by omega)
  set ys : YT d := ((fun _ => β), ϑch (wb := False) 1) with hys
  have hy0 : ys ∈ U0 :=
    ⟨kry_mix hd hd0 hh P β h1 h2 h3, gne_chain hd hh P 1 one_pos (by omega), fun r => hβ0⟩
  set V : Set (Th d False) := {ϑ | (ys.1, ϑ) ∈ U0} with hV
  have hVo : IsOpen V := hU0o.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ϑ₁, hϑ₁V, hϑ₁⟩ := hL V hVo ⟨ys.2, hy0⟩
  set Uf : Set (YT d) :=
    {y | finrank ℝ (Lsp d False) ≤ lieDim (liftF (wb := False) hd hh P (-c)) (y.2, 0)} with hUf
  have hUfo : IsOpen Uf :=
    (isOpen_setOf_le_lieDim (fun A => contDiff_liftF hd hh P (-c) A) _).preimage
      (continuous_snd.prodMk continuous_const)
  have hψ2 : ContDiff ℝ 2 (psiM (d := d) ((n : ℝ) * ds)) :=
    contDiff_infty.1 (contDiff_psiM _) 2
  have hfrm : ∀ y ∈ U0, FrmM F ds y := fun y hy =>
    exists_frame hg hq hpoly (le_max_left _ _) y hy.1
  refine mix_of_targets (U := U0 ∩ Uf) (hU0o.inter hUfo) ⟨(ys.1, ϑ₁), hϑ₁V, hϑ₁⟩
    (fun y hy => hfrm y hy.1) (TgM hd hh P ds n c) (fun A => contDiff_TgM hd hh P ds n c A) ?_ ?_
  · intro y hy A
    rw [TgM_eq hd hh P ds n c A y hy.1.2.2]
    exact Submodule.smul_mem _ _ (lifted_mem_vertSp P 1 ds (GiT hd P) (gradT hd hh P)
      (dt_pos hd 0) ha hn2 hP one_ne_zero hds (fieldForm_mix hd hd0 hh P ds)
      (analyticOnNhd_gM F) (analyticOnNhd_qM F ds) y hy.1.2.2 (hfrm y hy.1)
      (fun i => sepPoly_Gi hd P y.2 i) (fun ℓ => sepPoly_R hd hh P y.2 ℓ) hy.1.2.1.1
      (fun hn => hy.1.2.1.2 (hdeg.trans hn)) A)
  · intro y hy
    have hb := hy.1.2.2
    refine le_antisymm (Submodule.finrank_le _) ?_
    have hφ : ContDiffOn ℝ ∞ (fun y : YT d => (∏ r', y.1 r')⁻¹) {y | ∀ r, y.1 r ≠ 0} :=
      (contDiff_prod fun r' _ => contDiff_D r').contDiffOn.inv fun y hy =>
        Finset.prod_ne_zero_iff.2 fun r _ => hy r
    have hC : ∀ A, ∀ y ∈ {y : YT d | ∀ r, y.1 r ≠ 0},
        pullback ℝ (psiM ((n : ℝ) * ds)) (liftF hd hh P (-c) A) y =
          (∏ r', y.1 r')⁻¹ • TgM hd hh P ds n c A y := by
      intro A y hy
      have hp : (∏ r', y.1 r') ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => hy r
      rw [pullback_liftF_mix hd hh P ds n c hκ A y hy, TgM_eq hd hh P ds n c A y hy, smul_smul,
        inv_mul_cancel₀ hp, one_smul]
    calc finrank ℝ (YT d) = finrank ℝ (Lsp d False) := finrank_YT_Lsp
      _ ≤ lieDim (liftF (wb := False) hd hh P (-c)) (y.2, 0) := hy.2
      _ = lieDim (liftF (wb := False) hd hh P (-c)) (psiM ((n : ℝ) * ds) y) :=
          (lieDim_liftF_tau hd hh P (-c) (psiM ((n : ℝ) * ds) y)).symm
      _ = lieDim (fun A => pullback ℝ (psiM ((n : ℝ) * ds)) (liftF hd hh P (-c) A)) y :=
          (lieDim_pullback_eq hψ2 (fun A => contDiff_liftF hd hh P (-c) A)
            (dpsiMEquiv hκ y hb) (dpsiMEquiv_eq hκ y hb)).symm
      _ ≤ lieDim (TgM hd hh P ds n c) y :=
          Submodule.finrank_mono (lieEval_le_of_eq_smul_on
            (fun A => contDiff_TgM hd hh P ds n c A) (isOpen_Dne (d := d)) (fun _ => hφ) hC hb)

end

end Mix

end Heavy

end ConservationLaws
