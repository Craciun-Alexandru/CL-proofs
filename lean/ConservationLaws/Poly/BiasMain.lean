/-
Theorem `app-bias-thm` (Appendix E, networks with biases), the case `c ≠ 0`:
`σ(z) = a (z - z₀)^n + c` with `a ≠ 0`, `c ≠ 0`, `n ≥ 2` has full Lie rank at some parameter of
every layered architecture `(1, d_1, …, d_{h-1}, 1)` with biases, `h ≥ 2`, by the route of
Section `app-bias-sec`:

* `exists_vert_of_Sa`: if the fields `app-bias-eq:s` of the scalar sub-network
  `F' = (1, d_2, …, d_h, 1)` have full rank at some point, then the fields `app-bias-eq:Y` of the
  network `(1, d_1, …, d_h, 1)` have values in `E_F` on an open set of Krylov points and generate
  everything at some point of it (claim `app-bias-eq:claim`);
* `exists_lieEval_Sa_eq_top_of_depth`: by induction on the depth, the fields
  `app-bias-eq:s` have full rank at some point (base: one layer of weights; step:
  `exists_lieEval_Sa_eq_top`);
* `fullRankScalar_shiftedPower`: with `app-bias-eq:lower` the network has full rank;
* `AnalyticStatement.polyShiftedPowerBiased_unified`: the shift `z ↦ z - z₀` is absorbed by the
  biases.
-/
import ConservationLaws.Poly.BiasInd
import ConservationLaws.Poly.Class
import ConservationLaws.BiasCount

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section vert

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (hwb : wb)
  (hdl : d (Fin.last (h + 1)) = 1)

theorem Ss_eq (P : ℝ[X]) (c : ℝ) :
    Ss (wb := wb) hd hh P c = Sa (layered.sc_pos (dt_pos hd)) hh P c := rfl

include hd0 hdl hwb in
/-- **Claim `app-bias-eq:claim`, from the scalar sub-networks** (proof of Theorem `app-bias-thm`).
Let `σ = a X^n + c`. If the fields `app-bias-eq:s` of `F' = (1, d_2, …, d_h, 1)` have full rank
at some point, then there are smooth fields on the slow coordinates `y = (b, ϑ)` of
`F = (1, d_1, …, d_h, 1)` with values in `E_F` on an open set of Krylov points, generating
everything at some point of this set: the fields `app-bias-eq:Y`. -/
theorem exists_vert_of_Sa {a c : ℝ} (ha : a ≠ 0) {n : ℕ} (hn2 : 2 ≤ n)
    (hSa : ∃ q, lieEval (Sa (wb := wb) (layered.sc_pos (dt_pos hd)) hh
      (C a * X ^ n + C c) c) q = ⊤) :
    ∃ Tf : (Fin (dt d 0) → ℝ) → Yt d wb → Yt d wb, (∀ A, ContDiff ℝ ∞ (Tf A)) ∧
      ∃ U : Set (Yt d wb), IsOpen U ∧
        (∀ y ∈ U, Kry hd hd0 hh (C a * X ^ n + C c) y ∧
          ∀ A, Tf A y ∈ EF hd hd0 hh (C a * X ^ n + C c) y) ∧
        ∃ y ∈ U, finrank ℝ (Yt d wb) ≤ lieDim Tf y := by
  set P : ℝ[X] := C a * X ^ n + C c with hPdef
  have hPn : P.natDegree = n := by rw [hPdef, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hn2' : 2 ≤ P.natDegree := hPn ▸ hn2
  have hP : P = C a * X ^ P.natDegree + C c := by rw [hPn]
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  set he' := layered.sc_pos (dt_pos hd)
  -- the fields `Sa` have full rank on a dense open set
  obtain ⟨q₀, hq₀⟩ := hSa
  obtain ⟨g', hg'a, hg'0, hg'le⟩ := exists_analytic_le_lieDim_of_finiteDimensional
    (B := Sa (wb := wb) he' hh P c) (fun x => analyticOnNhd_Sa he' hh P c x) q₀
  have hfull : ∀ s θ', g' (q₀.1, θ') ≠ 0 → lieEval (Sa (wb := wb) he' hh P c) (s, θ') = ⊤ := by
    intro s θ' hne
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have h1 := hg'le _ hne
    have h2 := lieDim_Sa_fst (wb := wb) he' hh P c s q₀.1 θ'
    unfold lieDim at h1 h2
    rw [hq₀, finrank_top] at h1
    rw [h2]
    exact h1
  -- the open set of slow points
  set W := {y : Yt d wb | Kry hd hd0 hh P y ∧ Gne hd P y.2} with hW
  have hWo : IsOpen W := (isOpen_krylov hg).inter (isOpen_Gne hd P)
  obtain ⟨yw, hyw⟩ := PolyWitness.exists_witness (wb := wb) hd hd0 hh P hwb hn2'
  set A : Fin (dt d 0) → Set (Yt d wb) := fun i =>
    {y | g' (q₀.1, restrB (emb hd i) y.2) ≠ 0} ∩ {y | y.1 ⟨i, hwb⟩ ≠ 0} with hAdef
  have hA1a : ∀ i, AnalyticOnNhd ℝ (fun y : Yt d wb => g' (q₀.1, restrB (emb hd i) y.2)) univ := by
    intro i y _
    refine (hg'a _ (mem_univ _)).comp ?_
    exact analyticAt_const.prod (((restrBL (G := layered (dt d) wb)
      (G' := layered (dF d) wb) (emb hd i)).analyticAt _).comp analyticAt_snd)
  have hA2a : ∀ i, AnalyticOnNhd ℝ (fun y : Yt d wb => y.1 ⟨i, hwb⟩) univ := fun i y _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FB d wb => ℝ) ⟨i, hwb⟩).analyticAt
      _).comp analyticAt_fst
  have hAo : ∀ i, IsOpen (A i) := fun i =>
    (isOpen_ne_fun (hA1a i).continuous continuous_const).inter
      (isOpen_ne_fun (hA2a i).continuous continuous_const)
  have hAd : ∀ i, Dense (A i) := by
    intro i
    have hs := isSub_emb (wb := wb) hd hh i
    have h1 : Dense {y : Yt d wb | g' (q₀.1, restrB (emb hd i) y.2) ≠ 0} :=
      dense_setOf_ne_zero_of_analytic (hA1a i) (θ₀ := (0, extB (emb hd i) q₀.2))
        (by simpa [restrB_extB hs.inj hs.adj hs.bi] using hg'0)
    have h2 : Dense {y : Yt d wb | y.1 ⟨i, hwb⟩ ≠ 0} :=
      dense_setOf_ne_zero_of_analytic (hA2a i) (θ₀ := (fun _ => 1, 0)) (by simp)
    exact h1.inter_of_isOpen_left h2 (isOpen_ne_fun (hA1a i).continuous continuous_const)
  have hDd : Dense (⋂ i, A i) := dense_iInter_of_isOpen hAo hAd
  obtain ⟨y₂, hy₂W, hy₂A⟩ := hDd.inter_open_nonempty W hWo ⟨yw, hyw⟩
  rw [Set.mem_iInter] at hy₂A
  have hy₂b : ∀ i : Fin (dt d 0), y₂.1 ⟨i, hwb⟩ ≠ 0 := fun i => (hy₂A i).2
  choose ψ hψ δ hδ hψeq using fun i => exists_contDiff_eq_inv (hy₂b i)
  set U := W ∩ (⋂ i, A i) ∩ {y : Yt d wb | ∀ i, |y.1 ⟨i, hwb⟩ - y₂.1 ⟨i, hwb⟩| < δ i} with hU
  have hUo : IsOpen U := by
    refine (hWo.inter (isOpen_iInter_of_finite hAo)).inter ?_
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
    exact (continuous_abs.comp (((continuous_apply _).comp continuous_fst).sub continuous_const))
  have hψU : ∀ y ∈ U, ∀ i, ψ i (y.1 ⟨i, hwb⟩) * y.1 ⟨i, hwb⟩ = 1 := by
    rintro y ⟨⟨-, hyA⟩, hδy⟩ i
    rw [Set.mem_iInter] at hyA
    rw [hψeq i _ (hδy i), inv_mul_cancel₀ (hyA i).2]
  refine ⟨Yf (wb := wb) hd hh P c ψ, contDiff_Yf hd hh P hwb c hψ, U, hUo, ?_, y₂, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨⟨hK, hG⟩, -⟩, -⟩ := id hy
    exact ⟨hK, fun A => Yf_mem_EF hd hh P hwb hd0 hn2' hP y (frm_of_kry hd hd0 hh P y hK) hG
      (hψU y hy) A⟩
  · exact ⟨⟨hy₂W, Set.mem_iInter.mpr hy₂A⟩, fun i => by simpa using hδ i⟩
  · have hy₂U : y₂ ∈ U := ⟨⟨hy₂W, Set.mem_iInter.mpr hy₂A⟩, fun i => by simpa using hδ i⟩
    -- the coordinates `σ`
    have hrel := lieDim_le_of_fderiv_related (contDiff_sCoord (d := d) (wb := wb)
      (P.natDegree : ℝ) c) hUo (B := Yf (wb := wb) hd hh P c ψ) (B' := Ys (wb := wb) hd hh P c)
      (contDiff_Yf hd hh P hwb c hψ) (contDiff_Ys hd hh P c)
      (fun A y hy => fderiv_sCoord_Yf hd hh P hwb c y (hψU y hy) A) hy₂U
    -- covering by the sub-networks
    have htop : lieEval (Ys (wb := wb) hd hh P c) (sCoord (P.natDegree : ℝ) c y₂) = ⊤ := by
      refine eq_top_of_extI hd hh hwb hdl _ fun i q' => ?_
      have hret := map_lieEval_le_of_retract (extI hd hwb i) (projI hd hwb i)
        (projI_extI hd hh hwb i) (contDiff_Ys hd hh P c) (contDiff_Ss hd hh P c)
        (fun x => ⟨Pi.single i x, fun θ => Ys_single hd hh P hwb c i x θ⟩)
        (sCoord (P.natDegree : ℝ) c y₂)
      have hS : lieEval (Ss (wb := wb) hd hh P c)
          (projI hd hwb i (sCoord (P.natDegree : ℝ) c y₂)) = ⊤ := by
        rw [Ss_eq, projI_apply]
        exact hfull _ _ (hy₂A i).1
      rw [hS] at hret
      exact hret (Submodule.mem_map_of_mem Submodule.mem_top)
    have : lieDim (Ys (wb := wb) hd hh P c) (sCoord (P.natDegree : ℝ) c y₂)
        = finrank ℝ (Yt d wb) := by
      unfold lieDim; rw [htop, finrank_top]
    omega

end vert

/-! ### The induction on the depth -/

variable {a c : ℝ} {n : ℕ}

/-- **The fields `app-bias-eq:s` have full rank** at some point, for every scalar network with
biases `(1, d_1, …, d_{k-1}, 1)`, `k ≥ 1`, and `σ = a X^n + c`, `a ≠ 0`, `c ≠ 0`, `n ≥ 2`. -/
theorem exists_lieEval_Sa_eq_top_of_depth (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) {wb : Prop}
    (hwb : wb) :
    ∀ k : ℕ, 1 ≤ k → ∀ (e : Fin (k + 1) → ℕ) (he : ∀ ℓ, 0 < e ℓ) (hk : 0 < k), e 0 = 1 →
      e (Fin.last k) = 1 → ∃ q, lieEval (Sa (wb := wb) he hk (C a * X ^ n + C c) c) q = ⊤ := by
  set P : ℝ[X] := C a * X ^ n + C c with hPdef
  have hPn : P.natDegree = n := by rw [hPdef, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hn : P.natDegree ≠ 0 := by omega
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro e he hk he0 hel
    exact ⟨0, lieEval_Sa_eq_top_one he P hwb he0 hel hc hn 0⟩
  | succ k hk1 ih =>
    intro e he hk' he0 hel
    obtain ⟨h, rfl⟩ : ∃ h, k = h + 1 := ⟨k - 1, by omega⟩
    have hh : 0 < h + 1 := Nat.succ_pos h
    have hdl : e (Fin.last (h + 1 + 1)) = 1 := hel
    have hS := ih (dF e) (layered.sc_pos (dt_pos he)) hh (layered.sc_zero _) (layered.sc_last _)
    obtain ⟨Tf, hT, U, hU, hgood, y, hyU, hy⟩ :=
      exists_vert_of_Sa (wb := wb) he he0 hh hwb hdl ha hn2 hS
    obtain ⟨θ, hθ⟩ := exists_lieEval_Sa_eq_top he he0 hh P hdl hwb hc hn hT hU hgood ⟨y, hyU, hy⟩
    exact ⟨_, hθ⟩

/-- **Theorem `app-bias-thm`, the case `c ≠ 0`, for `σ = a z^n + c`**: full rank at some
parameter of every layered architecture `(1, d_1, …, d_{h-1}, 1)` with biases, `h ≥ 2`. -/
theorem fullRankScalar_shiftedPower (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) :
    AnalyticStatement.FullRankScalar True fun z => a * z ^ n + c := by
  intro H d hH hd hd0 hdl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 + 1 := ⟨H - 2, by omega⟩
  set P : ℝ[X] := C a * X ^ n + C c with hPdef
  have hPn : P.natDegree = n := by rw [hPdef, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hh : 0 < h + 1 := Nat.succ_pos h
  have hS := exists_lieEval_Sa_eq_top_of_depth ha hc hn2 trivial (h + 1) (by omega) (dF d)
    (layered.sc_pos (dt_pos hd)) hh (layered.sc_zero _) (layered.sc_last _)
  obtain ⟨Tf, hT, U, hU, hgood, y, hyU, hy⟩ :=
    exists_vert_of_Sa (wb := True) hd hd0 hh trivial hdl ha hn2 hS
  obtain ⟨θ, hθ⟩ := exists_le_lieRank_of_vert hd hd0 hh P hdl hT hU
    (fun y hy => ⟨frm_of_kry hd hd0 hh P y (hgood y hy).1, (hgood y hy).2⟩) ⟨y, hyU, hy⟩
  refine ⟨θ, le_antisymm (Submodule.finrank_le _) ?_⟩
  have e1 := finrank_param_eq (wb := True) hd hd0
  have eσ : (fun z : ℝ => a * z ^ n + c) = σP P := by
    funext z; simp [hPdef, σP]
  rw [eσ]
  have eV : finrank ℝ (Vt d) = finrank ℝ (Fin (dt d 0) → ℝ) := rfl
  omega

end PolyBias

namespace AnalyticStatement

open PolyNet Polynomial

/-- **Theorem `app-bias-thm`, the case `c ≠ 0`** (statement `polyShiftedPowerBiased`), by the
route of Section `app-bias-sec`: the fields `app-bias-eq:Y`, the coordinates `σ_i`, the
reduction to the scalar sub-networks, and Lemma `app-bias-lem:freeze` (c) for the augmented
fields `app-bias-eq:s`, by induction on the depth. -/
theorem polyShiftedPowerBiased_unified : polyShiftedPowerBiased := by
  intro a z₀ c n ha hc hn2 h d h2 hd hd0 hdl
  obtain ⟨θ₀, hθ₀⟩ := PolyBias.fullRankScalar_shiftedPower ha hc hn2 h d h2 hd hd0 hdl
  refine ⟨θ₀ - (layered d True).shiftVec z₀, ?_⟩
  have hb : ∀ v, (layered d True).IsHidden v → (layered d True).biased v := fun v hv =>
    ⟨trivial, hv.1⟩
  have := Graph.lieRank_shift (σ₀ := PolyRead.σP (C a * X ^ n + C c))
    (analyticOnNhd_poly (C a * X ^ n + C c)) z₀ hb (θ₀ - (layered d True).shiftVec z₀)
  rw [sub_add_cancel] at this
  have eσ : PolyRead.σP (C a * X ^ n + C c) = fun z => a * z ^ n + c := by
    funext z; simp [PolyRead.σP]
  rw [eσ, hθ₀] at this
  rw [← this]

end AnalyticStatement

end ConservationLaws
