/-
The lower bound `app-bias-eq:lower` of Section `app-bias-sec` (Appendix E, networks with
biases): smooth fields with values in the vertical space `E_F` give a lower bound for the rank
of the network.

Let `f` be the network `(1, d_1, …, d_{h+1})` with polynomial activation, `m = d_1`, and
`y = (b, ϑ)` the parameters other than the first weights `w`. For a slow point `y` with a
constant frame (`PolyRead.Frm`), `E_F(y)` is the vertical space of Lemma `app-bias-lem:freeze`
(a) at `v = 0` (`EF`). If smooth fields `T_j` on the space of `y` have values in `E_F` on an
open set `U` of such slow points and generate a Lie algebra of dimension at least `k` at a point
of `U`, then `K(θ) ≥ m + k` at some parameter `θ` (`exists_le_lieRank_of_vert`). This is
Lemma `app-bias-lem:freeze` (c) (`TwoScale.eventually_le_lieDim_zField`) together with the
rescaling `w = ε v`, `x = t / ε` of equation `app-bias-eq:fast` (`PolyStep.related`).
-/
import ConservationLaws.Poly.Assemble
import ConservationLaws.Poly.ReadingPower
import ConservationLaws.Lift.Select

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section step

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- The vertical space `E_F(y)` of Lemma `app-bias-lem:freeze` (a), at `v = 0`, for the fields
`app-bias-eq:fast` of the network with activation `P`. -/
noncomputable abbrev EF (y : Yt d wb) : Submodule ℝ (Yt d wb) :=
  TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y

theorem contDiff_gN : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) :=
  (analyticOnNhd_gN (wb := wb) hd hd0 hh P).contDiff

theorem contDiff_qN : ContDiff ℝ ∞ (qN (wb := wb) hd hd0 hh (σP P)) :=
  (analyticOnNhd_qN (wb := wb) hd hd0 hh P).contDiff

/-- On a nonempty open set of slow points with a constant frame there is a point near which
`dim E_F` is constant (a point where the dimension of the frozen Lie algebra is maximal). -/
theorem exists_eventually_finrank_EF {S : Set (Yt d wb)} (hS : IsOpen S) (hne : S.Nonempty)
    (hF : ∀ y ∈ S, Frm hd hd0 hh P y) :
    ∃ y₀ ∈ S, ∀ᶠ y in 𝓝 y₀, finrank ℝ (EF hd hd0 hh P y) = finrank ℝ (EF hd hd0 hh P y₀) := by
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  have hq := contDiff_qN (wb := wb) hd hd0 hh P
  obtain ⟨y₂, hy₂⟩ := hne
  set fdim : Yt d wb → ℕ := fun y => lieDim (TwoScale.auxField
    (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) y) (0, 0)
    with hfdim
  have hfD : ∀ y, fdim y ≤ finrank ℝ (Vt d × Yt d wb) := fun y => Submodule.finrank_le _
  obtain ⟨y₀, hy₀S, hy₀⟩ := Nat.findGreatest_spec (P := fun k => ∃ y ∈ S, fdim y = k)
    (hfD y₂) ⟨y₂, hy₂, rfl⟩
  have hmax : ∀ y ∈ S, fdim y ≤ fdim y₀ := fun y hy => by
    rw [hy₀]; exact Nat.le_findGreatest (hfD y) ⟨y, hy, rfl⟩
  have hW : ∀ k, ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) =>
      TwoScale.auxField (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P)))
        p.1 k p.2 := by
    intro k
    have hl : ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) => (k • p.2.1, p.1) :=
      ((contDiff_fst.comp contDiff_snd).const_smul k).prodMk contDiff_fst
    exact ((hg.comp hl).const_smul k).prodMk (hq.comp hl)
  have hlsc := eventually_lieDim_le hW y₀ (0, 0)
  have hdimf : ∀ y ∈ S, fdim y = finrank ℝ (Vt d) + finrank ℝ (EF hd hd0 hh P y) :=
    fun y hy => finrank_eq_add_of_fst_surj _ (fast_of_Frm hd hd0 hh P y (hF y hy))
  refine ⟨y₀, hy₀S, ?_⟩
  filter_upwards [hlsc, hS.mem_nhds hy₀S] with y h1 h2
  have h3 := hmax y h2
  have e1 := hdimf y h2
  have e2 := hdimf y₀ hy₀S
  simp only [hfdim] at h1 h3 e1 e2
  omega

/-- **The rescaling** `w = ε v`, `x = t / ε` (equation `app-bias-eq:fast`): the rank of the
network at the parameter with first weights `0` and slow coordinates `y₀` is at least the rank
of the two-scale fields `(P_t, ε² Q_t)` at `(0, y₀)`. -/
theorem lieDim_zField_le_lieRank (hdl : d (Fin.last (h + 1)) = 1) (y₀ : Yt d wb) {ε : ℝ}
    (hε0 : ε ≠ 0) :
    lieDim (TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P)))
        (Qf (qN (wb := wb) hd hd0 hh (σP P))) (ε ^ 2)) (0, y₀)
      ≤ ((layered d wb).family (σP P) ∅).lieRank (Φ hd0 (0 : Vt d) y₀) := by
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  have hq := contDiff_qN (wb := wb) hd hd0 hh P
  have hσa := analyticOnNhd_poly P
  have hPc : ∀ t, ContDiff ℝ ∞ (Pf (gN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qf (qN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Qf hq
  set θ := Φ hd0 (0 : Vt d) y₀ with hθ
  have hB : ∀ k, ContDiff ℝ ∞ (((layered d wb).family (σP P) ∅).gens k) := fun k =>
    (layered d wb).contDiff_field hσa k.1 k.2
  set Z := fun k : ((layered d wb).Input → ℝ) × (layered d wb).Output =>
    TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P)))
      (ε ^ 2) (ε * k.1 (inpI hd hd0)) with hZ
  have hB' : ∀ k, ContDiff ℝ ∞ (fun p => (ε⁻¹ ^ 2) • Z k p) := fun k =>
    (TwoScale.contDiff_zField hPc hQc _ _).const_smul _
  have hrel := lieDim_le_of_related (ρε hd0 ε) 0 hB hB'
    (fun k p => related hd hd0 hh P hdl hε0 k p) θ
  have hρθ : ρε hd0 ε θ + 0 = (0, y₀) := by
    rw [add_zero, ρε_apply, hθ, wt_Φ, btY_Φ, tP_Φ hd hd0, smul_zero]
  rw [hρθ, ← Family.lieRank_eq] at hrel
  refine le_trans ?_ hrel
  unfold lieDim
  apply Submodule.finrank_mono
  have hc := lieEval_const_smul (B := Z) (pow_ne_zero 2 (inv_ne_zero hε0)) ((0 : Vt d), y₀)
  have e : (fun k => (ε⁻¹ ^ 2) • Z k) = fun k p => (ε⁻¹ ^ 2) • Z k p := rfl
  rw [e] at hc
  rw [hc]
  refine lieEval_mono (fun t => ?_) _
  have e2 : TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) (ε ^ 2) t = Z (xs (t / ε), outF hd hh) := by
    simp only [hZ, xs]
    rw [mul_div_cancel₀ _ hε0]
  rw [e2]
  exact LieSpan.gen _

/-- **The lower bound `app-bias-eq:lower`** (Section `app-bias-sec`). Let `U` be an open set of
slow points `y = (b, ϑ)` with a constant frame, and let `T_j` be smooth fields on the space of
`y` with values in `E_F(y)` for `y ∈ U`, which generate a Lie algebra of dimension at least `k`
at some point of `U`. Then `K(θ) ≥ d_1 + k` at some parameter `θ`. -/
theorem exists_le_lieRank_of_vert (hdl : d (Fin.last (h + 1)) = 1) {J : Type*}
    {Tf : J → Yt d wb → Yt d wb} (hT : ∀ j, ContDiff ℝ ∞ (Tf j)) {U : Set (Yt d wb)}
    (hU : IsOpen U) (hgood : ∀ y ∈ U, Frm hd hd0 hh P y ∧ ∀ j, Tf j y ∈ EF hd hd0 hh P y)
    {k : ℕ} (hk : ∃ y ∈ U, k ≤ lieDim Tf y) :
    ∃ θ : (layered d wb).Param,
      finrank ℝ (Vt d) + k ≤ ((layered d wb).family (σP P) ∅).lieRank θ := by
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  have hq := contDiff_qN (wb := wb) hd hd0 hh P
  obtain ⟨y₁, hy₁U, hy₁⟩ := hk
  set S := U ∩ {y | k ≤ lieDim Tf y} with hSdef
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hyk⟩
    filter_upwards [hU.mem_nhds hyU, eventually_lieDim_ge hT y] with p hp1 hp2
    exact ⟨hp1, le_trans hyk hp2⟩
  obtain ⟨y₀, hy₀S, hdim⟩ := exists_eventually_finrank_EF hd hd0 hh P hS ⟨y₁, hy₁U, hy₁⟩
    (fun y hy => (hgood y hy.1).1)
  have hTE : ∀ᶠ y in 𝓝 y₀, ∀ j, Tf j y ∈ EF hd hd0 hh P y := by
    filter_upwards [hU.mem_nhds hy₀S.1] with y hy
    exact (hgood y hy).2
  have hPc : ∀ t, ContDiff ℝ ∞ (Pf (gN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qf (qN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Qf hq
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc
    (fast_of_Frm hd hd0 hh P y₀ (hgood y₀ hy₀S.1).1) hdim hT hTE
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hev' := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((hsq.eventually hTS).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε0, hε⟩ := hev'.exists
  have hε0' : ε ≠ 0 := hε0
  have hT2 := hε (pow_ne_zero 2 hε0')
  refine ⟨Φ hd0 (0 : Vt d) y₀, ?_⟩
  have := lieDim_zField_le_lieRank hd hd0 hh P hdl y₀ hε0'
  have hk0 : k ≤ lieDim Tf y₀ := hy₀S.2
  have eV : finrank ℝ (Vt d) = finrank ℝ (Fin (dt d 0) → ℝ) := rfl
  omega

end step

/-! ### A smooth function which is `1 / t` near a point `t₀ ≠ 0` -/

/-- A smooth function on `ℝ` which agrees with `t ↦ t⁻¹` near a given point `t₀ ≠ 0`. -/
theorem exists_contDiff_eq_inv {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∃ δ > 0, ∀ t, |t - t₀| < δ → ψ t = t⁻¹ := by
  have ha : 0 < |t₀| := abs_pos.mpr ht₀
  let f : ContDiffBump t₀ := ⟨|t₀| / 4, |t₀| / 2, by positivity, by linarith⟩
  refine ⟨fun t => f t * t⁻¹, ?_, |t₀| / 4, by positivity, fun t ht => ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht0 : t = 0
    · subst ht0
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hb : Metric.ball (0 : ℝ) (|t₀| / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hb] with s hs
      have hs' : |s| < |t₀| / 2 := by simpa [Real.dist_eq] using hs
      have hf : f s = 0 := by
        rw [← Function.notMem_support, f.support_eq]
        intro hm
        have : |s - t₀| < |t₀| / 2 := by simpa [Real.dist_eq] using hm
        have h3 : |t₀| ≤ |s| + |s - t₀| := by
          have := abs_sub (s : ℝ) (s - t₀)
          simp only [sub_sub_cancel] at this
          linarith [abs_sub_comm s (s - t₀)]
        linarith
      simp [hf]
    · exact (f.contDiff.contDiffAt).mul (contDiffAt_inv ℝ ht0)
  · have hf : f t = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact ht.le)
    simp [hf]

/-! ### The fields `app-bias-eq:Y` -/

section fields

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : ℝ[X]) (hwb : wb)

include hwb in
/-- **`G_i(A) = ⟨w_i, ∇_{b_2} G(A)⟩`**: with biases, the derivative of the tail output in its
input `A_i` is the inner product of the column `i` of the first weights of the tail with the
gradient of the tail output in the biases of its first layer. -/
theorem Gi_eq_sum_bias {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (ϑ : (layered (dt d) wb).Param)
    (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    Gi hd σ ϑ (tin A) i = ∑ t, weight ϑ ⟨0, i⟩ t
      * bias (((layered (dt d) wb).family σ ∅).field ϑ (tin A) (outT hd hh)) t := by
  unfold Gi
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Graph.bias_field hσ]
  by_cases ha : (layered (dt d) wb).adj ⟨0, i⟩ t
  · rw [ite_eq_left ⟨hwb, ⟨_, ha⟩⟩]
    rfl
  · rw [weight_of_not_adj _ ha, zero_mul, zero_mul]

include hh hwb in
theorem contDiff_Gi (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    ContDiff ℝ ∞ fun ϑ : (layered (dt d) wb).Param => Gi hd (σP P) ϑ (tin A) i := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  have e : (fun ϑ : (layered (dt d) wb).Param => Gi hd (σP P) ϑ (tin A) i) = fun ϑ =>
      ∑ t, weightL (G := layered (dt d) wb) ⟨0, i⟩ t ϑ
        * biasL (G := layered (dt d) wb) t
          (((layered (dt d) wb).family (σP P) ∅).field ϑ (tin A) (outT hd hh)) := by
    funext ϑ
    rw [Gi_eq_sum_bias hd hh hwb hσ]
    simp
  rw [e]
  refine ContDiff.sum fun t _ => ?_
  have h1 : ContDiff ℝ ∞ fun ϑ : (layered (dt d) wb).Param =>
      weightL (G := layered (dt d) wb) ⟨0, i⟩ t ϑ :=
    (weightL (G := layered (dt d) wb) ⟨0, i⟩ t).contDiff
  have h2 : ContDiff ℝ ∞ fun ϑ : (layered (dt d) wb).Param =>
      biasL (G := layered (dt d) wb) t
        (((layered (dt d) wb).family (σP P) ∅).field ϑ (tin A) (outT hd hh)) :=
    (biasL (G := layered (dt d) wb) t).contDiff.comp
      ((layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) _ _)
  exact h1.mul h2

/-- **The fields `app-bias-eq:Y`** for `σ = a X^n + c`, with `1 / b_i` replaced by the smooth
functions `ψ_i(b_i)`: `ḃ_i = n (A_i - c) G_i(A; ϑ) ψ_i(b_i)`, `ϑ̇ = ∇_ϑ G(A; ϑ)`. Near a slow
point where `ψ_i(b_i) = 1 / b_i` these are the fields of the paper. -/
noncomputable def Yf (c : ℝ) (ψ : Fin (dt d 0) → ℝ → ℝ) (A : Fin (dt d 0) → ℝ)
    (y : Yt d wb) : Yt d wb :=
  (fun r => (P.natDegree : ℝ) * (A r.1 - c) * Gi hd (σP P) y.2 (tin A) r.1 * ψ r.1 (y.1 r),
    ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh))

include hwb in
theorem contDiff_Yf (c : ℝ) {ψ : Fin (dt d 0) → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (A : Fin (dt d 0) → ℝ) : ContDiff ℝ ∞ (Yf (wb := wb) hd hh P c ψ A) := by
  refine ContDiff.prodMk ?_ (((layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) _ _).comp
    contDiff_snd)
  refine contDiff_pi.mpr fun r => ?_
  refine (contDiff_const.mul ((contDiff_Gi hd hh P hwb A r.1).comp contDiff_snd)).mul ?_
  have hr : ContDiff ℝ ∞ fun x : Yt d wb => x.1 r := by fun_prop
  exact (hψ r.1).comp hr

/-- **The fields `app-bias-eq:Y` have values in `E_F`** (proof of Theorem `app-bias-thm`, from
Lemma `app-bias-lem:E`): at a slow point with a constant frame and the nondegeneracy
conditions, where `ψ_i(b_i) b_i = 1` for all `i`, the inner product of the field with a vector
`λ = (β, κ)` orthogonal to `E_F` is the left side of equation `app-bias-eq:E`. -/
theorem Yf_mem_EF (hd0 : d 0 = 1) (hn2 : 2 ≤ P.natDegree) {a c : ℝ}
    (hP : P = C a * X ^ P.natDegree + C c) (y : Yt d wb) (hK : Frm hd hd0 hh P y)
    (hG : Gne hd P y.2) {ψ : Fin (dt d 0) → ℝ → ℝ}
    (hψ : ∀ i, ψ i (y.1 ⟨i, hwb⟩) * y.1 ⟨i, hwb⟩ = 1) (A : Fin (dt d 0) → ℝ) :
    Yf hd hh P c ψ A y ∈ EF hd hd0 hh P y := by
  by_contra hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hlam : ∀ η ∈ EF hd hd0 hh P y, (LinearMap.toContinuousLinearMap f) η = 0 := fun η hη => by
    have : f η ∈ (EF hd hd0 hh P y).map f := Submodule.mem_map_of_mem hη
    rw [hf] at this
    simpa using this
  obtain ⟨μ, hβ, hE⟩ := lam_targets_power hd hd0 hh P hn2 hP y hK hG _ hlam
  apply hfx
  have key : (LinearMap.toContinuousLinearMap f) (Yf hd hh P c ψ A y) = 0 := by
    have hsum : ∑ r : FB d wb, (P.natDegree : ℝ) * (A r.1 - c) * Gi hd (σP P) y.2 (tin A) r.1
        * ψ r.1 (y.1 r) * (LinearMap.toContinuousLinearMap f) (Pi.single r 1, 0)
        = ∑ i, (P.natDegree : ℝ) * μ i * (A i - c) * Gi hd (σP P) y.2 (tin A) i := by
      refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (p := fun _ : Fin (dt d 0) => wb)
        fun _ => hwb) _ _ fun r => ?_
      obtain ⟨i, hi⟩ := r
      rw [hβ]
      have hb : bfull (wb := wb) y.1 i = y.1 ⟨i, hwb⟩ := by simp [bfull, hwb]
      simp only [Equiv.subtypeUnivEquiv_apply]
      rw [hb]
      have := hψ i
      linear_combination ((P.natDegree : ℝ) * (A i - c) * Gi hd (σP P) y.2 (tin A) i * μ i)
        * this
    rw [Yf, lam_split]
    have h2 := hE A
    rw [← hsum] at h2
    convert h2 using 3
  simpa using key

include hwb in
/-- **Projection to `ϑ`**: the Lie algebra of the fields `app-bias-eq:Y` at `y = (b, ϑ)` has
dimension at least the rank `K_G(ϑ)` of the tail `G`. -/
theorem lieRank_le_lieDim_Yf (hdl : d (Fin.last (h + 1)) = 1) (c : ℝ)
    {ψ : Fin (dt d 0) → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (y : Yt d wb) :
    ((layered (dt d) wb).family (σP P) ∅).lieRank y.2 ≤ lieDim (Yf (wb := wb) hd hh P c ψ) y := by
  set F := (layered (dt d) wb).family (σP P) ∅
  have hB : ∀ k, ContDiff ℝ ∞ (F.gens k) := fun k =>
    (layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) k.1 k.2
  have hmap := map_lieEval_of_related (ContinuousLinearMap.snd ℝ (FB d wb → ℝ) _) 0
    (B := Yf hd hh P c ψ) (B' := fun A => F.gens (tin A, outT hd hh))
    (contDiff_Yf hd hh P hwb c hψ) (fun A => hB _) (fun A p => by simp [Yf, Family.gens, F]) y
  have hle : lieEval F.gens y.2 ≤ lieEval (fun A => F.gens (tin A, outT hd hh)) y.2 := by
    refine lieEval_mono (fun k => ?_) _
    obtain ⟨x, o⟩ := k
    have e1 := tin_eq (wb := wb) hd x
    have e2 := out_eq (wb := wb) hd hh hdl o
    have : F.gens (x, o) = F.gens (tin fun j => x ⟨⟨0, j⟩,
        (layered.isInput_iff (dt_pos hd) _).mpr rfl⟩, outT hd hh) := by
      rw [← e1, ← e2]
    rw [this]
    exact LieSpan.gen (B := fun A => F.gens (tin A, outT hd hh)) _
  simp only [ContinuousLinearMap.coe_snd', add_zero] at hmap
  rw [Family.lieRank_eq]
  calc finrank ℝ (lieEval F.gens y.2)
      ≤ finrank ℝ (lieEval (fun A => F.gens (tin A, outT hd hh)) y.2) := Submodule.finrank_mono hle
    _ = finrank ℝ ((lieEval (Yf (wb := wb) hd hh P c ψ) y).map
          ((ContinuousLinearMap.snd ℝ (FB d wb → ℝ) (layered (dt d) wb).Param :
            Yt d wb →L[ℝ] (layered (dt d) wb).Param) :
              Yt d wb →ₗ[ℝ] (layered (dt d) wb).Param)) := by
        rw [hmap]
    _ ≤ lieDim (Yf (wb := wb) hd hh P c ψ) y := Submodule.finrank_map_le _ _

end fields

end PolyBias

end ConservationLaws
