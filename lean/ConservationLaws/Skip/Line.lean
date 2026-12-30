/-
The step "Separation" of the proof of Theorem `dag-thm:skip` (sections/appendix/h-dag.tex): a
component of a law, of one bidegree `(i, j)`, which is flat at a generic parameter of `N`
vanishes identically as a function of the free pre-activations.

Paper (step "Separation of the edges"): "We fix a generic `x` and move `ϑ` in `L` near `ϑ_*`
with the parameters of the layers `j+1, …, h` fixed. […] By Lemma `app-m-lem:free` the
differential of `ϑ ↦ (u^i(x), u^j(x))` maps it onto `ℝ^{d_i} × ℝ^{d_j}`. Hence `u^i(x)` and
`u^j(x)` cover an open subset, while `Φ` does not change. So the polynomial
`∑_{u,t} c_{ut} σ(y_u) Γ_t(z)` in `(y, z)` vanishes."

Here the level set is not used. The function `Φ(p, ϑ)` (below: the sum in `class_eq_zero`)
computes `Π_{ij}` from the pre-activations `p` of the layers `i` (if `i ≥ 1`) and `j` (if
`j < h`) and from the weights above layer `J` (`J = j` if `j < h`, `J = i` otherwise). The fields
`Y` of `IsFlat.eq_zero_line` are obtained from a smooth right inverse of the differential of the
constraints of `Free.lean` (weights above `J`, balances of the layers `≤ J`, free
pre-activations); they take values in `ev_ϑ 𝔏(N)` because, at parameters of full rank where the
gradients of the balances are independent, `ev_ϑ 𝔏(N)` is the orthogonal complement of these
gradients (`lieEval_eq_orthogonal`).

* `class_eq_zero`: if `Π_{ij}(·, x)` is flat at `ϑ_*` along `𝔏(N)`, where `ϑ_*` is of full rank,
  every hidden neuron has a nonzero incoming weight, and the Gram determinants of `Free.lean` do
  not vanish at `(ϑ_*, x)`, then `Φ(p, ϑ_*) = 0` for every `p` supported on the free neurons.
-/
import ConservationLaws.Skip.Free
import ConservationLaws.Skip.Frame
import ConservationLaws.Skip.Homog
import ConservationLaws.LayeredLaw

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Flat

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val}

/-- The output of `N`. -/
def outN (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hlast : d (Fin.last h) = 1) :
    (layered d False).Output :=
  ⟨outV hlast, (layered.isOutput_iff hd hh _).mpr rfl⟩

/-- The fields `X_x` of `N` at its output; they generate `𝔏(N)`. -/
noncomputable def genN (r : ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hlast : d (Fin.last h) = 1)
    (x' : (layered d False).Input → ℝ) (η : (layered d False).Param) :
    (layered d False).Param :=
  ((layered d False).family (fun z => z ^ r) ∅).field η x' (outN hd hh hlast)

theorem contDiff_genN (r : ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hlast : d (Fin.last h) = 1)
    (x' : (layered d False).Input → ℝ) : ContDiff ℝ ∞ (genN r hd hh hlast x') :=
  (layered d False).contDiff_field (fun _ _ => analyticAt_id.pow r) x' _

theorem lieEval_family_eq (r : ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (hlast : d (Fin.last h) = 1) (η : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieEval η = lieEval (genN r hd hh hlast) η := by
  rw [Family.lieEval_eq]
  refine le_antisymm (lieEval_mono (fun k => ?_) η) (lieEval_mono (fun k => ?_) η)
  · have hk : k.2 = outN hd hh hlast :=
      Subtype.ext (eq_outV_of_layer hlast ((layered.isOutput_iff hd hh _).mp k.2.2))
    have : ((layered d False).family (fun z => z ^ r) ∅).gens k = genN r hd hh hlast k.1 := by
      funext η; simp only [Family.gens, genN, hk]
    rw [this]; exact LieSpan.gen k.1
  · exact LieSpan.gen (k, outN hd hh hlast)

/-- At a parameter of full rank at which the gradients of the balances are independent,
`ev_ϑ 𝔏(N)` is the orthogonal complement of these gradients. -/
theorem lieEval_eq_orthogonal {r : ℕ} (hr : 2 ≤ r) {η : (layered d False).Param}
    (hfull : ((layered d False).family (fun z => z ^ r) ∅).lieRank η
      + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param)
    (hli : LinearIndependent ℝ fun v : (layered d False).Hidden =>
      ∇ (Graph.Lambda (G := layered d False) 1 0 r v.1) η) :
    ((layered d False).family (fun z => z ^ r) ∅).lieEval η
      = (Submodule.span ℝ (range fun v : (layered d False).Hidden =>
          ∇ (Graph.Lambda (G := layered d False) 1 0 r v.1) η))ᗮ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => (hσ z (mem_univ z)).differentiableAt
  have hle : ((layered d False).family (fun z => z ^ r) ∅).lieEval η
      ≤ (Submodule.span ℝ (range fun v : (layered d False).Hidden =>
          ∇ (Graph.Lambda (G := layered d False) 1 0 r v.1) η))ᗮ := by
    refine Family.lieEval_le_orthogonal fun w hw Y hY => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      exact Family.LieGen.inner_gradient_eq_zero
        (fun x o => (layered d False).contDiff_field hσ x o) isOpen_univ
        (Graph.contDiff_Lambda _ _ _ _).contDiffOn (fun θ _ x o => by
          rw [Graph.gradient_Lambda]
          exact Graph.inner_zeta_field (propertyH₀_monomial (by omega)) hK v.2 (Or.inr rfl)
            (fun _ _ => notMem_empty _) o) hY η (mem_univ η)
    | zero => simp
    | add w w' _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c w _ h1 => rw [inner_smul_left, h1, mul_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range
    fun v : (layered d False).Hidden => ∇ (Graph.Lambda (G := layered d False) 1 0 r v.1) η))
  rw [finrank_span_eq_card hli] at h1
  have : ((layered d False).family (fun z => z ^ r) ∅).lieRank η
      = finrank ℝ (((layered d False).family (fun z => z ^ r) ∅).lieEval η) := rfl
  omega

/-- Near a parameter at which every hidden neuron has a nonzero incoming weight, the gradients
of the balances are independent. -/
theorem eventually_linearIndependent_gradient (r : ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    {ϑ : (layered d False).Param}
    (hnz : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ Graph.weight ϑ a v ≠ 0) :
    ∀ᶠ η in 𝓝 ϑ, LinearIndependent ℝ fun v : (layered d False).Hidden =>
      ∇ (Graph.Lambda (G := layered d False) 1 0 r v.1) η := by
  choose! a ha using hnz
  have hev : ∀ᶠ η in 𝓝 ϑ, ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ 1 * Graph.weight η a v ≠ 0 := by
    rw [eventually_all]
    intro v
    by_cases hv : 0 < v.1.val ∧ v.1.val < h
    · have hc : Continuous fun η : (layered d False).Param => Graph.weight η (a v) v :=
        (Graph.contDiff_weight (a v) v (n := 0)).continuous
      filter_upwards [hc.continuousAt.eventually_ne (ha v hv.1 hv.2).2] with η hη
      exact fun _ _ => ⟨a v, (ha v hv.1 hv.2).1, by rw [one_mul]; exact hη⟩
    · exact Eventually.of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ hv
  filter_upwards [hev] with η hη
  exact layered.linearIndependent_gradient_Lambda_withoutBiases 1 r hd η hη

/-- The activation of `u` computed from the point `p`: `x_u` for an input, `p_u^r` otherwise. -/
noncomputable def actP (r : ℕ) (x : (skipLayered d S hS).Input → ℝ) (p : LayeredVertex d → ℝ)
    (u : LayeredVertex d) : ℝ :=
  if hu : (skipLayered d S hS).IsInput u then x ⟨u, hu⟩ else p u ^ r

/-- **Separation** (step of the proof of Theorem `dag-thm:skip`, see the header). -/
theorem class_eq_zero {r : ℕ} (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (hlast : d (Fin.last h) = 1) {i j : ℕ} (hij : i + 2 ≤ j) (hjh : j ≤ h)
    (c : LayeredVertex d → LayeredVertex d → ℝ)
    (hc : ∀ u t, c u t ≠ 0 → u.1.val = i ∧ t.1.val = j)
    {ϑs : (layered d False).Param}
    (hfull : ((layered d False).family (fun z => z ^ r) ∅).lieRank ϑs
      + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param)
    (hnz : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ Graph.weight ϑs a v ≠ 0)
    (x : (skipLayered d S hS).Input → ℝ)
    (hg : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
      gram (S := S) (hS := hS) (fun z => z ^ r) ϑs x v ≠ 0)
    (hflat : IsFlat (LieSpan (genN r hd hh hlast)) ϑs (fun η => ∑ u, ∑ t, c u t *
      ((skipLayered d S hS).back (fun z => z ^ r) (ext η) x (outV hlast) t
        * (skipLayered d S hS).act (fun z => z ^ r) (ext η) x u)))
    (p : LayeredVertex d → ℝ)
    (hp : ∀ v : LayeredVertex d, ¬ ((v.1.val = i ∧ 1 ≤ i) ∨ (v.1.val = j ∧ j < h)) → p v = 0) :
    ∑ u, ∑ t, c u t * (backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) p (outV hlast) t
      * actP r x p u) = 0 := by
  have hσa : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  have hσ' : AnalyticOnNhd ℝ (deriv (fun z : ℝ => z ^ r)) univ := by
    have : deriv (fun z : ℝ => z ^ r) = fun z => (r : ℝ) * z ^ (r - 1) :=
      funext fun z => hasDeriv_pow z
    rw [this]; exact fun z _ => analyticAt_const.mul (analyticAt_id.pow _)
  have hσs : ContDiff ℝ ∞ (fun z : ℝ => z ^ r) := contDiff_id.pow r
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = if j < h then j else i := ⟨_, rfl⟩
  obtain ⟨Fr, hFrdef⟩ : ∃ Fr : LayeredVertex d → Prop,
      Fr = fun v => (v.1.val = i ∧ 1 ≤ i) ∨ (v.1.val = j ∧ j < h) := ⟨_, rfl⟩
  have hJh : J < h := by rw [hJ]; split_ifs <;> omega
  have hjJ : ∀ v : LayeredVertex d, j < v.1.val → J < v.1.val := by
    intro v hv; rw [hJ]; split_ifs <;> omega
  have hFr : ∀ v, Fr v → 1 ≤ v.1.val ∧ v.1.val ≤ J := by
    intro v hv; rw [hFrdef] at hv; rw [hJ]; rcases hv with hv | hv <;> split_ifs <;> omega
  -- the constraints and a smooth right inverse of their differential
  obtain ⟨Cn, hCn⟩ : ∃ Cn, Cn = constraints (S := S) (hS := hS) (fun z : ℝ => z ^ r) x (r : ℝ) J Fr :=
    ⟨_, rfl⟩
  have hCs : ContDiff ℝ ∞ Cn := hCn ▸ contDiff_constraints x (r : ℝ) J Fr hσs
  have hQ : ContDiff ℝ ∞ (fderiv ℝ Cn) := hCs.fderiv_right (m := ∞) (by simp)
  have hsurj : Function.Surjective (fderiv ℝ Cn ϑs) := hCn ▸
    surjective_fderiv_constraints x (r : ℝ) J Fr hd hσs (fun v h1 h2 => hg v h1 (by omega)) hFr
  obtain ⟨R, hRs, hRinv⟩ := exists_rightInverse_near hQ hsurj
  subst hCn
  have hcomp : ∀ η τ, ∀ tg : CIdx J Fr → ℝ, fderiv ℝ (constraints (S := S) (hS := hS) (fun z : ℝ => z ^ r) x (r : ℝ) J Fr) η τ = tg → ∀ k,
      fderiv ℝ (fun ϑ => (constraints (S := S) (hS := hS) (fun z : ℝ => z ^ r) x (r : ℝ) J Fr) ϑ k) η τ = tg k := fun η τ tg hη k => by
    rw [← fderiv_constraints_apply x (r : ℝ) J Fr hσs η τ k, hη]
  -- the moving point, the speed and the field
  set ψ : (layered d False).Param → (LayeredVertex d → ℝ) := fun η v =>
    if Fr v then (skipLayered d S hS).pre (fun z => z ^ r) (ext η) x v else 0 with hψdef
  have hψc : ∀ v, ContDiff ℝ ∞ (fun η => ψ η v) := by
    intro v
    by_cases hv : Fr v
    · rw [show (fun η => ψ η v) = fun η => (skipLayered d S hS).pre (fun z => z ^ r) (ext η) x v
        from funext fun η => if_pos hv]
      exact (Graph.contDiff_pre hσs x v).comp (extL (S := S) (hS := hS)).contDiff
    · rw [show (fun η => ψ η v) = fun _ => (0 : ℝ) from funext fun η => if_neg hv]
      exact contDiff_const
  have hψ : ContDiff ℝ ∞ ψ := contDiff_pi.mpr hψc
  set vdir : LayeredVertex d → ℝ := p - ψ ϑs with hvdir
  set tgt : CIdx J Fr → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun v => vdir v.1)
    with htgt
  set Y : (layered d False).Param → (layered d False).Param := fun η => R η tgt with hYdef
  set W : Submodule ℝ (layered d False).Param :=
    ⨅ e : {e : (layered d False).Edge // J < e.1.2.1.val},
      LinearMap.ker ((Graph.weightL (G := layered d False) e.1.1.1 e.1.1.2 :
        (layered d False).Param →L[ℝ] ℝ) : (layered d False).Param →ₗ[ℝ] ℝ) with hWdef
  have hmemW : ∀ τ, τ ∈ W ↔ ∀ a v : LayeredVertex d, J < v.1.val → Graph.weight τ a v = 0 := by
    intro τ
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Graph.weightL_apply]
    constructor
    · intro hτ a v hv
      by_cases hav : (layered d False).adj a v
      · exact hτ ⟨⟨(a, v), hav⟩, hv⟩
      · exact Graph.weight_of_not_adj τ hav
    · intro hτ e; exact hτ _ _ e.2
  have hYabove : ∀ η, fderiv ℝ (constraints (S := S) (hS := hS) (fun z : ℝ => z ^ r) x (r : ℝ) J Fr) η (Y η) = tgt →
      ∀ a v : LayeredVertex d, J < v.1.val → Graph.weight (Y η) a v = 0 := by
    intro η hη a v hv
    by_cases hav : (layered d False).adj a v
    · have := hcomp η (Y η) tgt hη (Sum.inl ⟨⟨(a, v), hav⟩, hv⟩)
      rw [show (fun ϑ => (constraints (S := S) (hS := hS) (fun z : ℝ => z ^ r) x (r : ℝ) J Fr) ϑ (Sum.inl ⟨⟨(a, v), hav⟩, hv⟩)) = fun ϑ => Graph.weight ϑ a v
        from rfl, (Graph.hasFDerivAt_weight a v η).fderiv, Graph.weightL_apply] at this
      exact this
    · exact Graph.weight_of_not_adj _ hav
  -- `Y` takes values in `W` and moves `ψ` with speed `vdir`
  have hYW : ∀ᶠ η in 𝓝 ϑs, Y η ∈ W ∧ fderiv ℝ ψ η (Y η) = vdir := by
    filter_upwards [hRinv] with η hη
    refine ⟨(hmemW _).mpr (hYabove η (hη tgt)), ?_⟩
    rw [fderiv_pi (φ := fun v η => ψ η v)
      (fun v => ((hψc v).differentiable (by simp)) η)]
    funext v
    rw [ContinuousLinearMap.pi_apply]
    by_cases hv : Fr v
    · rw [show (fun η => ψ η v) = fun η => (skipLayered d S hS).pre (fun z => z ^ r) (ext η) x v
        from funext fun η => if_pos hv]
      exact hcomp η (Y η) tgt (hη tgt) (Sum.inr (Sum.inr ⟨v, hv⟩))
    · rw [show (fun η => ψ η v) = fun _ => (0 : ℝ) from funext fun η => if_neg hv, fderiv_const_apply]
      have hv' : ¬ ((v.1.val = i ∧ 1 ≤ i) ∨ (v.1.val = j ∧ j < h)) := by
        rw [hFrdef] at hv; exact hv
      simp [hvdir, hψdef, hv, hp v hv']
  -- `Y` takes values in `ev 𝔏(N)`
  have h𝓑 : ∀ Z, LieSpan (genN r hd hh hlast) Z → ContDiff ℝ ∞ Z :=
    fun Z hZ => LieSpan.contDiff (contDiff_genN r hd hh hlast) hZ
  have hbound : ∀ η, ((layered d False).family (fun z => z ^ r) ∅).lieRank η
      + Fintype.card (layered d False).Hidden ≤ finrank ℝ (layered d False).Param :=
    fun η => Graph.lieRank_add_card_hidden_le (G := layered d False) hσa
      (propertyH₀_monomial (by omega)) (Or.inr rfl) η
  have hdim : ∀ᶠ η in 𝓝 ϑs, finrank ℝ (evalSpan (LieSpan (genN r hd hh hlast)) η)
      ≤ finrank ℝ (evalSpan (LieSpan (genN r hd hh hlast)) ϑs) := by
    refine Eventually.of_forall fun η => ?_
    show finrank ℝ (lieEval (genN r hd hh hlast) η) ≤ finrank ℝ (lieEval (genN r hd hh hlast) ϑs)
    rw [← lieEval_family_eq, ← lieEval_family_eq]
    have := hbound η
    have e1 : ((layered d False).family (fun z => z ^ r) ∅).lieRank η
      = finrank ℝ (((layered d False).family (fun z => z ^ r) ∅).lieEval η) := rfl
    have e2 : ((layered d False).family (fun z => z ^ r) ∅).lieRank ϑs
      = finrank ℝ (((layered d False).family (fun z => z ^ r) ∅).lieEval ϑs) := rfl
    omega
  have hfullnear : ∀ᶠ η in 𝓝 ϑs, ((layered d False).family (fun z => z ^ r) ∅).lieRank η
      + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
    have hopen := Family.isOpen_setOf_le_lieRank
      (F := (layered d False).family (fun z => z ^ r) ∅)
      (fun x o => (layered d False).contDiff_field hσa x o)
      (finrank ℝ (layered d False).Param - Fintype.card (layered d False).Hidden)
    filter_upwards [hopen.mem_nhds (show ϑs ∈ {θ | finrank ℝ (layered d False).Param
        - Fintype.card (layered d False).Hidden
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ} by
      show finrank ℝ (layered d False).Param - Fintype.card (layered d False).Hidden
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank ϑs
      omega)] with η hη
    have := hbound η
    have hη' : finrank ℝ (layered d False).Param - Fintype.card (layered d False).Hidden
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank η := hη
    omega
  have hYmem : ∀ᶠ η in 𝓝 ϑs, Y η ∈ evalSpan (LieSpan (genN r hd hh hlast)) η := by
    filter_upwards [hRinv, hfullnear, eventually_linearIndependent_gradient r hd hnz]
      with η hη hfη hliη
    show Y η ∈ lieEval (genN r hd hh hlast) η
    rw [← lieEval_family_eq, lieEval_eq_orthogonal hr hfη hliη]
    refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      rw [real_inner_comm, inner_gradient_eq_fderiv]
      by_cases hvJ : v.1.1.val ≤ J
      · have := hcomp η (Y η) tgt (hη tgt) (Sum.inr (Sum.inl ⟨v.1, v.2, hvJ⟩))
        exact this
      · rw [fderiv_Lambda_apply η (r : ℝ) v.1 (Y η)]
        have h1 : ∑ a, Graph.weight η a v.1 * Graph.weight (Y η) a v.1 = 0 :=
          Finset.sum_eq_zero fun a _ => by
            rw [hYabove η (hη tgt) a v.1 (by omega), mul_zero]
        have h2 : ∑ t, Graph.weight η v.1 t * Graph.weight (Y η) v.1 t = 0 :=
          Finset.sum_eq_zero fun t _ => by
            by_cases htJ : J < t.1.val
            · rw [hYabove η (hη tgt) v.1 t htJ, mul_zero]
            · have hnadj : ¬ (layered d False).adj v.1 t := by
                intro hadj
                have : v.1.1.val + 1 = t.1.val := hadj
                omega
              rw [Graph.weight_of_not_adj η hnadj, zero_mul]
        rw [h1, h2]; ring
    | zero => simp
    | add w w' _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul a w _ h1 => rw [inner_smul_left, h1, mul_zero]
  have hYs : ∀ᶠ η in 𝓝 ϑs, ContDiffAt ℝ ∞ Y η :=
    hRs.mono fun η hη => hη.clm_apply contDiffAt_const
  have hYflat : ∀ H, IsFlat (LieSpan (genN r hd hh hlast)) ϑs H → SmoothNear ϑs H →
      IsFlat (LieSpan (genN r hd hh hlast)) ϑs (fun η => fderiv ℝ H η (Y η)) :=
    fun H hH hHs => IsFlat.deriv_of_mem h𝓑 hdim hYs hYmem hH hHs
  -- the function `Φ`
  set Φ : (LayeredVertex d → ℝ) × (layered d False).Param → ℝ := fun q =>
    ∑ u, ∑ t, c u t * (backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) q.2) q.1
      (outV hlast) t * actP r x q.1 u) with hΦdef
  have hΦan : ∀ q, AnalyticAt ℝ Φ q := by
    intro q
    set M : (LayeredVertex d → ℝ) × (layered d False).Param →L[ℝ]
        (LayeredVertex d → ℝ) × (skipLayered d S hS).Param :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((extL (S := S) (hS := hS)).comp (ContinuousLinearMap.snd ℝ _ _)) with hM
    have hact : ∀ u, AnalyticAt ℝ (fun q : (LayeredVertex d → ℝ) × (layered d False).Param =>
        actP (S := S) (hS := hS) r x q.1 u) q := by
      intro u
      by_cases hu : (skipLayered d S hS).IsInput u
      · rw [show (fun q : (LayeredVertex d → ℝ) × (layered d False).Param =>
            actP (S := S) (hS := hS) r x q.1 u) = fun _ => x ⟨u, hu⟩ from
          funext fun q => dif_pos hu]
        exact analyticAt_const
      · rw [show (fun q : (LayeredVertex d → ℝ) × (layered d False).Param =>
            actP (S := S) (hS := hS) r x q.1 u) = fun q => q.1 u ^ r from
          funext fun q => dif_neg hu]
        exact (((ContinuousLinearMap.proj u).comp
          (ContinuousLinearMap.fst ℝ (LayeredVertex d → ℝ) (layered d False).Param)).analyticAt
            q).pow r
    have hback : ∀ t, AnalyticAt ℝ (fun q : (LayeredVertex d → ℝ) × (layered d False).Param =>
        backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) q.2) q.1 (outV hlast) t) q :=
      fun t => (analyticAt_backInj hσa hσ' j (outV hlast) t (M q)).comp (M.analyticAt q)
    exact Finset.analyticAt_fun_sum _ fun u _ => Finset.analyticAt_fun_sum _ fun t _ =>
      analyticAt_const.mul ((hback t).mul (hact u))
  have hΦon : AnalyticOnNhd ℝ Φ univ := fun q _ => hΦan q
  have hΦ : ContDiff ℝ ∞ Φ := hΦon.contDiff
  have hΦa : AnalyticOnNhd ℝ (fun q => Φ (q, ϑs)) univ := by
    intro q _
    have hpair : AnalyticAt ℝ (fun p : LayeredVertex d → ℝ => (p, ϑs)) q :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (f := fun p : LayeredVertex d → ℝ => (p, ϑs)) (hΦan (q, ϑs)) hpair
  have hWinv : ∀ (q : LayeredVertex d → ℝ) (η : (layered d False).Param), ∀ τ ∈ W,
      Φ (q, η + τ) = Φ (q, η) := by
    intro q η τ hτ
    simp only [hΦdef]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hct : c u t = 0
    · rw [hct, zero_mul, zero_mul]
    · rw [backInj_congr_param (fun z => z ^ r) j (θ' := ext η) (fun a v hv => ?_) q (outV hlast)
        t (by have := (hc u t hct).2; omega)]
      have hadd : Graph.weight (η + τ) a v = Graph.weight η a v + Graph.weight τ a v := by
        simp only [← Graph.weightL_apply, map_add]
      rw [weight_ext, weight_ext, hadd, (hmemW τ).mp hτ a v (hjJ v hv), add_zero]
  have hFeq : ∀ η, Φ (ψ η, η) = ∑ u, ∑ t, c u t *
      ((skipLayered d S hS).back (fun z => z ^ r) (ext η) x (outV hlast) t
        * (skipLayered d S hS).act (fun z => z ^ r) (ext η) x u) := by
    intro η
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hct : c u t = 0
    · rw [hct, zero_mul, zero_mul]
    obtain ⟨hu, ht⟩ := hc u t hct
    have hb : backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) η) (ψ η) (outV hlast) t
        = (skipLayered d S hS).back (fun z => z ^ r) (ext η) x (outV hlast) t := by
      by_cases hjh' : j < h
      · refine backInj_eq_back hd _ (by omega) (noSkip_ext η) x (fun v hv => ?_) _ t (by omega)
        show (if Fr v then _ else 0) = _
        rw [if_pos (by rw [hFrdef]; exact Or.inr ⟨hv, hjh'⟩)]
      · have htv : t = outV hlast := eq_outV_of_layer hlast (by omega)
        rw [htv, backInj_self, Graph.back_self]
    have ha : actP r x (ψ η) u = (skipLayered d S hS).act (fun z => z ^ r) (ext η) x u := by
      unfold actP
      by_cases hi : i = 0
      · have hin : (skipLayered d S hS).IsInput u := (isInput_iff hd u).mpr (by omega)
        rw [dif_pos hin, Graph.act_of_isInput _ _ _ hin]
      · have hin : ¬ (skipLayered d S hS).IsInput u := fun h' => hi (by
          have := (isInput_iff hd u).mp h'; omega)
        rw [dif_neg hin, Graph.act_of_not_isInput _ _ _ hin]
        show (if Fr u then _ else 0) ^ r = _
        rw [if_pos (by rw [hFrdef]; exact Or.inl ⟨hu, by omega⟩)]
    show c u t * (backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) η) (ψ η) (outV hlast) t
      * actP r x (ψ η) u) = _
    rw [hb, ha]
  have hF : IsFlat (LieSpan (genN r hd hh hlast)) ϑs (fun η => Φ (ψ η, η)) :=
    hflat.congr (Eventually.of_forall hFeq)
  have key := IsFlat.eq_zero_line hΦ W hWinv hψ hF vdir hYflat hYW hΦa 1
  have hpv : ψ ϑs + (1 : ℝ) • vdir = p := by
    rw [one_smul, hvdir]; abel
  rw [hpv] at key
  exact key

end skipLayered

end ConservationLaws
