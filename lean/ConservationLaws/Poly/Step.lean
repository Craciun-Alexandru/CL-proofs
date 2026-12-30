/-
Step N4 of the blueprint `polynomial`: the genericity argument and the two-scale lift.
If the tail `(d_1, …, d_{h+1})` reaches full rank somewhere and some slow point `y = (b, ϑ)`
satisfies the Krylov condition and the nondegeneracy conditions of Lemma R, then the network
`(1, d_1, …, d_{h+1})` with a polynomial activation of degree `≥ 2` which is not a shifted
power reaches full rank (`exists_fullRank_step`).
-/
import ConservationLaws.Poly.Open
import ConservationLaws.Lift
import ConservationLaws.FunctionMultiple
import ConservationLaws.Generic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyStep

open PolySplit PolyFrame PolyLine PolyNet PolyRead Graph Graph.Bi Finset Module Polynomial Set
  Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-! ### One input, one output -/

section unique

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)

theorem tin_eq (x : (layered (dt d) wb).Input → ℝ) :
    x = tin (fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).mpr rfl⟩) := by
  funext u
  rcases u with ⟨⟨ℓ, k⟩, hu⟩
  have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff (dt_pos hd) _).mp hu)
  subst hℓ
  simp [tin]

theorem out_eq (hdl : d (Fin.last (h + 1)) = 1) (o : (layered (dt d) wb).Output) :
    o = outT hd hh := by
  rcases o with ⟨⟨ℓ, k⟩, ho⟩
  have hℓ : ℓ = Fin.last h := Fin.ext ((layered.isOutput_iff (dt_pos hd) hh _).mp ho)
  subst hℓ
  apply Subtype.ext
  refine vx_ext rfl ?_
  have hk := k.isLt
  have e : dt d (Fin.last h) = 1 := by simp only [dt, Fin.succ_last]; exact hdl
  show (k : ℕ) = 0
  omega

theorem outF_eq (hdl : d (Fin.last (h + 1)) = 1) (o : (layered d wb).Output) :
    o = outF hd hh := by
  rcases o with ⟨⟨ℓ, k⟩, ho⟩
  have hℓ : ℓ = Fin.last (h + 1) := Fin.ext ((layered.isOutput_iff hd (by omega) _).mp ho)
  subst hℓ
  apply Subtype.ext
  refine vx_ext (Fin.ext ?_) ?_
  · show (Fin.last (h + 1) : ℕ) = ((Fin.last h).succ : ℕ)
    simp
  have hk : (k : ℕ) < 1 := by have := k.isLt; omega
  show (k : ℕ) = 0
  omega

variable (hd0 : d 0 = 1)

/-- The input of the network. -/
def inpI : (layered d wb).Input := ⟨inp hd0, (layered.isInput_iff hd _).mpr rfl⟩

theorem x_eq (x : (layered d wb).Input → ℝ) : x = xs (x (inpI hd hd0)) := by
  funext u
  have : u = inpI hd hd0 :=
    Subtype.ext (eq_inp hd0 ((Fin.ext ((layered.isInput_iff hd _).mp u.2))))
  rw [this]; rfl

end unique

/-! ### The targets -/

/-- The index set of the target fields. -/
abbrev Jt (d : Fin (h + 2) → ℕ) (wb : Prop) : Type :=
  FB d wb ⊕ ((layered (dt d) wb).Input → ℝ) × (layered (dt d) wb).Output

/-- The target fields on the slow space: the bias directions and the tail gradients. -/
noncomputable def Tf (P : ℝ[X]) : Jt d wb → Yt d wb → Yt d wb
  | Sum.inl r => fun _ => (Pi.single r 1, 0)
  | Sum.inr k => fun y => (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 k.1 k.2)

theorem contDiff_Tf (P : ℝ[X]) (j : Jt d wb) : ContDiff ℝ ∞ (Tf P j) := by
  cases j with
  | inl r => exact contDiff_const
  | inr k =>
    exact contDiff_const.prodMk
      (((layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) k.1 k.2).comp contDiff_snd)

/-- If the tail has full rank at `y.2`, the targets span everything at `y`. -/
theorem lieDim_Tf (P : ℝ[X]) (y : Yt d wb)
    (hfull : ((layered (dt d) wb).family (σP P) ∅).lieRank y.2
      = finrank ℝ (layered (dt d) wb).Param) :
    lieDim (Tf P) y = finrank ℝ (Yt d wb) := by
  set F := (layered (dt d) wb).family (σP P) ∅
  have htail : lieEval F.gens y.2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← hfull, Family.lieRank_eq]; rfl
  have hB : ∀ k, ContDiff ℝ ∞ (F.gens k) := fun k =>
    (layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) k.1 k.2
  have hmap := map_lieEval_of_related (ContinuousLinearMap.inr ℝ (FB d wb → ℝ) _)
    ((y.1, 0) : Yt d wb) (B := F.gens) (B' := fun k => Tf P (Sum.inr k)) hB
    (fun k => contDiff_Tf P _) (fun k p => by simp [Tf, Family.gens, F]) y.2
  have hy : (ContinuousLinearMap.inr ℝ (FB d wb → ℝ) _) y.2 + ((y.1, 0) : Yt d wb) = y := by
    simp
  rw [hy, htail] at hmap
  have h2 : ∀ η, ((0 : FB d wb → ℝ), η) ∈ lieEval (Tf P) y := fun η => by
    apply lieEval_comp_le (Tf P) Sum.inr y
    rw [← hmap]
    exact ⟨η, Submodule.mem_top, by simp⟩
  have h1 : (lieEval (Tf P) y).comap (LinearMap.inl ℝ (FB d wb → ℝ) _) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (FB d wb)).span_eq, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have := (LieSpan.gen (B := Tf P) (Sum.inl r)).mem_lieEval y
    simpa [Tf] using this
  have htop : lieEval (Tf P) y = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, η⟩ -
    have ha : a ∈ (lieEval (Tf P) y).comap (LinearMap.inl ℝ (FB d wb → ℝ) _) := by
      rw [h1]; exact Submodule.mem_top
    have e : ((a, η) : Yt d wb) = (a, 0) + (0, η) := by simp
    rw [e]
    exact add_mem ha (h2 η)
  unfold lieDim
  rw [htop, finrank_top]

/-! ### The vertical space contains the targets -/

section vert

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

theorem mem_vertSp_Tf (hdl : d (Fin.last (h + 1)) = 1) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, (wb ∨ z₀ = 0) → P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀))
    (y : Yt d wb) (hK : Frm hd hd0 hh P y) (hG : Gne hd P y.2) (j : Jt d wb) :
    Tf P j y ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y := by
  by_contra hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hlam : ∀ η ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y,
      (LinearMap.toContinuousLinearMap f) η = 0 := fun η hη => by
    have : f η ∈ (TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y).map f :=
      Submodule.mem_map_of_mem hη
    rw [hf] at this
    simpa using this
  obtain ⟨h1, h2⟩ := lam_targets hd hd0 hh P hn2 hnot y hK hG _ hlam
  apply hfx
  cases j with
  | inl r => exact h1 r
  | inr k =>
    obtain ⟨x, o⟩ := k
    have := h2 (fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).mpr rfl⟩)
    rw [← tin_eq hd, ← out_eq hd hh hdl o] at this
    exact this

theorem fast_of_Frm (y : Yt d wb) (hK : Frm hd hd0 hh P y) (a : Vt d) :
    ∃ η, (a, η) ∈ lieEval (TwoScale.auxField (Pf (gN hd hd0 hh (σP P)))
      (Qf (qN hd hd0 hh (σP P))) y) (0, 0) := by
  obtain ⟨n, c, Ω, hC⟩ := hK
  have hS : (lieEval (TwoScale.auxField (Pf (gN hd hd0 hh (σP P)))
      (Qf (qN hd hd0 hh (σP P))) y) (0, 0)).comap (LinearMap.inl ℝ (Vt d) (Yt d wb)) = ⊤ := by
    rw [eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := (hC j).mem_lieEval (0, 0)
    simp only [ConstFrame.frameField, map_zero] at this
    exact this
  refine ⟨0, ?_⟩
  have : a ∈ (lieEval (TwoScale.auxField (Pf (gN hd hd0 hh (σP P)))
      (Qf (qN hd hd0 hh (σP P))) y) (0, 0)).comap (LinearMap.inl ℝ (Vt d) (Yt d wb)) := by
    rw [hS]; exact Submodule.mem_top
  simpa using this

/-- The nondegeneracy conditions of Lemma R are open in the slow point. -/
theorem isOpen_Gne : IsOpen {y : Yt d wb | Gne hd P y.2} := by
  have hc : ∀ A i, Continuous fun y : Yt d wb => Gi hd (σP P) y.2 (tin A) i := by
    intro A i
    have hσ' : Continuous (deriv (σP P)) := by
      have : deriv (σP P) = fun z => (derivative P).eval z := funext fun z => Polynomial.deriv P
      rw [this]; exact (derivative P).continuous
    have h0 : Continuous fun ϑ : (layered (dt d) wb).Param => Gi hd (σP P) ϑ (tin A) i := by
      unfold Gi
      refine continuous_finsetSum _ fun t _ => ?_
      have hw : Continuous fun θ : (layered (dt d) wb).Param => weight θ ⟨0, i⟩ t := by
        rw [weight_eq_weightL]; exact (weightL (G := layered (dt d) wb) _ t).continuous
      exact hw.mul (Graph.continuous_back P.continuous hσ' _ _ _)
    exact h0.comp continuous_snd
  have h1 : IsOpen {y : Yt d wb | ∀ i, ∃ A, Gi hd (σP P) y.2 (tin A) i ≠ 0} := by
    simp only [setOf_forall, setOf_exists]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_iUnion fun A => isOpen_ne_fun (hc A i) continuous_const
  have h2 : IsOpen {y : Yt d wb | P.natDegree = 2 → ∀ i k, i ≠ k →
      ∃ A, Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0} := by
    by_cases hn : P.natDegree = 2
    · have e : {y : Yt d wb | P.natDegree = 2 → ∀ i k, i ≠ k →
          ∃ A, Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0}
          = ⋂ i, ⋂ k, {y : Yt d wb | i ≠ k →
            ∃ A, Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0} := by
        ext y
        simp only [mem_setOf_eq, mem_iInter]
        exact ⟨fun H => H hn, fun H _ => H⟩
      rw [e]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_
      by_cases hik : i = k
      · have e2 : {y : Yt d wb | i ≠ k →
            ∃ A, Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0} = univ := by
          ext y; simp [hik]
        rw [e2]; exact isOpen_univ
      · have e2 : {y : Yt d wb | i ≠ k →
            ∃ A, Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0}
            = ⋃ A, {y : Yt d wb | Gi hd (σP P) y.2 (tin A) i + Gi hd (σP P) y.2 (tin A) k ≠ 0} := by
          ext y
          simp only [mem_setOf_eq, mem_iUnion]
          exact ⟨fun H => H hik, fun H _ => H⟩
        rw [e2]
        exact isOpen_iUnion fun A => isOpen_ne_fun (g := fun _ => (0 : ℝ))
          ((hc A i).add (hc A k)) continuous_const
    · simp [hn]
  exact h1.inter h2

end vert

end PolyStep

end ConservationLaws
