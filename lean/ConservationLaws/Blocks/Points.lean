/-
Finite-dimensional spaces of functions: finitely many points determine the functions, a
polynomial curve passes through given points, and a basis `1, φ_1, …, φ_r` inside a finite
generating set.
Paper: Proposition `prop:glue` (c), proof (the initial space "has finite dimension", and the
inputs may be restricted to a curve on which it restricts injectively).
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fin.Tuple.Basic

namespace ConservationLaws

namespace Blocks

open Set Module

variable {X : Type*}

/-- **Finitely many points determine the elements of a finite-dimensional space of functions.**
-/
theorem exists_points_of_finiteDimensional (W : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ W] :
    ∃ (N : ℕ) (p : Fin N → X), ∀ w ∈ W, (∀ j, w (p j) = 0) → w = 0 := by
  classical
  -- the evaluations at the points of `X`, as functionals on `W`
  set ev : X → Module.Dual ℝ W := fun x => (LinearMap.proj x).comp W.subtype with hev
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (range ev)
  have hbfin : b.Finite := hbli.setFinite
  choose xof hxof using fun f : b => hbsub f.2
  have : Fintype b := hbfin.fintype
  set e := Fintype.equivFin b
  refine ⟨Fintype.card b, fun j => xof (e.symm j), fun w hw h0 => ?_⟩
  have hb0 : ∀ f ∈ b, f ⟨w, hw⟩ = 0 := by
    intro f hf
    have := h0 (e ⟨f, hf⟩)
    simp only [Equiv.symm_apply_apply] at this
    calc f ⟨w, hw⟩ = ev (xof ⟨f, hf⟩) ⟨w, hw⟩ := by rw [hxof]
      _ = w (xof ⟨f, hf⟩) := rfl
      _ = 0 := this
  have hspan : ∀ f ∈ Submodule.span ℝ b, f ⟨w, hw⟩ = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hb0 f hf
    | zero => rfl
    | add f g _ _ hf hg => simp [hf, hg]
    | smul c f _ hf => simp [hf]
  funext x
  have := hspan (ev x) (hbspan ▸ Submodule.subset_span ⟨x, rfl⟩)
  simpa [hev] using this

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **A polynomial curve through finitely many points**, at parameters in `[0, 1]`. -/
theorem exists_analytic_curve_through {N : ℕ} (p : Fin N → X) :
    ∃ xc : ℝ → X, (∀ ξ, AnalyticAt ℝ xc ξ) ∧ ∀ j, ∃ t ∈ Icc (0 : ℝ) 1, xc t = p j := by
  classical
  set t : Fin N → ℝ := fun j => 1 / ((j : ℝ) + 1) with ht
  have htinj : Function.Injective t := by
    intro i j hij
    simp only [ht, one_div] at hij
    have : (i : ℝ) + 1 = (j : ℝ) + 1 := inv_injective hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  set L : Fin N → ℝ → ℝ := fun j ξ => ∏ k ∈ Finset.univ.erase j, (ξ - t k) / (t j - t k)
  refine ⟨fun ξ => ∑ j, L j ξ • p j, fun ξ => ?_, fun j => ⟨t j, ⟨?_, ?_⟩, ?_⟩⟩
  · refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    refine AnalyticAt.smul ?_ analyticAt_const
    refine Finset.analyticAt_fun_prod _ fun k _ => ?_
    exact (analyticAt_id.sub analyticAt_const).div_const
  · simp only [ht]; positivity
  · simp only [ht]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  · show ∑ j', L j' (t j) • p j' = p j
    rw [Finset.sum_eq_single j]
    · have : L j (t j) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : t j - t k ≠ 0 := sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hk) (htinj h).symm
        exact div_self hkj
      rw [this, one_smul]
    · intro i _ hij
      have : L i (t j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩) ?_
        simp
      rw [this, zero_smul]
    · simp

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- **A basis `1, φ_1, …, φ_r` inside a finite set of functions** containing `1` and a
nonconstant function: the `φ_i` belong to the set, `1, φ_1, …, φ_r` are linearly independent,
and every element of the set is a combination of them; `r ≥ 1`. -/
theorem exists_basis_one {T : Set (X → ℝ)} (hT : T.Finite) (h1 : (fun _ => (1 : ℝ)) ∈ T)
    (hnc : ∃ f ∈ T, ∃ x x', f x ≠ f x') :
    ∃ (r : ℕ) (φ : Fin r → X → ℝ), 0 < r ∧ (∀ i, φ i ∈ T) ∧
      (∀ (c₀ : ℝ) (c : Fin r → ℝ), (∀ x, c₀ + ∑ i, c i * φ i x = 0) → c₀ = 0 ∧ ∀ i, c i = 0) ∧
      T ⊆ Submodule.span ℝ (insert (fun _ => (1 : ℝ)) (range φ)) := by
  classical
  set one : X → ℝ := fun _ => 1 with hone
  have hone0 : one ≠ 0 := fun h => one_ne_zero (congrFun h (hnc.choose_spec.2.choose))
  have hs : LinearIndepOn ℝ id ({one} : Set (X → ℝ)) := (linearIndepOn_singleton_iff ℝ).mpr hone0
  obtain ⟨b, hbT, h1b, hTb, hbli⟩ := exists_linearIndepOn_id_extension hs
    (Set.singleton_subset_iff.mpr h1)
  have hbfin : (b \ {one}).Finite := (hT.subset hbT).sdiff
  set F := hbfin.toFinset
  set r := F.card
  set e := F.equivFin
  set φ : Fin r → X → ℝ := fun i => (e.symm i : X → ℝ) with hφ
  have hφmem : ∀ i, φ i ∈ b \ {one} := fun i => hbfin.mem_toFinset.mp (e.symm i).2
  have hbsub : b ⊆ insert one (range φ) := by
    intro f hf
    by_cases h : f = one
    · exact Or.inl h
    · refine Or.inr ⟨e ⟨f, hbfin.mem_toFinset.mpr ⟨hf, h⟩⟩, ?_⟩
      simp [hφ]
  have hTspan : T ⊆ Submodule.span ℝ (insert one (range φ)) :=
    hTb.trans (Submodule.span_mono hbsub)
  refine ⟨r, φ, ?_, fun i => hbT (hφmem i).1, ?_, hTspan⟩
  · by_contra hr
    have hr0 : r = 0 := by omega
    obtain ⟨f, hf, x, x', hne⟩ := hnc
    have hfs := hTspan hf
    have hrange : range φ = ∅ := by
      rw [Set.range_eq_empty_iff]
      rw [hr0]
      infer_instance
    have hins : insert one (range φ) = {one} := by ext f; simp [hrange]
    rw [hins, SetLike.mem_coe, Submodule.mem_span_singleton] at hfs
    obtain ⟨c, rfl⟩ := hfs
    exact hne (by simp [hone])
  · intro c₀ c hc
    -- the family `1, φ_1, …, φ_r` is a reindexing of part of `b`
    set g : Fin (r + 1) → b := Fin.cons ⟨one, h1b rfl⟩ fun i => ⟨φ i, (hφmem i).1⟩ with hg
    have hginj : Function.Injective g := by
      intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · exfalso
        have : one = φ j' := by simpa [hg] using congrArg Subtype.val hij
        exact (hφmem j').2 this.symm
      · exfalso
        have : φ i' = one := by simpa [hg] using congrArg Subtype.val hij
        exact (hφmem i').2 this
      · have h' : φ i' = φ j' := by simpa [hg] using congrArg Subtype.val hij
        have : e.symm i' = e.symm j' := Subtype.ext h'
        rw [e.symm.injective this]
    have hli : LinearIndependent ℝ (fun j => ((g j : b) : X → ℝ)) :=
      (LinearIndepOn.linearIndependent hbli).comp g hginj
    have hsum : ∑ j, (Fin.cons c₀ c : Fin (r + 1) → ℝ) j • ((g j : b) : X → ℝ) = 0 := by
      rw [Fin.sum_univ_succ]
      funext x
      simpa [hg, hone] using hc x
    have h0 := Fintype.linearIndependent_iff.mp hli _ hsum
    exact ⟨by simpa using h0 0, fun i => by simpa using h0 i.succ⟩

end Blocks

end ConservationLaws
