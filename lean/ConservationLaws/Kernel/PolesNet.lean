/-
The layered network with scalar input in the proof of Theorem `app-thm:kernel` (d) by poles
(sections/appendix/c-no-laws.tex, "Proof of Theorem `app-thm:kernel` (d)").

We use the parameter `Dilation.θ0` of the descent of `Dilation/DescentGen.lean`: biases zero
and all weights into the neuron `k` of the layer `n + 1` equal to a length `s_{n,k}`, so that the
pre-activations of the layer `n + 1` are `s_{n,k} g_n` with `g_0 = x` and
`g_{n+1} = Σ_k σ(s_{n,k} g_n)`. The rows have the direction `(1, …, 1)` and the lengths
`s_{n,k}`, as in the paper ("choose the direction of the row ..., and for the others the length
of the row").

* `Poles.GC`: the functions `g_n` as complex rational functions; `Poles.GC_ev`: they agree with
  the real functions `(Dilation.LT σ dn s n).1` at all real points, where they are regular.
* `Poles.Scales`: the lengths are positive and `s_{n,k'} ρ ≠ s_{n,k} ρ'` for `k ≠ k'` and poles
  `ρ, ρ'` of `σ`.
* `Poles.Vs`: the real functions which agree on `ℝ` with a complex rational function `v` with
  `v = O(g_n²)` at the poles of `g_n` and `v` regular elsewhere (the invariant of the descent).
* `Poles.varSpaces`: under `Poles.Scales`, the spaces `Poles.Vs` satisfy the hypotheses
  `Dilation.VarSpaces` of the descent; the separation of the neurons of a layer is
  `Poles.layer_step`.
-/
import ConservationLaws.Kernel.PolesEval
import ConservationLaws.Kernel.PolesGeneric
import ConservationLaws.Kernel.Rational

namespace ConservationLaws

namespace Poles

open Polynomial _root_.ConservationLaws.Dilation

noncomputable section

theorem ev_sum {a : ℂ} {ι : Type*} (T : Finset ι) (f : ι → RatFunc ℂ)
    (hf : ∀ i ∈ T, Reg a (f i)) :
    Reg a (∑ i ∈ T, f i) ∧ ev a (∑ i ∈ T, f i) = ∑ i ∈ T, ev a (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨?_, by simp [ev]⟩
    unfold Reg
    rw [Finset.sum_empty, (place (some a)).map_zero]
    exact le_top
  | insert i T hi ih =>
    have h1 := hf i (Finset.mem_insert_self i T)
    obtain ⟨h2, h3⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨h1.add h2, by rw [ev_add h1 h2, h3]⟩

theorem eval_map_ofReal (P : ℝ[X]) (z : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (z : ℂ) = ((P.eval z : ℝ) : ℂ) := by
  rw [eval_cx]
  exact aeval_algMap P z

variable {σ : ℝ → ℝ} (D : RatData σ)

/-- The numerator of `σ` over `ℂ`. -/
def pC : ℂ[X] := D.A.map (algebraMap ℝ ℂ)

/-- The denominator of `σ` over `ℂ`. -/
def qC : ℂ[X] := D.B.map (algebraMap ℝ ℂ)

theorem qC_ne_zero : qC D ≠ 0 := by
  intro h
  have hB : D.B ≠ 0 := by
    intro h0
    exact D.hB 0 (by rw [h0, eval_zero])
  exact hB ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h)

theorem isRoot_qC {ρ : ℂ} : (qC D).IsRoot ρ ↔ aeval ρ D.B = 0 := by
  rw [IsRoot.def, qC, eval_cx]

theorem pC_ne_of_root {ρ : ℂ} (h : (qC D).IsRoot ρ) : (pC D).eval ρ ≠ 0 := by
  rw [pC, eval_cx]
  exact (D.hnc ρ).resolve_right (not_not.mpr ((isRoot_qC D).mp h))

theorem isRoot_ζ : (qC D).IsRoot D.ζ := (isRoot_qC D).mpr D.hζB

theorem isRoot_conj_ζ : (qC D).IsRoot ((starRingEnd ℂ) D.ζ) := by
  rw [isRoot_qC]
  have h := Polynomial.aeval_algHom_apply (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) D.ζ D.B
  rw [D.hζB, map_zero] at h
  simpa using h

theorem ζ_ne_conj : D.ζ ≠ (starRingEnd ℂ) D.ζ := by
  intro h
  exact D.hζim (Complex.conj_eq_iff_im.mp h.symm)

theorem qC_eval_ofReal_ne (z : ℝ) : (qC D).eval (z : ℂ) ≠ 0 := by
  rw [qC, eval_map_ofReal]
  exact_mod_cast D.hB z

theorem wronskian_qC :
    derivative (pC D) * qC D - pC D * derivative (qC D) = D.N.map (algebraMap ℝ ℂ) := by
  simp only [pC, qC, RatData.N, Polynomial.derivative_map, Polynomial.map_sub,
    Polynomial.map_mul]

/-- The functions `g_n` as complex rational functions. -/
def GC (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) : ℕ → RatFunc ℂ
  | 0 => RatFunc.X
  | n + 1 => ∑ k ∈ Finset.range (dn (n + 1)),
      comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) (s n k) * GC dn s n)

theorem GC_succ (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (n : ℕ) :
    GC D dn s (n + 1) = ∑ k ∈ Finset.range (dn (n + 1)),
      comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n) := rfl

variable {D}

/-- The value of `σ(s u)` at a real point. -/
theorem ev_comp_scale {x : ℝ} {U : RatFunc ℂ} {g : ℝ} (hU : Reg x U) (hg : ev x U = g)
    (c : ℝ) : Reg x (comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) c * U)) ∧
      ev x (comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) c * U)) = ((σ (c * g) : ℝ) : ℂ) := by
  have hcU : Reg x (algebraMap ℂ (RatFunc ℂ) c * U) := (reg_const _ _).mul hU
  have hev : ev x (algebraMap ℂ (RatFunc ℂ) c * U) = ((c * g : ℝ) : ℂ) := by
    rw [ev_mul (reg_const _ _) hU, ev_const, hg]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := ev_comp hcU (pC D) (qC D) (by rw [hev]; exact qC_eval_ofReal_ne D _)
  refine ⟨h1, ?_⟩
  rw [h2, hev, pC, qC, eval_map_ofReal, eval_map_ofReal, D.hσ]
  push_cast
  rfl

/-- The value of `σ'(s u)` at a real point. -/
theorem ev_compDeriv_scale {x : ℝ} {U : RatFunc ℂ} {g : ℝ} (hU : Reg x U) (hg : ev x U = g)
    (c : ℝ) : Reg x (compDeriv (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) c * U)) ∧
      ev x (compDeriv (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) c * U)) =
        ((deriv σ (c * g) : ℝ) : ℂ) := by
  have hcU : Reg x (algebraMap ℂ (RatFunc ℂ) c * U) := (reg_const _ _).mul hU
  have hev : ev x (algebraMap ℂ (RatFunc ℂ) c * U) = ((c * g : ℝ) : ℂ) := by
    rw [ev_mul (reg_const _ _) hU, ev_const, hg]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := ev_compDeriv hcU (pC D) (qC D)
    (by rw [hev]; exact qC_eval_ofReal_ne D _)
  refine ⟨h1, ?_⟩
  rw [h2, hev, wronskian_qC, qC, eval_map_ofReal, eval_map_ofReal, (D.hasDeriv _).deriv]
  push_cast
  rfl

/-- **The complex `g_n` agree with the real ones** at all real points, where they are
regular. -/
theorem GC_ev (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Reg x (GC D dn s n) ∧ ev x (GC D dn s n) = (((LT σ dn s n).1 x : ℝ) : ℂ) := by
  induction n with
  | zero => exact ⟨reg_X _, by rw [GC, ev_X]; rfl⟩
  | succ n ih =>
    have hk := fun k => ev_comp_scale (D := D) ih.1 ih.2 (s n k)
    obtain ⟨h1, h2⟩ := ev_sum (a := (x : ℂ)) (Finset.range (dn (n + 1))) _
      (fun k _ => (hk k).1)
    refine ⟨h1, ?_⟩
    rw [GC_succ, h2, LT_succ_fst]
    push_cast
    exact Finset.sum_congr rfl fun k _ => (hk k).2


theorem place_const' (y : Option ℂ) : ∀ c : ℂ, c ≠ 0 → place y (algebraMap ℂ (RatFunc ℂ) c) = 0 :=
  fun _ hc => place_const y hc

variable (D) in
/-- **The conditions on the lengths of the rows**: positive, and `s_{n,k'} ρ ≠ s_{n,k} ρ'` for
`k ≠ k'` and poles `ρ, ρ'` of `σ`. -/
structure Scales (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ n k, 0 < s n k
  ratio : ∀ n, ∀ k < dn (n + 1), ∀ k' < dn (n + 1), k ≠ k' → ∀ ρ ρ', (qC D).IsRoot ρ →
    (qC D).IsRoot ρ' → (s n k' : ℂ) * ρ ≠ (s n k : ℂ) * ρ'
  dn_pos : ∀ n, 0 < dn n

section Gen

variable {dn : ℕ → ℕ} {s : ℕ → ℕ → ℝ}

/-- No cancellation of poles in `g_{n+1} = Σ_k σ(s_{n,k} g_n)`. -/
theorem Scales.place_GC_succ (hS : Scales D dn s) (n : ℕ) {k : ℕ} (hk : k < dn (n + 1))
    (y : Option ℂ)
    (hneg : place y (comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n)) < 0) :
    place y (GC D dn s (n + 1)) =
      place y (comp (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n)) :=
  val_sum_comp_eq (place y) (place_const' y) (qC_ne_zero D) (s n) (hS.pos n) (hS.ratio n) hk
    hneg

theorem Scales.min_le_next (hS : Scales D dn s) (n : ℕ) {k : ℕ} (hk : k < dn (n + 1))
    (y : Option ℂ) :
    min 0 (place y (GC D dn s (n + 1) ^ 2)) ≤
      min 0 (place y (comp (pC D) (qC D)
        (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n) ^ 2)) := by
  by_cases h : place y (comp (pC D) (qC D)
      (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n)) < 0
  · rw [(place y).map_pow, (place y).map_pow, hS.place_GC_succ n hk y h]
  · push Not at h
    have h0 : 0 ≤ place y (comp (pC D) (qC D)
        (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D dn s n) ^ 2) := by
      rw [(place y).map_pow]
      exact nsmul_nonneg h 2
    rw [min_eq_left h0]
    exact min_le_left _ _

/-- **Every `g_n` has a pole.** -/
theorem Scales.GC_pole (hS : Scales D dn s) (n : ℕ) : ∃ y, place y (GC D dn s n) < 0 := by
  induction n with
  | zero =>
    refine ⟨none, ?_⟩
    rw [GC, place_X_none]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  | succ n ih =>
    obtain ⟨y0, hy0⟩ := ih
    set U := algebraMap ℂ (RatFunc ℂ) (s n 0) * GC D dn s n
    have hs0 : ((s n 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hS.pos n 0).ne'
    have hU : place y0 U < 0 := by
      rw [(place y0).map_mul, place_const y0 hs0, zero_add]
      exact hy0
    have hnc : ∀ c : ℂ, U ≠ algebraMap ℂ (RatFunc ℂ) c := fun c h => by
      rw [h] at hU
      exact absurd (val_const_nonneg (place y0) (place_const' y0) c) (not_le.mpr hU)
    obtain ⟨y, hy⟩ := exists_pos_place_sub hnc D.ζ
    have hneg := place_comp_neg hnc (qC_ne_zero D) (isRoot_ζ D) (pC_ne_of_root D (isRoot_ζ D)) hy
    exact ⟨y, by rw [hS.place_GC_succ n (hS.dn_pos _) y hneg]; exact hneg⟩

variable (D dn s) in
/-- The space of the variations of the pre-activations of the layer `n + 1`: real functions which
agree on `ℝ` with a complex rational function `v` with `v = O(g_n²)` at the poles of `g_n` and
`v` regular elsewhere. -/
def Vs (n : ℕ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ F : RatFunc ℂ, (∀ x : ℝ, Reg x F ∧ ev x F = ((f x : ℝ) : ℂ)) ∧
    ∀ y, min 0 (place y (GC D dn s n ^ 2)) ≤ place y F}
  add_mem' := by
    rintro f g ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
    refine ⟨F + G, fun x => ⟨(hF x).1.add (hG x).1, ?_⟩, fun y => ?_⟩
    · rw [ev_add (hF x).1 (hG x).1, (hF x).2, (hG x).2, Pi.add_apply]
      push_cast
      rfl
    · exact le_trans (le_min (hF' y) (hG' y)) ((place y).map_add _ _)
  zero_mem' := by
    refine ⟨0, fun x => ⟨?_, by simp [ev]⟩, fun y => by simp⟩
    unfold Reg
    rw [(place (some (x : ℂ))).map_zero]
    exact le_top
  smul_mem' := by
    rintro c f ⟨F, hF, hF'⟩
    refine ⟨algebraMap ℂ (RatFunc ℂ) (c : ℂ) * F,
      fun x => ⟨(reg_const _ _).mul (hF x).1, ?_⟩, fun y => ?_⟩
    · rw [ev_mul (reg_const _ _) (hF x).1, ev_const, (hF x).2, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    · rw [(place y).map_mul]
      exact le_trans (hF' y) (le_add_of_nonneg_left (val_const_nonneg _ (place_const' y) _))

theorem one_mem_Vs (n : ℕ) : (fun _ : ℝ => (1 : ℝ)) ∈ Vs D dn s n := by
  refine ⟨1, fun x => ⟨?_, by simp [ev]⟩, fun y => ?_⟩
  · unfold Reg
    rw [(place (some (x : ℂ))).map_one]
  · rw [(place y).map_one]
    exact min_le_left _ _

theorem place_scale_sq (y : Option ℂ) {c : ℝ} (hc : c ≠ 0) (G : RatFunc ℂ) :
    place y ((algebraMap ℂ (RatFunc ℂ) (c : ℂ) * G) ^ 2) = place y (G ^ 2) := by
  rw [mul_pow, (place y).map_mul, (place y).map_pow (algebraMap ℂ (RatFunc ℂ) (c : ℂ)),
    place_const y (by exact_mod_cast hc), nsmul_zero, zero_add]



/-- **The separation of the neurons of a layer by poles** (the hypothesis `Dilation.Sep` of the
descent, on `[0, 1]`): this is `Poles.layer_step`. -/
theorem Scales.sep (hS : Scales D dn s) (n : ℕ) :
    Sep σ (LT σ dn s n).1 (Vs D dn s n) (dn (n + 1)) (s n) := by
  refine ⟨fun k => (hS.pos n k).ne', fun c0 c v hv hEq => ?_⟩
  set m := dn (n + 1)
  set G := GC D dn s n
  have hFex : ∀ k, ∃ F : RatFunc ℂ, k < m →
      (∀ x : ℝ, Reg x F ∧ ev x F = ((v k x : ℝ) : ℂ)) ∧
        ∀ y, min 0 (place y (G ^ 2)) ≤ place y F := fun k => by
    by_cases hk : k < m
    · obtain ⟨F, hF⟩ := hv k hk
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose F hF using hFex
  have hsC : ∀ k, ((s n k : ℝ) : ℂ) ≠ 0 := fun k => by exact_mod_cast (hS.pos n k).ne'
  let u : Fin m → RatFunc ℂ := fun i => algebraMap ℂ (RatFunc ℂ) (s n i) * G
  have hvar : ∑ i : Fin m, term (pC D) (qC D) ((c i : ℝ) : ℂ) 1 (u i) (F i) +
      algebraMap ℂ (RatFunc ℂ) ((c0 : ℝ) : ℂ) = 0 := by
    refine eq_zero_of_ev (S := (fun x : ℝ => (x : ℂ)) '' Set.Icc 0 1)
      ((Set.Icc_infinite zero_lt_one).image Complex.ofReal_injective.injOn) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hg := GC_ev (D := D) dn s n x
    have hterm : ∀ i : Fin m, Reg x (term (pC D) (qC D) ((c i : ℝ) : ℂ) 1 (u i) (F i)) ∧
        ev x (term (pC D) (qC D) ((c i : ℝ) : ℂ) 1 (u i) (F i)) =
          ((c i * σ (s n i * (LT σ dn s n).1 x) +
            v i x * deriv σ (s n i * (LT σ dn s n).1 x) : ℝ) : ℂ) := by
      intro i
      obtain ⟨h1, h2⟩ := ev_comp_scale hg.1 hg.2 (s n i)
      obtain ⟨h3, h4⟩ := ev_compDeriv_scale hg.1 hg.2 (s n i)
      obtain ⟨h5, h6⟩ := (hF i i.2).1 x
      unfold term
      refine ⟨((reg_const _ _).mul h1).add (((reg_const _ _).mul h3).mul h5), ?_⟩
      rw [ev_add ((reg_const _ _).mul h1) (((reg_const _ _).mul h3).mul h5),
        ev_mul (reg_const _ _) h1, ev_mul ((reg_const _ _).mul h3) h5,
        ev_mul (reg_const _ _) h3, ev_const, ev_const, h2, h4, h6]
      push_cast
      ring
    obtain ⟨hs1, hs2⟩ := ev_sum Finset.univ _ (fun i _ => (hterm i).1)
    refine ⟨hs1.add (reg_const _ _), ?_⟩
    rw [ev_add hs1 (reg_const _ _), hs2, ev_const, Finset.sum_congr rfl (fun i _ => (hterm i).2)]
    have h' := congrArg (fun r : ℝ => (r : ℂ)) (hEq x hx)
    rw [Finset.sum_range] at h'
    push_cast at h' ⊢
    linear_combination h'
  obtain ⟨hi, hc0⟩ := layer_step place (fun y c hc => place_const y hc)
    (fun f hf => exists_eq_const_of_regular hf) (J := Fin m) (qC_ne_zero D)
    (fun ρ hρ => pC_ne_of_root D hρ) (ζ_ne_conj D) (isRoot_ζ D) (isRoot_conj_ζ D)
    (u := u) (v := fun i => F i) (w := fun _ => 1) (dw := fun i => ((c i : ℝ) : ℂ))
    (db := ((c0 : ℝ) : ℂ)) (fun _ => one_ne_zero)
    (fun i => by
      obtain ⟨y, hy⟩ := hS.GC_pole n
      exact ⟨y, by rw [(place y).map_mul, place_const y (hsC i), zero_add]; exact hy⟩)
    (fun i y => by
      show min 0 (place y ((algebraMap ℂ (RatFunc ℂ) ((s n i : ℝ) : ℂ) * G) ^ 2)) ≤ _
      rw [place_scale_sq y (hS.pos n i).ne']
      exact (hF i i.2).2 y)
    (fun i k hki y hy => by
      rcases hy with hy | hy
      · exact comp_nonneg_of_ratio (place y) (place_const' y) (qC_ne_zero D) (hsC i) (hsC k) hy
          (fun ρ' hρ' => hS.ratio n i i.2 k k.2 (fun e => hki (Fin.ext e.symm)) _ _
            (isRoot_ζ D) hρ')
      · exact comp_nonneg_of_ratio (place y) (place_const' y) (qC_ne_zero D) (hsC i) (hsC k) hy
          (fun ρ' hρ' => hS.ratio n i i.2 k k.2 (fun e => hki (Fin.ext e.symm)) _ _
            (isRoot_conj_ζ D) hρ'))
    hvar
  refine ⟨by exact_mod_cast hc0, fun k hk => by exact_mod_cast (hi ⟨k, hk⟩).1,
    fun k hk x hx => ?_⟩
  have h0 : F k = 0 := (hi ⟨k, hk⟩).2
  have := ((hF k hk).1 x).2
  rw [h0] at this
  simp only [ev, RatFunc.eval_zero] at this
  exact_mod_cast this.symm

end Gen

section Net

open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop} {s : ℕ → ℕ → ℝ}

/-- **The hypotheses of the descent hold for the spaces `Poles.Vs`.** -/
theorem Scales.varSpaces (hS : Scales D (dn d) s) : VarSpaces σ d s (Vs D (dn d) s) where
  one0 := one_mem_Vs 0
  id0 := ⟨RatFunc.X, fun x => ⟨reg_X _, by rw [ev_X]⟩,
    fun y => min_zero_val_sq_le_val (place y) RatFunc.X⟩
  one n := one_mem_Vs (n + 1)
  comp n k hk := ⟨_, fun x => ev_comp_scale (GC_ev (D := D) (dn d) s n x).1
      (GC_ev (D := D) (dn d) s n x).2 (s n k),
    fun y => le_trans (hS.min_le_next n hk y) (min_zero_val_sq_le_val (place y) _)⟩
  mul n k hk v hv := by
    obtain ⟨F, hF, hF'⟩ := hv
    have hg := fun x => GC_ev (D := D) (dn d) s n x
    refine ⟨compDeriv (pC D) (qC D) (algebraMap ℂ (RatFunc ℂ) (s n k) * GC D (dn d) s n) * F,
      fun x => ⟨(ev_compDeriv_scale (hg x).1 (hg x).2 (s n k)).1.mul (hF x).1, ?_⟩,
      fun y => le_trans (hS.min_le_next n hk y) ?_⟩
    · rw [ev_mul (ev_compDeriv_scale (hg x).1 (hg x).2 (s n k)).1 (hF x).1,
        (ev_compDeriv_scale (hg x).1 (hg x).2 (s n k)).2, (hF x).2]
      push_cast
      rfl
    · refine min_le_val_compDeriv_mul (place y) (place_const' y) (qC_ne_zero D)
        (fun ρ hρ => pC_ne_of_root D hρ) ?_
      rw [place_scale_sq y (hS.pos n k).ne']
      exact hF' y
  sep n := hS.sep n

/-- **The kernel vanishes at `θ0`** (scalar input, with or without biases), for lengths of the
rows satisfying `Poles.Scales`. -/
theorem kernel_θ0_poles (hS : Scales D (dn d) s) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h) : ((layered d wb).family σ ∅).kernel (θ0 d wb s) = ⊥ :=
  kernel_θ0' D.analytic hd hS.varSpaces hd0 hh

end Net

end

end Poles

end ConservationLaws
