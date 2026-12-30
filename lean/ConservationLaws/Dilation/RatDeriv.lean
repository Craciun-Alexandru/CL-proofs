/-
"When the derivative alone is rational" in Section `an-dilation` of Appendix
`sec:appendix-analytic` (sections/appendix/c2-analytic.tex): `σ` real analytic, `σ' = P/Q`
rational, `σ` not rational. The tangent kernel is zero at a parameter of the same kind as in
`Dilation/Descent.lean`, and the Lie rank is full there.
-/
import ConservationLaws.Dilation.Descent
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- The normal form of the class: `σ' = P/Q` with `Q` without real zeros, a complex zero `ζ` of
`Q` which is not a zero of `P`, and `σ` transcendental over the polynomials. -/
structure RatDerivData (σ : ℝ → ℝ) where
  P : ℝ[X]
  Q : ℝ[X]
  hQ : ∀ z : ℝ, Q.eval z ≠ 0
  hd : ∀ z : ℝ, deriv σ z = P.eval z / Q.eval z
  ζ : ℂ
  hζ : aeval ζ Q = 0
  hPζ : aeval ζ P ≠ 0
  htr : ∀ (N : ℕ) (p : Fin (N + 1) → ℝ[X]),
    (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0

theorem aeval_ofReal (p : ℝ[X]) (r : ℝ) : aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) :=
  Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval r p

theorem RatDerivData.im_ne {σ : ℝ → ℝ} (A : RatDerivData σ) : A.ζ.im ≠ 0 := by
  intro h
  have e : A.ζ = (A.ζ.re : ℂ) := Complex.ext rfl (by simp [h])
  have h1 := A.hζ
  rw [e, aeval_ofReal] at h1
  exact A.hQ _ (by exact_mod_cast h1)

/-! ### Spaces of products with powers -/

/-- The span of the products `g^i w`, `i ≤ D`, `w ∈ W`. -/
noncomputable def powSpace (g : ℝ → ℝ) (W : Submodule ℝ (ℝ → ℝ)) (D : ℕ) :
    Submodule ℝ (ℝ → ℝ) :=
  ⨆ i : Fin (D + 1), W.map (LinearMap.mulLeft ℝ (g ^ (i : ℕ)))

instance powSpace_finite (g : ℝ → ℝ) (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W] (D : ℕ) :
    Module.Finite ℝ (powSpace g W D) := by
  unfold powSpace
  infer_instance

theorem pow_mul_mem_powSpace {g : ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {D i : ℕ} (hi : i ≤ D)
    {w : ℝ → ℝ} (hw : w ∈ W) : (fun x => g x ^ i * w x) ∈ powSpace g W D :=
  (le_iSup (fun i : Fin (D + 1) => W.map (LinearMap.mulLeft ℝ (g ^ (i : ℕ)))) ⟨i, by omega⟩)
    ⟨w, hw, rfl⟩

theorem eval_mul_mem_powSpace {g : ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {D : ℕ} (p : ℝ[X])
    (hp : p.natDegree ≤ D) {w : ℝ → ℝ} (hw : w ∈ W) :
    (fun x => p.eval (g x) * w x) ∈ powSpace g W D := by
  have e : (fun x => p.eval (g x) * w x)
      = ∑ i ∈ range (D + 1), p.coeff i • (fun x => g x ^ i * w x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (pow_mul_mem_powSpace (by have := mem_range.mp hi; omega) hw)

theorem powSpace_le_An {S : Set ℝ} {g : ℝ → ℝ} (hg : g ∈ An S) {W : Submodule ℝ (ℝ → ℝ)}
    (hW : W ≤ An S) (D : ℕ) : powSpace g W D ≤ An S := by
  refine iSup_le fun i => ?_
  rintro _ ⟨w, hw, rfl⟩
  have h1 : AnalyticOnNhd ℝ (g ^ (i : ℕ)) S := AnalyticOnNhd.pow hg _
  exact h1.mul (hW hw)

/-- `p(t z)` as a polynomial in `z`. -/
noncomputable def scl (p : ℝ[X]) (t : ℝ) : ℝ[X] := p.comp (C t * X)

theorem eval_scl (p : ℝ[X]) (t z : ℝ) : (scl p t).eval z = p.eval (t * z) := by
  simp [scl]

theorem natDegree_scl_le (p : ℝ[X]) (t : ℝ) : (scl p t).natDegree ≤ p.natDegree := by
  unfold scl
  refine natDegree_comp_le.trans ?_
  calc p.natDegree * (C t * X).natDegree ≤ p.natDegree * 1 :=
        Nat.mul_le_mul_left _ ((natDegree_C_mul_le t X).trans natDegree_X_le)
    _ = p.natDegree := mul_one _

theorem aeval_scl (p : ℝ[X]) (t : ℝ) (z : ℂ) : aeval z (scl p t) = aeval ((t : ℂ) * z) p := by
  unfold scl
  rw [aeval_comp]
  simp

/-! ### The properties of the scales of one layer -/

/-- `1` and the functions `σ(s_k g)`, `k < m`, are independent with coefficients in `E`. -/
def LI1 (σ : ℝ → ℝ) (g : ℝ → ℝ) (E : Submodule ℝ (ℝ → ℝ)) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ (e0 : ℝ → ℝ) (e : ℕ → ℝ → ℝ), e0 ∈ E → (∀ k < m, e k ∈ E) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, e0 x + ∑ k ∈ range m, e k x * σ (s k * g x) = 0) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, e0 x = 0) ∧ ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, e k x = 0

/-- No quotient of two scales moves the zero `ζ` of `Q` to a zero of `Q`. -/
def Ratio {σ : ℝ → ℝ} (A : RatDerivData σ) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ k < m, ∀ k' < m, k ≠ k' → aeval ((s k' : ℂ) * (A.ζ / (s k : ℂ))) A.Q ≠ 0

/-- The powers `g^d`, `d ≤ N`, are independent with coefficients in `F`. -/
def PG (g : ℝ → ℝ) (F : Submodule ℝ (ℝ → ℝ)) (N : ℕ) : Prop :=
  ∀ w : ℕ → ℝ → ℝ, (∀ d, w d ∈ F) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ d ∈ range (N + 1), w d x * g x ^ d = 0) →
    ∀ d ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, w d x = 0

/-- The property of a pair `(g, V)` which is passed from layer to layer: `V ⊆ F + ℝ g` for a
space `F ∋ 1` over which the powers of `g` up to `N` are independent. -/
def Inv (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (N : ℕ) : Prop :=
  ∃ F : Submodule ℝ (ℝ → ℝ), (fun _ : ℝ => (1 : ℝ)) ∈ F ∧ V ≤ F ⊔ Submodule.span ℝ {g} ∧
    PG g F N

theorem pow_htr {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (N : ℕ) (i : Fin (N + 1)) :
    AnalyticAt ℝ (fun z => σ z ^ (i : ℕ)) 0 := (hσ 0 (Set.mem_univ _)).pow _

/-- One more neuron: for all small `t ≠ 0` the scales `s_0, …, s_{m-1}, t` are again good. -/
theorem step_eventually {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatDerivData σ)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) (E : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) {m : ℕ} {s : ℕ → ℝ}
    (hs0 : ∀ k, s k ≠ 0) (hR : Ratio A m s) (hLI : LI1 σ g E m s) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), (∀ k, (fun k => if k = m then t else s k) k ≠ 0) ∧
      Ratio A (m + 1) (fun k => if k = m then t else s k) ∧
      LI1 σ g E (m + 1) (fun k => if k = m then t else s k) := by
  -- the dilation test for `1, σ`
  set Ek : Submodule ℝ (ℝ → ℝ) :=
    E ⊔ ⨆ k : Fin m, E.map (LinearMap.mulLeft ℝ (fun x => σ (s k * g x))) with hEk
  have hEkAn : Ek ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hE (iSup_le fun k => ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (comp_mem_An hσ hg (s k)).mul (hE hw)
  have hdil := dilation_sub (q := 1 + 1) (f := fun i z => σ z ^ (i : ℕ)) zero_lt_one
    (pow_htr hσ 1) (A.htr 1) hg hgc Ek hEkAn
  -- the quotients
  have hr1 : ∀ k < m, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), aeval ((t : ℂ) * (A.ζ / (s k : ℂ))) A.Q ≠ 0 := by
    intro k _
    have hc : Continuous (fun t : ℝ => aeval ((t : ℂ) * (A.ζ / (s k : ℂ))) A.Q) :=
      (Polynomial.continuous_aeval A.Q).comp (by fun_prop)
    have h0 : aeval (((0 : ℝ) : ℂ) * (A.ζ / (s k : ℂ))) A.Q ≠ 0 := by
      have e : ((0 : ℝ) : ℂ) * (A.ζ / (s k : ℂ)) = ((0 : ℝ) : ℂ) := by simp
      rw [e, aeval_ofReal]
      exact_mod_cast A.hQ 0
    exact (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  have hdeg : 0 < (A.Q.map (algebraMap ℝ ℂ)).degree := by
    rw [degree_map]
    by_contra hcon
    have hC := eq_C_of_degree_le_zero (not_lt.mp hcon)
    have h1 := A.hζ
    rw [hC, aeval_C] at h1
    have h2 := A.hQ 0
    rw [hC, eval_C] at h2
    exact h2 (by simpa using h1)
  have hr2 : ∀ k < m, ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), aeval ((s k : ℂ) * (A.ζ / (t : ℂ))) A.Q ≠ 0 := by
    intro k _
    have hne : (s k : ℂ) * A.ζ ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hs0 k) ?_
      intro h
      exact A.im_ne (by rw [h]; rfl)
    have ht1 : Tendsto (fun t : ℝ => ‖(s k : ℂ) * (A.ζ / (t : ℂ))‖) (𝓝[≠] (0 : ℝ)) atTop := by
      have h1 : Tendsto (fun t : ℝ => ‖(s k : ℂ) * A.ζ‖ * ‖t⁻¹‖) (𝓝[≠] (0 : ℝ)) atTop :=
        tendsto_norm_inv_nhdsNE_zero_atTop.const_mul_atTop (norm_pos_iff.mpr hne)
      refine h1.congr fun t => ?_
      rw [← mul_div_assoc, norm_div, norm_inv, Complex.norm_real, div_eq_mul_inv]
    have ht2 := (A.Q.map (algebraMap ℝ ℂ)).tendsto_norm_atTop hdeg ht1
    filter_upwards [ht2.eventually_gt_atTop 0] with t ht
    intro h
    rw [aeval_def, eval₂_eq_eval_map] at h
    rw [h, norm_zero] at ht
    exact lt_irrefl _ ht
  have hr1' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ k < m, aeval ((t : ℂ) * (A.ζ / (s k : ℂ))) A.Q ≠ 0 := by
    have := (eventually_all_finset (range m)).mpr (fun k hk => hr1 k (mem_range.mp hk))
    filter_upwards [this] with t ht k hk using ht k (mem_range.mpr hk)
  have hr2' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ∀ k < m, aeval ((s k : ℂ) * (A.ζ / (t : ℂ))) A.Q ≠ 0 := by
    have := (eventually_all_finset (range m)).mpr (fun k hk => hr2 k (mem_range.mp hk))
    filter_upwards [this] with t ht k hk using ht k (mem_range.mpr hk)
  filter_upwards [hdil, hr1', hr2', eventually_mem_nhdsWithin] with t ht h1 h2 ht0
  have ht0' : t ≠ 0 := ht0
  refine ⟨fun k => ?_, ?_, ?_⟩
  · show (if k = m then t else s k) ≠ 0
    split_ifs
    · exact ht0'
    · exact hs0 k
  · intro k hk k' hk' hkk'
    show aeval (((if k' = m then t else s k' : ℝ) : ℂ)
      * (A.ζ / ((if k = m then t else s k : ℝ) : ℂ))) A.Q ≠ 0
    by_cases e1 : k = m
    · have e2 : k' ≠ m := fun h => hkk' (e1.trans h.symm)
      rw [if_pos e1, if_neg e2]
      exact h2 k' (by omega)
    · by_cases e2 : k' = m
      · rw [if_neg e1, if_pos e2]
        exact h1 k (by omega)
      · rw [if_neg e1, if_neg e2]
        exact hR k (by omega) k' (by omega) hkk'
  · intro e0 e he0 he hrel
    have hsum : ∀ x, ∑ k ∈ range m, e k x * σ ((if k = m then t else s k) * g x)
        = ∑ k ∈ range m, e k x * σ (s k * g x) := by
      intro x
      refine sum_congr rfl fun k hk => ?_
      have hkm : k ≠ m := (mem_range.mp hk).ne
      simp only [hkm, ite_false]
    have hw0 : (fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x)) ∈ Ek := by
      have e' : (fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x))
          = e0 + ∑ k ∈ range m, (fun x => σ (s k * g x) * e k x) := by
        funext x
        simp only [Pi.add_apply, Finset.sum_apply]
        congr 1
        exact sum_congr rfl fun k _ => mul_comm _ _
      rw [e']
      refine Submodule.add_mem _ (le_sup_left (a := E) he0) (Submodule.sum_mem _ fun k hk => ?_)
      have hk' := mem_range.mp hk
      refine (le_sup_right : _ ≤ Ek) ?_
      exact (le_iSup (fun k : Fin m => E.map (LinearMap.mulLeft ℝ (fun x => σ (s k * g x))))
        ⟨k, hk'⟩) ⟨e k, he k (by omega), rfl⟩
    have key := ht ![fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x), e m]
      (fun i => by
        fin_cases i
        · exact hw0
        · exact le_sup_left (a := E) (he m (by omega)))
      (fun x hx => by
        have h3 := hrel x hx
        rw [sum_range_succ, hsum x] at h3
        simp only [ite_true] at h3
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
          pow_zero, pow_one, mul_one]
        linarith)
    have k0 := key 0
    have k1 := key 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1
    obtain ⟨h0, hk⟩ := hLI e0 e he0 (fun k hk => he k (by omega)) k0
    refine ⟨h0, fun k hk' => ?_⟩
    rcases Nat.lt_or_ge k m with hlt | hge
    · exact hk k hlt
    · obtain rfl : k = m := by omega
      exact k1

/-- Good scales for `m` neurons. -/
theorem exists_good {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatDerivData σ)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) (E : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (m : ℕ) :
    ∃ s : ℕ → ℝ, (∀ k, s k ≠ 0) ∧ Ratio A m s ∧ LI1 σ g E m s := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun k hk => by omega, fun e0 e _ _ hrel => ⟨?_, ?_⟩⟩
    · intro x hx
      simpa using hrel x hx
    · intro k hk
      omega
  | succ m ih =>
    obtain ⟨s, hs0, hR, hLI⟩ := ih
    obtain ⟨t, ht⟩ := (step_eventually hσ A hg hgc E hE hs0 hR hLI).exists
    exact ⟨_, ht⟩

/-- **Separation for one layer.** If the scales are good and `(g, V)` has the property `Inv`,
then `c_0 + ∑_k (c_k σ(s_k g) + v_k σ'(s_k g)) = 0` with `v_k ∈ V` forces `c_0 = 0`, `c_k = 0`,
`v_k = 0`. -/
theorem sep_of {σ : ℝ → ℝ} (A : RatDerivData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)}
    (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ} {s : ℕ → ℝ} (hs0 : ∀ k, s k ≠ 0)
    (hR : Ratio A m s) {δ : ℕ} (hPδ : A.P.natDegree ≤ δ) (hQδ : A.Q.natDegree ≤ δ)
    (hLI : LI1 σ g (powSpace g V ((m + 1) * δ)) m s) (hInv : Inv g V ((m + 1) * δ + 1)) :
    Sep σ g V m s := by
  refine ⟨hs0, fun c0 c v hv hrel => ?_⟩
  obtain ⟨F, h1F, hVF, hPG⟩ := hInv
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set Pp : ℝ[X] := ∏ k ∈ range m, scl A.Q (s k) with hPp
  set Ψ : ℕ → ℝ[X] := fun k => scl A.P (s k) * ∏ j ∈ (range m).erase k, scl A.Q (s j) with hΨ
  have hPpdeg : Pp.natDegree ≤ (m + 1) * δ := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ range m, (scl A.Q (s k)).natDegree ≤ ∑ k ∈ range m, δ :=
          Finset.sum_le_sum fun k _ => (natDegree_scl_le _ _).trans hQδ
      _ = m * δ := by simp
      _ ≤ (m + 1) * δ := Nat.mul_le_mul_right _ (Nat.le_succ m)
  have hΨdeg : ∀ k, (Ψ k).natDegree ≤ (m + 1) * δ := by
    intro k
    refine natDegree_mul_le.trans ?_
    have h1 : (scl A.P (s k)).natDegree ≤ δ := (natDegree_scl_le _ _).trans hPδ
    have h2 : (∏ j ∈ (range m).erase k, scl A.Q (s j)).natDegree ≤ m * δ := by
      refine (natDegree_prod_le _ _).trans ?_
      calc ∑ j ∈ (range m).erase k, (scl A.Q (s j)).natDegree
          ≤ ∑ j ∈ (range m).erase k, δ :=
            Finset.sum_le_sum fun j _ => (natDegree_scl_le _ _).trans hQδ
        _ = ((range m).erase k).card * δ := by simp
        _ ≤ m * δ := by
            refine Nat.mul_le_mul_right _ ?_
            calc ((range m).erase k).card ≤ (range m).card := Finset.card_erase_le
              _ = m := Finset.card_range m
    calc (scl A.P (s k)).natDegree + (∏ j ∈ (range m).erase k, scl A.Q (s j)).natDegree
        ≤ δ + m * δ := Nat.add_le_add h1 h2
      _ = (m + 1) * δ := by ring
  have hPpne : ∀ x, Pp.eval (g x) ≠ 0 := by
    intro x
    rw [hPp, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    rw [eval_scl]
    exact A.hQ _
  -- `Π σ'(s_k g) = Ψ_k`
  have hkey : ∀ x, ∀ k < m, Pp.eval (g x) * deriv σ (s k * g x) = (Ψ k).eval (g x) := by
    intro x k hk
    have e1 : Pp = scl A.Q (s k) * ∏ j ∈ (range m).erase k, scl A.Q (s j) :=
      (Finset.mul_prod_erase (range m) (fun j => scl A.Q (s j)) (mem_range.mpr hk)).symm
    rw [e1, hΨ, eval_mul, eval_mul, eval_scl, eval_scl, A.hd]
    have := A.hQ (s k * g x)
    field_simp
  -- the relation multiplied by `Π`
  set e0 : ℝ → ℝ := fun x => c0 * Pp.eval (g x) + ∑ k ∈ range m, (Ψ k).eval (g x) * v k x
    with he0
  set e : ℕ → ℝ → ℝ := fun k x => c k * Pp.eval (g x) with he
  have hPpmem : (fun x => Pp.eval (g x) * 1) ∈ powSpace g V ((m + 1) * δ) :=
    eval_mul_mem_powSpace Pp hPpdeg h1V
  have he0mem : e0 ∈ powSpace g V ((m + 1) * δ) := by
    have e' : e0 = c0 • (fun x => Pp.eval (g x) * 1)
        + ∑ k ∈ range m, (fun x => (Ψ k).eval (g x) * v k x) := by
      funext x
      simp only [he0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
    rw [e']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hPpmem) (Submodule.sum_mem _ fun k hk =>
      eval_mul_mem_powSpace (Ψ k) (hΨdeg k) (hv k (mem_range.mp hk)))
  have hemem : ∀ k < m, e k ∈ powSpace g V ((m + 1) * δ) := by
    intro k _
    have e' : e k = c k • (fun x => Pp.eval (g x) * 1) := by
      funext x
      simp only [he, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [e']
    exact Submodule.smul_mem _ _ hPpmem
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1, e0 x + ∑ k ∈ range m, e k x * σ (s k * g x) = 0 := by
    intro x hx
    have h1 := hrel x hx
    have h2 : e0 x + ∑ k ∈ range m, e k x * σ (s k * g x)
        = Pp.eval (g x) * (c0 + ∑ k ∈ range m,
            (c k * σ (s k * g x) + v k x * deriv σ (s k * g x))) := by
      simp only [he0, he]
      rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        have := hkey x k (mem_range.mp hk)
        linear_combination (-(v k x)) * this
    rw [h2, h1, mul_zero]
  obtain ⟨he0z, hez⟩ := hLI e0 e he0mem hemem hrel'
  have hc : ∀ k < m, c k = 0 := fun k hk =>
    (mul_eq_zero.mp (hez k hk 0 h0I)).resolve_right (hPpne 0)
  -- `v_k = ω_k + λ_k g`
  have hdec : ∀ k, ∃ (ω : ℝ → ℝ) (lam : ℝ), ω ∈ F ∧ (k < m → v k = ω + lam • g) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hVF (hv k hk))
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨y, a, hy, fun _ => hyz.symm⟩
    · exact ⟨0, 0, Submodule.zero_mem _, fun h => absurd h hk⟩
  choose ω lam hωF hvk using hdec
  set N := (m + 1) * δ + 1 with hN
  set px : ℝ → ℝ[X] := fun x => C c0 * Pp
    + ∑ k ∈ range m, (C (ω k x) * Ψ k + C (lam k) * (X * Ψ k)) with hpx
  set w : ℕ → ℝ → ℝ := fun d x => c0 * Pp.coeff d
    + ∑ k ∈ range m, (ω k x * (Ψ k).coeff d + lam k * (X * Ψ k).coeff d) with hw
  have hcoeff : ∀ d x, (px x).coeff d = w d x := by
    intro d x
    simp only [hpx, hw, coeff_add, coeff_C_mul, finsetSum_coeff]
  have hwF : ∀ d, w d ∈ F := by
    intro d
    have e' : w d = (c0 * Pp.coeff d + ∑ k ∈ range m, lam k * (X * Ψ k).coeff d)
          • (fun _ : ℝ => (1 : ℝ)) + ∑ k ∈ range m, (Ψ k).coeff d • ω k := by
      funext x
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
      rw [Finset.sum_add_distrib]
      have : ∑ k ∈ range m, (Ψ k).coeff d * ω k x = ∑ k ∈ range m, ω k x * (Ψ k).coeff d :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      ring
    rw [e']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1F)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hωF k))
  have hpxdeg : ∀ x, (px x).natDegree ≤ N := by
    intro x
    refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (hPpdeg.trans (by omega)))
      (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
    refine natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans ((hΨdeg k).trans (by omega))) ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := hΨdeg k
    have h2 : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  have hpxeval : ∀ x ∈ Set.Icc (0 : ℝ) 1, (px x).eval (g x) = 0 := by
    intro x hx
    rw [← he0z x hx]
    simp only [hpx, he0, eval_add, eval_mul, eval_C, eval_finsetSum, eval_X]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hvk k (mem_range.mp hk)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpx0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, px x = 0 := by
    have hall := hPG w hwF (fun x hx => by
      rw [← hpxeval x hx, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hpxdeg x))]
      exact Finset.sum_congr rfl fun d _ => by rw [hcoeff])
    intro x hx
    ext d
    rw [coeff_zero]
    rcases Nat.lt_or_ge N d with hlt | hge
    · exact coeff_eq_zero_of_natDegree_lt ((hpxdeg x).trans_lt hlt)
    · rw [hcoeff]
      exact hall d hge x hx
  -- evaluation at `ζ / s_k`
  have hQk : ∀ k, aeval (A.ζ / (s k : ℂ)) (scl A.Q (s k)) = 0 := by
    intro k
    have hsk : (s k : ℂ) ≠ 0 := by exact_mod_cast hs0 k
    rw [aeval_scl, mul_div_cancel₀ _ hsk]
    exact A.hζ
  have hΨk : ∀ k < m, aeval (A.ζ / (s k : ℂ)) (Ψ k) ≠ 0 := by
    intro k hk
    have hsk : (s k : ℂ) ≠ 0 := by exact_mod_cast hs0 k
    rw [hΨ]
    simp only [map_mul, map_prod]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · rw [aeval_scl, mul_div_cancel₀ _ hsk]
      exact A.hPζ
    · rw [aeval_scl]
      exact hR k hk j (mem_range.mp (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj).symm
  have hΨj : ∀ k < m, ∀ j, j ≠ k → aeval (A.ζ / (s k : ℂ)) (Ψ j) = 0 := by
    intro k hk j hjk
    rw [hΨ]
    simp only [map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, mem_range.mpr hk⟩) (hQk k),
      mul_zero]
  have hPpk : ∀ k < m, aeval (A.ζ / (s k : ℂ)) Pp = 0 := by
    intro k hk
    rw [hPp, map_prod]
    exact Finset.prod_eq_zero (mem_range.mpr hk) (hQk k)
  have hcx : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (ω k x : ℂ) + (lam k : ℂ) * (A.ζ / (s k : ℂ)) = 0 := by
    intro k hk x hx
    have h1 : aeval (A.ζ / (s k : ℂ)) (px x) = 0 := by rw [hpx0 x hx, map_zero]
    simp only [hpx, map_add, map_mul, map_sum, aeval_C, aeval_X, hPpk k hk, mul_zero,
      zero_add] at h1
    rw [Finset.sum_eq_single k (fun j _ hjk => by rw [hΨj k hk j hjk]; simp)
      (fun hk' => absurd (mem_range.mpr hk) hk')] at h1
    have h2 : ((ω k x : ℂ) + (lam k : ℂ) * (A.ζ / (s k : ℂ)))
        * aeval (A.ζ / (s k : ℂ)) (Ψ k) = 0 := by
      rw [← h1]
      simp only [Complex.coe_algebraMap]
      ring
    exact (mul_eq_zero.mp h2).resolve_right (hΨk k hk)
  have hlam : ∀ k < m, lam k = 0 := by
    intro k hk
    have h1 := congrArg Complex.im (hcx k hk 0 h0I)
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.div_ofReal_im,
      Complex.zero_im, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right (div_ne_zero A.im_ne (hs0 k))
  have hω : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, ω k x = 0 := by
    intro k hk x hx
    have h1 := hcx k hk x hx
    rw [hlam k hk] at h1
    simpa using h1
  have hvz : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0 := by
    intro k hk x hx
    rw [hvk k hk]
    simp [hω k hk x hx, hlam k hk]
  refine ⟨?_, hc, hvz⟩
  have h1 := he0z 0 h0I
  simp only [he0] at h1
  rw [Finset.sum_eq_zero (fun k hk => by rw [hvz k (mem_range.mp hk) 0 h0I, mul_zero]),
    add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right (hPpne 0)

/-! ### The next layer -/

/-- The dilation property of the last scale `t` of a layer. -/
def LastOK (σ : ℝ → ℝ) (g : ℝ → ℝ) (Ft : Submodule ℝ (ℝ → ℝ)) (N : ℕ) (t : ℝ) : Prop :=
  ∀ w : Fin (N + 1) → ℝ → ℝ, (∀ i, w i ∈ Ft) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, w i x * σ (t * g x) ^ (i : ℕ) = 0) →
    ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, w i x = 0

/-- The pair of the next layer has the property `Inv`, if the last scale is chosen by the
dilation test for the powers of `σ`. -/
theorem inv_next {σ : ℝ → ℝ} (A : RatDerivData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)}
    (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ} {s : ℕ → ℝ} {t : ℝ} {δ : ℕ}
    (hPδ : A.P.natDegree ≤ δ) (hQδ : A.Q.natDegree ≤ δ) {N : ℕ}
    (hlast : LastOK σ g (powSpace (fun x => ∑ k ∈ range m, σ (s k * g x))
      (powSpace g (layerSpace σ g V s m) δ) N) N t) :
    Inv (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1
      (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).2 N := by
  have hgn : ∀ x, (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1 x
      = (∑ k ∈ range m, σ (s k * g x)) + σ (t * g x) := by
    intro x
    simp only [nextLT]
    rw [sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ m := (mem_range.mp hk).ne
      simp [this]
    · simp
  set gn := (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1 with hgndef
  set r : ℝ → ℝ := fun x => ∑ k ∈ range m, σ (s k * g x) with hr
  set W := layerSpace σ g V s m with hW
  set F0 := powSpace g W δ with hF0
  set Qt : ℝ → ℝ := fun x => A.Q.eval (t * g x) with hQt
  set Fn : Submodule ℝ (ℝ → ℝ) := F0.comap (LinearMap.mulLeft ℝ Qt) with hFn
  have hWFn : W ≤ Fn := by
    intro w hw
    show (LinearMap.mulLeft ℝ Qt) w ∈ F0
    have e : (LinearMap.mulLeft ℝ Qt) w = fun x => (scl A.Q t).eval (g x) * w x := by
      funext x
      simp [hQt, eval_scl]
    rw [e]
    exact eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans hQδ) hw
  have hVW : V ≤ W := le_layerSpace σ g V s m
  have hrW : r ∈ W := by
    have e : r = ∑ k ∈ range m, fun x => σ (s k * g x) := by
      funext x
      simp [hr]
    rw [e]
    exact Submodule.sum_mem _ fun k hk => comp_mem_layerSpace σ g V s (mem_range.mp hk)
  refine ⟨Fn, hWFn (hVW h1V), ?_, ?_⟩
  · show layerSpace σ g V (fun k => if k = m then t else s k) (m + 1) ≤ _
    unfold layerSpace
    refine sup_le ((hVW.trans hWFn).trans le_sup_left) (iSup_le fun k => sup_le ?_ ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      by_cases hk : (k : ℕ) = m
      · have e : (fun x => σ ((fun k => if k = m then t else s k) (k : ℕ) * g x))
            = (-r) + gn := by
          funext x
          simp only [Pi.add_apply, Pi.neg_apply, hgn x, hk, if_true, hr]
          ring
        rw [e]
        exact Submodule.add_mem _ (le_sup_left (a := Fn) (hWFn (Submodule.neg_mem _ hrW)))
          (le_sup_right (a := Fn) (Submodule.mem_span_singleton_self _))
      · have hk' : (k : ℕ) < m := by
          have := k.2
          omega
        have e : (fun x => σ ((fun k => if k = m then t else s k) (k : ℕ) * g x))
            = fun x => σ (s k * g x) := by
          funext x
          simp [hk]
        rw [e]
        exact le_sup_left (a := Fn) (hWFn (comp_mem_layerSpace σ g V s hk'))
    · rintro _ ⟨v, hv, rfl⟩
      refine le_sup_left (a := Fn) ?_
      by_cases hk : (k : ℕ) = m
      · show (LinearMap.mulLeft ℝ Qt) (LinearMap.mulLeft ℝ
          (fun x => deriv σ ((fun k => if k = m then t else s k) (k : ℕ) * g x)) v) ∈ F0
        have e : (LinearMap.mulLeft ℝ Qt) (LinearMap.mulLeft ℝ
            (fun x => deriv σ ((fun k => if k = m then t else s k) (k : ℕ) * g x)) v)
            = fun x => (scl A.P t).eval (g x) * v x := by
          funext x
          have hq := A.hQ (t * g x)
          simp only [LinearMap.mulLeft_apply, Pi.mul_apply, hQt, hk, if_true, A.hd, eval_scl]
          field_simp
        rw [e]
        exact eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans hPδ) (hVW hv)
      · have hk' : (k : ℕ) < m := by
          have := k.2
          omega
        have e : LinearMap.mulLeft ℝ
            (fun x => deriv σ ((fun k => if k = m then t else s k) (k : ℕ) * g x)) v
            = fun x => deriv σ (s k * g x) * v x := by
          funext x
          simp [hk]
        rw [e]
        exact hWFn (mul_mem_layerSpace σ g V s hk' hv)
  · intro w hw hrel d hd x hx
    set wt : ℕ → ℝ → ℝ := fun d x => Qt x * w d x with hwt
    have hwtF : ∀ d, wt d ∈ F0 := fun d => hw d
    set px : ℝ → ℝ[X] := fun x => ∑ d ∈ range (N + 1), C (wt d x) * (X + C (r x)) ^ d with hpx
    set cf : ℕ → ℝ → ℝ := fun i x =>
      ∑ d ∈ range (N + 1), wt d x * (r x ^ (d - i) * (d.choose i : ℝ)) with hcf
    have hcoeff : ∀ i x, (px x).coeff i = cf i x := by
      intro i x
      simp only [hpx, hcf, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
    have hcfF : ∀ i, cf i ∈ powSpace r F0 N := by
      intro i
      have e : cf i
          = ∑ d ∈ range (N + 1), (d.choose i : ℝ) • (fun x => r x ^ (d - i) * wt d x) := by
        funext x
        simp only [hcf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [e]
      exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _
        (pow_mul_mem_powSpace (by have := mem_range.mp hd; omega) (hwtF d))
    have hpxdeg : ∀ x, (px x).natDegree ≤ N := by
      intro x
      refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      rw [natDegree_X_add_C, mul_one]
      have := mem_range.mp hd
      omega
    have hpxeval : ∀ x ∈ Set.Icc (0 : ℝ) 1, (px x).eval (σ (t * g x)) = 0 := by
      intro x hx
      have h1 := hrel x hx
      simp only [hpx, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
      have h2 : ∑ d ∈ range (N + 1), wt d x * (σ (t * g x) + r x) ^ d
          = Qt x * ∑ d ∈ range (N + 1), w d x * gn x ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hgn x]
        simp only [hwt, hr]
        ring
      rw [h2, h1, mul_zero]
    have hall := hlast (fun i => cf i) (fun i => hcfF i) (fun x hx => by
      rw [← hpxeval x hx, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hpxdeg x)),
        Fin.sum_univ_eq_sum_range (fun i => cf i x * σ (t * g x) ^ i) (N + 1)]
      exact Finset.sum_congr rfl fun i _ => by rw [hcoeff])
    have hpx0 : px x = 0 := by
      ext i
      rw [coeff_zero]
      rcases Nat.lt_or_ge N i with hlt | hge
      · exact coeff_eq_zero_of_natDegree_lt ((hpxdeg x).trans_lt hlt)
      · rw [hcoeff]
        exact hall ⟨i, by omega⟩ x hx
    have h2 : (∑ d' ∈ range (N + 1), C (wt d' x) * X ^ d' : ℝ[X]) = 0 :=
      Polynomial.funext fun z => by
        have h3 := congrArg (eval (z - r x)) hpx0
        simpa [hpx, eval_finsetSum] using h3
    have h3 := congrArg (fun p : ℝ[X] => p.coeff d) h2
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, mem_range] at h3
    have hd' : d < N + 1 := by omega
    rw [if_pos hd'] at h3
    exact (mul_eq_zero.mp h3).resolve_left (A.hQ _)

/-- **One layer** when `σ'` is rational and `σ` is not: scales which separate the neurons and
pass the property `Inv` to the next layer. -/
theorem arc_step {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatDerivData σ) {δ : ℕ}
    (hPδ : A.P.natDegree ≤ δ) (hQδ : A.Q.natDegree ≤ δ) {g : ℝ → ℝ}
    {V : Submodule ℝ (ℝ → ℝ)} (hG : Good g V) {m : ℕ} (hm : 0 < m) (N : ℕ)
    (hInv : Inv g V ((m + 1) * δ + 1)) :
    ∃ t : ℕ → ℝ, Sep σ g V m t ∧ Inv (nextLT σ (g, V) t m).1 (nextLT σ (g, V) t m).2 N := by
  obtain ⟨hg, hgc, hfin, hVAn, h1V⟩ := hG
  have := hfin
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
  have hE : powSpace g V ((m0 + 1 + 1) * δ) ≤ An (Set.Icc (0 : ℝ) 1) :=
    powSpace_le_An hg hVAn _
  obtain ⟨s, hs0, hR, hLI⟩ := exists_good hσ A hg hgc _ hE m0
  have h1 := step_eventually hσ A hg hgc _ hE hs0 hR hLI
  have hrAn : (fun x => ∑ k ∈ range m0, σ (s k * g x)) ∈ An (Set.Icc (0 : ℝ) 1) := by
    have e : (fun x => ∑ k ∈ range m0, σ (s k * g x))
        = ∑ k ∈ range m0, fun x => σ (s k * g x) := by
      funext x
      simp
    rw [e]
    exact Submodule.sum_mem _ fun k _ => comp_mem_An hσ hg _
  have hFt : powSpace (fun x => ∑ k ∈ range m0, σ (s k * g x))
      (powSpace g (layerSpace σ g V s m0) δ) N ≤ An (Set.Icc (0 : ℝ) 1) :=
    powSpace_le_An hrAn (powSpace_le_An hg (layerSpace_le_An hσ hg hVAn s m0) δ) N
  have h2 := dilation_sub (q := N + 1) (f := fun i z => σ z ^ (i : ℕ)) zero_lt_one
    (pow_htr hσ N) (A.htr N) hg hgc _ hFt
  obtain ⟨t, ⟨ht0, htR, htLI⟩, ht2⟩ := (h1.and h2).exists
  exact ⟨_, sep_of A h1V ht0 htR hPδ hQδ htLI hInv, inv_next A h1V hPδ hQδ ht2⟩

theorem inv_zero (N : ℕ) :
    Inv (fun x : ℝ => x) (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}) N := by
  refine ⟨Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}, Submodule.subset_span rfl, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · exact le_sup_left (a := Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)})
        (Submodule.subset_span rfl)
    · exact le_sup_right (a := Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)})
        (Submodule.subset_span rfl)
  · intro w hw hrel d hd x hx
    have hc : ∀ d, ∃ c : ℝ, w d = fun _ => c := fun d => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hw d)
      refine ⟨c, ?_⟩
      rw [← hc]
      funext y
      simp
    choose c hc using hc
    have hp : (∑ d ∈ range (N + 1), C (c d) * X ^ d : ℝ[X]) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.Icc_infinite (zero_lt_one (α := ℝ))).mono fun y hy => ?_
      have h1 := hrel y hy
      simp only [Set.mem_setOf_eq, IsRoot.def, eval_finsetSum, eval_mul, eval_C, eval_pow,
        eval_X]
      rw [← h1]
      exact Finset.sum_congr rfl fun d _ => by rw [hc d]
    have h3 := congrArg (fun p : ℝ[X] => p.coeff d) hp
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, mem_range] at h3
    have hd' : d < N + 1 := by omega
    rw [if_pos hd'] at h3
    rw [hc d]
    exact h3

end Dilation

open _root_.ConservationLaws.Dilation in
/-- **Full Lie rank when `σ'` is rational and `σ` is transcendental** (Section `an-dilation`
of `c2-analytic.tex`, "When the derivative alone is rational"), for every architecture
`(1, d_1, …, d_{h-1}, d_h)` with scalar input, with biases (`wb = True`) or without
(`wb = False`). -/
theorem AnalyticStatement.fullRankScalar_of_ratDerivData {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatDerivData σ) (wb : Prop) :
    AnalyticStatement.FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  obtain ⟨s, hS⟩ := exists_seq hσ (dn_pos hd)
    (fun n p => Inv p.1 p.2 ((dn d (n + 1) + 1) * (max A.P.natDegree A.Q.natDegree) + 1))
    (inv_zero _)
    (fun n p hp hJ => arc_step hσ A (le_max_left _ _) (le_max_right _ _) hp (dn_pos hd _) _ hJ)
  exact fullRank_of_sep hσ hd hd0 (by omega) hS

end ConservationLaws
