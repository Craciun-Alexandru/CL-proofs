/-
"Separating neurons" in Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex), the analytic part.

* `dilation_sub`: Lemma `an-dil` with the coefficient space given as a finite-dimensional
  space `V` of functions which are analytic near `[a, b]`.
* `exists_scales`: if `1, σ, σ'` are independent over the polynomials, `g` is analytic and not
  constant on `[a, b]`, and `1 ∈ V`, then for every `m` there are nonzero scales `s_0, …, s_{m-1}`
  such that `1`, the functions `σ(s_k g)` and the spaces `σ'(s_k g) V` are independent:
  `c_0 + ∑_k (c_k σ(s_k g) + v_k σ'(s_k g)) = 0` with `v_k ∈ V` forces `c_0 = 0`, `c_k = 0`,
  `v_k = 0`. The scales are chosen one after the other ("scaling each incoming row with the
  other rows fixed"); the space for the next neuron contains the functions of the previous ones.
-/
import ConservationLaws.Dilation.Main

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Finset Polynomial Filter Module

/-- The functions which are analytic near the set `S`. -/
def An (S : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | AnalyticOnNhd ℝ v S}
  add_mem' := fun hu hv => hu.add hv
  zero_mem' := fun _ _ => analyticAt_const
  smul_mem' := fun c _ hv => (analyticOnNhd_const (v := c)).smul hv

theorem mem_An {S : Set ℝ} {v : ℝ → ℝ} : v ∈ An S ↔ AnalyticOnNhd ℝ v S := Iff.rfl

/-- Lemma `an-dil` for a finite-dimensional coefficient space. -/
theorem dilation_sub {q : ℕ} {f : Fin q → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hfi : ∀ P : Fin q → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hg : AnalyticOnNhd ℝ g (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ v : Fin q → ℝ → ℝ, (∀ i, v i ∈ V) →
      (∀ x ∈ Set.Icc a b, ∑ i, v i x * f i (s * g x) = 0) →
      ∀ i, ∀ x ∈ Set.Icc a b, v i x = 0 := by
  obtain ⟨N, e, he⟩ := Module.Finite.exists_fin (R := ℝ) (M := V)
  have h := dilationTest q N f g (fun k => (e k : ℝ → ℝ)) a b hab hf hfi hg hgc
    (fun k => hV (e k).2)
  filter_upwards [h] with s hs v hv hrel
  have hc : ∀ i, ∃ c : Fin N → ℝ, ∑ k, c k • e k = ⟨v i, hv i⟩ := fun i => by
    have h1 : (⟨v i, hv i⟩ : V) ∈ Submodule.span ℝ (Set.range e) := by
      rw [he]
      exact Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  choose c hc using hc
  have hv' : ∀ i x, v i x = ∑ k, c i k * (e k : ℝ → ℝ) x := by
    intro i x
    have h1 := congrArg (fun u : V => (u : ℝ → ℝ) x) (hc i)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    exact h1.symm
  have h2 := hs c (fun x hx => by
    refine Eq.trans ?_ (hrel x hx)
    exact sum_congr rfl fun i _ => by rw [hv' i x])
  intro i x hx
  rw [hv' i x]
  exact h2 i x hx

/-- The functions `1, σ, σ'`. -/
noncomputable def f3 (σ : ℝ → ℝ) : Fin 3 → ℝ → ℝ := ![fun _ => 1, σ, deriv σ]

/-- `1, σ, σ'` are linearly independent over the polynomials (near `0`; for real-analytic `σ`
this is independence over `ℂ(z)`). -/
def Indep3 (σ : ℝ → ℝ) : Prop :=
  ∀ P : Fin 3 → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f3 σ i z = 0) → P = 0

theorem analyticAt_f3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (i : Fin 3) :
    AnalyticAt ℝ (f3 σ i) 0 := by
  fin_cases i
  · exact analyticAt_const
  · exact hσ 0 (Set.mem_univ _)
  · exact (hσ 0 (Set.mem_univ _)).deriv

theorem comp_mem_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {S : Set ℝ} {g : ℝ → ℝ}
    (hg : g ∈ An S) (t : ℝ) : (fun x => σ (t * g x)) ∈ An S := fun x hx =>
  AnalyticAt.comp (g := σ) (f := fun x => t * g x) (hσ (t * g x) (Set.mem_univ _))
    (analyticAt_const.mul (hg x hx))

theorem deriv_comp_mem_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {S : Set ℝ} {g : ℝ → ℝ}
    (hg : g ∈ An S) (t : ℝ) : (fun x => deriv σ (t * g x)) ∈ An S := fun x hx =>
  AnalyticAt.comp (g := deriv σ) (f := fun x => t * g x)
    (hσ (t * g x) (Set.mem_univ _)).deriv (analyticAt_const.mul (hg x hx))

/-- The space of the functions of the neurons `0, …, m - 1` with scales `s`:
`V`, the functions `σ(s_k g)` and the spaces `σ'(s_k g) V`. -/
noncomputable def layerSpace (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (s : ℕ → ℝ)
    (m : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  V ⊔ ⨆ k : Fin m, (Submodule.span ℝ {fun x => σ (s k * g x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (s k * g x))))

instance layerSpace_finite (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ V] (s : ℕ → ℝ) (m : ℕ) : Module.Finite ℝ (layerSpace σ g V s m) := by
  unfold layerSpace
  infer_instance

theorem layerSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {S : Set ℝ} {g : ℝ → ℝ}
    (hg : g ∈ An S) {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An S) (s : ℕ → ℝ) (m : ℕ) :
    layerSpace σ g V s m ≤ An S := by
  refine sup_le hV (iSup_le fun k => sup_le ?_ ?_)
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (comp_mem_An hσ hg _))
  · rintro _ ⟨v, hv, rfl⟩
    exact (deriv_comp_mem_An hσ hg _).mul (hV hv)

theorem le_layerSpace (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (s : ℕ → ℝ) (m : ℕ) :
    V ≤ layerSpace σ g V s m := le_sup_left

theorem comp_mem_layerSpace (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (s : ℕ → ℝ)
    {m k : ℕ} (hk : k < m) : (fun x => σ (s k * g x)) ∈ layerSpace σ g V s m := by
  refine (le_sup_right : _ ≤ layerSpace σ g V s m) ?_
  refine (le_iSup (fun k : Fin m => (Submodule.span ℝ {fun x => σ (s k * g x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (s k * g x))))) ⟨k, hk⟩) ?_
  exact le_sup_left (a := Submodule.span ℝ {fun x => σ (s k * g x)})
    (Submodule.subset_span rfl)

theorem mul_mem_layerSpace (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (s : ℕ → ℝ)
    {m k : ℕ} (hk : k < m) {v : ℝ → ℝ} (hv : v ∈ V) :
    (fun x => deriv σ (s k * g x) * v x) ∈ layerSpace σ g V s m := by
  refine (le_sup_right : _ ≤ layerSpace σ g V s m) ?_
  refine (le_iSup (fun k : Fin m => (Submodule.span ℝ {fun x => σ (s k * g x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (s k * g x))))) ⟨k, hk⟩) ?_
  exact le_sup_right (b := V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (s k * g x))))
    ⟨v, hv, rfl⟩

/-- **Separating the neurons of one layer.** -/
theorem exists_scales {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep3 σ) {a b : ℝ}
    (hab : a < b) {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc a b))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c) (V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc a b)) (h1 : (fun _ : ℝ => (1 : ℝ)) ∈ V) (m : ℕ) :
    ∃ s : ℕ → ℝ, (∀ k, s k ≠ 0) ∧ ∀ (c0 : ℝ) (c : ℕ → ℝ) (v : ℕ → ℝ → ℝ),
      (∀ k < m, v k ∈ V) →
      (∀ x ∈ Set.Icc a b,
        c0 + ∑ k ∈ range m, (c k * σ (s k * g x) + v k x * deriv σ (s k * g x)) = 0) →
      c0 = 0 ∧ (∀ k < m, c k = 0) ∧ ∀ k < m, ∀ x ∈ Set.Icc a b, v k x = 0 := by
  have haS : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun c0 c v _ hrel => ⟨?_, ?_, ?_⟩⟩
    · simpa using hrel a haS
    · intro k hk
      omega
    · intro k hk
      omega
  | succ m ih =>
    obtain ⟨s, hs0, hs⟩ := ih
    have hdil := dilation_sub hab (analyticAt_f3 hσ) hind hg hgc (layerSpace σ g V s m)
      (layerSpace_le_An hσ hg hV s m)
    obtain ⟨t, ht, ht0⟩ := (hdil.and eventually_mem_nhdsWithin).exists
    have ht0' : t ≠ 0 := ht0
    refine ⟨fun k => if k = m then t else s k, fun k => ?_, fun c0 c v hv hrel => ?_⟩
    · show (if k = m then t else s k) ≠ 0
      split_ifs
      · exact ht0'
      · exact hs0 k
    have hsum : ∀ x, ∑ k ∈ range m, (c k * σ ((if k = m then t else s k) * g x)
          + v k x * deriv σ ((if k = m then t else s k) * g x))
        = ∑ k ∈ range m, (c k * σ (s k * g x) + v k x * deriv σ (s k * g x)) := by
      intro x
      refine sum_congr rfl fun k hk => ?_
      have hkm : k ≠ m := (mem_range.mp hk).ne
      simp only [hkm, ite_false]
    have hw0 : (fun x => c0 + ∑ k ∈ range m, (c k * σ (s k * g x)
        + v k x * deriv σ (s k * g x))) ∈ layerSpace σ g V s m := by
      have e : (fun x => c0 + ∑ k ∈ range m, (c k * σ (s k * g x)
            + v k x * deriv σ (s k * g x)))
          = c0 • (fun _ : ℝ => (1 : ℝ)) + ∑ k ∈ range m, (c k • (fun x => σ (s k * g x))
            + fun x => deriv σ (s k * g x) * v k x) := by
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
        congr 1
        exact sum_congr rfl fun k _ => by ring
      rw [e]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (le_layerSpace σ g V s m h1))
        (Submodule.sum_mem _ fun k hk => ?_)
      have hk' := mem_range.mp hk
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (comp_mem_layerSpace σ g V s hk'))
        (mul_mem_layerSpace σ g V s hk' (hv k (by omega)))
    have hc : (fun _ : ℝ => c m) ∈ layerSpace σ g V s m := by
      have e : (fun _ : ℝ => c m) = c m • (fun _ : ℝ => (1 : ℝ)) := by
        funext x
        simp
      rw [e]
      exact Submodule.smul_mem _ _ (le_layerSpace σ g V s m h1)
    have key := ht ![fun x => c0 + ∑ k ∈ range m, (c k * σ (s k * g x)
        + v k x * deriv σ (s k * g x)), fun _ => c m, v m]
      (fun i => by
        fin_cases i
        · exact hw0
        · exact hc
        · exact le_layerSpace σ g V s m (hv m (by omega)))
      (fun x hx => by
        have h2 := hrel x hx
        rw [sum_range_succ, hsum x] at h2
        simp only [ite_true] at h2
        rw [Fin.sum_univ_three]
        simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_one]
        linarith)
    have k0 := key 0
    have k1 := key 1
    have k2 := key 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at k0 k1 k2
    obtain ⟨hc0, hck, hvk⟩ := hs c0 c v (fun k hk => hv k (by omega)) k0
    have hcm : c m = 0 := k1 a haS
    refine ⟨hc0, fun k hk => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_or_ge k m with hlt | hge
      · exact hck k hlt
      · obtain rfl : k = m := by omega
        exact hcm
    · rcases Nat.lt_or_ge k m with hlt | hge
      · exact hvk k hlt
      · obtain rfl : k = m := by omega
        exact k2

end Dilation

end ConservationLaws
