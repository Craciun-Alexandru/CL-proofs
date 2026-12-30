/-
**Lemma `an-dil` (dilation test)** of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex), for analytic data: `dilationTest` proves the statement
`AnalyticStatement.DilationTest` of `AnalyticCases.lean`.

The proof follows the paper (substitution `X = z/s`, `Formal.lean`), with one change of
organization: instead of taking a relation of lowest order in `s`, we test independence of the
functions `e_k · f_i(s g)` by a determinant of their values at finitely many points. Its Taylor
series in `s` is the determinant of the formal series (`Taylor.lean`), which is not zero because
the formal series have no common annihilator (`Points.lean`, `Formal.lean`). So the determinant
does not vanish for small `s ≠ 0`.
-/
import ConservationLaws.Dilation.Formal
import ConservationLaws.Dilation.Taylor
import ConservationLaws.Dilation.Points
import ConservationLaws.AnalyticCases
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Finset Polynomial Filter Module

/-- Multiplication by a nonzero polynomial in `g` is injective on continuous functions, if `g` is
analytic and not constant on `[a, b]`. -/
theorem hq_of_analytic {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    {N : ℕ} {e : Fin N → ℝ → ℝ} (he : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (Q : ℝ[X]) (hQ : Q ≠ 0) (P : Fin N → ℝ[X])
    (h : ∀ x ∈ Set.Icc a b, Q.eval (g x) * ∑ k, (P k).eval (g x) * e k x = 0) :
    ∀ x ∈ Set.Icc a b, ∑ k, (P k).eval (g x) * e k x = 0 := by
  have hu : AnalyticOnNhd ℝ (fun x => Q.eval (g x)) (Set.Icc a b) := fun x hx => by
    have h1 := (hg x hx).aeval_polynomial Q
    simpa using h1
  have hgcont : ContinuousOn g (Set.Icc a b) := hg.continuousOn
  have hv : ContinuousOn (fun x => ∑ k, (P k).eval (g x) * e k x) (Set.Icc a b) := by
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact ((P k).continuous.comp_continuousOn hgcont).mul (he k)
  by_cases h0 : Set.EqOn (fun x => Q.eval (g x)) 0 (Set.Icc a b)
  · exfalso
    apply hgc
    refine ⟨g a, fun x hx => ?_⟩
    by_contra hne
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    have hsub : Set.uIcc (g x) (g a) ⊆ {y | Q.IsRoot y} := by
      intro y hy
      have hc : ContinuousOn g (Set.uIcc x a) := hgcont.mono (Set.uIcc_subset_Icc hx ha)
      obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc hc hy
      show Q.eval (g z) = 0
      exact h0 (Set.uIcc_subset_Icc hx ha hz)
    have hinf : (Set.uIcc (g x) (g a)).Infinite := Set.Icc_infinite (inf_lt_sup.mpr hne)
    exact hinf ((Polynomial.finite_setOfPred_isRoot hQ).subset hsub)
  · have h1 : ∀ x ∈ Set.Icc a b, ∀ᶠ w in 𝓝[≠] x, Q.eval (g w) ≠ 0 := by
      intro x hx
      rcases (hu x hx).eventually_eq_zero_or_eventually_ne_zero with h2 | h2
      · exact absurd (hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc hx h2) h0
      · exact h2
    intro x hx
    obtain ⟨l, hl, hlne, hlS⟩ : ∃ l : Filter ℝ, l ≤ 𝓝[≠] x ∧ l.NeBot ∧ l ≤ 𝓟 (Set.Icc a b) := by
      rcases lt_or_eq_of_le hx.2 with hxb | hxb
      · refine ⟨𝓝[Set.Ioo x b] x, nhdsWithin_mono _ (fun y hy => ne_of_gt hy.1),
          left_nhdsWithin_Ioo_neBot hxb, ?_⟩
        exact le_principal_iff.mpr (mem_of_superset self_mem_nhdsWithin
          (fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩))
      · have hax : a < x := by rw [hxb]; exact hab
        refine ⟨𝓝[Set.Ioo a x] x, nhdsWithin_mono _ (fun y hy => ne_of_lt hy.2),
          right_nhdsWithin_Ioo_neBot hax, ?_⟩
        exact le_principal_iff.mpr (mem_of_superset self_mem_nhdsWithin
          (fun y hy => ⟨hy.1.le, hy.2.le.trans hx.2⟩))
    have hev : ∀ᶠ w in l, ∑ k, (P k).eval (g w) * e k w = 0 := by
      have h1' := (h1 x hx).filter_mono hl
      have h2 : ∀ᶠ w in l, w ∈ Set.Icc a b := le_principal_iff.mp hlS
      filter_upwards [h1', h2] with w hw1 hw2
      exact (mul_eq_zero.mp (h w hw2)).resolve_left hw1
    have ht : Tendsto (fun x => ∑ k, (P k).eval (g x) * e k x) l
        (𝓝 (∑ k, (P k).eval (g x) * e k x)) :=
      (hv x hx).mono_left (le_inf (hl.trans nhdsWithin_le_nhds) hlS)
    have ht0 : Tendsto (fun x => ∑ k, (P k).eval (g x) * e k x) l (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm)
    exact tendsto_nhds_unique ht ht0

theorem hasT_self {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) : HasT F (T F) := ⟨h, rfl⟩

/-- Independence over the polynomials, for the Taylor coefficients. -/
theorem hind_of {q : ℕ} {f : Fin q → ℝ → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hfi : ∀ P : Fin q → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (P : Fin q → ℝ[X])
    (h : ∀ N, ∑ i, ∑ j ∈ range (N + 1), (P i).coeff (N - j) * tc (f i) j = 0) : P = 0 := by
  apply hfi
  have hT : HasT (fun z => ∑ i, f i z * (P i).eval z)
      (∑ i, T (f i) * (P i : PowerSeries ℝ)) :=
    hasT_sum _ _ _ fun i _ => (hasT_self (hf i)).mul (hasT_eval (P i))
  have h0 : (∑ i, T (f i) * (P i : PowerSeries ℝ)) = 0 := by
    ext N
    rw [map_sum, map_zero]
    refine Eq.trans ?_ (h N)
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => PowerSeries.coeff k (T (f i)) * PowerSeries.coeff l (P i : PowerSeries ℝ))]
    refine sum_congr rfl fun j _ => ?_
    rw [coeff_T, Polynomial.coeff_coe, mul_comm]
  have h1 := eventually_eq_zero_of_T hT.1 (hT.2.trans h0)
  filter_upwards [h1] with z hz
  refine Eq.trans ?_ hz
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The dilation test for functions `e_k` which are linearly independent on `[a, b]`. -/
theorem dilation_indep {q N : ℕ} {f : Fin q → ℝ → ℝ} {g : ℝ → ℝ} {e : Fin N → ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hfi : ∀ P : Fin q → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hg : AnalyticOnNhd ℝ g (Set.Icc a b)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc a b, g x = c)
    (he : ∀ k, ContinuousOn (e k) (Set.Icc a b))
    (hei : ∀ c : Fin N → ℝ, (∀ x ∈ Set.Icc a b, ∑ k, c k * e k x = 0) → c = 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ c : Fin q → Fin N → ℝ,
      (∀ x ∈ Set.Icc a b, ∑ i, (∑ k, c i k * e k x) * f i (s * g x) = 0) → c = 0 := by
  classical
  let Φ : ℝ → Fin q × Fin N → PowerSeries ℝ := fun x α =>
    PowerSeries.C (e α.2 x) * PowerSeries.rescale (g x) (T (f α.1))
  have hann : ∀ ĉ : Fin q × Fin N → PowerSeries ℝ,
      (∀ x ∈ Set.Icc a b, ∑ α, Φ x α * ĉ α = 0) → ĉ = 0 := by
    intro ĉ hĉ
    have key := coeff_module (S := Set.Icc a b) (g := g) (e := e)
      (hq_of_analytic hab hg hgc he) (fun i => tc (f i)) (hind_of hf hfi)
      (fun i k m => PowerSeries.coeff m (ĉ (i, k))) ?_
    · funext α
      obtain ⟨i, k⟩ := α
      ext m
      have h1 := hei (fun k => PowerSeries.coeff m (ĉ (i, k))) (key i m)
      rw [Pi.zero_apply, map_zero]
      exact congrFun h1 k
    · intro n x hx
      have h2 := congrArg (PowerSeries.coeff n) (hĉ x hx)
      rw [map_sum, map_zero, Fintype.sum_prod_type] at h2
      refine Eq.trans ?_ h2
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j m => PowerSeries.coeff j (Φ x (i, k)) * PowerSeries.coeff m (ĉ (i, k)))]
      refine sum_congr rfl fun j _ => ?_
      simp only [Φ, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, coeff_T]
      ring
  obtain ⟨pts, hpts, hdet⟩ := exists_det_ne_zero (Set.Icc a b) Φ hann
  · have hT : HasT (fun s => (Matrix.of fun α β : Fin q × Fin N =>
          e β.2 (pts α) * f β.1 (g (pts α) * s)).det)
        (Matrix.of fun α β => Φ (pts α) β).det :=
      hasT_det _ _ fun α β => (hasT_const _).mul (hasT_comp_mul (hf β.1) _)
    filter_upwards [hT.eventually_ne hdet] with s hs c hc
    have hv : (Matrix.of fun α β : Fin q × Fin N =>
        e β.2 (pts α) * f β.1 (g (pts α) * s)).mulVec (fun β => c β.1 β.2) = 0 := by
      funext α
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ (hc (pts α) (hpts α))
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm s]
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hs hv
    funext i k
    exact congrFun h0 (i, k)

/-- **Lemma `an-dil` (dilation test), for analytic data.** -/
theorem dilationTest : AnalyticStatement.DilationTest := by
  intro q N f g e a b hab hf hfi hg hgc he
  classical
  let E : Fin N → (Set.Icc a b → ℝ) := fun k x => e k x
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range E)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range E)
  obtain ⟨w, hw, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range E)
  choose κ hκ using hw
  have hα : ∀ k, ∃ α : Fin (finrank ℝ (Submodule.span ℝ (Set.range E))) → ℝ,
      ∑ l, α l • w l = E k := fun k => by
    have h1 : E k ∈ Submodule.span ℝ (Set.range w) := by
      rw [hspan]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  choose α hα using hα
  have hE : ∀ x ∈ Set.Icc a b, ∀ k, e k x = ∑ l, α k l * e (κ l) x := by
    intro x hx k
    have h1 := congrFun (hα k) ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hκ] at h1
    exact h1.symm
  have hmain := dilation_indep (e := fun l => e (κ l)) hab hf hfi hg hgc
    (fun l => (he (κ l)).continuousOn) ?_
  · filter_upwards [hmain] with s hs c hc i x hx
    have hsw : ∀ x ∈ Set.Icc a b, ∀ i,
        ∑ l, (∑ k, c i k * α k l) * e (κ l) x = ∑ k, c i k * e k x := by
      intro x hx i
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [hE x hx k, Finset.mul_sum]
      exact sum_congr rfl fun l _ => by ring
    have hc' := hs (fun i l => ∑ k, c i k * α k l) (fun x hx => by
      refine Eq.trans ?_ (hc x hx)
      exact sum_congr rfl fun i _ => by rw [hsw x hx i])
    rw [← hsw x hx i]
    refine sum_eq_zero fun l _ => ?_
    have h1 := congrFun (congrFun hc' i) l
    simp only [Pi.zero_apply] at h1
    rw [h1, zero_mul]
  · intro c hc
    have h1 : ∑ l, c l • w l = 0 := by
      funext x
      obtain ⟨x, hx⟩ := x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hκ, Pi.zero_apply]
      exact hc x hx
    funext l
    exact Fintype.linearIndependent_iff.mp hli c h1 l

end Dilation

end ConservationLaws
