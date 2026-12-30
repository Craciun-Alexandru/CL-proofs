/-
Lemma `an-dil` (Dilation) of the appendix on the proof of the tangent kernel theorem
(`appendix/proof-details.tex`), in the generality of the paper: the functions are analytic on an
interval `J ∋ 0`, the set `B ⊆ ℝ^N` is open and connected, the scales run through an open
interval `I ∋ 0`, and the exceptional scales form a discrete subset of `I`.

* `exists_finset_points`: finitely many points of a set detect the vanishing of the functions of
  a finite-dimensional space on that set.
* `exists_segment`: through every point of `B` there is a segment in `B` along which a
  nonconstant analytic function `g` is not constant.
* `exists_good_scale`: one scale `s₀ ∈ I` for which the conclusion holds. It is obtained from the
  one-dimensional lemma `Dilation.dilation_sub` on finitely many segments.
* `dilation`: Lemma `an-dil`. The exceptional set is the zero set in `I` of the determinant of
  the values of the functions `e_k f_i(s g)` at finitely many points, which is analytic in `s`
  and does not vanish at `s₀`.
-/
import ConservationLaws.Dilation.Scales
import ConservationLaws.Dilation.Points
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.Polynomial

namespace ConservationLaws

namespace Appendix

namespace DilGeneral

open scoped Topology
open Finset Polynomial Filter Module

/-- Finitely many points of a set `S` detect the vanishing on `S` of the functions of a
finite-dimensional space. -/
theorem exists_finset_points {X : Type*} (S : Set X) (V : Submodule ℝ (X → ℝ))
    [Module.Finite ℝ V] :
    ∃ F : Finset X, (↑F ⊆ S) ∧ ∀ v ∈ V, (∀ p ∈ F, v p = 0) → ∀ x ∈ S, v x = 0 := by
  classical
  let K : Finset X → Submodule ℝ V := fun F =>
    ⨅ p ∈ F, LinearMap.ker ((LinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p).comp V.subtype)
  have hK : ∀ F (v : V), v ∈ K F ↔ ∀ p ∈ F, (v : X → ℝ) p = 0 := by
    intro F v
    simp [K, Submodule.mem_iInf]
  have hex : ∃ n, ∃ F : Finset X, ↑F ⊆ S ∧ finrank ℝ (K F) = n := ⟨_, ∅, by simp, rfl⟩
  obtain ⟨F, hFS, hF⟩ := Nat.find_spec hex
  refine ⟨F, hFS, fun v hv hvF x hx => ?_⟩
  have hle : K (insert x F) ≤ K F := fun u hu => by
    rw [hK] at hu ⊢
    exact fun p hp => hu p (Finset.mem_insert_of_mem hp)
  have hge : finrank ℝ (K F) ≤ finrank ℝ (K (insert x F)) := by
    rw [hF]
    refine Nat.find_min' hex ⟨insert x F, ?_, rfl⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset hx hFS
  have heq := Submodule.eq_of_le_of_finrank_le hle hge
  have h1 : (⟨v, hv⟩ : V) ∈ K (insert x F) := by
    rw [heq, hK]
    exact hvF
  rw [hK] at h1
  exact h1 x (Finset.mem_insert_self x F)

/-- A family of functions of a finite-dimensional space whose restrictions to `S` form a basis
of the restrictions to `S` of all functions of the space. -/
theorem exists_basis_on {X : Type*} (S : Set X) (V : Submodule ℝ (X → ℝ)) [Module.Finite ℝ V] :
    ∃ (m : ℕ) (e : Fin m → X → ℝ), (∀ k, e k ∈ V) ∧
      (∀ c : Fin m → ℝ, (∀ x ∈ S, ∑ k, c k * e k x = 0) → c = 0) ∧
      ∀ v ∈ V, ∃ c : Fin m → ℝ, ∀ x ∈ S, v x = ∑ k, c k * e k x := by
  classical
  let ρ : (X → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)
  have hρ : ∀ (u : X → ℝ) (x : S), ρ u x = u x := fun _ _ => rfl
  let W := V.map ρ
  let b := Module.finBasis ℝ W
  have hb : ∀ k, ∃ e ∈ V, ρ e = b k := fun k => (b k).2
  choose e he hρe using hb
  refine ⟨_, e, he, fun c hc => ?_, fun v hv => ?_⟩
  · have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← hρe, hρ, Submodule.coe_zero, Pi.zero_apply]
      exact hc x.1 x.2
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  · let u : W := ⟨ρ v, Submodule.mem_map_of_mem hv⟩
    refine ⟨fun k => b.repr u k, fun x hx => ?_⟩
    have h1 := b.sum_repr u
    have h2 := congrArg (fun z : W => (z : S → ℝ) ⟨x, hx⟩) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← hρe, hρ, u] at h2
    exact h2.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Through every point `p` of a connected open set `B` there is a segment `p + [0, 1] w` in `B`
at whose ends a nonconstant analytic function `g` takes different values. -/
theorem exists_segment {B : Set E} (hBo : IsOpen B) (hBc : IsPreconnected B) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g B) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) {p : E} (hp : p ∈ B) :
    ∃ w : E, (∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • w ∈ B) ∧ g (p + w) ≠ g p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hBo p hp
  by_contra hcon
  push Not at hcon
  apply hgc
  refine ⟨g p, fun x hx => ?_⟩
  have hev : g =ᶠ[𝓝 p] fun _ => g p := by
    filter_upwards [Metric.ball_mem_nhds p hr] with y hy
    have h1 := hcon (y - p) (fun t ht => hball ?_)
    · simpa using h1
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc t * ‖y - p‖ ≤ 1 * ‖y - p‖ := by gcongr; exact ht.2
        _ < r := by simpa using hy
  exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hBc hp hev hx

/-- Independence over the polynomials on a connected open set `J ∋ 0` gives independence near
`0`, for analytic functions. -/
theorem indep_nhds_zero {n : ℕ} {J : Set ℝ} (hJc : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, AnalyticOnNhd ℝ (f i) J)
    (hind : ∀ P : Fin n → ℝ[X], (∀ z ∈ J, ∑ i, (P i).eval z * f i z = 0) → P = 0) :
    ∀ P : Fin n → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0 := by
  intro P hP
  refine hind P fun z hz => ?_
  have ha : AnalyticOnNhd ℝ (fun z => ∑ i, (P i).eval z * f i z) J := by
    intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i) z (Set.mem_univ _)).mul (hf i z hz)
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hJc hJ0 hP hz

section

variable {n : ℕ} {J I : Set ℝ} {f : Fin n → ℝ → ℝ} {B : Set E} {g : E → ℝ}
  {V : Submodule ℝ (E → ℝ)} [Module.Finite ℝ V]

/-- One scale `s₀ ∈ I` for which the conclusion of Lemma `an-dil` holds. -/
theorem exists_good_scale (hJc : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) J)
    (hind : ∀ P : Fin n → ℝ[X], (∀ z ∈ J, ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B)
    (hIo : IsOpen I) (hI0 : (0 : ℝ) ∈ I) :
    ∃ s₀ ∈ I, ∀ v : Fin n → E → ℝ, (∀ i, v i ∈ V) →
      (∀ x ∈ B, ∑ i, v i x * f i (s₀ * g x) = 0) → ∀ i, ∀ x ∈ B, v i x = 0 := by
  classical
  obtain ⟨F, hFB, hF⟩ := exists_finset_points B V
  have hdir : ∀ p ∈ F, ∃ w : E, (∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • w ∈ B) ∧ g (p + w) ≠ g p :=
    fun p hp => exists_segment hBo hBc hg hgc (hFB hp)
  choose! w hwB hwg using hdir
  have hline : ∀ p : E, AnalyticOnNhd ℝ (fun t : ℝ => p + t • w p) Set.univ := fun p t _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hloc : ∀ p ∈ F, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ v : Fin n → ℝ → ℝ,
      (∀ i, v i ∈ V.map (LinearMap.funLeft ℝ ℝ (fun t : ℝ => p + t • w p))) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i, v i t * f i (s * g (p + t • w p)) = 0) →
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, v i t = 0 := by
    intro p hp
    refine Dilation.dilation_sub zero_lt_one (fun i => hf i 0 hJ0)
      (indep_nhds_zero hJc hJ0 hf hind) ?_ ?_ _ ?_
    · intro t ht
      exact AnalyticAt.comp (g := g) (f := fun t : ℝ => p + t • w p) (hg _ (hwB p hp t ht))
        (hline p t (Set.mem_univ _))
    · rintro ⟨c, hc⟩
      have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
      have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
      simp only [zero_smul, add_zero, one_smul] at h0 h1
      exact hwg p hp (h1.trans h0.symm)
    · rintro _ ⟨v, hv, rfl⟩ t ht
      exact AnalyticAt.comp (g := v) (f := fun t : ℝ => p + t • w p) (hV v hv _ (hwB p hp t ht))
        (hline p t (Set.mem_univ _))
  have hall := (Filter.eventually_all_finset F).2 hloc
  have hI : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ I := nhdsWithin_le_nhds (hIo.mem_nhds hI0)
  obtain ⟨s₀, hs, hsI⟩ := (hall.and hI).exists
  refine ⟨s₀, hsI, fun v hv hrel i x hx => ?_⟩
  refine hF (v i) (hv i) (fun p hp => ?_) x hx
  have h := hs p hp (fun i t => v i (p + t • w p)) (fun i => ⟨v i, hv i, rfl⟩)
    (fun t ht => hrel _ (hwB p hp t ht)) i 0 ⟨le_rfl, zero_le_one⟩
  simpa using h

/-- The determinant of a matrix whose entries are analytic on `U` is analytic on `U`. -/
theorem analyticOnNhd_det {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Set ℝ}
    (M : ℝ → Matrix κ κ ℝ) (hM : ∀ α β, AnalyticOnNhd ℝ (fun s => M s α β) U) :
    AnalyticOnNhd ℝ (fun s => (M s).det) U := by
  intro s hs
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun p _ => ?_
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => hM _ _ s hs)

/-- **Lemma `an-dil` (Dilation).** Let `J` be an interval containing zero, and let
`f_1, …, f_n` be real-analytic functions on `J` that are linearly independent over `ℝ(z)`. Let
`B` be open and connected, let `g` be a nonconstant analytic function on `B`, and let `V` be a
finite-dimensional space of analytic functions on `B`. Let `I` be an open interval containing
zero with `s g(x) ∈ J` for all `s ∈ I` and `x ∈ B`. Then, for all `s ∈ I` outside a discrete
subset of `I`, a relation `∑ v_i f_i(s g) = 0` on `B` with `v_i ∈ V` implies `v_i = 0` on `B`.

Intervals are the connected subsets of `ℝ`. The interval `J` need not be open. "Outside a
discrete subset of `I`" is the filter `codiscreteWithin I`: the exceptional scales have no
accumulation point in `I`. -/
theorem dilation (hJc : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) J)
    (hind : ∀ P : Fin n → ℝ[X], (∀ z ∈ J, ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B)
    (hIo : IsOpen I) (hIc : IsPreconnected I) (hI0 : (0 : ℝ) ∈ I)
    (hIJ : ∀ s ∈ I, ∀ x ∈ B, s * g x ∈ J) :
    ∀ᶠ s in codiscreteWithin I, ∀ v : Fin n → E → ℝ, (∀ i, v i ∈ V) →
      (∀ x ∈ B, ∑ i, v i x * f i (s * g x) = 0) → ∀ i, ∀ x ∈ B, v i x = 0 := by
  classical
  obtain ⟨s₀, hs₀I, hs₀⟩ := exists_good_scale hJc hJ0 hf hind hBo hBc hg hgc hV hIo hI0
  obtain ⟨m, e, heV, heli, hesp⟩ := exists_basis_on B V
  let Φ : ℝ → E → Fin n × Fin m → ℝ := fun s x β => e β.2 x * f β.1 (s * g x)
  have h0 : ∀ c : Fin n × Fin m → ℝ, (∀ x ∈ B, ∑ β, Φ s₀ x β * c β = 0) → c = 0 := by
    intro c hc
    have h1 := hs₀ (fun i x => ∑ k, c (i, k) * e k x)
      (fun i => by
        have : (fun x => ∑ k, c (i, k) * e k x) = ∑ k, c (i, k) • e k := by
          funext x
          simp [Finset.sum_apply]
        rw [this]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (heV k))
      (fun x hx => by
        rw [← hc x hx, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp only [Φ]; ring)
    funext β
    obtain ⟨i, k⟩ := β
    exact congrFun (heli (fun k => c (i, k)) (h1 i)) k
  obtain ⟨pts, hpts, hdet⟩ := Dilation.exists_det_ne_zero B (Φ s₀) h0
  have hD : AnalyticOnNhd ℝ (fun s => (Matrix.of fun α β => Φ s (pts α) β).det) I := by
    refine analyticOnNhd_det _ fun α β s hs => ?_
    simp only [Matrix.of_apply, Φ]
    exact analyticAt_const.mul (AnalyticAt.comp (g := f β.1) (f := fun s => s * g (pts α))
      (hf β.1 _ (hIJ s hs _ (hpts α))) (analyticAt_id.mul analyticAt_const))
  rcases hD.eqOn_zero_or_eventually_ne_zero_of_preconnected hIc with h | h
  · exact absurd (h hs₀I) hdet
  filter_upwards [h] with s hs v hv hrel
  choose c hc using fun i => hesp (v i) (hv i)
  have hmul : (Matrix.of fun α β => Φ s (pts α) β).mulVec (fun β => c β.1 β.2) = 0 := by
    funext α
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hrel (pts α) (hpts α), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i (pts α) (hpts α), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [Φ]; ring
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hs hmul
  intro i x hx
  rw [hc i x hx]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 : c i k = 0 := congrFun hc0 (i, k)
  rw [h2, zero_mul]

/-- **Lemma `an-dil`** for `B ⊆ ℝ^N`. -/
theorem dilation_euclidean {N : ℕ} {B : Set (Fin N → ℝ)} {g : (Fin N → ℝ) → ℝ}
    {V : Submodule ℝ ((Fin N → ℝ) → ℝ)} [Module.Finite ℝ V]
    (hJc : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) J)
    (hind : ∀ P : Fin n → ℝ[X], (∀ z ∈ J, ∑ i, (P i).eval z * f i z = 0) → P = 0)
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hg : AnalyticOnNhd ℝ g B)
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ B, g x = c) (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v B)
    (hIo : IsOpen I) (hIc : IsPreconnected I) (hI0 : (0 : ℝ) ∈ I)
    (hIJ : ∀ s ∈ I, ∀ x ∈ B, s * g x ∈ J) :
    ∀ᶠ s in codiscreteWithin I, ∀ v : Fin n → (Fin N → ℝ) → ℝ, (∀ i, v i ∈ V) →
      (∀ x ∈ B, ∑ i, v i x * f i (s * g x) = 0) → ∀ i, ∀ x ∈ B, v i x = 0 :=
  dilation hJc hJ0 hf hind hBo hBc hg hgc hV hIo hIc hI0 hIJ

end

end DilGeneral

end Appendix

end ConservationLaws
