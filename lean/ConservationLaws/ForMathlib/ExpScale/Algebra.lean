/-
**Expansions in exponential scales: uniqueness and the algebra** (sections/appendix/c-no-laws.tex,
subsection `app-s-sec:calc`, Lemma `app-s-lem:calc` (a), (b), (c)).

For exponential scales `S` (`ForMathlib/ExpScale/Basic.lean`) and a moderate algebra `𝒞` of
functions (every element is power-tame for the scale `x`), `S.HasExp 𝒞 f c` says that `f` has the
expansion `∑_n c_n E^n` with coefficients `c_n ∈ 𝒞`.

* `ExpScales.HasExp.isNull_of_zero`, `ExpScales.HasExp.coeff_unique`: (a), the coefficients are
  determined by `f` up to eventual equality.
* `ExpScales.HasExp.add`, `.mul`, `.pow`, `.sum`, `hasExp_C`, `hasExp_X`: (b), the functions with
  an expansion form an algebra, and coefficients multiply like those of power series.
* `ExpScales.isNull_of_mul`: (c), if `c d` is null and `c` is not, then `d` is null.
-/
import ConservationLaws.ForMathlib.ExpScale.Basic
import Mathlib.RingTheory.Adjoin.Basic

open Filter Finset Real

namespace Asymptotics

namespace ExpScales

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ExpScales ι}

variable (S) in
/-- The multi-indices of weight `≤ M`, a finite set. -/
noncomputable def low (M : ℝ) : Finset (ι →₀ ℕ) :=
  (Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun ν => ⌈M / S.lam ν⌉₊)).filter
    fun n => S.wt n ≤ M

theorem mem_low {M : ℝ} {n : ι →₀ ℕ} : n ∈ S.low M ↔ S.wt n ≤ M := by
  unfold low
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨⟨zero_le, fun ν => ?_⟩, h⟩⟩
  rw [Finsupp.coe_equivFunOnFinite_symm]
  have h1 := (coord_le_wt (S := S) n ν).trans h
  have h2 : (n ν : ℝ) ≤ M / S.lam ν := by rw [le_div_iff₀ (S.lam_pos ν)]; exact h1
  exact Nat.cast_le.mp (h2.trans (Nat.le_ceil _))

variable (S) in
/-- The partial sum `∑_{|n|_λ ≤ M} c_n E^n`. -/
noncomputable def psum (c : MvPowerSeries ι (ℝ → ℝ)) (M : ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ S.low M, MvPowerSeries.coeff n c x * S.mono n x

variable (S) in
/-- **`f` has the expansion `∑_n c_n E^n`** (Section `app-s-sec:calc`): all coefficients lie in
`𝒞`, and for every `M` the difference `f - ∑_{|n|_λ ≤ M} c_n E^n` is `O(exp(-M' x^p))` for some
`M' > M`. -/
def HasExp (𝒞 : Subalgebra ℝ (ℝ → ℝ)) (f : ℝ → ℝ) (c : MvPowerSeries ι (ℝ → ℝ)) : Prop :=
  (∀ n, MvPowerSeries.coeff n c ∈ 𝒞) ∧ ∀ M, S.Small M fun x => f x - S.psum c M x

/-- **`c ∼ 0`**: every coefficient vanishes near `+∞`. -/
def IsNull (c : MvPowerSeries ι (ℝ → ℝ)) : Prop :=
  ∀ n, MvPowerSeries.coeff n c =ᶠ[atTop] 0

variable {𝒞 : Subalgebra ℝ (ℝ → ℝ)}

/-- A moderate algebra. -/
def IsModerate (𝒞 : Subalgebra ℝ (ℝ → ℝ)) : Prop := ∀ c ∈ 𝒞, IsPowTame atTop (fun x => x) c

theorem psum_sub (c d : MvPowerSeries ι (ℝ → ℝ)) (M x : ℝ) :
    S.psum (c - d) M x = S.psum c M x - S.psum d M x := by
  simp only [psum, map_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem psum_add (c d : MvPowerSeries ι (ℝ → ℝ)) (M x : ℝ) :
    S.psum (c + d) M x = S.psum c M x + S.psum d M x := by
  simp only [psum, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem polyBdd_psum (h𝒞 : IsModerate 𝒞) {c : MvPowerSeries ι (ℝ → ℝ)}
    (hc : ∀ n, MvPowerSeries.coeff n c ∈ 𝒞) (M : ℝ) : PolyBdd (S.psum c M) := by
  have : S.psum c M = ∑ n ∈ S.low M, (MvPowerSeries.coeff n c * S.mono n) := by
    funext x; simp [psum]
  rw [this]
  exact PolyBdd.sum _ fun n _ => (PolyBdd.of_isPowTame (h𝒞 _ (hc n))).mul (polyBdd_mono n)

/-- A larger finite sum differs from the partial sum by terms beyond `M`. -/
theorem small_sum_sub_psum (h𝒞 : IsModerate 𝒞) {c : MvPowerSeries ι (ℝ → ℝ)}
    (hc : ∀ n, MvPowerSeries.coeff n c ∈ 𝒞) {M : ℝ} (F : Finset (ι →₀ ℕ))
    (hF : ∀ n, S.wt n ≤ M → n ∈ F) :
    S.Small M fun x => ∑ n ∈ F, MvPowerSeries.coeff n c x * S.mono n x - S.psum c M x := by
  have hsub : S.low M ⊆ F := fun n hn => hF n (mem_low.mp hn)
  have : (fun x => ∑ n ∈ F, MvPowerSeries.coeff n c x * S.mono n x - S.psum c M x)
      = ∑ n ∈ F \ S.low M, fun x => MvPowerSeries.coeff n c x * S.mono n x := by
    funext x
    rw [psum, ← Finset.sum_sdiff hsub, add_sub_cancel_right, Finset.sum_apply]
  rw [this]
  refine Small.sum _ fun n hn => ?_
  have hn' : M < S.wt n := by
    rw [Finset.mem_sdiff, mem_low] at hn; exact not_le.mp hn.2
  exact small_mul_mono (PolyBdd.of_isPowTame (h𝒞 _ (hc n))) hn'

theorem HasExp.congr {f g : ℝ → ℝ} {c : MvPowerSeries ι (ℝ → ℝ)} (h : S.HasExp 𝒞 g c)
    (hfg : f =ᶠ[atTop] g) : S.HasExp 𝒞 f c :=
  ⟨h.1, fun M => (h.2 M).congr (hfg.mono fun x hx => by simp only [hx])⟩

/-- A function with an expansion is polynomially bounded. -/
theorem HasExp.polyBdd (h𝒞 : IsModerate 𝒞) {f : ℝ → ℝ} {c : MvPowerSeries ι (ℝ → ℝ)}
    (h : S.HasExp 𝒞 f c) : PolyBdd f := by
  have h1 := ((h.2 0).polyBdd le_rfl).add (polyBdd_psum (S := S) h𝒞 h.1 0)
  exact h1.congr (Eventually.of_forall fun x => by simp)

theorem HasExp.add {f g : ℝ → ℝ} {c d : MvPowerSeries ι (ℝ → ℝ)} (hf : S.HasExp 𝒞 f c)
    (hg : S.HasExp 𝒞 g d) : S.HasExp 𝒞 (f + g) (c + d) := by
  refine ⟨fun n => by rw [map_add]; exact add_mem (hf.1 n) (hg.1 n), fun M => ?_⟩
  refine ((hf.2 M).add (hg.2 M)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, psum_add]; ring

theorem HasExp.sub {f g : ℝ → ℝ} {c d : MvPowerSeries ι (ℝ → ℝ)} (hf : S.HasExp 𝒞 f c)
    (hg : S.HasExp 𝒞 g d) : S.HasExp 𝒞 (f - g) (c - d) := by
  refine ⟨fun n => by rw [map_sub]; exact sub_mem (hf.1 n) (hg.1 n), fun M => ?_⟩
  refine ((hf.2 M).sub (hg.2 M)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, psum_sub]; ring

theorem hasExp_zero : S.HasExp 𝒞 0 0 :=
  ⟨fun n => by rw [map_zero]; exact zero_mem _, fun M =>
    (small_zero M).congr (Eventually.of_forall fun x => by simp [psum])⟩

/-- **Constants of `𝒞`**: `g ∈ 𝒞` has the expansion with the single coefficient `c_0 = g`. -/
theorem hasExp_C (h𝒞 : IsModerate 𝒞) {g : ℝ → ℝ} (hg : g ∈ 𝒞) :
    S.HasExp 𝒞 g (MvPowerSeries.C g) := by
  refine ⟨fun n => ?_, fun M => ?_⟩
  · rw [MvPowerSeries.coeff_C]; split_ifs
    · exact hg
    · exact zero_mem _
  have hps : ∀ x, S.psum (MvPowerSeries.C g) M x = if 0 ≤ M then g x else 0 := by
    intro x
    simp only [psum, MvPowerSeries.coeff_C]
    by_cases hM : 0 ≤ M
    · rw [Finset.sum_eq_single (0 : ι →₀ ℕ)]
      · simp [hM]
      · intro n _ hn; simp [hn]
      · intro h0; exact absurd (mem_low.mpr (by simpa using hM)) h0
    · rw [Finset.sum_eq_zero, if_neg hM]
      intro n hn
      have : n ≠ 0 := by rintro rfl; rw [mem_low, wt_zero] at hn; exact hM hn
      simp [this]
  by_cases hM : 0 ≤ M
  · exact (small_zero M).congr (Eventually.of_forall fun x => by simp [hps, hM])
  · exact ((PolyBdd.of_isPowTame (h𝒞 g hg)).small (not_le.mp hM)).congr
      (Eventually.of_forall fun x => by simp [hps, hM])

theorem hasExp_const (h𝒞 : IsModerate 𝒞) (b : ℝ) :
    S.HasExp 𝒞 (fun _ => b) (MvPowerSeries.C (fun _ => b)) :=
  hasExp_C h𝒞 (algebraMap_mem 𝒞 b)

/-- **A scale**: `E_ν` has the expansion `X_ν`. -/
theorem hasExp_X (ν : ι) : S.HasExp 𝒞 (S.E ν) (MvPowerSeries.X ν) := by
  refine ⟨fun n => ?_, fun M => ?_⟩
  · rw [MvPowerSeries.coeff_X]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hps : ∀ x, S.psum (MvPowerSeries.X ν) M x
      = if Finsupp.single ν 1 ∈ S.low M then S.E ν x else 0 := by
    intro x
    simp only [psum, MvPowerSeries.coeff_X]
    by_cases hM : Finsupp.single ν 1 ∈ S.low M
    · rw [Finset.sum_eq_single (Finsupp.single ν 1)]
      · simp [mono_single, hM]
      · intro n _ hn; simp [hn]
      · intro h0; exact absurd hM h0
    · rw [Finset.sum_eq_zero, if_neg hM]
      intro n hn
      have : n ≠ Finsupp.single ν 1 := by rintro rfl; exact hM hn
      simp [this]
  by_cases hM : Finsupp.single ν 1 ∈ S.low M
  · exact (small_zero M).congr (Eventually.of_forall fun x => by simp [hps, hM])
  · have hlt : M < S.wt (Finsupp.single ν 1) := by rw [mem_low] at hM; exact not_le.mp hM
    refine (small_mul_mono (PolyBdd.const 1) hlt).congr (Eventually.of_forall fun x => ?_)
    simp [hps, hM, mono_single]

/-- **(b) Products**: coefficients multiply like those of power series. -/
theorem HasExp.mul (h𝒞 : IsModerate 𝒞) {f g : ℝ → ℝ} {c d : MvPowerSeries ι (ℝ → ℝ)}
    (hf : S.HasExp 𝒞 f c) (hg : S.HasExp 𝒞 g d) : S.HasExp 𝒞 (f * g) (c * d) := by
  refine ⟨fun n => ?_, fun M => ?_⟩
  · rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun p _ => mul_mem (hf.1 _) (hg.1 _)
  set P := S.psum c M
  set Q := S.psum d M
  have hP := polyBdd_psum (S := S) h𝒞 hf.1 M
  have hgB := hg.polyBdd h𝒞
  -- `PQ` minus the partial sum of `cd`
  set T := (S.low M ×ˢ S.low M).filter fun p => M < S.wt (p.1 + p.2)
  have hPQ : ∀ x, P x * Q x - S.psum (c * d) M x
      = ∑ p ∈ T, MvPowerSeries.coeff p.1 c x * MvPowerSeries.coeff p.2 d x
          * S.mono (p.1 + p.2) x := by
    intro x
    have h1 : P x * Q x = ∑ p ∈ S.low M ×ˢ S.low M,
        MvPowerSeries.coeff p.1 c x * MvPowerSeries.coeff p.2 d x * S.mono (p.1 + p.2) x := by
      simp only [P, Q, psum, Finset.sum_mul_sum, ← Finset.sum_product', mono_add]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : S.psum (c * d) M x = ∑ p ∈ (S.low M ×ˢ S.low M).filter
        (fun p => ¬ M < S.wt (p.1 + p.2)),
        MvPowerSeries.coeff p.1 c x * MvPowerSeries.coeff p.2 d x * S.mono (p.1 + p.2) x := by
      have hdisj : (↑(S.low M) : Set (ι →₀ ℕ)).PairwiseDisjoint Finset.antidiagonal := by
        intro n _ m _ hnm
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hnm ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
      have hset : (S.low M).biUnion Finset.antidiagonal
          = (S.low M ×ˢ S.low M).filter (fun p => ¬ M < S.wt (p.1 + p.2)) := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product, mem_low, not_lt]
        constructor
        · rintro ⟨n, hn, rfl⟩
          refine ⟨⟨(wt_le_of_le le_self_add).trans hn, (wt_le_of_le le_add_self).trans hn⟩, hn⟩
        · rintro ⟨_, h⟩; exact ⟨_, h, rfl⟩
      rw [← hset, Finset.sum_biUnion hdisj, psum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [MvPowerSeries.coeff_mul, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal.mp hp, Pi.mul_apply]
    rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not (S.low M ×ˢ S.low M)
      (fun p => M < S.wt (p.1 + p.2)), add_sub_cancel_right]
  have hT : S.Small M fun x => ∑ p ∈ T, MvPowerSeries.coeff p.1 c x
      * MvPowerSeries.coeff p.2 d x * S.mono (p.1 + p.2) x := by
    have : (fun x => ∑ p ∈ T, MvPowerSeries.coeff p.1 c x * MvPowerSeries.coeff p.2 d x
        * S.mono (p.1 + p.2) x) = ∑ p ∈ T, fun x => (MvPowerSeries.coeff p.1 c
          * MvPowerSeries.coeff p.2 d) x * S.mono (p.1 + p.2) x := by
      funext x; simp [Finset.sum_apply]
    rw [this]
    refine Small.sum _ fun p hp => small_mul_mono ?_ (Finset.mem_filter.mp hp).2
    exact (PolyBdd.of_isPowTame (h𝒞 _ (hf.1 _))).mul (PolyBdd.of_isPowTame (h𝒞 _ (hg.1 _)))
  -- `fg - psum = (PQ - psum) + P (g - Q) + (f - P) g`
  have hsum := (hT.add ((hg.2 M).polyBdd_mul hP)).add ((hf.2 M).mul_polyBdd hgB)
  refine hsum.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [← hPQ x]
  ring

theorem HasExp.pow (h𝒞 : IsModerate 𝒞) {f : ℝ → ℝ} {c : MvPowerSeries ι (ℝ → ℝ)}
    (hf : S.HasExp 𝒞 f c) (k : ℕ) : S.HasExp 𝒞 (f ^ k) (c ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (hasExp_const h𝒞 1).congr (Eventually.of_forall fun x => by simp)
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h𝒞 hf

theorem HasExp.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    {c : κ → MvPowerSeries ι (ℝ → ℝ)} (h : ∀ i ∈ s, S.HasExp 𝒞 (f i) (c i)) :
    S.HasExp 𝒞 (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact hasExp_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem HasExp.const_mul (h𝒞 : IsModerate 𝒞) {f : ℝ → ℝ} {c : MvPowerSeries ι (ℝ → ℝ)}
    (hf : S.HasExp 𝒞 f c) (b : ℝ) :
    S.HasExp 𝒞 (fun x => b * f x) (MvPowerSeries.C (fun _ => b) * c) :=
  ((hasExp_const h𝒞 b).mul h𝒞 hf).congr (Eventually.of_forall fun x => rfl)

/-! ### (a) Uniqueness and (c) cancellation -/

/-- A non-null series has a nonzero coefficient of least weight. -/
theorem exists_min_nonnull {c : MvPowerSeries ι (ℝ → ℝ)} (h : ¬ IsNull c) :
    ∃ a, ¬ MvPowerSeries.coeff a c =ᶠ[atTop] 0 ∧
      ∀ m, ¬ MvPowerSeries.coeff m c =ᶠ[atTop] 0 → S.wt a ≤ S.wt m := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ¬ MvPowerSeries.coeff n c =ᶠ[atTop] 0 := by
    by_contra h'; push_neg at h'; exact h h'
  set T := (S.low (S.wt n)).filter fun m => ¬ MvPowerSeries.coeff m c =ᶠ[atTop] 0
  have hT : T.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨mem_low.mpr le_rfl, hn⟩⟩
  obtain ⟨a, haT, hamin⟩ := T.exists_min_image S.wt hT
  refine ⟨a, (Finset.mem_filter.mp haT).2, fun m hm => ?_⟩
  by_cases hmn : S.wt m ≤ S.wt n
  · exact hamin m (Finset.mem_filter.mpr ⟨mem_low.mpr hmn, hm⟩)
  · exact (mem_low.mp (Finset.mem_filter.mp haT).1).trans (not_le.mp hmn).le

/-- **Lemma `app-s-lem:calc` (a), the core**: an expansion of `0` is null. -/
theorem HasExp.isNull_of_zero (h𝒞 : IsModerate 𝒞) {c : MvPowerSeries ι (ℝ → ℝ)}
    (h : S.HasExp 𝒞 0 c) : IsNull c := by
  classical
  by_contra hnull
  obtain ⟨a, ha, hmin⟩ := exists_min_nonnull (S := S) hnull
  set M := S.wt a
  have hothers : ∀ m ∈ (S.low M).erase a, MvPowerSeries.coeff m c =ᶠ[atTop] 0 := by
    intro m hm
    by_contra hm'
    obtain ⟨hma, hmM⟩ := Finset.mem_erase.mp hm
    exact hma (S.inj m a (le_antisymm (mem_low.mp hmM) (hmin m hm')))
  have hev : ∀ᶠ x in atTop, ∀ m ∈ (S.low M).erase a, MvPowerSeries.coeff m c x = 0 :=
    (eventually_all_finset _).2 hothers
  have hps : (fun x => (0 : ℝ → ℝ) x - S.psum c M x)
      =ᶠ[atTop] fun x => -(MvPowerSeries.coeff a c x * S.mono a x) := by
    filter_upwards [hev] with x hx
    rw [psum, ← Finset.add_sum_erase _ _ (mem_low.mpr le_rfl),
      Finset.sum_eq_zero fun m hm => by rw [hx m hm, zero_mul]]
    simp
  have hsmall : S.Small M fun x => MvPowerSeries.coeff a c x * S.mono a x :=
    ((h.2 M).congr hps.symm).neg.congr (Eventually.of_forall fun x => by simp)
  rcases h𝒞 _ (h.1 a) with h0 | ⟨K, hK⟩
  · exact ha h0
  · exact not_small_mul_mono (hK.mono fun x hx => hx.1) a hsmall

/-- **Lemma `app-s-lem:calc` (a)**: the coefficients of an expansion are determined by the
function, up to eventual equality. -/
theorem HasExp.coeff_unique (h𝒞 : IsModerate 𝒞) {f : ℝ → ℝ} {c d : MvPowerSeries ι (ℝ → ℝ)}
    (hc : S.HasExp 𝒞 f c) (hd : S.HasExp 𝒞 f d) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n c =ᶠ[atTop] MvPowerSeries.coeff n d := by
  have h := ((hc.sub hd).congr (Eventually.of_forall fun x => by simp)).isNull_of_zero h𝒞 n
  filter_upwards [h] with x hx
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx
  exact hx

/-- If `f ∼ 0` (some expansion of `f` is null), every expansion of `f` is null. -/
theorem HasExp.isNull_of_isNull (h𝒞 : IsModerate 𝒞) {f : ℝ → ℝ} {c d : MvPowerSeries ι (ℝ → ℝ)}
    (hc : S.HasExp 𝒞 f c) (hd : S.HasExp 𝒞 f d) (hnull : IsNull d) : IsNull c := fun n =>
  (hc.coeff_unique h𝒞 hd n).trans (hnull n)

theorem eventually_ne_zero_of_not_null (h𝒞 : IsModerate 𝒞) {g : ℝ → ℝ} (hg : g ∈ 𝒞)
    (h : ¬ g =ᶠ[atTop] 0) : ∀ᶠ x in atTop, g x ≠ 0 := by
  rcases h𝒞 g hg with h0 | ⟨K, hK⟩
  · exact absurd h0 h
  · filter_upwards [hK, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have : 0 < (x ^ K)⁻¹ := by positivity
    exact abs_pos.mp (this.trans_le hx.1)

/-- **Lemma `app-s-lem:calc` (c)**, for series: if `c d ∼ 0` and `c ≁ 0`, then `d ∼ 0`. -/
theorem isNull_of_mul (S : ExpScales ι) (h𝒞 : IsModerate 𝒞) {c d : MvPowerSeries ι (ℝ → ℝ)}
    (hc : ∀ n, MvPowerSeries.coeff n c ∈ 𝒞) (hd : ∀ n, MvPowerSeries.coeff n d ∈ 𝒞)
    (hcd : IsNull (c * d)) (hc0 : ¬ IsNull c) : IsNull d := by
  classical
  by_contra hd0
  obtain ⟨a, ha, hamin⟩ := exists_min_nonnull (S := S) hc0
  obtain ⟨b, hb, hbmin⟩ := exists_min_nonnull (S := S) hd0
  have hothers : ∀ p ∈ (Finset.antidiagonal (a + b)).erase (a, b),
      (fun x => MvPowerSeries.coeff p.1 c x * MvPowerSeries.coeff p.2 d x) =ᶠ[atTop] 0 := by
    intro p hp
    obtain ⟨hpab, hp⟩ := Finset.mem_erase.mp hp
    have hsum : p.1 + p.2 = a + b := Finset.mem_antidiagonal.mp hp
    by_cases h1 : MvPowerSeries.coeff p.1 c =ᶠ[atTop] 0
    · exact h1.mono fun x hx => by simp [hx]
    by_cases h2 : MvPowerSeries.coeff p.2 d =ᶠ[atTop] 0
    · exact h2.mono fun x hx => by simp [hx]
    exfalso
    have e1 := hamin _ h1
    have e2 := hbmin _ h2
    have hw : S.wt p.1 + S.wt p.2 = S.wt a + S.wt b := by rw [← wt_add, ← wt_add, hsum]
    have hp1 : p.1 = a := wt_inj (S := S) (by linarith)
    have hp2 : p.2 = b := wt_inj (S := S) (by linarith)
    exact hpab (Prod.ext hp1 hp2)
  have hev := (eventually_all_finset _).2 hothers
  have hab := hcd (a + b)
  have hna := eventually_ne_zero_of_not_null h𝒞 (hc a) ha
  have hnb := eventually_ne_zero_of_not_null h𝒞 (hd b) hb
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := (hev.and (hab.and (hna.and hnb))).exists
  rw [MvPowerSeries.coeff_mul, Finset.sum_apply,
    ← Finset.add_sum_erase (Finset.antidiagonal (a + b)) _
      (show (a, b) ∈ Finset.antidiagonal (a + b) from Finset.mem_antidiagonal.mpr rfl)] at hx2
  rw [Finset.sum_eq_zero fun p hp => by simpa using hx1 p hp] at hx2
  simp only [Pi.mul_apply, add_zero, Pi.zero_apply] at hx2
  exact mul_ne_zero hx3 hx4 hx2

end ExpScales

end Asymptotics
