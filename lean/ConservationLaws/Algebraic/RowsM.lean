/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The case `a = 0`", without biases: the mixed powers of a row.

`PowMem2 V u K m` says that `u^{K-m} - β u^{-m}` lies in `V` for a scalar `β` (written as
`u^m v = u^K - β`). If this fails for one predecessor `a`, it fails for `g + τ a` for all but
finitely many `τ`.
-/
import ConservationLaws.Algebraic.NetU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

/-- `u^{K-m} - β u^{-m} ∈ V` for a scalar `β`, on `[0, 1]`. -/
def PowMem2 (V : Submodule ℝ (ℝ → ℝ)) (u : ℝ → ℝ) (K m : ℕ) : Prop :=
  ∃ β : ℝ, ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ m * v x = u x ^ K - β

/-- **Varying one weight of a row, mixed powers.** If `a^{K-m} - β a^{-m} ∉ V` for all `β`,
then the same holds for `g + τ a` for all but finitely many `τ`. -/
theorem finite_powMem2_tau {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V]
    (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) {g a : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (ha : a ∈ An (Set.Icc (0 : ℝ) 1))
    (ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0) {K m : ℕ} (hm : 1 ≤ m) (hKm : m ≤ K)
    (hK : ¬ PowMem2 V a K m) :
    {τ : ℝ | PowMem2 V (fun x => g x + τ * a x) K m}.Finite := by
  by_cases hprop : ∃ l : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = l * a x
  · obtain ⟨l, hl⟩ := hprop
    refine (Set.finite_singleton (-l)).subset ?_
    rintro τ ⟨β, v, hv, hveq⟩
    by_contra hτ
    have hlt : l + τ ≠ 0 := fun h => hτ (by rw [Set.mem_singleton_iff]; linarith)
    exact hK ⟨β / (l + τ) ^ K, ((l + τ) ^ m / (l + τ) ^ K) • v, V.smul_mem _ hv, fun x hx => by
      have := hveq x hx
      beta_reduce at this
      rw [hl x hx, show l * a x + τ * a x = (l + τ) * a x by ring, mul_pow, mul_pow] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      have h0 : (l + τ) ^ K ≠ 0 := pow_ne_zero _ hlt
      field_simp
      linear_combination this⟩
  -- the solutions with `β = 0`
  have hfin0 : {τ : ℝ | MemI V (fun x => (g x + τ * a x) ^ (K - m))}.Finite := by
    refine finite_pow_tau fun ⟨v, hv, hveq⟩ => hK ⟨0, v, hv, fun x hx => ?_⟩
    rw [← hveq x hx, ← pow_add, sub_zero]
    congr 1
    omega
  -- the solutions with `β ≠ 0`
  have hfin1 : {τ : ℝ | ∃ β : ℝ, β ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (g x + τ * a x) ^ m * v x = (g x + τ * a x) ^ K - β}.Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K - m := ⟨_, rfl⟩
    obtain ⟨S, hS, hcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (finrank ℝ V + (n + 1) + 1)
    have hS' : ∀ ρ ∈ S, ∃ β : ℝ, β ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (g x + ρ * a x) ^ m * v x = (g x + ρ * a x) ^ K - β :=
      fun ρ hρ => hS (Finset.mem_coe.mpr hρ)
    choose! β hβ v hv hveq using hS'
    have hnli : ¬ LinearIndependent ℝ
        (fun i : S => ((⟨v i.1, hv i.1 i.2⟩, fun t : Fin (n + 1) => i.1 ^ (t : ℕ)) :
          V × (Fin (n + 1) → ℝ))) := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, hcard, Module.finrank_prod, Module.finrank_fin_fun] at this
      omega
    obtain ⟨cf, hcf, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnli
    have hcf1 : ∀ x, ∑ i : S, cf i * v i.1 x = 0 := fun x => by
      have := congrArg (fun w : V × (Fin (n + 1) → ℝ) => (w.1 : ℝ → ℝ) x) hcf
      simpa [Prod.fst_sum, Submodule.coe_sum, Finset.sum_apply] using this
    have hcf2 : ∀ t : ℕ, t ≤ n → ∑ i : S, cf i * i.1 ^ t = 0 := fun t ht => by
      have := congrArg (fun w : V × (Fin (n + 1) → ℝ) => w.2 ⟨t, by omega⟩) hcf
      simpa [Prod.snd_sum, Finset.sum_apply] using this
    have hmom : ∀ z : ℝ, ∑ i : S, cf i * (z + i.1) ^ n = 0 := fun z => by
      have e : ∀ i : S, cf i * (z + i.1) ^ n
          = ∑ t ∈ range (n + 1), z ^ t * (n.choose t : ℝ) * (cf i * i.1 ^ (n - t)) :=
        fun i => by
          rw [add_pow, Finset.mul_sum]
          exact sum_congr rfl fun t _ => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← Finset.mul_sum, hcf2 (n - t) (by omega), mul_zero]
    let Qp : ℝ[X] := ∑ i : S, C (cf i * β i.1) * ∏ j ∈ univ.erase i, (X + C j.1) ^ m
    have hQ : Qp = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine (ratio_infinite hg ha ha0 hprop).mono ?_
      rintro z ⟨x, hx, hax, rfl⟩
      simp only [Set.mem_ofPred_eq, IsRoot, Qp, eval_finsetSum, eval_mul, eval_C, eval_prod,
        eval_pow, eval_add, eval_X]
      obtain ⟨z, hz⟩ : ∃ z : ℝ, z = g x / a x := ⟨_, rfl⟩
      rw [← hz]
      have hy : ∀ j : S, g x + j.1 * a x = a x * (z + j.1) := fun j => by
        rw [hz]
        field_simp
      have hb : ∀ j : S, (z + j.1) ^ m * (v j.1 x / a x ^ n)
          = (z + j.1) ^ K - β j.1 / a x ^ K := by
        intro j
        have h1 := hveq j.1 j.2 x hx
        rw [hy j, mul_pow, mul_pow] at h1
        have hKe : a x ^ K = a x ^ n * a x ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have h0 : a x ^ m ≠ 0 := pow_ne_zero _ hax
        have h0' : a x ^ n ≠ 0 := pow_ne_zero _ hax
        rw [hKe]
        rw [hKe] at h1
        field_simp
        linear_combination h1
      have hKe2 : ∀ j : S, (z + j.1) ^ K = (z + j.1) ^ n * (z + j.1) ^ m := fun j => by
        rw [← pow_add]
        congr 1
        omega
      have h2 : ∀ i : S, cf i * (β i.1 / a x ^ K) * ∏ j ∈ univ.erase i, (z + j.1) ^ m
          = (cf i * (z + i.1) ^ n - cf i * v i.1 x / a x ^ n)
            * ∏ j : S, (z + j.1) ^ m := by
        intro i
        rw [← Finset.mul_prod_erase univ (fun j : S => (z + j.1) ^ m) (mem_univ i)]
        have := hb i
        rw [hKe2 i] at this
        linear_combination (cf i * ∏ j ∈ univ.erase i, (z + j.1) ^ m) * this
      have h3 : ∑ i : S, cf i * (β i.1 / a x ^ K) * ∏ j ∈ univ.erase i, (z + j.1) ^ m = 0 := by
        rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, Finset.sum_sub_distrib,
          hmom z]
        have : ∑ i : S, cf i * v i.1 x / a x ^ n = 0 := by
          rw [← Finset.sum_div, hcf1 x, zero_div]
        rw [this, sub_zero, zero_mul]
      have h4 : ∑ i : S, cf i * β i.1 * ∏ j ∈ univ.erase i, (z + j.1) ^ m
          = a x ^ K * ∑ i : S, cf i * (β i.1 / a x ^ K)
            * ∏ j ∈ univ.erase i, (z + j.1) ^ m := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        have h0 : a x ^ K ≠ 0 := pow_ne_zero _ hax
        field_simp
      rw [h4, h3, mul_zero]
    have h3 := congrArg (eval (-i0.1)) hQ
    simp only [Qp, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X,
      eval_zero] at h3
    rw [Finset.sum_eq_single i0] at h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact hi0 h5
        · exact hβ i0.1 i0.2 h5
      · obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h4
        have h5 : -i0.1 + j.1 = 0 := by simpa using pow_eq_zero_iff (by omega) |>.mp hj0
        exact (Finset.ne_of_mem_erase hj) (Subtype.ext (by linarith))
    · intro i _ hne
      rw [Finset.prod_eq_zero (i := i0) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) (by
        rw [neg_add_cancel, zero_pow (by omega)]), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  refine (hfin0.union hfin1).subset ?_
  rintro τ ⟨β, v, hv, hveq⟩
  by_cases hβ0 : β = 0
  · left
    subst hβ0
    refine ⟨v, hv, ?_⟩
    have hgt : (fun x => g x + τ * a x) ∈ An (Set.Icc (0 : ℝ) 1) :=
      Submodule.add_mem _ hg ((An _).smul_mem τ ha)
    have hnz : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, (g x + τ * a x) ^ m = 0 := fun h0 =>
      hprop ⟨-τ, fun x hx => by
        have := pow_eq_zero_iff (by omega) |>.mp (h0 x hx)
        linarith⟩
    have hz := cancel_An
      (f := fun x => (g x + τ * a x) ^ (K - m) - v x)
      (g := fun x => (g x + τ * a x) ^ m)
      (mem_An.mpr (((mem_An.mp hgt).pow (K - m)).sub (mem_An.mp (hV hv))))
      ((mem_An.mp hgt).pow m).continuousOn
      (fun x hx => by
        have := hveq x hx
        beta_reduce at this
        rw [sub_zero] at this
        have hKe : (g x + τ * a x) ^ K = (g x + τ * a x) ^ m * (g x + τ * a x) ^ (K - m) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hKe] at this
        linear_combination -this) hnz
    intro x hx
    linarith [hz x hx]
  · right
    exact ⟨β, hβ0, v, hv, hveq⟩

/-- In the first layer the mixed power is not in the span of `x`. -/
theorem not_powMem2_level_one {w : ℝ} (hw : w ≠ 0) {K m : ℕ} (hK : K ≠ m + 1) (hK0 : K ≠ 0) :
    ¬ PowMem2 (Submodule.span ℝ {fun x : ℝ => x}) (fun x => w * x) K m := by
  rintro ⟨β, v, hv, hveq⟩
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h1 : C (w ^ m * α) * X ^ (m + 1) - C (w ^ K) * X ^ K + C β = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => ?_
    have := hveq x hx
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [Set.mem_ofPred_eq, IsRoot, eval_add, eval_sub, eval_mul, eval_C, eval_pow,
      eval_X]
    linear_combination this
  have h2 := congrArg (fun p : ℝ[X] => p.coeff K) h1
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_zero] at h2
  simp only [hK0, hK, if_true, if_false, mul_zero, mul_one, zero_sub, add_zero,
    neg_eq_zero] at h2
  exact pow_ne_zero K hw h2

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- Without biases the pre-activation of a neuron of the layer `N + 1` lies in `V_N`. -/
theorem pr_mem_VS0 (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (θ : (layered d False).Param)
    {v : LayeredVertex d} {N : ℕ} (hv : v.1.val = N + 1) :
    pr σ θ v ∈ VS0 σ (pr σ θ) N := by
  have hb : Graph.bias θ v = 0 := Graph.bias_of_not_biased θ (layered.withoutBiases d v)
  cases N with
  | zero =>
    have e : pr σ θ v = Graph.weight θ (a0 hd) v • (fun x : ℝ => x) := by
      funext x
      rw [pr_one hd hd0 hv, hb, add_zero]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | succ n =>
    have e : pr σ θ v = ∑ a ∈ lev d (n + 1),
        Graph.weight θ a v • (fun x => σ (pr σ θ a x)) := by
      funext x
      rw [pr_succ hd hv, hb, add_zero, Finset.sum_apply]
      rfl
    rw [e]
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
    show _ ∈ Submodule.span ℝ (gen0 σ (pr σ θ) (VS0 σ (pr σ θ) n) n)
    exact Submodule.subset_span ⟨a, mem_lev.mp ha, Or.inl rfl⟩

end Alg

end ConservationLaws
