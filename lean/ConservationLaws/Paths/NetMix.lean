/-
**Case 2 of the moving-pole argument** (Section `an-rad`, paragraph "Paths", the
"two-predecessor moving-pole argument"; blueprint `paths`, Part C,
item C2 (ii)).

On the line of rows `u_τ = u + τ a` (`a = σ(u_{i₁})`), Case 2 (`q₀ = 0`, `q₂ ≠ 0`, only for
`c ≠ 0`) gives `u_τ^{m+1} ∈ V_{n+1}` on `[0, 1]`. For `m + 2` values of `τ` the interpolation
in `τ` (`Paths.coeff_mem_of_line`) gives `a^{m+1}, a^m u ∈ V_{n+1}`, hence
`a^m ∑_{i ≠ i₁} w_{ij} σ(u_i) ∈ V_{n+1}`. The property `Paths.MixAt` of the layer `n + 1`
excludes this (`Paths.finite_case2`). With the genericity of `MixAt` as the **named hypothesis**
`Paths.MixStep`, the moving-pole step holds for all `c` (`Paths.noPoleStep_of_mixStep`), and so
does the paper's path case (`AnalyticStatement.algRadMobiusUnbiased_of_mixStep`).

**Superseded.** The reduction to `Paths.MixStep` (`MixAt`, `MixLocal`, `MixStep`,
`finite_case2`, `noPoleLocal_of_mix`, `noPoleStep_of_mixStep`, `mixStepMobius`,
`pathDescentMobius_of_mixStep`, `algRadMobiusUnbiased_of_mixStep`) is no longer used:
one mixed monomial suffices (`Paths.MonoAt`, `NetMono.lean`), and its genericity is proved
(`Paths.monoLocal_of_mobius`, `NetMonoGen.lean`), whence
`AnalyticStatement.algRadMobiusUnbiased_holds` (`NetMobius.lean`). The general lemmas
`Paths.zeroOn`, `Paths.mem_sup_zeroOn`, `Paths.coeff_mem_of_line` of this file are used there.
-/
import ConservationLaws.Paths.NetAffine
import ConservationLaws.Paths.ChainDone

namespace ConservationLaws

namespace Paths

open PolyExp Finset Set Alg Polynomial
open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {b c : ℝ}

/-- The functions vanishing on `I`. -/
def zeroOn (I : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∀ x ∈ I, f x = 0}
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun r f hf x hx => by simp [hf x hx]

theorem mem_sup_zeroOn {V : Submodule ℝ (ℝ → ℝ)} {I : Set ℝ} {f : ℝ → ℝ} :
    f ∈ V ⊔ zeroOn I ↔ ∃ v ∈ V, ∀ x ∈ I, f x = v x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, fun x hx => by simp [show z x = 0 from hz x hx]⟩
  · rintro ⟨v, hv, hfv⟩
    exact ⟨v, hv, f - v, fun x hx => by simp [hfv x hx], by simp⟩

/-- **Interpolation in `τ`**: if `(u + τ a)^N ∈ W` for `N + 1` distinct `τ`, then every
`binom(N, K) a^K u^{N-K}` is in `W`. -/
theorem coeff_mem_of_line {W : Submodule ℝ (ℝ → ℝ)} {u a : ℝ → ℝ} {N : ℕ} {S : Finset ℝ}
    (hS : S.card = N + 1) (hmem : ∀ τ ∈ S, (fun x => (u x + τ * a x) ^ N) ∈ W) (K : ℕ) :
    (fun x => a x ^ K * u x ^ (N - K) * (N.choose K : ℝ)) ∈ W := by
  have e : (fun x => a x ^ K * u x ^ (N - K) * (N.choose K : ℝ))
      = ∑ r ∈ S, ((Lagrange.basis S id r).coeff K) • (fun x => (u x + r * a x) ^ N) := by
    funext x
    set f : ℝ[X] := (C (a x) * X + C (u x)) ^ N
    have hdeg : f.degree < S.card := by
      rw [hS]
      calc f.degree ≤ N := by
            refine (degree_pow_le _ _).trans ?_
            calc N • (C (a x) * X + C (u x)).degree ≤ N • (1 : WithBot ℕ) :=
                  nsmul_le_nsmul_right (by
                    refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by norm_num)))
                    exact (degree_C_mul_X_le _)) N
              _ = N := by simp
        _ < (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self N
    have hint := Lagrange.eq_interpolate (s := S) (v := id) (Set.injOn_id _) hdeg
    have hc := congrArg (fun p : ℝ[X] => p.coeff K) hint
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id] at hc
    have hfK : f.coeff K = a x ^ K * u x ^ (N - K) * (N.choose K : ℝ) := by
      simp only [f]
      rw [add_pow, finsetSum_coeff]
      have hterm : ∀ k ∈ Finset.range (N + 1), ((C (a x) * X) ^ k * C (u x) ^ (N - k)
          * (N.choose k : ℝ[X])).coeff K
          = if K = k then a x ^ k * u x ^ (N - k) * (N.choose k : ℝ) else 0 := by
        intro k _
        have : (C (a x) * X) ^ k * C (u x) ^ (N - k) * (N.choose k : ℝ[X])
            = C (a x ^ k * u x ^ (N - k) * (N.choose k : ℝ)) * X ^ k := by
          rw [C_mul, C_mul, C_pow, C_pow, map_natCast]
          ring
        rw [this, coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      by_cases hK : K ∈ Finset.range (N + 1)
      · rw [if_pos hK]
      · rw [if_neg hK]
        have : N < K := by simpa using hK
        rw [Nat.choose_eq_zero_of_lt this]
        simp
    rw [hfK] at hc
    rw [hc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f, Pi.smul_apply, smul_eq_mul, eval_pow, eval_add, eval_mul, eval_C, eval_X]
    ring
  rw [e]
  exact Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (hmem r hr)

/-- **Mixed products of the layer `n + 1`**: `σ(u_{i₀})^m ∑_{i ≠ i₀} e_i σ(u_i)` with all
`e_i ≠ 0` is not in `V_{n+1}` on `[0, 1]`. -/
def MixAt (σ : ℝ → ℝ) (m : ℕ) (θ : (layered d False).Param) (n : ℕ) : Prop :=
  ∀ i0 ∈ lev d (n + 1), ∀ e : LayeredVertex d → ℝ, (∀ i ∈ lev d (n + 1), i ≠ i0 → e i ≠ 0) →
    ¬ ∃ v ∈ VS0 σ (pr σ θ) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      σ (pr σ θ i0 x) ^ m * ∑ i ∈ (lev d (n + 1)).erase i0, e i * σ (pr σ θ i x) = v x

theorem mixAt_congr {θ θ' : (layered d False).Param} {n : ℕ}
    (hlow : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ v = pr σ θ' v)
    (H : MixAt σ m θ n) : MixAt σ m θ' n := by
  rintro i0 hi0 e he ⟨v, hv, hrel⟩
  rw [← VS0_congr (n + 1) hlow] at hv
  refine H i0 hi0 e he ⟨v, hv, fun x hx => ?_⟩
  rw [← hrel x hx, hlow i0 (by rw [mem_lev.mp hi0])]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hlow i (by rw [mem_lev.mp (Finset.mem_of_mem_erase hi)])]

/-- **Case 2 occurs for finitely many `τ` only** at a parameter with `MixAt`. -/
theorem finite_case2 (hσ : AnalyticOnNhd ℝ σ univ) (hm : 1 ≤ m) (hd : ∀ ℓ, 0 < d ℓ)
    {θ : (layered d False).Param} (hnz : Nz θ) {n : ℕ} {i1 j : LayeredVertex d}
    (hi1 : i1 ∈ lev d (n + 1)) (hj : j.1.val = n + 2)
    (ha1 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i1 x) = 0) (hmix : MixAt σ m θ n) :
    (case2Set σ m c θ i1 j n).Finite := by
  set u := pr σ θ j
  set A : ℝ → ℝ := fun x => σ (pr σ θ i1 x)
  set V := VS0 σ (pr σ θ) (n + 1)
  have hPan : ∀ v, pr σ θ v ∈ _root_.ConservationLaws.Dilation.An (Icc (0 : ℝ) 1) :=
    fun v => pr_mem_An hσ θ v _
  have hV : V ≤ _root_.ConservationLaws.Dilation.An (Icc (0 : ℝ) 1) := VS0_le_An hσ hPan _
  -- the values with `u_τ ≡ 0` on `[0, 1]`: at most one
  have hsub : {τ : ℝ | ∀ x ∈ Icc (0 : ℝ) 1, u x + τ * A x = 0}.Subsingleton := by
    intro τ hτ τ' hτ'
    by_contra hne
    apply ha1
    intro x hx
    have e1 := hτ x hx
    have e2 := hτ' x hx
    have : (τ - τ') * A x = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  by_contra hinf
  have hG : {τ | τ ∈ case2Set σ m c θ i1 j n ∧ ∃ x ∈ Icc (0 : ℝ) 1, u x + τ * A x ≠ 0}.Infinite := by
    intro hfin
    apply hinf
    refine (hfin.union hsub.finite).subset fun τ hτ => ?_
    by_cases hx : ∃ x ∈ Icc (0 : ℝ) 1, u x + τ * A x ≠ 0
    · exact Or.inl ⟨hτ, hx⟩
    · push Not at hx
      exact Or.inr hx
  -- on these values `u_τ^{m+1} ∈ V` on `[0, 1]`
  have hmem : ∀ τ ∈ {τ | τ ∈ case2Set σ m c θ i1 j n ∧ ∃ x ∈ Icc (0 : ℝ) 1, u x + τ * A x ≠ 0},
      (fun x => (u x + τ * A x) ^ (m + 1)) ∈ V ⊔ zeroOn (Icc (0 : ℝ) 1) := by
    rintro τ ⟨⟨_, q2, hq2, v, hv, hrel⟩, x0, hx0, hne⟩
    rw [mem_sup_zeroOn]
    refine ⟨(1 / q2) • v, Submodule.smul_mem _ _ hv, ?_⟩
    have hz := cancel_An (f := fun x => (1 / q2) * v x - (u x + τ * A x) ^ (m + 1))
      (g := fun x => (u x + τ * A x) ^ (m - 1))
      (fun x hx => (analyticAt_const.mul (hV hv x hx)).sub
        (((analytic_pr hσ θ j x (mem_univ _)).add (analyticAt_const.mul
          ((hσ _ (mem_univ _)).comp (analytic_pr hσ θ i1 x (mem_univ _))))).pow _))
      (((continuousOn_univ.mp (analytic_pr hσ θ j).continuousOn).add
        (continuous_const.mul (hσ.continuousOn.comp_continuous
          (continuousOn_univ.mp (analytic_pr hσ θ i1).continuousOn)
          fun _ => mem_univ _))).pow _).continuousOn
      (fun x hx => by
        have e1 := hrel x hx
        have hp : (u x + τ * A x) ^ (m - 1) * (u x + τ * A x) ^ (m + 1)
            = ((u x + τ * A x) ^ m) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
        field_simp
        linear_combination e1 - q2 * hp)
      (fun h0 => hne (eq_zero_of_pow_eq_zero (h0 x0 hx0)))
    intro x hx
    have := hz x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  -- interpolation in `τ`
  obtain ⟨S, hSG, hScard⟩ := hG.exists_subset_card_eq (m + 1 + 1)
  have hK1 := coeff_mem_of_line hScard (fun τ hτ => hmem τ (hSG hτ)) (m + 1)
  have hK0 := coeff_mem_of_line hScard (fun τ hτ => hmem τ (hSG hτ)) m
  have hF := Submodule.sub_mem _ (Submodule.smul_mem _ (1 / ((m : ℝ) + 1)) hK0)
    (Submodule.smul_mem _ (Graph.weight θ i1 j) hK1)
  obtain ⟨v, hv, hFv⟩ := mem_sup_zeroOn.mp hF
  refine hmix i1 hi1 (fun i => Graph.weight θ i j)
    (fun i hi _ => hnz i j (adj_of_lev hi hj)) ⟨v, hv, fun x hx => ?_⟩
  rw [← hFv x hx]
  have hu : u x = Graph.weight θ i1 j * A x
      + ∑ i ∈ (lev d (n + 1)).erase i1, Graph.weight θ i j * σ (pr σ θ i x) := by
    have e1 := pr_succ (σ := σ) hd hj θ x
    rw [bias_zero, add_zero] at e1
    show pr σ θ j x = Graph.weight θ i1 j * σ (pr σ θ i1 x) + _
    rw [Finset.add_sum_erase _ (fun i => Graph.weight θ i j * σ (pr σ θ i x)) hi1]
    exact e1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, mul_one, Nat.choose_succ_self_right,
    show m + 1 - m = 1 by omega, pow_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  rw [hu]
  ring

/-- **The genericity of `MixAt`, for one architecture** (named hypothesis; the "mixed product"
step of the moving-pole argument in the case `c ≠ 0`). At a parameter with nonzero weights,
nonconstant pre-activations and good up to the layer `n + 1`, if the layer `n + 1` has at least
two neurons, then arbitrarily close by there is a parameter with the same properties at which
`MixAt` holds for the layer `n + 1`. -/
def MixLocal (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (d : Fin (h + 1) → ℕ) : Prop :=
  ∀ (n : ℕ) (θ : (layered d False).Param), n + 2 ≤ h → Nz θ → NonConst σ θ →
    GoodUpTo σ m b c (n + 1) θ → 2 ≤ (lev d (n + 1)).card →
    ∀ O : Set (layered d False).Param, IsOpen O → θ ∈ O →
      ∃ θ' ∈ O, Nz θ' ∧ NonConst σ θ' ∧ GoodUpTo σ m b c (n + 1) θ' ∧ MixAt σ m θ' n

/-- **The moving-pole step from the genericity of `MixAt`.** -/
theorem noPoleLocal_of_mix (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) (hd : ∀ ℓ, 0 < d ℓ) (hMix : MixLocal σ m b c d) : NoPoleLocal σ m b c d := by
  intro n θ hnh hnz hNC hG hcard O hO hθ
  obtain ⟨θ1, h1O, h1nz, h1NC, h1G, h1M⟩ := hMix n θ hnh hnz hNC hG hcard O hO hθ
  obtain ⟨θ', h'O, h'low, h'P⟩ := noPole_rows hσ hσc hm hd h1nz h1NC h1G hcard
    (fun θ' i1 j hnz' hlow hi1 hj => by
      have hlow' : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ1 v = pr σ θ' v :=
        fun v hv => (hlow v hv).symm
      refine finite_case2 hσ (by omega) hd hnz' hi1 hj ?_ (mixAt_congr hlow' h1M)
      rw [hlow i1 (by rw [mem_lev.mp hi1])]
      exact act_ne_zero_Icc hσ hσc (h1NC i1 (by rw [mem_lev.mp hi1]; omega)))
    hO h1O
  exact ⟨θ', h'O, goodUpTo_congr (fun v hv => (h'low v hv).symm) h1G, h'P⟩

/-- **The genericity of `MixAt` (named hypothesis)** for all bias-free architectures
`(1, d₁, …, d_{h-1}, 1)` with `h ≥ 2`. -/
def MixStep (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    MixLocal σ m b c d

theorem noPoleStep_of_mixStep (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) (hMix : MixStep σ m b c) : NoPoleStep σ m b c :=
  fun h d hh hd hd0 hdl => noPoleLocal_of_mix hσ hσc hm hd (hMix h d hh hd hd0 hdl)

end Paths

namespace AnalyticStatement

/-- **The genericity of the mixed products** (`Paths.MixStep`) for the activations of
`algRadMobiusUnbiased` with `c ≠ 0`. Statement only. -/
def mixStepMobius : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → c ≠ 0 →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → Paths.MixStep σ m b c

/-- **The descent to paths from the genericity of the mixed products** (unconditional for
`c = 0`). -/
theorem pathDescentMobius_of_mixStep (hS : mixStepMobius) : pathDescentMobius := by
  intro σ hσ hnr m a b c d hm hmin hd hdet hbc hE
  have hN := Paths.MobiusNormal.of_eq (by omega) hdet hE
  by_cases hc : c = 0
  · subst hc
    exact Paths.pathDescent_of_c_eq_zero hN hσ hnr hm
  · have hσc := nonconst_of_not_isRat hnr
    exact Paths.pathDescent_of_multiSep hN hσ hσc (Paths.multiSep_of_noPoleStep hN hσ hσc
      (Alg.indep2_of_not_isRat hσ hnr) (Paths.noPoleStep_of_mixStep hσ hσc hm
        (hS σ hσ hnr m a b c d hm hmin hd hdet hc hE)))

/-- **The paper's path case** (`algRadMobiusUnbiased`) from the genericity of the mixed
products in the case `c ≠ 0`. -/
theorem algRadMobiusUnbiased_of_mixStep (hS : mixStepMobius) : algRadMobiusUnbiased :=
  algRadMobiusUnbiased_of_pathDescent (pathDescentMobius_of_mixStep hS)

end AnalyticStatement

end ConservationLaws
