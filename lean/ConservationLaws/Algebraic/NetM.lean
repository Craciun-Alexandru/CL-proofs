/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The case `a = 0`", without biases: the descent over the layers.

"We show that `R(g)` belongs generically to no variation span, so that (3) descends to zero
kernel and this case does not reach the path argument."

Three properties are carried from layer to layer: (3) descends; (5) for the powers `0` and
`k₀ = -m` has no solution; the mixed form of (5), for `σ^{K-m} - β σ^{-m}` with a free scalar
`β`, has no solution.
-/
import ConservationLaws.Algebraic.OneM

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- The data of "The case `a = 0`": `R = RN/RD` with the exponent `k₀ = -m`, the mixed pair
`(K, m)`, and the two one-neuron properties. -/
structure DataM (σ : ℝ → ℝ) where
  P1 : ℝ[X]
  P2 : ℝ[X]
  RN : ℝ[X]
  RD : ℝ[X]
  K : ℕ
  m : ℕ
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0
  hP1 : P1 ≠ 0
  hR : P1 * RN = -(P2 * RD)
  hRcop : IsCoprime RN RD
  hRD : RD ≠ 0
  hRna : ∀ a : ℝ, RN ≠ C a * X * RD
  hRexp : ∀ (κ : ℝ) (e : ℕ), RD = C κ * X ^ e → ∃ j, RN.coeff j ≠ 0 ∧ (j : ℤ) - e = -(m : ℤ)
  hR0 : BaseP σ 0 RN RD
  hm : 1 ≤ m
  hKm : m + 2 ≤ K
  hstep : ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    g ∈ V → ¬ PowMem2 V g K m → NoSol σ (-(m : ℤ)) g V
  hmix : ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    NoSolM σ (K, m) g V

/-- The powers of the descent. -/
def ksM (A : DataM σ) : Finset ℤ := {0, -(A.m : ℤ)}

/-- The mixed pairs of the descent. -/
def msM (A : DataM σ) : Finset (ℕ × ℕ) := {(A.K, A.m)}

/-- All weights are nonzero and the layers `1, …, N` have the properties. -/
def GoodM (A : DataM σ) (N : ℕ) (θ : (layered d False).Param) : Prop :=
  Nz θ ∧ ∀ n < N, StarU σ (pr σ θ) n (lev d (n + 1))
    ∧ KUM σ (pr σ θ) n (lev d (n + 1)) (ksM A) (msM A)

theorem GoodM_congr {A : DataM σ} {θ θ' : (layered d False).Param} {N : ℕ}
    (hw : Nz θ') (hpr : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v)
    (hG : GoodM A N θ) : GoodM A N θ' :=
  ⟨hw, fun n hn =>
    ⟨StarU_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).1,
      KUM_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).2⟩⟩

/-- At a good parameter the pre-activations of the layers `1, …, N + 1` are not constant. -/
theorem prM_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {A : DataM σ} {N : ℕ}
    {θ : (layered d False).Param} (hG : GoodM A N θ) {v : LayeredVertex d}
    (hv1 : 0 < v.1.val) (hv : v.1.val ≤ N + 1) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
  have hb : Graph.bias θ v = 0 := Graph.bias_of_not_biased θ (layered.withoutBiases d v)
  cases n with
  | zero =>
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    rw [pr_one hd hd0 hn] at h0 h1
    have hw : Graph.weight θ (a0 hd) v ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v.1.val
      rw [hn]
      rfl)
    apply hw
    linarith
  | succ n =>
    obtain ⟨hS, a₁, ha₁, hK⟩ := hG.2 n (by omega)
    have hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∑ a ∈ lev d (n + 1), Graph.weight θ a v * σ (pr σ θ a x) = c := fun x hx => by
      have h1 := hc x hx
      rw [pr_succ hd hn, hb, add_zero] at h1
      exact h1
    by_cases hc0 : c = 0
    · have key := hS (fun a => Graph.weight θ a v) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          have h1 := hsum x hx
          simp only [Pi.zero_apply, mul_zero, add_zero]
          rw [h1, hc0])
      have hlt := v.1.isLt
      let a : LayeredVertex d := ⟨⟨n + 1, by omega⟩, ⟨0, hd _⟩⟩
      have hw : Graph.weight θ a v ≠ 0 := hG.1 _ _ (by
        show n + 1 + 1 = v.1.val
        omega)
      exact hw (key a (mem_lev.mpr rfl)).1
    · refine hK.1 0 (by simp [ksM]) (fun a => Graph.weight θ a v / c) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => ?_)
      rw [powEq_nonneg le_rfl]
      simp only [Int.toNat_zero, pow_zero, Pi.zero_apply, mul_zero, add_zero]
      have e : ∑ a ∈ lev d (n + 1), Graph.weight θ a v / c * σ (pr σ θ a x)
          = (∑ a ∈ lev d (n + 1), Graph.weight θ a v * σ (pr σ θ a x)) / c := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun a _ => by ring
      rw [e, hsum x hx, div_self hc0]

/-- **Preparation of a row**: after a change of one weight, the scales `s` with
`R(s u) ∈ V` are finitely many and (5) for the power `-m` has no solution at a generic
scale. -/
theorem row_readyM (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : DataM σ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : d 0 = 1) {N : ℕ} {θ : (layered d False).Param} (hG : GoodM A N θ)
    {v0 : LayeredVertex d} (hv0 : v0.1.val = N + 1) {O : Set (layered d False).Param}
    (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧
      (∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ' v = pr σ θ v) ∧
      (∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 → pr σ θ' v = pr σ θ v) ∧
      (BadS (VS0 σ (pr σ θ) N) A.RN A.RD (pr σ θ' v0)).Finite ∧
      NoSol σ (-(A.m : ℤ)) (pr σ θ' v0) (VS0 σ (pr σ θ) N) := by
  have hKm := A.hKm
  have hm := A.hm
  cases N with
  | zero =>
    have hw : Graph.weight θ (a0 hd) v0 ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v0.1.val
      rw [hv0]
      rfl)
    have e : pr σ θ v0 = fun x => Graph.weight θ (a0 hd) v0 * x := by
      funext x
      rw [pr_one hd hd0 hv0, Graph.bias_of_not_biased θ (layered.withoutBiases d v0), add_zero]
    have hnc := prM_nonconst hd hd0 hG (v := v0) (by omega) (by omega)
    have hPan : pr σ θ v0 ∈ An (Set.Icc (0 : ℝ) 1) := pr_mem_An hσ θ v0 _
    have := VS0_finite σ (pr σ θ) 0
    have hV : VS0 σ (pr σ θ) 0 ≤ An (Set.Icc (0 : ℝ) 1) :=
      VS0_le_An hσ (fun v => pr_mem_An hσ θ v _) 0
    refine ⟨θ, hθ, hG.1, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · rw [e]
      show (BadS (Submodule.span ℝ {fun x : ℝ => x}) _ _ _).Finite
      rw [badS_level_one0 A.hRna hw]
      exact Set.finite_empty
    · refine A.hstep _ hPan hnc _ hV (pr_mem_VS0 hd hd0 θ hv0) ?_
      rw [e]
      show ¬ PowMem2 (Submodule.span ℝ {fun x : ℝ => x}) _ _ _
      exact not_powMem2_level_one hw (by omega) (by omega)
  | succ n =>
    have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
    have := VS0_finite σ (pr σ θ) (n + 1)
    have hV : VS0 σ (pr σ θ) (n + 1) ≤ An (Set.Icc (0 : ℝ) 1) := VS0_le_An hσ hPan _
    obtain ⟨hS, a₁, ha₁, hK, hKmix⟩ := hG.2 n (Nat.lt_succ_self n)
    have ha₁' : a₁.1.val = n + 1 := mem_lev.mp ha₁
    have hadj : (layered d False).adj a₁ v0 := by
      show a₁.1.val + 1 = v0.1.val
      omega
    have haAn : (fun x => σ (pr σ θ a₁ x)) ∈ An (Set.Icc (0 : ℝ) 1) := by
      simpa using comp_mem_An hσ (hPan a₁) 1
    have ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, σ (pr σ θ a₁ x) = 0 := by
      intro h0
      have := hS (fun a => if a = a₁ then 1 else 0) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb])
            (fun hn => absurd ha₁ hn)]
          simpa using h0 x hx)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (this a₁ ha₁).1)
    have hKm1 : ¬ PowMem (VS0 σ (pr σ θ) (n + 1)) (fun x => σ (pr σ θ a₁ x)) (-(A.m : ℤ)) := by
      rintro ⟨v, hv, hveq⟩
      obtain ⟨c, w, hw, hrep⟩ := VS0_rep σ (pr σ θ) n hv
      exact hK (-(A.m : ℤ)) (by simp [ksM]) c w hw (fun x hx => by
        rw [← hrep x]
        exact hveq x hx)
    have hKm2 : ¬ PowMem2 (VS0 σ (pr σ θ) (n + 1)) (fun x => σ (pr σ θ a₁ x)) A.K A.m := by
      rintro ⟨β, v, hv, hveq⟩
      obtain ⟨c, w, hw, hrep⟩ := VS0_rep σ (pr σ θ) n hv
      exact hKmix (A.K, A.m) (by simp [msM]) β c w hw (fun x hx => by
        rw [← hrep x]
        exact hveq x hx)
    have hcont1 : Continuous fun τ : ℝ => θ + τ • eWU False a₁ v0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ + τ • eWU False a₁ v0 ∈ O := by
      have h1 : θ + (0 : ℝ) • eWU False a₁ v0 ∈ O := by simpa using hθ
      exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    have hbad1 := eventually_notMem_of_finite
      (finite_powMem_tau (hPan v0) haAn ha0 hKm1) 0
    have hbad2 := eventually_notMem_of_finite
      (finite_powMem2_tau hV (hPan v0) haAn ha0 hm (by omega) hKm2) 0
    have hbadw := eventually_notMem_of_finite
      (Set.finite_singleton (-Graph.weight θ a₁ v0)) 0
    obtain ⟨τ, ⟨⟨hτO, hτ1⟩, hτ2⟩, hτw⟩ := (((hO1.and hbad1).and hbad2).and hbadw).exists
    have hpr1 : pr σ (θ + τ • eWU False a₁ v0) v0
        = fun x => pr σ θ v0 x + τ * σ (pr σ θ a₁ x) := by
      funext x
      rw [pr_add_eWU_self θ τ hadj, layered.act_layer_pos hd σ θ _ a₁ (by omega)]
      rfl
    have hnz1 : Nz (θ + τ • eWU False a₁ v0) := by
      intro a v hav
      rw [weight_add_eWU]
      by_cases hc : (layered d False).adj a v ∧ a = a₁ ∧ v = v0
      · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
        intro h0
        exact hτw (by rw [Set.mem_singleton_iff]; linarith)
      · rw [if_neg hc, mul_zero, add_zero]
        exact hG.1 a v hav
    have hlow1 : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 →
        pr σ (θ + τ • eWU False a₁ v0) v = pr σ θ v := fun v hv =>
      pr_add_eWU_lt θ τ a₁ v0 (by omega)
    have hG1 : GoodM A (n + 1) (θ + τ • eWU False a₁ v0) :=
      GoodM_congr hnz1 (fun v hv => (hlow1 v hv).symm) hG
    have hnc1 := prM_nonconst hd hd0 hG1 (v := v0) (by omega) (by omega)
    have hAn1 : pr σ (θ + τ • eWU False a₁ v0) v0 ∈ An (Set.Icc (0 : ℝ) 1) :=
      pr_mem_An hσ _ v0 _
    have hVS1 : VS0 σ (pr σ (θ + τ • eWU False a₁ v0)) (n + 1) = VS0 σ (pr σ θ) (n + 1) :=
      VS0_congr (n + 1) hlow1
    refine ⟨_, hτO, hnz1, hlow1,
      fun v hv hne => pr_add_eWU_ne θ τ a₁ v0 (by omega) hne, ?_, ?_⟩
    · by_contra hinf
      apply hτ1
      have := powMem_of_badS hV hAn1 hnc1 A.hRcop A.hRD A.hRexp (Set.not_finite.mp hinf)
      rw [hpr1] at this
      exact this
    · refine A.hstep _ hAn1 hnc1 _ hV ?_ ?_
      · rw [← hVS1]
        exact pr_mem_VS0 hd hd0 _ hv0
      · intro hmem
        apply hτ2
        rw [hpr1] at hmem
        exact hmem

/-- **Good parameters are dense**, layer by layer and row by row. -/
theorem exists_goodM (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) (A : DataM σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∀ N : ℕ, N ≤ h → ∀ O : Set (layered d False).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodM A N θ := by
  intro N
  induction N with
  | zero =>
    intro _ O hO hne
    obtain ⟨θ, hθ, hnz⟩ := exists_nz hO hne
    exact ⟨θ, hθ, hnz, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    intro hN O hO hne
    obtain ⟨θ, hθO, hG⟩ := ih (by omega) O hO hne
    have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = N + 1) →
        ∃ θ ∈ O, GoodM A N θ ∧ StarU σ (pr σ θ) N T
          ∧ (T.Nonempty → KUM σ (pr σ θ) N T (ksM A) (msM A)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ, hθO, hG, fun c δ _ _ a ha => by simp at ha,
          fun hne => absurd rfl hne.ne_empty⟩
      | insert v0 T hv0T ihT =>
        intro hT
        have hT' : ∀ v ∈ T, v.1.val = N + 1 := fun v hv => hT v (mem_insert_of_mem hv)
        obtain ⟨θ1, h1O, h1G, h1S, h1K⟩ := ihT hT'
        have hv0 := hT v0 (mem_insert_self _ _)
        have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
        obtain ⟨θ2, h2O, h2nz, h2low, h2ne, h2R, h2T⟩ :=
          row_readyM hσ A hd hd0 h1G hv0 hO h1O
        have h2G : GoodM A N θ2 := GoodM_congr h2nz (fun v hv => (h2low v hv).symm) h1G
        have hVS : VS0 σ (pr σ θ2) N = VS0 σ (pr σ θ1) N := VS0_congr N h2low
        have h2S : StarU σ (pr σ θ2) N T :=
          StarU_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) h1S
        have h2K : T.Nonempty → KUM σ (pr σ θ2) N T (ksM A) (msM A) := fun hne =>
          KUM_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) (h1K hne)
        have hnc := prM_nonconst hd hd0 h2G (v := v0) (by omega) (by omega)
        have hPan2 : pr σ θ2 v0 ∈ An (Set.Icc (0 : ℝ) 1) := pr_mem_An hσ θ2 v0 _
        have hV2 : VS0 σ (pr σ θ2) N ≤ An (Set.Icc (0 : ℝ) 1) :=
          VS0_le_An hσ (fun v => pr_mem_An hσ θ2 v _) N
        have := VS0_finite σ (pr σ θ2) N
        obtain ⟨θ3, h3O, h3nz, h3low, h3S, h3K⟩ :=
          scale_stepU hσ hind A.hrel A.hP1 A.hR (ksM A) (msM A) h2nz hnc hv0 hv0T hT' h2S h2K
            (by rw [hVS]; exact h2R)
            (fun k hk => by
              simp only [ksM, mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact noSol_of_baseP A.hR0 hPan2 hnc hV2 (by rw [hVS]; exact h2R)
              · rw [hVS]
                exact h2T)
            (fun Km hKm => by
              simp only [msM, mem_singleton] at hKm
              rw [hKm]
              exact A.hmix _ hPan2 hnc _ hV2) hO h2O
        exact ⟨θ3, h3O, GoodM_congr h3nz (fun v hv => (h3low v hv).symm) h2G, h3S,
          fun _ => h3K⟩
    obtain ⟨θ2, h2O, h2G, h2S, h2K⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    have hne' : (lev d (N + 1)).Nonempty :=
      ⟨⟨⟨N + 1, by omega⟩, ⟨0, hd _⟩⟩, mem_lev.mpr rfl⟩
    refine ⟨θ2, h2O, h2G.1, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact h2G.2 n hlt
    · obtain rfl : n = N := by omega
      exact ⟨h2S, h2K hne'⟩

end Alg

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation _root_.ConservationLaws.PolyExp Module

/-- **Section `an-rad`, "The case `a = 0`", network part**: given the data `Alg.DataM` of a
real-analytic activation with `1, σ` independent over the polynomials, the tangent kernel is
zero at a dense set of parameters without biases, so the Lie rank is full (scalar input and
output, any widths). -/
theorem fullRankScalar_of_dataM {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Indep2 σ) (A : Alg.DataM σ) : FullRankScalar False σ := by
  intro h d hh hd hd0 _
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ, -, hG⟩ := Alg.exists_goodM hσ hind A hd hd0 h le_rfl Set.univ
    isOpen_univ Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := Alg.kernel_eq_bot_of_starU hσd hd hd0 (by omega) hG.1 fun n hn => (hG.2 n hn).1
  have key := (layered d False).finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end AnalyticStatement

end ConservationLaws
