/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients", without biases: the descent over the layers with the property
(6) of the paper in a window of exponents.

"Choose the first layer in which some Laurent polynomial in its generic preactivation `g`,
outside `ℂ g`, belongs to the incoming variation span. ... At the preceding layer, for generic
rows `u` with variation span `V`, `V ∩ ℂ[u, u⁻¹] = ℂ u`. (6)"

Three properties are carried from layer to layer: (3) descends; `1` is not a combination of
the neurons; no combination `∑_{i ≠ 0} p_i σ(u)^{1+mi}` (`|i| ≤ D`) is a combination of the
neurons. The window `D` shrinks from layer to layer (`Alg.Wd`), as the degrees grow in the
paper's argument.
-/
import ConservationLaws.Algebraic.NetG
import ConservationLaws.Algebraic.Window
import ConservationLaws.Algebraic.RowsM

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- The window forms of (5): `σ^{mD-1} · (…) = P(σ^m)` with `deg P ≤ 2D` and a nonzero
coefficient outside `D`, i.e. `∑_{i ≠ 0, |i| ≤ D} p_i σ^{1+mi} = c σ + σ' v` (and the term
`i = 0` is free). -/
def QWin (m D : ℕ) : Set (ℕ × ℝ[X]) :=
  {q | ∃ P : ℝ[X], P.natDegree ≤ 2 * D ∧ (∃ j, j ≠ D ∧ P.coeff j ≠ 0) ∧
    q = (m * D - 1, expand ℝ m P)}

/-- The forms of the descent: the power `0` and the window forms. -/
noncomputable def QW (m D : ℕ) : Set (ℕ × ℝ[X]) := insert (0, 1) (QWin m D)

theorem QW_bound (m D : ℕ) : ∀ q ∈ QW m D, q.1 ≤ m * (2 * D) ∧ q.2.natDegree ≤ m * (2 * D) := by
  rintro q (rfl | ⟨P, hP, -, rfl⟩)
  · simp
  · refine ⟨by
      show m * D - 1 ≤ m * (2 * D)
      have : m * D ≤ m * (2 * D) := Nat.mul_le_mul_left _ (by omega)
      omega, ?_⟩
    show (expand ℝ m P).natDegree ≤ m * (2 * D)
    rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left _ hP

/-- The data of the descent with windows: a relation `P₂σ' + P₁σ = 0`, `R = -P₂/P₁ = RN/RD`;
`m ≥ 1`; a least window `D₀ ≥ 1` such that window independence of a row excludes the bad
scales of `R`; a window map `Fw` such that window independence for the window `Fw D` of a row
`g` excludes the window forms of (5) of width `D` for the neuron `σ(s g)` at a generic
scale. -/
structure DataW (σ : ℝ → ℝ) where
  P1 : ℝ[X]
  P2 : ℝ[X]
  RN : ℝ[X]
  RD : ℝ[X]
  m : ℕ
  D0 : ℕ
  Fw : ℕ → ℕ
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0
  hP1 : P1 ≠ 0
  hR : P1 * RN = -(P2 * RD)
  hm : 1 ≤ m
  hD0 : 1 ≤ D0
  hFw : ∀ D, 1 ≤ Fw D
  hR0 : BaseP σ 0 RN RD
  hbad : ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V],
    V ≤ An (Set.Icc (0 : ℝ) 1) → g ∈ V → IndW m D0 V g → (BadS V RN RD g).Finite
  hone : ∀ D, 1 ≤ D → ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    g ∈ V → IndW m (Fw D) V g → NoSolG σ (QWin m D) g V

/-- The windows, counted from the top layer. -/
def Wd (A : DataW σ) : ℕ → ℕ
  | 0 => A.D0
  | j + 1 => max A.D0 (A.Fw (Wd A j))

theorem one_le_Wd (A : DataW σ) (j : ℕ) : 1 ≤ Wd A j := by
  cases j with
  | zero => exact A.hD0
  | succ j => exact le_trans A.hD0 (le_max_left _ _)

/-- All weights are nonzero and the layers `1, …, N` have the properties (window
`Wd A (H - n)` in the layer `n + 1`). -/
def GoodW (A : DataW σ) (H N : ℕ) (θ : (layered d False).Param) : Prop :=
  Nz θ ∧ ∀ n < N, StarU σ (pr σ θ) n (lev d (n + 1))
    ∧ KUG σ (pr σ θ) n (lev d (n + 1)) (QW A.m (Wd A (H - n)))

theorem GoodW_congr {A : DataW σ} {H : ℕ} {θ θ' : (layered d False).Param} {N : ℕ}
    (hw : Nz θ') (hpr : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v)
    (hG : GoodW A H N θ) : GoodW A H N θ' :=
  ⟨hw, fun n hn =>
    ⟨StarU_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).1,
      KUG_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).2⟩⟩

/-- At a good parameter the pre-activations of the layers `1, …, N + 1` are not constant. -/
theorem prW_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {A : DataW σ} {H N : ℕ}
    {θ : (layered d False).Param} (hG : GoodW A H N θ) {v : LayeredVertex d}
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
    · refine hK (0, 1) (Set.mem_insert _ _) (fun a => Graph.weight θ a v / c) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => ?_)
      simp only [pow_zero, one_mul, Pi.zero_apply, mul_zero, add_zero, eval_one]
      have e : ∑ a ∈ lev d (n + 1), Graph.weight θ a v / c * σ (pr σ θ a x)
          = (∑ a ∈ lev d (n + 1), Graph.weight θ a v * σ (pr σ θ a x)) / c := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun a _ => by ring
      rw [e, hsum x hx, div_self hc0]

/-- The window property of a neuron from `KG1`. -/
theorem indW_of_KG1 {A : DataW σ} {D n : ℕ} {θ : (layered d False).Param}
    {a₁ : LayeredVertex d}
    (hK : KG1 σ (pr σ θ) n (lev d (n + 1)) a₁ (QW A.m D)) :
    IndW A.m D (VS0 σ (pr σ θ) (n + 1)) (fun x => σ (pr σ θ a₁ x)) := by
  intro P hP ⟨v, hv, hveq⟩ j hj
  by_contra hPj
  obtain ⟨c, w, hw, hrep⟩ := VS0_rep σ (pr σ θ) n hv
  refine hK (A.m * D - 1, expand ℝ A.m P)
    (Set.mem_insert_of_mem _ ⟨P, hP, ⟨j, hj, hPj⟩, rfl⟩) c w hw (fun x hx => ?_)
  simp only
  rw [← hrep x, expand_eval]
  exact hveq x hx

/-- **Preparation of a row**: after a change of one weight, the bad scales of `R` are finitely
many and the forms of (5) for the window of the layer have no solution at a generic scale. -/
theorem row_readyW (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : DataW σ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : d 0 = 1) {H N : ℕ} (hNH : N + 1 ≤ H) {θ : (layered d False).Param}
    (hG : GoodW A H N θ)
    {v0 : LayeredVertex d} (hv0 : v0.1.val = N + 1) {O : Set (layered d False).Param}
    (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧
      (∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ' v = pr σ θ v) ∧
      (∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 → pr σ θ' v = pr σ θ v) ∧
      (BadS (VS0 σ (pr σ θ) N) A.RN A.RD (pr σ θ' v0)).Finite ∧
      NoSolG σ (QW A.m (Wd A (H - N))) (pr σ θ' v0) (VS0 σ (pr σ θ) N) := by
  have hm := A.hm
  -- the conclusion from window independence of the new row
  have finish : ∀ (g : ℝ → ℝ), g ∈ An (Set.Icc (0 : ℝ) 1) →
      (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
      ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
      g ∈ V → IndW A.m (Wd A (H - N + 1)) V g →
      (BadS V A.RN A.RD g).Finite ∧ NoSolG σ (QW A.m (Wd A (H - N))) g V := by
    intro g hg hgc V _ hV hgV hI
    have hWd : Wd A (H - N + 1) = max A.D0 (A.Fw (Wd A (H - N))) := rfl
    have hbad := A.hbad g hg hgc V hV hgV
      (indW_mono hm A.hD0 (by rw [hWd]; exact le_max_left _ _) hI)
    refine ⟨hbad, ?_⟩
    have h1 := noSol_of_baseP A.hR0 hg hgc hV hbad
    have h2 := A.hone (Wd A (H - N)) (one_le_Wd A _) g hg hgc V hV hgV
      (indW_mono hm (A.hFw _) (by rw [hWd]; exact le_max_right _ _) hI)
    filter_upwards [h1, h2] with s hs1 hs2
    rintro q (rfl | hq) c δ hδ hall
    · refine hs1 c δ hδ fun x hx => ?_
      rw [powEq_nonneg le_rfl]
      have := hall x hx
      simp only [pow_zero, one_mul, eval_one] at this
      simpa using this.symm
    · exact hs2 q hq c δ hδ hall
  cases N with
  | zero =>
    have hw : Graph.weight θ (a0 hd) v0 ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v0.1.val
      rw [hv0]
      rfl)
    have e : pr σ θ v0 = fun x => Graph.weight θ (a0 hd) v0 * x := by
      funext x
      rw [pr_one hd hd0 hv0, Graph.bias_of_not_biased θ (layered.withoutBiases d v0), add_zero]
    have hnc := prW_nonconst hd hd0 hG (v := v0) (by omega) (by omega)
    have hPan : pr σ θ v0 ∈ An (Set.Icc (0 : ℝ) 1) := pr_mem_An hσ θ v0 _
    have := VS0_finite σ (pr σ θ) 0
    have hV : VS0 σ (pr σ θ) 0 ≤ An (Set.Icc (0 : ℝ) 1) :=
      VS0_le_An hσ (fun v => pr_mem_An hσ θ v _) 0
    have hI : IndW A.m (Wd A (H - 0 + 1)) (VS0 σ (pr σ θ) 0) (pr σ θ v0) := by
      rw [e]
      exact indW_level_one hm (one_le_Wd A _) hw
    obtain ⟨h1, h2⟩ := finish _ hPan hnc _ hV (pr_mem_VS0 hd hd0 θ hv0) hI
    exact ⟨θ, hθ, hG.1, fun _ _ => rfl, fun _ _ _ => rfl, h1, h2⟩
  | succ n =>
    have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
    have := VS0_finite σ (pr σ θ) (n + 1)
    have hV : VS0 σ (pr σ θ) (n + 1) ≤ An (Set.Icc (0 : ℝ) 1) := VS0_le_An hσ hPan _
    obtain ⟨hS, a₁, ha₁, hK⟩ := hG.2 n (Nat.lt_succ_self n)
    have ha₁' : a₁.1.val = n + 1 := mem_lev.mp ha₁
    have hadj : (layered d False).adj a₁ v0 := by
      show a₁.1.val + 1 = v0.1.val
      omega
    have haV : (fun x => σ (pr σ θ a₁ x)) ∈ VS0 σ (pr σ θ) (n + 1) := by
      show _ ∈ Submodule.span ℝ (gen0 σ (pr σ θ) (VS0 σ (pr σ θ) n) n)
      exact Submodule.subset_span ⟨a₁, ha₁', Or.inl rfl⟩
    have ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, σ (pr σ θ a₁ x) = 0 := by
      intro h0
      have := hS (fun a => if a = a₁ then 1 else 0) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb])
            (fun hn => absurd ha₁ hn)]
          simpa using h0 x hx)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (this a₁ ha₁).1)
    have hIa := indW_of_KG1 (A := A) hK
    have hHN : H - n = H - (n + 1) + 1 := by omega
    rw [hHN] at hIa
    have hcont1 : Continuous fun τ : ℝ => θ + τ • eWU False a₁ v0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ + τ • eWU False a₁ v0 ∈ O := by
      have h1 : θ + (0 : ℝ) • eWU False a₁ v0 ∈ O := by simpa using hθ
      exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    have hbad1 := eventually_notMem_of_finite
      (finite_indW_tau hm (one_le_Wd A _) hV (pr_mem_VS0 hd hd0 θ hv0) haV ha0 hIa) 0
    have hbadw := eventually_notMem_of_finite
      (Set.finite_singleton (-Graph.weight θ a₁ v0)) 0
    obtain ⟨τ, ⟨hτO, hτ1⟩, hτw⟩ := ((hO1.and hbad1).and hbadw).exists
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
    have hG1 : GoodW A H (n + 1) (θ + τ • eWU False a₁ v0) :=
      GoodW_congr hnz1 (fun v hv => (hlow1 v hv).symm) hG
    have hnc1 := prW_nonconst hd hd0 hG1 (v := v0) (by omega) (by omega)
    have hAn1 : pr σ (θ + τ • eWU False a₁ v0) v0 ∈ An (Set.Icc (0 : ℝ) 1) :=
      pr_mem_An hσ _ v0 _
    have hVS1 : VS0 σ (pr σ (θ + τ • eWU False a₁ v0)) (n + 1) = VS0 σ (pr σ θ) (n + 1) :=
      VS0_congr (n + 1) hlow1
    have hmem : pr σ (θ + τ • eWU False a₁ v0) v0 ∈ VS0 σ (pr σ θ) (n + 1) := by
      rw [← hVS1]
      exact pr_mem_VS0 hd hd0 _ hv0
    have hI1 : IndW A.m (Wd A (H - (n + 1) + 1)) (VS0 σ (pr σ θ) (n + 1))
        (pr σ (θ + τ • eWU False a₁ v0) v0) := by
      rw [hpr1]
      exact not_not.mp hτ1
    obtain ⟨h1, h2⟩ := finish _ hAn1 hnc1 _ hV hmem hI1
    exact ⟨_, hτO, hnz1, hlow1, fun v hv hne => pr_add_eWU_ne θ τ a₁ v0 (by omega) hne, h1, h2⟩

/-- **Good parameters are dense**, layer by layer and row by row. -/
theorem exists_goodW (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) (A : DataW σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∀ N : ℕ, N ≤ h → ∀ O : Set (layered d False).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodW A h N θ := by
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
        ∃ θ ∈ O, GoodW A h N θ ∧ StarU σ (pr σ θ) N T
          ∧ (T.Nonempty → KUG σ (pr σ θ) N T (QW A.m (Wd A (h - N)))) := by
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
          row_readyW hσ A hd hd0 (by omega) h1G hv0 hO h1O
        have h2G : GoodW A h N θ2 := GoodW_congr h2nz (fun v hv => (h2low v hv).symm) h1G
        have hVS : VS0 σ (pr σ θ2) N = VS0 σ (pr σ θ1) N := VS0_congr N h2low
        have h2S : StarU σ (pr σ θ2) N T :=
          StarU_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) h1S
        have h2K : T.Nonempty → KUG σ (pr σ θ2) N T (QW A.m (Wd A (h - N))) := fun hne =>
          KUG_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) (h1K hne)
        have hnc := prW_nonconst hd hd0 h2G (v := v0) (by omega) (by omega)
        obtain ⟨θ3, h3O, h3nz, h3low, h3S, h3K⟩ :=
          scale_stepG hσ hind A.hrel A.hP1 A.hR (QW A.m (Wd A (h - N)))
            (A.m * (2 * Wd A (h - N))) (QW_bound _ _) h2nz hnc hv0 hv0T hT' h2S h2K
            (by rw [hVS]; exact h2R) (by rw [hVS]; exact h2T) hO h2O
        exact ⟨θ3, h3O, GoodW_congr h3nz (fun v hv => (h3low v hv).symm) h2G, h3S,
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

/-- **Section `an-rad`, "Allowing moving coefficients", network part**: given the data
`Alg.DataW` of a real-analytic activation with `1, σ` independent over the polynomials, the
tangent kernel is zero at a dense set of parameters without biases, so the Lie rank is full
(scalar input and output, any widths). -/
theorem fullRankScalar_of_dataW {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Indep2 σ) (A : Alg.DataW σ) : FullRankScalar False σ := by
  intro h d hh hd hd0 _
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ, -, hG⟩ := Alg.exists_goodW hσ hind A hd hd0 h le_rfl Set.univ
    isOpen_univ Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := Alg.kernel_eq_bot_of_starU hσd hd hd0 (by omega) hG.1 fun n hn => (hG.2 n hn).1
  have key := (layered d False).finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end AnalyticStatement

end ConservationLaws
