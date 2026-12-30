/-
**The moving-pole step from one mixed monomial** (Section `an-rad`, paragraph "Paths", the
"two-predecessor moving-pole argument", case `c ≠ 0`; blueprint `paths`,
Part C, item C2 (ii)).

`Paths.MonoAt`: for some two neurons `i₁ ≠ i₂` of the layer `n + 1`, the monomial
`σ(u_{i₁})^m σ(u_{i₂})` is not in `V_{n+1}` on `[0, 1]`. On the line of rows `w_{i₁ j} + τ`,
infinitely many `τ` of Case 2 give `σ(u_{i₁})^m u_j ∈ V_{n+1}` (`Paths.case2_mem`); for two
values of `w_{i₂ j}` the difference gives `σ(u_{i₁})^m σ(u_{i₂}) ∈ V_{n+1}`. So, after moving
`w_{i₂ j}` off at most one value, Case 2 is finite on the line (`Paths.noPole_rows_mono`), and
the moving-pole step follows from the genericity of `MonoAt` (`Paths.noPoleLocal_of_mono`).
-/
import ConservationLaws.Paths.NetMonoAlg

namespace ConservationLaws

namespace Paths

open PolyExp Finset Set Alg Polynomial Filter
open scoped Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {b c : ℝ}

/-- **One mixed monomial of the layer `n + 1`** is not in `V_{n+1}` on `[0, 1]`. -/
def MonoAt (σ : ℝ → ℝ) (m : ℕ) (θ : (layered d False).Param) (n : ℕ) : Prop :=
  ∃ i1 ∈ lev d (n + 1), ∃ i2 ∈ lev d (n + 1), i1 ≠ i2 ∧
    ¬ ∃ v ∈ VS0 σ (pr σ θ) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      σ (pr σ θ i1 x) ^ m * σ (pr σ θ i2 x) = v x

theorem monoAt_congr {θ θ' : (layered d False).Param} {n : ℕ}
    (hlow : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ v = pr σ θ' v)
    (H : MonoAt σ m θ n) : MonoAt σ m θ' n := by
  obtain ⟨i1, hi1, i2, hi2, hne, hno⟩ := H
  refine ⟨i1, hi1, i2, hi2, hne, fun ⟨v, hv, hrel⟩ => hno ⟨v, ?_, fun x hx => ?_⟩⟩
  · rw [VS0_congr (n + 1) hlow]; exact hv
  · rw [hlow i1 (by rw [mem_lev.mp hi1]), hlow i2 (by rw [mem_lev.mp hi2])]
    exact hrel x hx

/-- **Case 2 infinitely often** gives `σ(u_{i₁})^m u_j ∈ V_{n+1}` on `[0, 1]`. -/
theorem case2_mem (hσ : AnalyticOnNhd ℝ σ univ) (hm : 1 ≤ m) {θ : (layered d False).Param}
    {n : ℕ} {i1 j : LayeredVertex d} (ha1 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i1 x) = 0)
    (hinf : (case2Set σ m c θ i1 j n).Infinite) :
    (fun x => σ (pr σ θ i1 x) ^ m * pr σ θ j x)
      ∈ VS0 σ (pr σ θ) (n + 1) ⊔ zeroOn (Icc (0 : ℝ) 1) := by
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
  have hK0 := coeff_mem_of_line hScard (fun τ hτ => hmem τ (hSG hτ)) m
  have e : (fun x => σ (pr σ θ i1 x) ^ m * pr σ θ j x)
      = (1 / ((m : ℝ) + 1)) • (fun x => A x ^ m * u x ^ (m + 1 - m) * ((m + 1).choose m : ℝ)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Nat.choose_succ_self_right,
      show m + 1 - m = 1 by omega, pow_one, A, u]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
  rw [e]
  exact Submodule.smul_mem _ _ hK0

/-- **At most one value of `w_{i₂ j}` makes Case 2 infinite** on the line `w_{i₁ j} + τ`, when
the monomial `σ(u_{i₁})^m σ(u_{i₂})` is not in `V_{n+1}`. -/
theorem case2_line_subsingleton (hσ : AnalyticOnNhd ℝ σ univ) (hm : 1 ≤ m)
    (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d False).Param} {n : ℕ} {i1 i2 j : LayeredVertex d}
    (hi1 : i1 ∈ lev d (n + 1)) (hi2 : i2 ∈ lev d (n + 1)) (hj : j.1.val = n + 2)
    (ha1 : ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ i1 x) = 0)
    (hmono : ¬ ∃ v ∈ VS0 σ (pr σ θ) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
      σ (pr σ θ i1 x) ^ m * σ (pr σ θ i2 x) = v x) :
    {τ : ℝ | (case2Set σ m c (θ + τ • eWU False i2 j) i1 j n).Infinite}.Subsingleton := by
  have hadj : (layered d False).adj i2 j := adj_of_lev hi2 hj
  have hlow : ∀ (τ : ℝ) (v : LayeredVertex d), v.1.val ≤ n + 1 →
      pr σ (θ + τ • eWU False i2 j) v = pr σ θ v :=
    fun τ v hv => pr_add_eWU_lt θ τ i2 j (by omega)
  have hpr : ∀ (τ x : ℝ), pr σ (θ + τ • eWU False i2 j) j x
      = pr σ θ j x + τ * σ (pr σ θ i2 x) := by
    intro τ x
    rw [pr_add_eWU_self θ τ hadj, layered.act_layer_pos hd σ θ _ i2 (by rw [mem_lev.mp hi2]; omega)]
    rfl
  have hmem : ∀ τ ∈ {τ : ℝ | (case2Set σ m c (θ + τ • eWU False i2 j) i1 j n).Infinite},
      (fun x => σ (pr σ θ i1 x) ^ m * (pr σ θ j x + τ * σ (pr σ θ i2 x)))
        ∈ VS0 σ (pr σ θ) (n + 1) ⊔ zeroOn (Icc (0 : ℝ) 1) := by
    intro τ hτ
    have h1 := case2_mem hσ hm (by rw [hlow τ i1 (by rw [mem_lev.mp hi1])]; exact ha1) hτ
    rw [VS0_congr (n + 1) (hlow τ)] at h1
    have e : (fun x => σ (pr σ (θ + τ • eWU False i2 j) i1 x) ^ m
        * pr σ (θ + τ • eWU False i2 j) j x)
        = fun x => σ (pr σ θ i1 x) ^ m * (pr σ θ j x + τ * σ (pr σ θ i2 x)) := by
      funext x
      rw [hlow τ i1 (by rw [mem_lev.mp hi1]), hpr]
    rw [e] at h1
    exact h1
  intro τ hτ τ' hτ'
  by_contra hne
  have hdiff := Submodule.smul_mem _ (1 / (τ - τ')) (Submodule.sub_mem _ (hmem τ hτ) (hmem τ' hτ'))
  obtain ⟨v, hv, hrel⟩ := mem_sup_zeroOn.mp hdiff
  refine hmono ⟨v, hv, fun x hx => ?_⟩
  rw [← hrel x hx]
  have hτ0 : τ - τ' ≠ 0 := sub_ne_zero.mpr hne
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **The rows of the layer `n + 2`, given one mixed monomial of the layer `n + 1`.** -/
theorem noPole_rows_mono (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) (hd : ∀ ℓ, 0 < d ℓ) {n : ℕ} {θ : (layered d False).Param} (hnz : Nz θ)
    (hNC : NonConst σ θ) (hG : GoodUpTo σ m b c (n + 1) θ) (hM : MonoAt σ m θ n)
    {O : Set (layered d False).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) ∧
      ∀ j : LayeredVertex d, j.1.val = n + 2 → NoPoleAt σ m b c θ' j n := by
  obtain ⟨i1, hi1, i2, hi2, hne, hmono⟩ := hM
  have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = n + 2) →
      ∃ θ' ∈ O, Nz θ' ∧ (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) ∧
        ∀ j ∈ T, NoPoleAt σ m b c θ' j n := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨θ, hθ, hnz, fun _ _ => rfl, fun j hj => by simp at hj⟩
    | insert j0 T hj0T ihT =>
      intro hT
      obtain ⟨θ3, h3O, h3nz, h3low, h3P⟩ := ihT fun v hv => hT v (mem_insert_of_mem hv)
      have hj0 := hT j0 (mem_insert_self _ _)
      have hlow' : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ v = pr σ θ3 v :=
        fun v hv => (h3low v hv).symm
      have hG3 : GoodUpTo σ m b c (n + 1) θ3 := goodUpTo_congr hlow' hG
      have ha : ∀ i ∈ lev d (n + 1), ¬ ∀ x ∈ Icc (0 : ℝ) 1, σ (pr σ θ3 i x) = 0 := by
        intro i hi
        rw [h3low i (by rw [mem_lev.mp hi])]
        exact act_ne_zero_Icc hσ hσc (hNC i (by rw [mem_lev.mp hi]; omega))
      have hmono3 : ¬ ∃ v ∈ VS0 σ (pr σ θ3) (n + 1), ∀ x ∈ Icc (0 : ℝ) 1,
          σ (pr σ θ3 i1 x) ^ m * σ (pr σ θ3 i2 x) = v x := by
        rw [VS0_congr (n + 1) h3low, h3low i1 (by rw [mem_lev.mp hi1]),
          h3low i2 (by rw [mem_lev.mp hi2])]
        exact hmono
      -- first move `w_{i₂ j₀}` off the value making Case 2 infinite
      have hsub := case2_line_subsingleton (c := c) hσ (by omega) hd hi1 hi2 hj0 (ha i1 hi1)
        hmono3
      have hcont2 : Continuous fun τ : ℝ => θ3 + τ • eWU False i2 j0 :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hO2 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ3 + τ • eWU False i2 j0 ∈ O := by
        have h1 : θ3 + (0 : ℝ) • eWU False i2 j0 ∈ O := by simpa using h3O
        exact ((hcont2.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
      obtain ⟨τ2, ⟨hτ2O, hτ2bad⟩, hτ2w⟩ := ((hO2.and (eventually_notMem_of_finite hsub.finite 0)).and
        (eventually_notMem_of_finite (Set.finite_singleton (-Graph.weight θ3 i2 j0)) 0)).exists
      set θ4 := θ3 + τ2 • eWU False i2 j0 with hθ4
      have h4low : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ4 v = pr σ θ3 v :=
        fun v hv => pr_add_eWU_lt θ3 τ2 i2 j0 (by omega)
      have h4nz : Nz θ4 := by
        intro a v hav
        rw [hθ4, weight_add_eWU]
        by_cases hc : (layered d False).adj a v ∧ a = i2 ∧ v = j0
        · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
          intro h0
          exact hτ2w (by rw [Set.mem_singleton_iff]; linarith)
        · rw [if_neg hc, mul_zero, add_zero]
          exact h3nz a v hav
      have hfin := finite_bad_line (b := b) hσ hm hd h4nz hi1 hi2 hne hj0
        (SepT_congr (fun v hv => (h4low v (by omega)).symm)
          (fun a ha => (h4low a (by rw [mem_lev.mp ha])).symm) (hG3.1 n (by omega)))
        (by rw [h4low i1 (by rw [mem_lev.mp hi1])]; exact ha i1 hi1)
        (by rw [h4low i2 (by rw [mem_lev.mp hi2])]; exact ha i2 hi2)
        (Set.not_infinite.mp hτ2bad)
      -- then move `w_{i₁ j₀}` along the line
      have hO4 : θ4 ∈ O := hτ2O
      have hcont1 : Continuous fun τ : ℝ => θ4 + τ • eWU False i1 j0 :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ4 + τ • eWU False i1 j0 ∈ O := by
        have h1 : θ4 + (0 : ℝ) • eWU False i1 j0 ∈ O := by simpa using hO4
        exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
      obtain ⟨τ, ⟨hτO, hτbad⟩, hτw⟩ := ((hO1.and (eventually_notMem_of_finite hfin 0)).and
        (eventually_notMem_of_finite (Set.finite_singleton (-Graph.weight θ4 i1 j0)) 0)).exists
      refine ⟨θ4 + τ • eWU False i1 j0, hτO, ?_, fun v hv => ?_, fun j hj => ?_⟩
      · intro a v hav
        rw [weight_add_eWU]
        by_cases hc : (layered d False).adj a v ∧ a = i1 ∧ v = j0
        · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
          intro h0
          exact hτw (by rw [Set.mem_singleton_iff]; linarith)
        · rw [if_neg hc, mul_zero, add_zero]
          exact h4nz a v hav
      · rw [pr_add_eWU_lt θ4 τ i1 j0 (by omega), h4low v hv]
        exact h3low v hv
      · rcases mem_insert.mp hj with rfl | hjT
        · by_contra hno
          exact hτbad hno
        · have hjne : j ≠ j0 := fun h => hj0T (h ▸ hjT)
          have hjv := hT j (mem_insert_of_mem hjT)
          refine noPoleAt_congr
            (VS0_congr (n + 1) fun v hv => (pr_add_eWU_lt θ4 τ i1 j0 (by omega)).symm)
            (pr_add_eWU_ne θ4 τ i1 j0 (by omega) hjne).symm ?_
          exact noPoleAt_congr
            (VS0_congr (n + 1) fun v hv => (pr_add_eWU_lt θ3 τ2 i2 j0 (by omega)).symm)
            (pr_add_eWU_ne θ3 τ2 i2 j0 (by omega) hjne).symm (h3P j hjT)
  obtain ⟨θ', h'O, -, h'low, h'P⟩ := key (lev d (n + 2)) fun v hv => mem_lev.mp hv
  exact ⟨θ', h'O, h'low, fun j hj => h'P j (mem_lev.mpr hj)⟩

/-- **The genericity of one mixed monomial, for one architecture.** At a parameter with nonzero
weights, nonconstant pre-activations and good up to the layer `n + 1`, if the layer `n + 1` has
at least two neurons, then arbitrarily close by there is a parameter with the same properties
at which `MonoAt` holds for the layer `n + 1`. -/
def MonoLocal (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) (d : Fin (h + 1) → ℕ) : Prop :=
  ∀ (n : ℕ) (θ : (layered d False).Param), n + 2 ≤ h → Nz θ → NonConst σ θ →
    GoodUpTo σ m b c (n + 1) θ → 2 ≤ (lev d (n + 1)).card →
    ∀ O : Set (layered d False).Param, IsOpen O → θ ∈ O →
      ∃ θ' ∈ O, Nz θ' ∧ NonConst σ θ' ∧ GoodUpTo σ m b c (n + 1) θ' ∧ MonoAt σ m θ' n

/-- **The moving-pole step from the genericity of one mixed monomial.** -/
theorem noPoleLocal_of_mono (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hm : 2 ≤ m) (hd : ∀ ℓ, 0 < d ℓ) (hMono : MonoLocal σ m b c d) : NoPoleLocal σ m b c d := by
  intro n θ hnh hnz hNC hG hcard O hO hθ
  obtain ⟨θ1, h1O, h1nz, h1NC, h1G, h1M⟩ := hMono n θ hnh hnz hNC hG hcard O hO hθ
  obtain ⟨θ', h'O, h'low, h'P⟩ := noPole_rows_mono hσ hσc hm hd h1nz h1NC h1G h1M hO h1O
  exact ⟨θ', h'O, goodUpTo_congr (fun v hv => (h'low v hv).symm) h1G, h'P⟩

end Paths

end ConservationLaws
