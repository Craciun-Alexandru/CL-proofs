/-
**Proof of Theorem `app-s-thm:deep`, Steps 2 and 3: the variations** (sections/appendix/c-no-laws.tex).

Fix a direction `ξ` of the parameter space. Along the ray `t e_{i₀}`, the variation `U_v = dpre ξ v`
of a neuron `v` of layer `ℓ` has an expansion in `𝒟_{<ℓ}` whose constant coefficient is affine in
`t` (`step_var`, first part). If the variations of all neurons of layer `ℓ` are null, then `ξ`
vanishes on all biases of the layers `1, …, ℓ`, on the weights `W_1[·, i₀]`, and on all weights
into the layers `2, …, ℓ` (`step_var`, second part; this is the descending induction of the paper,
written as an ascending induction on the statement).
-/
import ConservationLaws.DeepKernel.StepOne
import ConservationLaws.ExpKernel.Tower

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

local notation "𝓖" => layered d True
local notation "Cs" => MvPowerSeries.C (σ := LayeredVertex d)

/-- The conclusion of the induction: `ξ` vanishes on the biases of the layers `1, …, ℓ`, on the
weights `W_1[·, i₀]`, and on the weights into the layers `2, …, ℓ`. -/
def ZeroUpTo (ξ : (𝓖).Param) (i₀ : Fin (d 0)) (ℓ : ℕ) : Prop :=
  ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ ℓ →
    Graph.bias ξ v = 0 ∧ (v.1.val = 1 → Graph.weight ξ (inV i₀) v = 0) ∧
      ∀ (ℓ' : Fin (h + 1)) (j : Fin (d ℓ')), ℓ'.val + 1 = v.1.val → 0 < ℓ'.val →
        Graph.weight ξ ⟨ℓ', j⟩ v = 0

/-- **Steps 2 and 3.** For `1 ≤ ℓ ≤ h`: every variation `U_v` of layer `ℓ` has an expansion in
`𝒟_{<ℓ}` with affine constant coefficient; and if all of them are null then `ZeroUpTo ξ i₀ ℓ`. -/
theorem step_var (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) {θ : (𝓖).Param} {i₀ : Fin (d 0)} {c : LayeredVertex d → ℝ}
    (hR : RayHyp A p θ i₀ c) (ξ : (𝓖).Param) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ h →
      (∀ v : LayeredVertex d, v.1.val = ℓ → ∃ U,
        (scl hσ hR).HasExp (alg a b c (Dv A B θ)) (fun t => (𝓖).dpre σ θ (ray i₀ t) ξ v) U ∧
        SuppIn (below ℓ) U ∧ ∃ g₁ g₀ : ℝ, MvPowerSeries.constantCoeff U = fun t => g₁ * t + g₀) ∧
      ((∀ v : LayeredVertex d, v.1.val = ℓ → ∃ U,
        (scl hσ hR).HasExp (alg a b c (Dv A B θ)) (fun t => (𝓖).dpre σ θ (ray i₀ t) ξ v) U ∧
        IsNull U) → ZeroUpTo ξ i₀ ℓ) := by
  have h𝒞 := alg_moderate hσ hR.pos (Dv A B θ)
  have hid := id_mem_alg a b c (Dv A B θ)
  have hσd : Differentiable ℝ σ := hσ.contDiff.differentiable one_ne_zero
  intro ℓ hℓ1
  induction ℓ, hℓ1 using Nat.le_induction with
  | base =>
    intro _
    have hexp : ∀ v : LayeredVertex d, v.1.val = 1 → (scl hσ hR).HasExp (alg a b c (Dv A B θ))
        (fun t => (𝓖).dpre σ θ (ray i₀ t) ξ v)
        (Cs fun t => Graph.weight ξ (inV i₀) v * t + Graph.bias ξ v) := fun v hv =>
      (hasExp_C h𝒞 (affine_mem hid)).congr
        (Eventually.of_forall fun t => dpre_layer_one hd σ θ ξ i₀ t v hv)
    refine ⟨fun v hv => ⟨_, hexp v hv, suppIn_C _ _, _, _, by rw [MvPowerSeries.constantCoeff_C]⟩, fun hnull v hv1 hv2 => ?_⟩
    have hv : v.1.val = 1 := le_antisymm hv2 hv1
    obtain ⟨U, hU, hU0⟩ := hnull v hv
    have h0 := (hexp v hv).isNull_of_isNull h𝒞 hU hU0 0
    rw [MvPowerSeries.coeff_zero_C] at h0
    obtain ⟨hw, hb⟩ := ExpTower.affine_eq_zero h0
    refine ⟨hb, fun _ => hw, fun ℓ' j h1 h2 => ?_⟩
    omega
  | succ ℓ hℓ1 ih =>
    intro hℓh
    obtain ⟨ihE, ihN⟩ := ih (by omega)
    set ℓ' : Fin (h + 1) := ⟨ℓ, by omega⟩ with hℓ'
    have hℓ'0 : 0 < ℓ'.val := by simp [ℓ']; omega
    -- data of layer `ℓ`
    have hδ := fun j : Fin (d ℓ') => step_one hd hσ hR ℓ hℓ1 (by omega) ⟨ℓ', j⟩ rfl
    choose δs hδE hδ0 hδJ using hδ
    have hNE := fun j : Fin (d ℓ') => neuron_expansion hσ h𝒞 (S := scl hσ hR) rfl
      hid (J := below ℓ) (ν := ⟨ℓ', j⟩) (by simp [below, ℓ'])
      (hR.pos ⟨ℓ', j⟩) rfl (fun n hn i => gen_mem_alg_a c _ _ hn i)
      (fun n hn i => gen_mem_alg_b c _ _ hn i) (hδE j) (hδ0 j) (hδJ j)
    choose e α β he he1 heJ hα hβ hαJ hβJ hT using hNE
    have hUl := fun j : Fin (d ℓ') => ihE ⟨ℓ', j⟩ rfl
    choose U hU hUJ g₁ g₀ hUc using hUl
    -- the expansion of the variation of a neuron of layer `ℓ + 1`
    have hvar := fun (L : Fin (h + 1)) (hL : ℓ'.val + 1 = L.val) (k : Fin (d L)) =>
      (var_step (S := scl hσ hR) (a := a) (b := b) h𝒞 B (vj := fun j : Fin (d ℓ') => (⟨ℓ', j⟩ : LayeredVertex d))
        (J := below ℓ) (fun j => by simp [below, ℓ']) hid hδE hδJ hT hU hUJ
        (fun j => Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩) (fun j => Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩)
        (Graph.bias ξ ⟨L, k⟩)).congr (Eventually.of_forall fun t => by
          simp only [add_sub_cancel]
          exact dpre_layer hd hσd θ ξ _ hL hℓ'0 k)
    have hsupp : ∀ (L : Fin (h + 1)) (k : Fin (d L)),
        SuppIn (below ℓ) (∑ j : Fin (d ℓ'), (Cs (fun _ => Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩) *
          (Cs (fun t => A * (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩) + B) + Cs (fun _ => A) * δs j)
            + Cs (fun _ => Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩ * A) * U j)
          + Cs (fun _ => Graph.bias ξ ⟨L, k⟩)) := fun L k =>
      (SuppIn.sum _ fun j _ => ((suppIn_C _ _).mul ((suppIn_C _ _).add
        ((suppIn_C _ _).mul (hδJ j)))).add ((suppIn_C _ _).mul (hUJ j))).add (suppIn_C _ _)
    have hsuppΘ : ∀ (L : Fin (h + 1)) (k : Fin (d L)) (j : Fin (d ℓ')) (n : ℕ),
        SuppIn (below ℓ) (e j ^ n * (Cs (fun _ => Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩) * α j n
          + Cs (fun _ => Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩) * β j n * U j)) := fun L k j n =>
      ((heJ j).pow n).mul (((suppIn_C _ _).mul (hαJ j n)).add
        (((suppIn_C _ _).mul (hβJ j n)).mul (hUJ j)))
    have hbelow : below (d := d) ℓ ⊆ below (ℓ + 1) := below_mono (Nat.le_succ ℓ)
    refine ⟨fun ⟨L, k⟩ hv => ⟨_, hvar L (by simp [ℓ']; exact hv.symm) k,
      ((hsupp L k).mono hbelow).add (SuppIn.sum _ fun j _ =>
        (SuppIn.shift (J := below ℓ) fun n => hsuppΘ L k j n).mono ?_), ?_⟩, fun hnull => ?_⟩
    · intro w hw
      rcases hw with rfl | hw
      · show ℓ < ℓ + 1; omega
      · exact hbelow hw
    · refine ⟨∑ j : Fin (d ℓ'), (Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩ * (A * c ⟨ℓ', j⟩)
          + Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩ * A * g₁ j),
        ∑ j : Fin (d ℓ'), (Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩ * (A * Dv A B θ ⟨ℓ', j⟩ + B)
          + Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩ * A * g₀ j) + Graph.bias ξ ⟨L, k⟩, ?_⟩
      funext t
      simp only [map_add, map_sum, map_mul, MvPowerSeries.constantCoeff_C, hδ0, hUc,
        constantCoeff_shift, mul_zero, add_zero, Finset.sum_const_zero, Pi.add_apply,
        Finset.sum_apply, Pi.mul_apply]
      simp only [Pi.zero_apply, add_zero]
      rw [Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    -- the null implication
    have hlayer : ∀ (L : Fin (h + 1)) (hL : ℓ'.val + 1 = L.val) (k : Fin (d L)),
        (∃ U', (scl hσ hR).HasExp (alg a b c (Dv A B θ))
          (fun t => (𝓖).dpre σ θ (ray i₀ t) ξ ⟨L, k⟩) U' ∧ IsNull U') →
        (∀ j, Graph.weight ξ ⟨ℓ', j⟩ ⟨L, k⟩ = 0) ∧ (∀ j, IsNull (U j)) ∧
          Graph.bias ξ ⟨L, k⟩ = 0 := by
      rintro L hL k ⟨U', hU', hU'0⟩
      have hN := (hvar L hL k).isNull_of_isNull h𝒞 hU' hU'0
      obtain ⟨hG, hΘ⟩ := var_null (vj := fun j : Fin (d ℓ') => (⟨ℓ', j⟩ : LayeredVertex d))
        (fun j₁ j₂ hj => eq_of_heq (Sigma.mk.inj_iff.mp hj).2) (fun j => by simp [below, ℓ'])
        (hsupp L k) (hsuppΘ L k) hN
      have hkey := fun j => key_step (scl hσ hR) hσ h𝒞 (hR.pos ⟨ℓ', j⟩) (he j) (he1 j)
        (hα j) (hβ j) (hU j).1 (hUc j) (hR.wne ℓ' L hL hℓ'0 j k) (hΘ j)
      refine ⟨fun j => (hkey j).1, fun j => (hkey j).2, ?_⟩
      have h0 := hG 0
      have hU0 : ∀ j, ∀ᶠ t in atTop, MvPowerSeries.constantCoeff (U j) t = 0 := fun j =>
        ((hkey j).2 0).mono fun t ht => by simpa using ht
      have hall : ∀ᶠ t in atTop, ∀ j, MvPowerSeries.constantCoeff (U j) t = 0 :=
        eventually_all.2 hU0
      have h00 : ∀ᶠ t in atTop, (0 : ℝ) * t + Graph.bias ξ ⟨L, k⟩ = 0 := by
        filter_upwards [h0, hall] with t ht hall
        simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_sum, map_mul,
          MvPowerSeries.constantCoeff_C, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hall,
          (fun j => (hkey j).1), Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add,
          Finset.sum_const_zero] at ht ⊢
        exact ht
      exact (ExpTower.affine_eq_zero h00).2
    have hfirst : ∀ j : Fin (d ℓ'), ∃ U', (scl hσ hR).HasExp (alg a b c (Dv A B θ))
        (fun t => (𝓖).dpre σ θ (ray i₀ t) ξ ⟨ℓ', j⟩) U' ∧ IsNull U' := by
      intro j
      obtain ⟨L, hL⟩ : ∃ L : Fin (h + 1), ℓ'.val + 1 = L.val := ⟨⟨ℓ + 1, by omega⟩, rfl⟩
      have hk := hnull ⟨L, ⟨0, hd L⟩⟩ (by show L.val = ℓ + 1; simp [ℓ'] at hL; omega)
      exact ⟨U j, hU j, (hlayer L hL ⟨0, hd L⟩ hk).2.1 j⟩
    have hZ := ihN fun ⟨L, j⟩ hv => by
      obtain rfl : L = ℓ' := Fin.ext (by simpa [ℓ'] using hv)
      exact hfirst j
    intro ⟨L, k⟩ hv1 hv2
    change 1 ≤ L.val at hv1
    change L.val ≤ ℓ + 1 at hv2
    rcases Nat.lt_or_ge L.val (ℓ + 1) with hlt | hge
    · exact hZ ⟨L, k⟩ hv1 (show L.val ≤ ℓ by omega)
    · have hL : ℓ'.val + 1 = L.val := by show ℓ + 1 = L.val; omega
      obtain ⟨hw, -, hb⟩ := hlayer L hL k (hnull ⟨L, k⟩ (show L.val = ℓ + 1 by omega))
      refine ⟨hb, fun h1 => by change L.val = 1 at h1; omega, fun ℓ'' j h1 _ => ?_⟩
      change ℓ''.val + 1 = L.val at h1
      obtain rfl : ℓ'' = ℓ' := Fin.ext (by show ℓ''.val = ℓ; omega)
      exact hw j

end DeepKernel

end ConservationLaws
