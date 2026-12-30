/-
**Proof of Theorem `app-s-thm:deep`, Step 1: the pre-activations** (sections/appendix/c-no-laws.tex,
equation `app-s-eq:u`).

Along the ray `t e_{i₀}`, for every layer `ℓ ≤ h` and neuron `v` of that layer,
`u_v(t) = c_v t + D_v + δ_v(t)` with `δ_v ∈ 𝒟_{<ℓ}` small (`step_one`). Here the scales are those
of `mkScales` (the neurons are all vertices; only those of the hidden layers occur), and `𝒞` is the
algebra of (T2) for the family `(c_v, D_v)` (`alg`).
-/
import ConservationLaws.DeepKernel.Ray

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

local notation "𝓖" => layered d True
local notation "Cs" => MvPowerSeries.C (σ := LayeredVertex d)

/-- `D_v`: the pre-activation of the affine network `z ↦ A z + B` at the input `0`. -/
noncomputable def Dv (A B : ℝ) (θ : (𝓖).Param) (v : LayeredVertex d) : ℝ :=
  (𝓖).pre (fun z => A * z + B) θ 0 v

theorem ray_zero (i₀ : Fin (d 0)) : ray (d := d) i₀ 0 = 0 := by
  funext x; simp [ray]

/-- **The algebra `𝒞` of (T2)** for the family `(c_v, D_v)`, indexed through `Fin S`. -/
noncomputable def alg (a b : ℕ → ℝ → ℝ) (c D : LayeredVertex d → ℝ) : Subalgebra ℝ (ℝ → ℝ) :=
  tailAlgebra a b (fun ν => c ((Fintype.equivFin (LayeredVertex d)).symm ν))
    (fun ν => D ((Fintype.equivFin (LayeredVertex d)).symm ν))

theorem alg_moderate {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) {c : LayeredVertex d → ℝ} (hc : ∀ v, 0 < c v)
    (D : LayeredVertex d → ℝ) : IsModerate (alg a b c D) :=
  hσ.moderate _ _ _ fun _ => hc _

theorem id_mem_alg (a b : ℕ → ℝ → ℝ) (c D : LayeredVertex d → ℝ) :
    (fun t : ℝ => t) ∈ alg a b c D := id_mem_tailAlgebra _ _ _ _

theorem gen_mem_alg_a {a b : ℕ → ℝ → ℝ} (c D : LayeredVertex d → ℝ) (v : LayeredVertex d)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (fun t => iteratedDeriv i (a n) (c v * t + D v)) ∈ alg a b c D := by
  have := iteratedDeriv_mem_tailAlgebra_a (a := a) (b := b)
    (C := fun ν => c ((Fintype.equivFin (LayeredVertex d)).symm ν))
    (D := fun ν => D ((Fintype.equivFin (LayeredVertex d)).symm ν)) hn i
    (Fintype.equivFin (LayeredVertex d) v)
  simp only [Equiv.symm_apply_apply] at this
  exact this

theorem gen_mem_alg_b {a b : ℕ → ℝ → ℝ} (c D : LayeredVertex d → ℝ) (v : LayeredVertex d)
    {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (fun t => iteratedDeriv i (b n) (c v * t + D v)) ∈ alg a b c D := by
  have := iteratedDeriv_mem_tailAlgebra_b (a := a) (b := b)
    (C := fun ν => c ((Fintype.equivFin (LayeredVertex d)).symm ν))
    (D := fun ν => D ((Fintype.equivFin (LayeredVertex d)).symm ν)) hn i
    (Fintype.equivFin (LayeredVertex d) v)
  simp only [Equiv.symm_apply_apply] at this
  exact this

/-- The neurons of the layers below `ℓ` (the index set `J` of `𝒟_{<ℓ}`). -/
def below (ℓ : ℕ) : Set (LayeredVertex d) := {w | w.1.val < ℓ}

theorem below_mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : below (d := d) ℓ ⊆ below ℓ' :=
  fun _ hw => lt_of_lt_of_le hw h

/-- The data of the proof along the ray, as hypotheses: positive `c_v` with `c_v^p` independent
over `ℚ`, `W_1[k, i₀] = c_{1,k}`, `∑_j W_{ℓ+1}[k, j] A c_{ℓ,j} = c_{ℓ+1,k}`, and nonzero weights
between hidden layers and into the output layer. -/
structure RayHyp (A : ℝ) (p : ℕ) (θ : (𝓖).Param) (i₀ : Fin (d 0)) (c : LayeredVertex d → ℝ) :
    Prop where
  pos : ∀ v, 0 < c v
  indep : LinearIndependent ℚ fun v => c v ^ p
  w1 : ∀ v : LayeredVertex d, v.1.val = 1 → Graph.weight θ (inV i₀) v = c v
  wl : ∀ (ℓ' ℓ : Fin (h + 1)), ℓ'.val + 1 = ℓ.val → 0 < ℓ'.val → ∀ k : Fin (d ℓ),
    ∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (A * c ⟨ℓ', j⟩) = c ⟨ℓ, k⟩
  wne : ∀ (ℓ' ℓ : Fin (h + 1)), ℓ'.val + 1 = ℓ.val → 0 < ℓ'.val → ∀ (j : Fin (d ℓ'))
    (k : Fin (d ℓ)), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ ≠ 0

/-- **The scales of the proof**, `E_v(t) = 𝔢(c_v t + D_v)`. -/
noncomputable def scl {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) {θ : (𝓖).Param} {i₀ : Fin (d 0)} {c : LayeredVertex d → ℝ}
    (hR : RayHyp A p θ i₀ c) : ExpScales (LayeredVertex d) :=
  mkScales hσ.p_mem hσ.κ_pos c (Dv A B θ) hR.pos hR.indep

/-- The pre-activations of the affine network along the ray: `c_v t + D_v`. -/
theorem pre_affine' (hd : ∀ ℓ, 0 < d ℓ) {A : ℝ} (B : ℝ) {p : ℕ} {θ : (𝓖).Param}
    {i₀ : Fin (d 0)} {c : LayeredVertex d → ℝ} (hR : RayHyp A p θ i₀ c) (t : ℝ)
    (v : LayeredVertex d) (hv : 0 < v.1.val) :
    (𝓖).pre (fun z => A * z + B) θ (ray i₀ t) v = c v * t + Dv A B θ v := by
  rw [pre_affine hd A B θ i₀ c hR.w1 hR.wl t v hv, ray_zero, Dv]

/-- **Step 1** (equation `app-s-eq:u`): `u_v = c_v t + D_v + δ_v` with `δ_v ∈ 𝒟_{<ℓ}` small, for
every neuron `v` of a layer `1 ≤ ℓ ≤ h`. -/
theorem step_one (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) {θ : (𝓖).Param} {i₀ : Fin (d 0)} {c : LayeredVertex d → ℝ}
    (hR : RayHyp A p θ i₀ c) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ h → ∀ v : LayeredVertex d, v.1.val = ℓ →
      ∃ δs, (scl hσ hR).HasExp (alg a b c (Dv A B θ))
          (fun t => (𝓖).pre σ θ (ray i₀ t) v - (c v * t + Dv A B θ v)) δs ∧
        MvPowerSeries.constantCoeff δs = 0 ∧ SuppIn (below ℓ) δs := by
  have h𝒞 := alg_moderate hσ hR.pos (Dv A B θ)
  intro ℓ hℓ1
  induction ℓ, hℓ1 using Nat.le_induction with
  | base =>
    intro _ v hv
    refine ⟨0, hasExp_zero.congr (Eventually.of_forall fun t => ?_), map_zero _,
      suppIn_zero _⟩
    have h1 := pre_affine' hd B hR t v (by omega)
    show _ - _ = (0 : ℝ)
    rw [pre_layer_one hd σ θ i₀ t v hv]
    rw [pre_layer_one hd _ θ i₀ t v hv] at h1
    linarith
  | succ ℓ hℓ1 ih =>
    intro hℓh v hv
    obtain ⟨L, k⟩ := v
    set ℓ' : Fin (h + 1) := ⟨ℓ, by omega⟩ with hℓ'
    have hLℓ : ℓ'.val + 1 = L.val := by simp [ℓ']; exact hv.symm
    have hℓ'0 : 0 < ℓ'.val := by simp [ℓ']; omega
    -- the data of the layer `ℓ`
    have hδ := fun j : Fin (d ℓ') => ih (by omega) ⟨ℓ', j⟩ rfl
    choose δs hδE hδ0 hδJ using hδ
    have hNE := fun j : Fin (d ℓ') => neuron_expansion hσ h𝒞 (S := scl hσ hR) rfl
      (id_mem_alg a b c _) (J := below ℓ) (ν := ⟨ℓ', j⟩) (by simp [below, ℓ'])
      (hR.pos ⟨ℓ', j⟩) rfl (fun n hn i => gen_mem_alg_a c _ _ hn i)
      (fun n hn i => gen_mem_alg_b c _ _ hn i) (hδE j) (hδ0 j) (hδJ j)
    choose e α β he he1 heJ hα hβ hαJ hβJ hT using hNE
    have hρ := fun j : Fin (d ℓ') => hT j 1 0 0 0 hasExp_zero (suppIn_zero _)
    refine ⟨∑ j : Fin (d ℓ'), Cs (fun _ => Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩) *
        (Cs (fun _ => A) * δs j + shift ⟨ℓ', j⟩ fun n => e j ^ n *
          (Cs (fun _ => (1 : ℝ)) * α j n + Cs (fun _ => (0 : ℝ)) * β j n * 0)), ?_, ?_, ?_⟩
    · refine (HasExp.sum Finset.univ (f := fun j t => Graph.weight θ ⟨ℓ', j⟩ ⟨L, k⟩ *
        (A * ((𝓖).pre σ θ (ray i₀ t) ⟨ℓ', j⟩ - (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩))
          + (1 * (σ (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩ + ((𝓖).pre σ θ (ray i₀ t) ⟨ℓ', j⟩
              - (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩)))
            - A * (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩ + ((𝓖).pre σ θ (ray i₀ t) ⟨ℓ', j⟩
              - (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩))) - B)
            + 0 * (deriv σ (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩ + ((𝓖).pre σ θ (ray i₀ t) ⟨ℓ', j⟩
              - (c ⟨ℓ', j⟩ * t + Dv A B θ ⟨ℓ', j⟩))) - A) * (0 : ℝ → ℝ) t)))
        fun j _ => ((((hδE j).const_mul h𝒞 A).add (hρ j)).const_mul h𝒞 _).congr
          (Eventually.of_forall fun t => rfl)).congr (Eventually.of_forall fun t => ?_)
      simp only [Finset.sum_apply, add_sub_cancel, one_mul, zero_mul, add_zero, Pi.zero_apply,
        mul_zero]
      have h1 := pre_affine' hd B hR t ⟨L, k⟩ (by have : L.val = ℓ + 1 := hv; show 0 < L.val; omega)
      rw [pre_layer hd σ θ _ hLℓ hℓ'0 k]
      rw [pre_layer hd _ θ _ hLℓ hℓ'0 k] at h1
      beta_reduce at h1
      rw [← h1, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pre_affine' hd B hR t ⟨ℓ', j⟩ hℓ'0]
      ring
    · simp only [map_sum, map_mul, map_add, MvPowerSeries.constantCoeff_C, hδ0,
        constantCoeff_shift, mul_zero, add_zero, Finset.sum_const_zero]
    · refine SuppIn.sum _ fun j _ => (suppIn_C _ _).mul (((suppIn_C _ _).mul
        ((hδJ j).mono (below_mono (by omega)))).add ((SuppIn.shift (J := below ℓ) fun n =>
          ((heJ j).pow n).mul (((suppIn_C _ _).mul (hαJ j n)).add
            (((suppIn_C _ _).mul (hβJ j n)).mul (suppIn_zero _)))).mono ?_))
      intro w hw
      rcases hw with rfl | hw
      · show ℓ < ℓ + 1; omega
      · exact below_mono (Nat.le_succ ℓ) hw

end DeepKernel

end ConservationLaws
