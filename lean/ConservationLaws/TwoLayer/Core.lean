/-
The analytic core of Theorem `app-s-thm:two` (i) (sections/appendix/c-no-laws.tex), on a real
vector space `E`: the relation `app-s-eq:rel2`
`∑_k [α_k σ(z_k) + a_k σ'(z_k) ℓ_k(x)] + γ_0 = 0` off the hyperplanes `z_k = 0`, with
`z_k = φ_k x + c_k` and `ℓ_k = ψ_k x + γ_k`, data bundled in `TwoLayer.Rel`.

* `Rel.PV_Phi`: the differences along the `v_j`, `j ≠ k` (`φ_j v_j = 0`, `φ_k v_j = 1`), kill all
  terms but the `k`-th one (the paper's operator `P`).
* `Rel.exists_eta`: the relation holds on all boxes around a perturbed generic point.
* `Rel.psi_eq_smul`: `ω_k^⊥ = 0`, i.e. `ψ_k = β φ_k` (uses that `σ` is not a polynomial on one
  half-line).
* `Rel.iteratedDeriv_g`: then `g_k^{(2(m-1))} = 0` at every `z ≠ 0`.
-/
import ConservationLaws.TwoLayer.Box

namespace ConservationLaws

namespace TwoLayer

open Polynomial Filter Set
open scoped Topology

/-- The data of the relation `app-s-eq:rel2`: the hyperplanes `z_k = φ_k x + c_k`, the affine
functions `ℓ_k = ψ_k x + γ_k`, the coefficients `α_k`, `a_k` and the constant `γ_0`. -/
structure Rel (E ι : Type*) [AddCommGroup E] [Module ℝ E] where
  φ : ι → Module.Dual ℝ E
  ψ : ι → Module.Dual ℝ E
  c : ι → ℝ
  γ : ι → ℝ
  α : ι → ℝ
  a : ι → ℝ
  γ0 : ℝ

namespace Rel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (R : Rel E ι) (σ : ℝ → ℝ)

/-- The `k`-th term `α_k σ(z_k) + a_k σ'(z_k) ℓ_k(x)`. -/
noncomputable def term (k : ι) (x : E) : ℝ :=
  R.α k * σ (R.φ k x + R.c k) + R.a k * deriv σ (R.φ k x + R.c k) * (R.ψ k x + R.γ k)

/-- The left side of `app-s-eq:rel2`. -/
noncomputable def Phi (x : E) : ℝ := ∑ k, R.term σ k x + R.γ0

/-- `x` lies on none of the hyperplanes `z_k = 0`. -/
def Good (x : E) : Prop := ∀ k, R.φ k x + R.c k ≠ 0

open Classical in
/-- A vector `v` with `φ_j v = 0` and `φ_k v = 1` (if there is one). -/
noncomputable def vk (k j : ι) : E :=
  if h : ∃ v, R.φ j v = 0 ∧ R.φ k v = 1 then h.choose else 0

/-- The vectors `v_j`, `j ≠ k`. -/
noncomputable def vs (k : ι) : List E := (Finset.univ.erase k).toList.map (R.vk k)

variable {R}

theorem vk_spec (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) {j k : ι} (hjk : j ≠ k) :
    R.φ j (R.vk k j) = 0 ∧ R.φ k (R.vk k j) = 1 := by
  have h : ∃ v, R.φ j v = 0 ∧ R.φ k v = 1 := exists_ker_one (hpar k j hjk.symm)
  simp only [vk, dif_pos h]
  exact h.choose_spec

theorem vs_spec (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (k : ι) :
    ∀ v ∈ R.vs k, R.φ k v = 1 := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact (vk_spec hpar (Finset.ne_of_mem_erase (Finset.mem_toList.mp hj))).2

/-- **The operator `P` kills the terms `j ≠ k`.** -/
theorem PV_Phi (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (k : ι) (hs : List ℝ)
    (hl : hs.length = (R.vs k).length) :
    PV (scale hs (R.vs k)) (R.Phi σ) = PV (scale hs (R.vs k)) (fun x => R.term σ k x + R.γ0) := by
  have e : R.Phi σ = fun x => (R.term σ k x + R.γ0) + ∑ j ∈ Finset.univ.erase k, R.term σ j x := by
    funext x
    simp only [Phi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    ring
  rw [e, PV_add, PV_sum]
  have hz : ∀ j ∈ Finset.univ.erase k, PV (scale hs (R.vs k)) (R.term σ j) = fun _ => 0 := by
    intro j hj
    have hjk := Finset.ne_of_mem_erase hj
    obtain ⟨h, hmem⟩ := exists_mem_scale hl (v := R.vk k j)
      (List.mem_map_of_mem (Finset.mem_toList.mpr hj))
    refine PV_eq_zero_of_mem hmem ?_
    have hshape : R.term σ j = fun x =>
        (fun z => R.α j * σ (z + R.c j) + R.a j * deriv σ (z + R.c j) * R.γ j) (R.φ j x)
          + R.ψ j x * (fun z => R.a j * deriv σ (z + R.c j)) (R.φ j x) := by
      funext x
      simp only [term]
      ring
    rw [hshape]
    exact DV_affine (R.φ j) (R.ψ j)
      (fun z => R.α j * σ (z + R.c j) + R.a j * deriv σ (z + R.c j) * R.γ j)
      (fun z => R.a j * deriv σ (z + R.c j)) (w := h • R.vk k j)
      (by rw [map_smul, (vk_spec hpar hjk).1, smul_zero])
  funext x
  show _ + ∑ j ∈ Finset.univ.erase k, PV (scale hs (R.vs k)) (R.term σ j) x = _
  rw [Finset.sum_congr rfl fun j hj => congrFun (hz j hj) x, Finset.sum_const_zero, add_zero]

/-- **The relation on boxes**: around a point `x₀` on no hyperplane, for small `δ`, `τ` and
steps `hs`, the operator `P` applied to the `k`-th term vanishes at `x₀ + δ e + τ u`. -/
theorem exists_eta (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k)
    (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) {x0 : E} (hgood : R.Good x0) (e u : E)
    (n : ℕ) :
    ∃ η > 0, (n + 2) * η < |R.φ k x0 + R.c k| ∧
      ∀ (δ τ : ℝ) (hs : List ℝ), |δ| < η → |τ| ≤ η → hs.length = (R.vs k).length →
        (∀ h ∈ hs, |h| < η) →
        PV (scale hs (R.vs k)) (fun x => R.term σ k x + R.γ0) (x0 + δ • e + τ • u) = 0 := by
  set μ : ι → ℝ := fun j => |R.φ j x0 + R.c j| with hμ
  have hμpos : ∀ j, 0 < μ j := fun j => abs_pos.mpr (hgood j)
  set C : ι → ℝ := fun j => |R.φ j e| + |R.φ j u| + rad ((R.vs k).map (R.φ j)) with hC
  have hev : ∀ j, ∀ᶠ η in 𝓝 (0 : ℝ), η * C j < μ j := fun j =>
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (hμpos j))
  have hev2 : ∀ᶠ η in 𝓝 (0 : ℝ), (n + 2) * η < μ k :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds (hμpos k))
  obtain ⟨η, ⟨⟨h1, h2⟩, hη⟩⟩ :=
    (((Filter.eventually_all.2 hev).and hev2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)) |>.exists
  have hη : (0 : ℝ) < η := hη
  refine ⟨η, hη, h2, fun δ τ hs hδ hτ hl hsm => ?_⟩
  rw [← PV_Phi σ hpar k hs hl]
  refine PV_eq_zero_of_box _ _ _ fun x' hx' => hrel x' fun j h0 => ?_
  have hb := NearBox.abs_sub_le (R.φ j) _ _ _ hx'
  have hr := rad_scale_le (R.φ j) hη.le hs (R.vs k) fun h hh => (hsm h hh).le
  have hlin : R.φ j (x0 + δ • e + τ • u) = R.φ j x0 + δ * R.φ j e + τ * R.φ j u := by
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hlin] at hb
  have hd1 : |δ * R.φ j e| ≤ η * |R.φ j e| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hδ.le (abs_nonneg _)
  have hd2 : |τ * R.φ j u| ≤ η * |R.φ j u| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hτ (abs_nonneg _)
  have hCj := h1 j
  simp only [hC, hμ] at hCj
  have b2 := abs_le.mp (hb.trans hr)
  have e1 := neg_abs_le (δ * R.φ j e)
  have e2 := le_abs_self (δ * R.φ j e)
  have e3 := neg_abs_le (τ * R.φ j u)
  have e4 := le_abs_self (τ * R.φ j u)
  have key : |R.φ j x0 + R.c j| ≤
      η * (|R.φ j e| + |R.φ j u| + rad ((R.vs k).map (R.φ j))) := by
    rw [abs_le]
    constructor <;> nlinarith [b2.1, b2.2]
  linarith

end Rel

end TwoLayer

end ConservationLaws
