/-
Sections `an-dilation` ("The remaining linear dependence", (2), (3)) and `an-minimal` of
Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), with biases: the network
part of the argument.

The activation satisfies `P₂ σ' + P₁ σ + P₀ = 0` with polynomials, and `R = -P₂/P₁ = RN/RD` is
not affine. At suitable parameters the tangent kernel is zero.
-/
import ConservationLaws.Algebraic.Rows
import ConservationLaws.PolyExp.Law

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-! ### Changing the bias of one neuron -/

theorem weight_add_eB (θ : (layered d True).Param) (ρ : ℝ) (v0 a' v' : LayeredVertex d) :
    Graph.weight (θ + ρ • eB v0) a' v' = Graph.weight θ a' v' := by
  rw [Graph.weight_add, Graph.weight_smul, weight_eB, mul_zero, add_zero]

theorem bias_add_eB (θ : (layered d True).Param) (ρ : ℝ) (v0 v' : LayeredVertex d) :
    Graph.bias (θ + ρ • eB v0) v' = Graph.bias θ v'
      + ρ * (if (layered d True).biased v' ∧ v' = v0 then 1 else 0) := by
  rw [Graph.bias_add, Graph.bias_smul, bias_eB]

theorem pr_add_eB_lt (θ : (layered d True).Param) (ρ : ℝ) (v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val < v0.1.val) :
    pr σ (θ + ρ • eB v0) v = pr σ θ v := by
  funext t
  refine pre_congr_lt v0.1.val (fun a' v' hv' => weight_add_eB θ ρ v0 a' v') (fun v' hv' => ?_) _
    v hv
  rw [bias_add_eB, if_neg (fun h => by rw [h.2] at hv'; exact lt_irrefl _ hv'), mul_zero,
    add_zero]

theorem pr_add_eB_ne (θ : (layered d True).Param) (ρ : ℝ) (v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val = v0.1.val) (hne : v ≠ v0) :
    pr σ (θ + ρ • eB v0) v = pr σ θ v := by
  funext t
  rw [pr_eq, pr_eq, bias_add_eB, if_neg (fun h => hne h.2), mul_zero, add_zero]
  congr 1
  refine sum_congr rfl fun a' _ => ?_
  rw [weight_add_eB]
  by_cases hadj : (layered d True).adj a' v
  · have h' : a'.1.val + 1 = v.1.val := hadj
    rw [act_congr (congrFun (pr_add_eB_lt (σ := σ) θ ρ v0 (v := a') (by omega)) t)]
  · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

theorem pr_add_eB_self (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d True).Param) (ρ : ℝ)
    {v0 : LayeredVertex d} (hv0 : 0 < v0.1.val) (t : ℝ) :
    pr σ (θ + ρ • eB v0) v0 t = pr σ θ v0 t + ρ := by
  rw [pr_eq, pr_eq, bias_add_eB, if_pos ⟨biased_of_pos hd hv0, rfl⟩, mul_one, ← add_assoc]
  congr 2
  refine sum_congr rfl fun a' _ => ?_
  rw [weight_add_eB]
  by_cases hadj : (layered d True).adj a' v0
  · have h' : a'.1.val + 1 = v0.1.val := hadj
    rw [act_congr (congrFun (pr_add_eB_lt (σ := σ) θ ρ v0 (v := a') (by omega)) t)]
  · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

/-! ### The properties of a layer -/

/-- **Descent.** A relation `∑_a (c_a σ(u_a) + σ'(u_a) δ_a) + β = 0` with `δ_a ∈ V_{n+1}` among
the neurons of `T` is trivial. -/
def StarP (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d)) :
    Prop :=
  ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ), (∀ a, δ a ∈ VS σ P n) → ∀ β : ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x) + β = 0) →
    ∀ a ∈ T, c a = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, δ a x = 0

/-- The square of the activation of some neuron of `T` is not in the span of `1`, `σ(u_a)`,
`σ'(u_a) V_{n+1}`, `a ∈ T` (equation (5) of the paper has no solution). -/
def KIP (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d)) :
    Prop :=
  ∃ a₁ ∈ T, ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
    (∀ a, δ a ∈ VS σ P n) → ∀ β : ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (P a₁ x) ^ 2 = β + ∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x)) → False

theorem StarP_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a) (H : StarP σ P n T) :
    StarP σ P' n T := by
  intro c δ hδ β hrel
  have hVS : VS σ P n = VS σ P' n := VS_congr n hlow
  refine H c δ (fun a => by rw [hVS]; exact hδ a) β (fun x hx => ?_)
  rw [← hrel x hx]
  congr 1
  exact sum_congr rfl fun a ha => by rw [hT a ha]

theorem KIP_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a) (H : KIP σ P n T) :
    KIP σ P' n T := by
  obtain ⟨a₁, ha₁, H⟩ := H
  refine ⟨a₁, ha₁, fun c δ hδ β hrel => ?_⟩
  have hVS : VS σ P n = VS σ P' n := VS_congr n hlow
  refine H c δ (fun a => by rw [hVS]; exact hδ a) β (fun x hx => ?_)
  rw [hT a₁ ha₁, hrel x hx]
  congr 1
  exact sum_congr rfl fun a ha => by rw [hT a ha]

/-- All weights are nonzero and the layers `1, …, N` have the two properties. -/
def GoodA (σ : ℝ → ℝ) (N : ℕ) (θ : (layered d True).Param) : Prop :=
  Nz θ ∧ ∀ n < N, StarP σ (pr σ θ) n (lev d (n + 1)) ∧ KIP σ (pr σ θ) n (lev d (n + 1))

theorem GoodA_congr {θ θ' : (layered d True).Param} {N : ℕ} (hw : Nz θ')
    (hpr : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v) (H : GoodA σ N θ) :
    GoodA σ N θ' :=
  ⟨hw, fun n hn =>
    ⟨StarP_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (H.2 n hn).1,
      KIP_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (H.2 n hn).2⟩⟩

/-- The elements of `V_{n+2}` as sums over the neurons of the layer `n + 1`. -/
theorem VS_rep (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : f ∈ VS σ P (n + 1)) :
    ∃ (β : ℝ) (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a, δ a ∈ VS σ P n) ∧
      ∀ x, f x = β + ∑ a ∈ lev d (n + 1), (c a * σ (P a x) + deriv σ (P a x) * δ a x) := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | ∃ (β : ℝ) (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
        (∀ a, δ a ∈ VS σ P n) ∧
        ∀ x, f x = β + ∑ a ∈ lev d (n + 1), (c a * σ (P a x) + deriv σ (P a x) * δ a x)}
      zero_mem' := ⟨0, fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _, fun x => by simp⟩
      add_mem' := by
        rintro f g ⟨β1, c1, w1, hw1, h1⟩ ⟨β2, c2, w2, hw2, h2⟩
        refine ⟨β1 + β2, fun v => c1 v + c2 v, fun v => w1 v + w2 v,
          fun v => Submodule.add_mem _ (hw1 v) (hw2 v), fun x => ?_⟩
        rw [Pi.add_apply, h1 x, h2 x, add_add_add_comm, ← Finset.sum_add_distrib]
        congr 1
        refine sum_congr rfl fun v _ => ?_
        simp only [Pi.add_apply]
        ring
      smul_mem' := by
        rintro a f ⟨β1, c1, w1, hw1, h1⟩
        refine ⟨a * β1, fun v => a * c1 v, fun v => a • w1 v,
          fun v => Submodule.smul_mem _ _ (hw1 v), fun x => ?_⟩
        rw [Pi.smul_apply, h1 x, smul_eq_mul, mul_add, Finset.mul_sum]
        congr 1
        refine sum_congr rfl fun v _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have hle : VS σ P (n + 1) ≤ S := by
    rw [VS]
    refine sup_le (Submodule.span_le.mpr ?_) (iSup_le fun v => sup_le
      (Submodule.span_le.mpr ?_) ?_)
    · rintro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact ⟨1, fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _, fun x => by simp⟩
    · rintro f hf
      rw [Set.mem_singleton_iff.mp hf]
      refine ⟨0, fun a => if a = v.1 then 1 else 0, fun _ => 0,
        fun _ => Submodule.zero_mem _, fun x => ?_⟩
      rw [Finset.sum_eq_single v.1]
      · simp
      · intro a _ hne
        simp [hne]
      · intro hn
        exact absurd (mem_lev.mpr v.2) hn
    · rintro _ ⟨w0, hw0, rfl⟩
      refine ⟨0, fun _ => 0, fun a => if a = v.1 then w0 else 0, fun a => ?_, fun x => ?_⟩
      · by_cases ha : a = v.1
        · simp only [ha, if_true]
          exact hw0
        · simp only [ha, if_false]
          exact Submodule.zero_mem _
      · rw [Finset.sum_eq_single v.1]
        · simp
        · intro a _ hne
          simp [hne]
        · intro hn
          exact absurd (mem_lev.mpr v.2) hn
  exact hle hf

/-- A neuron of the layer `n + 1` whose squared activation is not in `V_{n+2}`. -/
theorem exists_sq_notMem {P : LayeredVertex d → ℝ → ℝ} {n : ℕ}
    (hK : KIP σ P n (lev d (n + 1))) :
    ∃ a ∈ lev d (n + 1), ¬ MemI (VS σ P (n + 1)) (fun x => σ (P a x) ^ 2) := by
  obtain ⟨a₁, ha₁, H⟩ := hK
  refine ⟨a₁, ha₁, ?_⟩
  rintro ⟨v, hv, hveq⟩
  obtain ⟨β, c, δ, hδ, hrep⟩ := VS_rep σ P n hv
  exact H c δ hδ β (fun x hx => (hveq x hx).trans (hrep x))

/-- At a good parameter the pre-activations of the layers `1, …, N + 1` are not constant. -/
theorem prA_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {θ : (layered d True).Param} {N : ℕ}
    (hG : GoodA σ N θ) {v : LayeredVertex d} (hv1 : 0 < v.1.val) (hv : v.1.val ≤ N + 1) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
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
    have hS := (hG.2 n (by omega)).1
    have key := hS (fun a => Graph.weight θ a v) (fun _ => 0) (fun _ => Submodule.zero_mem _)
      (Graph.bias θ v - c) (fun x hx => by
        have h1 := hc x hx
        rw [pr_succ hd hn] at h1
        simp only [Pi.zero_apply, mul_zero, add_zero]
        linarith)
    have hlt := v.1.isLt
    let a : LayeredVertex d := ⟨⟨n + 1, by omega⟩, ⟨0, hd _⟩⟩
    have hw : Graph.weight θ a v ≠ 0 := hG.1 _ _ (by
      show n + 1 + 1 = v.1.val
      omega)
    exact hw (key a (mem_lev.mpr rfl)).1

/-! ### Generic rows -/

theorem eventually_notMem_of_finite {F : Set ℝ} (hF : F.Finite) (a : ℝ) :
    ∀ᶠ t in 𝓝[≠] a, t ∉ F := by
  have h1 : (F \ {a})ᶜ ∈ 𝓝 a :=
    (hF.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht hta htF
  exact ht ⟨htF, hta⟩

theorem eval_comp_mem_An (p : ℝ[X]) {S : Set ℝ} {u : ℝ → ℝ} (hu : u ∈ An S) :
    (fun x => p.eval (u x)) ∈ An S := fun x hx =>
  AnalyticAt.comp (g := fun z => p.eval z) (f := u)
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p (u x) (Set.mem_univ _)) (hu x hx)

/-- The scales `s` for which `(N/D)(s u)` lies in `V`. -/
def BadS (V : Submodule ℝ (ℝ → ℝ)) (N D : ℝ[X]) (u : ℝ → ℝ) : Set ℝ :=
  {s : ℝ | s ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    N.eval (s * u x) = D.eval (s * u x) * v x}

/-- In the first layer no scale is bad: `V_1` is the space of the affine functions. -/
theorem badS_level_one {N D : ℝ[X]} (hna : ∀ a b : ℝ, N ≠ (C a * X + C b) * D) {w b : ℝ}
    (hw : w ≠ 0) (P : LayeredVertex d → ℝ → ℝ) :
    BadS (VS σ P 0) N D (fun x => w * x + b) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro s ⟨hs, v, hv, hveq⟩
  rw [VS] at hv
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.mp hv
  let L : ℝ[X] := C (s * w) * X + C (s * b)
  let Li : ℝ[X] := C (s * w)⁻¹ * X - C (b / w)
  have hsw : s * w ≠ 0 := mul_ne_zero hs hw
  have h1 : N.comp L - D.comp L * (C β * X + C α) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => ?_
    have h2 := hveq x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h2
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_comp, eval_mul, eval_add, eval_C,
      eval_X, L]
    have e : s * w * x + s * b = s * (w * x + b) := by ring
    rw [e, h2]
    ring
  have h3 : L.comp Li = X := by
    simp only [L, Li, add_comp, mul_comp, C_comp, X_comp, sub_comp]
    rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hsw, C_1, one_mul, ← C_mul]
    have e : s * w * (b / w) = s * b := by field_simp
    rw [e]
    ring
  have h4 := congrArg (fun p : ℝ[X] => p.comp Li) (sub_eq_zero.mp h1)
  simp only [mul_comp, comp_assoc, h3, comp_X, add_comp, C_comp, X_comp] at h4
  apply hna (β * (s * w)⁻¹) (α - β * (b / w))
  rw [h4, mul_comm D]
  congr 1
  simp only [Li, C_mul, C_sub]
  ring

/-- **Preparation of a row** of a layer `≥ 2`: after a change of one weight and of the bias,
the powers `u^k`, `2 ≤ k ≤ K`, and `u^{-e}`, `1 ≤ e ≤ E`, of the row are not in `V`. -/
theorem row_prepare (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    {n : ℕ} {θ : (layered d True).Param} (hG : GoodA σ (n + 1) θ) {v0 : LayeredVertex d}
    (hv0 : v0.1.val = n + 2) (Kmax Emax : ℕ) {O : Set (layered d True).Param}
    (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧
      (∀ v : LayeredVertex d, v.1.val ≤ n + 1 → pr σ θ' v = pr σ θ v) ∧
      (∀ v : LayeredVertex d, v.1.val = n + 2 → v ≠ v0 → pr σ θ' v = pr σ θ v) ∧
      (∀ k, 2 ≤ k → k ≤ Kmax →
        ¬ MemI (VS σ (pr σ θ) (n + 1)) (fun x => pr σ θ' v0 x ^ k)) ∧
      (∀ e, 1 ≤ e → e ≤ Emax → ¬ ∃ v ∈ VS σ (pr σ θ) (n + 1),
        ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ' v0 x ^ e * v x = 1) := by
  obtain ⟨a₁, ha₁, hsq⟩ := exists_sq_notMem (hG.2 n (Nat.lt_succ_self n)).2
  have ha₁' : a₁.1.val = n + 1 := mem_lev.mp ha₁
  have hadj : (layered d True).adj a₁ v0 := by
    show a₁.1.val + 1 = v0.1.val
    omega
  -- the weight
  have hcont1 : Continuous fun τ : ℝ => θ + τ • eW a₁ v0 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ + τ • eW a₁ v0 ∈ O := by
    have h1 : θ + (0 : ℝ) • eW a₁ v0 ∈ O := by simpa using hθ
    exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hbad1 := eventually_notMem_of_finite
    (finite_sq_tau (u := pr σ θ v0) hsq) 0
  have hbadw := eventually_notMem_of_finite
    (Set.finite_singleton (-Graph.weight θ a₁ v0)) 0
  obtain ⟨τ, ⟨hτO, hτ1⟩, hτw⟩ := ((hO1.and hbad1).and hbadw).exists
  have hpr1 : ∀ x, pr σ (θ + τ • eW a₁ v0) v0 x = pr σ θ v0 x + τ * σ (pr σ θ a₁ x) := by
    intro x
    rw [pr_add_eW_self θ τ hadj, layered.act_layer_pos hd σ θ _ a₁ (by omega)]
    rfl
  have hnz1 : Nz (θ + τ • eW a₁ v0) := by
    intro a v hav
    rw [weight_add_eW]
    by_cases hc : (layered d True).adj a v ∧ a = a₁ ∧ v = v0
    · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
      intro h0
      exact hτw (by rw [Set.mem_singleton_iff]; linarith)
    · rw [if_neg hc, mul_zero, add_zero]
      exact hG.1 a v hav
  have hlow1 : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 →
      pr σ (θ + τ • eW a₁ v0) v = pr σ θ v := fun v hv =>
    pr_add_eW_lt θ τ a₁ v0 (by omega)
  have hG1 : GoodA σ (n + 1) (θ + τ • eW a₁ v0) :=
    GoodA_congr hnz1 (fun v hv => (hlow1 v hv).symm) hG
  have hsq1 : ¬ MemI (VS σ (pr σ θ) (n + 1))
      (fun x => pr σ (θ + τ • eW a₁ v0) v0 x ^ 2) := by
    intro hm
    apply hτ1
    obtain ⟨v, hv, hveq⟩ := hm
    exact ⟨v, hv, fun x hx => by
      have e := hveq x hx
      simp only [hpr1] at e
      exact e⟩
  have hnc1 := prA_nonconst hd hd0 hG1 (v := v0) (by omega) (by omega)
  have hc1 : ContinuousOn (pr σ (θ + τ • eW a₁ v0) v0) (Set.Icc (0 : ℝ) 1) :=
    AnalyticOnNhd.continuousOn (pr_mem_An hσ _ v0 _)
  -- the bias
  haveI := VS_finite σ (pr σ θ) (n + 1)
  have hcont2 : Continuous fun ρ : ℝ => (θ + τ • eW a₁ v0) + ρ • eB v0 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hO2 : ∀ᶠ ρ in 𝓝[≠] (0 : ℝ), (θ + τ • eW a₁ v0) + ρ • eB v0 ∈ O := by
    have h1 : (θ + τ • eW a₁ v0) + (0 : ℝ) • eB v0 ∈ O := by simpa using hτO
    exact ((hcont2.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hbadk : ∀ᶠ ρ in 𝓝[≠] (0 : ℝ), ∀ k ∈ Finset.Icc 2 Kmax,
      ρ ∉ {ρ : ℝ | MemI (VS σ (pr σ θ) (n + 1))
        (fun x => (pr σ (θ + τ • eW a₁ v0) v0 x + ρ) ^ k)} :=
    (eventually_all_finset _).mpr fun k hk =>
      eventually_notMem_of_finite (finite_pow_rho hsq1 (Finset.mem_Icc.mp hk).1) 0
  have hbade : ∀ᶠ ρ in 𝓝[≠] (0 : ℝ), ∀ e ∈ Finset.Icc 1 Emax,
      ρ ∉ {ρ : ℝ | ∃ v ∈ VS σ (pr σ θ) (n + 1), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (pr σ (θ + τ • eW a₁ v0) v0 x + ρ) ^ e * v x = 1} :=
    (eventually_all_finset _).mpr fun e he =>
      eventually_notMem_of_finite (finite_neg hc1 hnc1 (Finset.mem_Icc.mp he).1) 0
  obtain ⟨ρ, ⟨hρO, hρk⟩, hρe⟩ := ((hO2.and hbadk).and hbade).exists
  have hv0pos : 0 < v0.1.val := by omega
  refine ⟨_, hρO, ?_, ?_, ?_, ?_, ?_⟩
  · intro a v hav
    rw [weight_add_eB]
    exact hnz1 a v hav
  · intro v hv
    rw [pr_add_eB_lt _ ρ v0 (by omega), hlow1 v hv]
  · intro v hv hne
    rw [pr_add_eB_ne _ ρ v0 (by omega) hne, pr_add_eW_ne θ τ a₁ v0 (by omega) hne]
  · intro k hk2 hkK hm
    apply hρk k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)
    obtain ⟨v, hv, hveq⟩ := hm
    exact ⟨v, hv, fun x hx => by
      have e := hveq x hx
      simp only [pr_add_eB_self hd _ ρ hv0pos] at e
      exact e⟩
  · rintro e he1 heE ⟨v, hv, hveq⟩
    apply hρe e (Finset.mem_Icc.mpr ⟨he1, heE⟩)
    exact ⟨v, hv, fun x hx => by
      have e := hveq x hx
      simp only [pr_add_eB_self hd _ ρ hv0pos] at e
      exact e⟩

/-! ### The data of the activation -/

/-- The data of the class: a relation `P₂ σ' + P₁ σ + P₀ = 0` with `R = -P₂/P₁ = RN/RD` not
affine, a second rational function `TN/TD` which is not affine, and the property of one neuron
(equation (5) of the paper for one neuron and generic scales): a solution of (5) gives
`(TN/TD)(u) ∈ V`. -/
structure NetData (σ : ℝ → ℝ) where
  P0 : ℝ[X]
  P1 : ℝ[X]
  P2 : ℝ[X]
  RN : ℝ[X]
  RD : ℝ[X]
  TN : ℝ[X]
  TD : ℝ[X]
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0
  hP1 : P1 ≠ 0
  hR : P1 * RN = -(P2 * RD)
  hRcop : IsCoprime RN RD
  hRD : RD ≠ 0
  hRna : ∀ a b : ℝ, RN ≠ (C a * X + C b) * RD
  hTcop : IsCoprime TN TD
  hTD : TD ≠ 0
  hTna : ∀ a b : ℝ, TN ≠ (C a * X + C b) * TD
  hbase : ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ β c : ℝ, ∀ δ ∈ V,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        σ (s * g x) ^ 2 = β + c * σ (s * g x) + deriv σ (s * g x) * δ x) →
      ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, TN.eval (s * g x) = TD.eval (s * g x) * v x

/-- **One row.** Scaling the row of `v0` by a generic factor near `1` extends the two
properties of the layer from `T` to `T ∪ {v0}`. -/
theorem scale_step (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) (A : NetData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {N : ℕ} {θ : (layered d True).Param}
    (hG : GoodA σ N θ) {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : StarP σ (pr σ θ) N T) (hK : T.Nonempty → KIP σ (pr σ θ) N T)
    (hbadR : (BadS (VS σ (pr σ θ) N) A.RN A.RD (pr σ θ v0)).Finite)
    (hbadT : (BadS (VS σ (pr σ θ) N) A.TN A.TD (pr σ θ v0)).Finite)
    {O : Set (layered d True).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, GoodA σ N θ' ∧ StarP σ (pr σ θ') N (insert v0 T) ∧
      KIP σ (pr σ θ') N (insert v0 T) := by
  have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have hgc := prA_nonconst hd hd0 hG (v := v0) (by omega) (by omega)
  have hgcont : ContinuousOn (pr σ θ v0) (Set.Icc (0 : ℝ) 1) :=
    AnalyticOnNhd.continuousOn hg
  haveI := VS_finite σ (pr σ θ) N
  have hV : VS σ (pr σ θ) N ≤ An (Set.Icc (0 : ℝ) 1) := VS_le_An hσ hPan N
  let E : Submodule ℝ (ℝ → ℝ) := VS σ (pr σ θ) N ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
    (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
      ⊔ Submodule.span ℝ {fun x => σ (pr σ θ a.1 x) ^ 2}
      ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x))))
  haveI : Module.Finite ℝ E := by
    show Module.Finite ℝ (VS σ (pr σ θ) N ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
      (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
        ⊔ Submodule.span ℝ {fun x => σ (pr σ θ a.1 x) ^ 2}
        ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hσP : ∀ a, (fun x => σ (pr σ θ a x)) ∈ An (Set.Icc (0 : ℝ) 1) := fun a =>
    by simpa using comp_mem_An hσ (hPan a) 1
  have hE : E ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hV (iSup_le fun a => sup_le (sup_le ?_ ?_) ?_)
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      exact hσP a.1
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      exact fun x hx => (hσP a.1 x hx).pow 2
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
  let D : ℕ := A.P0.natDegree + A.P1.natDegree + A.P2.natDegree
  have hEP : powSpace (pr σ θ v0) E D ≤ An (Set.Icc (0 : ℝ) 1) := powSpace_le_An hg hE D
  have hsep := sep_dense hσ hind hg hgc (powSpace (pr σ θ v0) E D) hEP 1
  have hb := A.hbase (pr σ θ v0) hg hgc (VS σ (pr σ θ) N) hV
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  have hcont : Continuous fun s : ℝ => scaleRow θ v0 s := by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ v0 s ∈ O := by
    have h1 : scaleRow θ v0 1 ∈ O := by
      unfold scaleRow
      simpa using hθ
    exact ((hcont.tendsto 1).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hnR := eventually_notMem_of_finite hbadR 1
  have hnT := eventually_notMem_of_finite hbadT 1
  obtain ⟨s, ⟨⟨⟨⟨⟨hs, hbs⟩, hs0⟩, hsO⟩, hsR⟩, hsT⟩⟩ :=
    (((((hsep.and hb).and hne0).and hO').and hnR).and hnT).exists
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
  have hnz : Nz (scaleRow θ v0 s) := by
    intro a v hadj
    rw [weight_scaleRow]
    split_ifs
    · exact mul_ne_zero hs0 (hG.1 a v hadj)
    · exact hG.1 a v hadj
  have hVS : VS σ (pr σ (scaleRow θ v0 s)) N = VS σ (pr σ θ) N := VS_congr N h1
  have hS' : StarP σ (pr σ (scaleRow θ v0 s)) N T :=
    StarP_congr (fun v hv => (h1 v hv).symm) (fun a ha => (h2 a (hT a ha) (hTne a ha)).symm) hS
  have hK' : T.Nonempty → KIP σ (pr σ (scaleRow θ v0 s)) N T := fun hne =>
    KIP_congr (fun v hv => (h1 v hv).symm) (fun a ha => (h2 a (hT a ha) (hTne a ha)).symm)
      (hK hne)
  -- sums over `T` lie in `E`
  have hmem : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a, δ a ∈ VS σ (pr σ θ) N) →
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)) ∈ E := by
    intro c δ hδ
    have e : (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
        = ∑ a ∈ T.attach, (c a.1 • (fun x => σ (pr σ θ a.1 x))
            + (fun x => deriv σ (pr σ θ a.1 x)) * δ a.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      exact (Finset.sum_attach T
        (fun a => c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)).symm
    rw [e]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ Submodule.span ℝ {fun x => σ (pr σ θ a.1 x) ^ 2}
          ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      a ?_)
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
      (Submodule.mem_sup_right ⟨δ a.1, hδ a.1, rfl⟩)
  have hsqE : ∀ a ∈ T, (fun x => σ (pr σ θ a x) ^ 2) ∈ E := fun a ha =>
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ Submodule.span ℝ {fun x => σ (pr σ θ a.1 x) ^ 2}
          ⊔ (VS σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      ⟨a, ha⟩ (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span rfl))))
  have hVE : VS σ (pr σ θ) N ≤ E := le_sup_left
  -- elimination of the new neuron
  have elim : ∀ (c0 : ℝ) (δ0 : ℝ → ℝ), δ0 ∈ VS σ (pr σ θ) N → ∀ w' ∈ E,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, w' x + c0 * σ (s * pr σ θ v0 x)
        + deriv σ (s * pr σ θ v0 x) * δ0 x = 0) →
      c0 = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, δ0 x = 0 := by
    intro c0 δ0 hδ0 w' hw' hrel
    have hP2D : (scl A.P2 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have hP1D : (scl A.P1 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have hP0D : (scl A.P0 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
    have key := hs
      (fun x => (scl A.P2 s).eval (pr σ θ v0 x) * w' x
        - (scl A.P0 s).eval (pr σ θ v0 x) * δ0 x)
      (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D hw')
        (eval_mul_mem_powSpace _ hP0D (hVE hδ0)))
      (fun x => (scl A.P2 s).eval (pr σ θ v0 x) * (fun _ : ℝ => c0) x
        - (scl A.P1 s).eval (pr σ θ v0 x) * δ0 x)
      (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D (hVE (const_mem_VS σ _ N c0)))
        (eval_mul_mem_powSpace _ hP1D (hVE hδ0)))
      (fun x hx => by
        have e1 := hrel x hx
        have e2 := A.hrel (s * pr σ θ v0 x)
        simp only [eval_scl]
        linear_combination A.P2.eval (s * pr σ θ v0 x) * e1 - δ0 x * e2)
    simp only [eval_scl] at key
    have hP1ne : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, A.P1.eval (s * pr σ θ v0 x) = 0 := fun h0 =>
      A.hP1 (poly_zero_of_vals hgcont hgc hs0 A.P1 h0)
    have hsg : (fun x => s * pr σ θ v0 x) ∈ An (Set.Icc (0 : ℝ) 1) :=
      (An _).smul_mem s hg
    have hP1c : ContinuousOn (fun x => A.P1.eval (s * pr σ θ v0 x)) (Set.Icc (0 : ℝ) 1) :=
      AnalyticOnNhd.continuousOn (eval_comp_mem_An A.P1 hsg)
    by_cases hc0 : c0 = 0
    · refine ⟨hc0, cancel_An (hV hδ0) hP1c (fun x hx => ?_) hP1ne⟩
      have := key x hx
      rw [hc0] at this
      linarith
    · exfalso
      apply hsR
      refine ⟨hs0, (-1 / c0) • δ0, Submodule.smul_mem _ _ hδ0, ?_⟩
      have hf : (fun x => A.RN.eval (s * pr σ θ v0 x)
          - A.RD.eval (s * pr σ θ v0 x) * ((-1 / c0) • δ0) x) ∈ An (Set.Icc (0 : ℝ) 1) :=
        Submodule.sub_mem _ (eval_comp_mem_An A.RN hsg)
          ((mem_An.mp (eval_comp_mem_An A.RD hsg)).mul
            (hV (Submodule.smul_mem _ _ hδ0)))
      have hz := cancel_An hf hP1c (fun x hx => by
        have e1 := key x hx
        have e2 := congrArg (eval (s * pr σ θ v0 x)) A.hR
        simp only [eval_mul, eval_neg] at e2
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination c0 * e2 - A.RD.eval (s * pr σ θ v0 x) * e1) hP1ne
      intro x hx
      linarith [hz x hx]
  have hrw : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (pr σ (scaleRow θ v0 s) a x)
        + deriv σ (pr σ (scaleRow θ v0 s) a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [h2 a (hT a ha) (hTne a ha)]
  refine ⟨scaleRow θ v0 s, hsO, GoodA_congr hnz (fun v hv => (h1 v hv).symm) hG, ?_, ?_⟩
  · intro c δ hδ β hrel
    rw [hVS] at hδ
    have hel := elim (c v0) (δ v0) (hδ v0)
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) + β)
      (Submodule.add_mem _ (hmem c δ hδ) (hVE (const_mem_VS σ _ N β)))
      (fun x hx => by
        have e1 := hrel x hx
        rw [Finset.sum_insert hv0T, hrw, h3] at e1
        linarith)
    have hrest := hS' c δ (fun a => by rw [hVS]; exact hδ a) β (fun x hx => by
      have e1 := hrel x hx
      rw [Finset.sum_insert hv0T, hel.1, hel.2 x hx] at e1
      linarith)
    intro a ha
    rcases mem_insert.mp ha with rfl | haT
    · exact hel
    · exact hrest a haT
  · by_cases hne : T.Nonempty
    · obtain ⟨a₁, ha₁, HK⟩ := hK' hne
      refine ⟨a₁, mem_insert_of_mem ha₁, fun c δ hδ β hrel => ?_⟩
      have hδ' := hδ
      rw [hVS] at hδ
      have hel := elim (c v0) (δ v0) (hδ v0)
        (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) + β
          - σ (pr σ θ a₁ x) ^ 2)
        (Submodule.sub_mem _ (Submodule.add_mem _ (hmem c δ hδ)
          (hVE (const_mem_VS σ _ N β))) (hsqE a₁ ha₁))
        (fun x hx => by
          have e1 := hrel x hx
          rw [Finset.sum_insert hv0T, hrw, h3, h2 a₁ (hT a₁ ha₁) (hTne a₁ ha₁)] at e1
          linarith)
      exact HK c δ hδ' β (fun x hx => by
        have e1 := hrel x hx
        rw [Finset.sum_insert hv0T, hel.1, hel.2 x hx] at e1
        linarith)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨v0, mem_insert_self _ _, fun c δ hδ β hrel => ?_⟩
      rw [hVS] at hδ
      apply hsT
      refine ⟨hs0, hbs β (c v0) (δ v0) (hδ v0) (fun x hx => ?_)⟩
      have e1 := hrel x hx
      rw [Finset.sum_insert hv0T, Finset.sum_empty, add_zero, h3] at e1
      beta_reduce at e1
      linarith

/-- **Good parameters are dense.** -/
theorem exists_goodA (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) (A : NetData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∀ N : ℕ, N ≤ h → ∀ O : Set (layered d True).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodA σ N θ := by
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
        ∃ θ ∈ O, GoodA σ N θ ∧ StarP σ (pr σ θ) N T ∧ (T.Nonempty → KIP σ (pr σ θ) N T) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ, hθO, hG, fun c δ _ β _ a ha => by simp at ha,
          fun hne => absurd hne Finset.not_nonempty_empty⟩
      | insert v0 T hv0T ihT =>
        intro hT
        obtain ⟨θ1, h1O, h1G, h1S, h1K⟩ := ihT (fun v hv => hT v (mem_insert_of_mem hv))
        have hv0 := hT v0 (mem_insert_self _ _)
        have hT' := fun v hv => hT v (mem_insert_of_mem hv)
        have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
        -- prepare the row
        obtain ⟨θ2, h2O, h2G, h2S, h2K, hbR, hbT⟩ : ∃ θ2 ∈ O, GoodA σ N θ2 ∧
            StarP σ (pr σ θ2) N T ∧ (T.Nonempty → KIP σ (pr σ θ2) N T) ∧
            (BadS (VS σ (pr σ θ2) N) A.RN A.RD (pr σ θ2 v0)).Finite ∧
            (BadS (VS σ (pr σ θ2) N) A.TN A.TD (pr σ θ2 v0)).Finite := by
          cases N with
          | zero =>
            refine ⟨θ1, h1O, h1G, h1S, h1K, ?_, ?_⟩
            · have e : pr σ θ1 v0
                  = fun x => Graph.weight θ1 (a0 hd) v0 * x + Graph.bias θ1 v0 :=
                funext fun x => pr_one hd hd0 hv0 θ1 x
              rw [e, badS_level_one A.hRna (h1G.1 _ _ (by
                show (a0 hd).1.val + 1 = v0.1.val
                rw [hv0]
                rfl))]
              exact Set.finite_empty
            · have e : pr σ θ1 v0
                  = fun x => Graph.weight θ1 (a0 hd) v0 * x + Graph.bias θ1 v0 :=
                funext fun x => pr_one hd hd0 hv0 θ1 x
              rw [e, badS_level_one A.hTna (h1G.1 _ _ (by
                show (a0 hd).1.val + 1 = v0.1.val
                rw [hv0]
                rfl))]
              exact Set.finite_empty
          | succ n =>
            obtain ⟨θ2, h2O, h2nz, h2low, h2ne, hpos, hneg⟩ := row_prepare hσ hd hd0 h1G hv0
              (max A.RN.natDegree A.TN.natDegree) (max A.RD.natDegree A.TD.natDegree) hO h1O
            have h2G : GoodA σ (n + 1) θ2 := GoodA_congr h2nz (fun v hv => (h2low v hv).symm) h1G
            have hVS : VS σ (pr σ θ2) (n + 1) = VS σ (pr σ θ1) (n + 1) :=
              VS_congr (n + 1) h2low
            have hnc := prA_nonconst hd hd0 h2G (v := v0) (by omega) (by omega)
            have hc : ContinuousOn (pr σ θ2 v0) (Set.Icc (0 : ℝ) 1) :=
              AnalyticOnNhd.continuousOn (pr_mem_An hσ _ v0 _)
            have := VS_finite σ (pr σ θ1) (n + 1)
            refine ⟨θ2, h2O, h2G,
              StarP_congr (fun v hv => (h2low v hv).symm)
                (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) h1S,
              fun hne => KIP_congr (fun v hv => (h2low v hv).symm)
                (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) (h1K hne), ?_, ?_⟩
            · rw [hVS]
              exact finite_bad_scales hc hnc A.hRcop A.hRD A.hRna
                (fun k hk2 hkN => hpos k hk2 (le_max_of_le_left hkN))
                (fun e he1 heD => hneg e he1 (le_max_of_le_left heD))
            · rw [hVS]
              exact finite_bad_scales hc hnc A.hTcop A.hTD A.hTna
                (fun k hk2 hkN => hpos k hk2 (le_max_of_le_right hkN))
                (fun e he1 heD => hneg e he1 (le_max_of_le_right heD))
        obtain ⟨θ3, h3O, h3G, h3S, h3K⟩ := scale_step hσ hind A hd hd0 h2G hv0 hv0T hT' h2S h2K
          hbR hbT hO h2O
        exact ⟨θ3, h3O, h3G, h3S, fun _ => h3K⟩
    obtain ⟨θ2, h2O, h2G, h2S, h2K⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    have hne : (lev d (N + 1)).Nonempty :=
      ⟨⟨⟨N + 1, by omega⟩, ⟨0, hd _⟩⟩, mem_lev.mpr rfl⟩
    refine ⟨θ2, h2O, h2G.1, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact h2G.2 n hlt
    · obtain rfl : n = N := by omega
      exact ⟨h2S, h2K hne⟩

/-- **The tangent kernel is zero at the good parameters.** -/
theorem kernel_eq_bot_of_goodA (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h) {θ : (layered d True).Param} (hG : GoodA σ h θ) :
    ((layered d True).family σ ∅).kernel θ = ⊥ := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  have hker : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv t _ =>
    hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
      ⟨v, (layered.isOutput_iff hd hh _).mpr hv⟩
  -- one step
  have step : ∀ (n : ℕ) (w : LayeredVertex d), w.1.val = n + 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ w t = 0) →
      (∀ a ∈ lev d (n + 1), Graph.weight ξ a w = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ a t = 0) ∧ Graph.bias ξ w = 0 := by
    intro n w hw hz
    have hlt := w.1.isLt
    have hmem := dpr_mem_VS hσ hd hd0 θ ξ n
    have hrel : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ a ∈ lev d (n + 1),
        (Graph.weight ξ a w * σ (pr σ θ a x) + deriv σ (pr σ θ a x)
          * (if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0) x)
        + Graph.bias ξ w = 0 := by
      intro x hx
      have e1 := hz x hx
      rw [dpr_succ hσ hd hw] at e1
      rw [← e1]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_lev.mp ha)]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have key := (hG.2 n (by omega)).1 (fun a => Graph.weight ξ a w)
      (fun a => if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0)
      (fun a => by
        split_ifs with ha
        · exact Submodule.smul_mem _ _ (hmem a ha)
        · exact Submodule.zero_mem _) (Graph.bias ξ w) hrel
    refine ⟨fun a ha => ⟨(key a ha).1, fun t ht => ?_⟩, ?_⟩
    · have e1 := (key a ha).2 t ht
      rw [if_pos (mem_lev.mp ha)] at e1
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      have hW : Graph.weight θ a w ≠ 0 := hG.1 a w (by
        show a.1.val + 1 = w.1.val
        have := mem_lev.mp ha
        omega)
      exact (mul_eq_zero.mp e1).resolve_left hW
    · have e1 := hrel 0 h0I
      rw [Finset.sum_eq_zero (fun a ha => by
        rw [(key a ha).1, (key a ha).2 0 h0I]
        ring)] at e1
      linarith
  have hall : ∀ (k : ℕ) (v : LayeredVertex d), v.1.val + k = h → 0 < v.1.val →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv _ t ht
      exact hker v (by omega) t ht
    | succ k ih =>
      intro v hv hv0
      obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      let w : LayeredVertex d := ⟨⟨n + 2, by omega⟩, ⟨0, hd _⟩⟩
      have hw : w.1.val = n + 2 := rfl
      exact ((step n w hw (ih w (by omega) (by omega))).1 v (mem_lev.mpr hn)).2
  have hz : ∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv =>
    hall (h - v.1.val) v (by have := v.1.isLt; omega) hv
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hadj : (layered d True).adj a v
    · have hadj' : a.1.val + 1 = v.1.val := hadj
      rcases Nat.eq_zero_or_pos a.1.val with ha0 | hapos
      · have e0 := hz v (by omega) 0 h0I
        have e1 := hz v (by omega) 1 h1I
        rw [dpr_one hσ hd hd0 (by omega)] at e0 e1
        rw [eq_a0 hd hd0 a ha0]
        linarith
      · obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
        exact ((step n v (by omega) (hz v (by omega))).1 a (mem_lev.mpr hn)).1
    · exact Graph.weight_of_not_adj ξ hadj
  · rw [Graph.bias_zero]
    rcases Nat.eq_zero_or_pos v.1.val with hv0 | hvpos
    · refine Graph.bias_of_not_biased _ (fun hb => ?_)
      obtain ⟨_, a, ha⟩ := hb
      have ha' : a.1.val + 1 = v.1.val := ha
      omega
    · obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      cases n with
      | zero =>
        have e0 := hz v hvpos 0 h0I
        rw [dpr_one hσ hd hd0 hn] at e0
        linarith
      | succ n => exact (step n v hn (hz v hvpos)).2

end Alg

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation _root_.ConservationLaws.PolyExp Module

/-- **Full Lie rank with biases from the data `Alg.NetData`**: zero tangent kernel at a dense
set of parameters. -/
theorem fullRankScalar_of_netData {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Indep2 σ) (A : Alg.NetData σ) : FullRankScalar True σ := by
  intro h d hh hd hd0 _
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ, -, hG⟩ := Alg.exists_goodA hσ hind A hd hd0 h le_rfl Set.univ isOpen_univ
    Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := Alg.kernel_eq_bot_of_goodA hσd hd hd0 (by omega) hG
  have key := (layered d True).finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end AnalyticStatement

end ConservationLaws
