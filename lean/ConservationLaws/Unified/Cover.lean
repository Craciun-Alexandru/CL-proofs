/-
The constant coefficients of the activations cover an open set.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Lemma `app-m-lem:forms`.

Consider the network `o · u^r` with `u = ∑_k w_k a_{x,k}` obtained from a feature system `𝔞` by a
layer of width one and a linear output, at a parameter `θ₀ = (θ, w, o)` with `u_0 = 0` for the
input `x`. `𝔞.Cov r θ₀` says that the vectors `a_x(θ)_0` of the constant coefficients of the
activations, for parameters `θ` near `θ₀` on the level set of the balances through `θ₀` with
`u_0 = 0`, cover a set with nonempty interior.

`FeatSys.cov_of_free`: this holds if the constant coefficients of the activations move freely
(`Free`), `w` is linearly independent of `a_x(θ)_0`, and the gradients of the balances are
linearly independent. The proof applies the open mapping form of the inverse function theorem to
the polynomial map `θ ↦ (balances, u_0, a_x(θ)_0)`, whose derivative at `θ₀` is onto.
-/
import ConservationLaws.Unified.GenericPoints
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial Filter Topology

/-- Polynomial functions are strictly differentiable. -/
theorem hasStrictFDerivAt_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (θ : σ → ℝ) :
    HasStrictFDerivAt (fun y => eval y p) (evalFDeriv p θ) θ :=
  (contDiff_eval p (n := 1)).contDiffAt.hasStrictFDerivAt (hasFDerivAt_eval p θ) one_ne_zero

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-- The constant coefficients `a_0` of the activations, at inputs `x` and parameters `θ` of the
network `o · u^r` near `θ₀` on the level set of the balances through `θ₀` with `u_0 = 0`, cover a
set with nonempty interior. -/
def Cov (𝔞 : FeatSys ι 𝒳 n) (r : ℕ) (θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) : Prop :=
  ∀ U ∈ 𝓝 θ₀, (interior {a : Fin n → ℝ | ∃ x, ∃ θ ∈ U,
      (∀ b, eval θ ((𝔞.layer r 1).readoutBal r b) = eval θ₀ ((𝔞.layer r 1).readoutBal r b)) ∧
      eval (θ ∘ Sum.inl) ((𝔞.pre 1 x 0).coeff 0) = 0 ∧
      a = 𝔞.A0 x (θ ∘ Sum.inl ∘ Sum.inl)}).Nonempty

/-- Directions which keep the balances of `o · u^r` stationary and move `u_0` and the constant
coefficients of the activations with prescribed speeds. -/
theorem Free.exists_dir {r : ℕ} {x : 𝒳} {θ : ι → ℝ} {W : Fin 1 × Fin n → ℝ} {o : Fin 1 → ℝ}
    (hfree : 𝔞.Free x θ) (hw : LinearIndependent ℝ ![fun k => W (0, k), 𝔞.A0 x θ])
    (α : Fin n → ℝ) (p : ℝ) :
    ∃ d : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ,
      (∀ b, evalFDeriv ((𝔞.layer r 1).readoutBal r b) (Sum.elim (Sum.elim θ W) o) d = 0) ∧
      evalFDeriv (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) (Sum.elim (Sum.elim θ W) o) d = p ∧
      ∀ k, evalFDeriv (rename Sum.inl (rename Sum.inl ((𝔞.a x k).coeff 0)))
        (Sum.elim (Sum.elim θ W) o) d = α k := by
  obtain ⟨ω, hω⟩ := exists_sum_mul_eq hw ![0, p - ∑ k, W (0, k) * α k]
  have h0 := hω 0
  have h1 := hω 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  let T : Fin 1 × Fin n → ℝ := fun q => ω q.2
  obtain ⟨v, hv1, hv2, hv3⟩ :=
    hfree α fun t => (r : ℝ) * ∑ i : Fin 1, W (i, 𝔞.nb t) * T (i, 𝔞.nb t)
  refine ⟨Sum.elim (Sum.elim v T) 0, ?_, ?_, fun k => ?_⟩
  · rintro (ν | t)
    · rw [readoutBal_inl, evalFDeriv_rename_inl]
      rcases ν with ν | t
      · rw [layer_lower_inl, evalFDeriv_rename_inl, hv1]
      rw [layer_lower_inr, evalFDeriv_sub,
        evalFDeriv_rename_inl, hv2, evalFDeriv_C_mul, evalFDeriv_sum, sub_eq_zero,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [evalFDeriv_pow]
      ring
    · rw [readoutBal_inr, evalFDeriv_sub, evalFDeriv_rename_inl, layer_rho (𝔞 := 𝔞) r 1 t,
        evalFDeriv_C_mul, evalFDeriv_C_mul, evalFDeriv_sum]
      have hs : ∀ i : Fin 1, ∑ k, W (i, k) * ω k = 0 := fun i => by
        rw [Fin.fin_one_eq_zero i, ← h0]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      simp [evalFDeriv_pow, T]
      simp only [mul_assoc, ← Finset.mul_sum]
      exact (congrArg (2 * ·) (hs t)).trans (mul_zero 2)
  · rw [evalFDeriv_rename_inl, evalFDeriv_coeff_pre]
    simp only [hv3, Finset.sum_add_distrib, T]
    change ∑ k, ω k * 𝔞.A0 x θ k + _ = p
    rw [h1]
    ring
  · rw [evalFDeriv_rename_inl, evalFDeriv_rename_inl, hv3]

/-- **The constant coefficients cover an open set** (Lemma `app-m-lem:forms`), at a parameter
written as `(θ, W, o)`. -/
theorem cov_of_free' {r : ℕ} (hr : 1 ≤ r) {x : 𝒳} {θ : ι → ℝ} {W : Fin 1 × Fin n → ℝ}
    {o : Fin 1 → ℝ} (hfree : 𝔞.Free x θ)
    (hw : LinearIndependent ℝ ![fun k => W (0, k), 𝔞.A0 x θ])
    (hu : ∑ k, W (0, k) * 𝔞.A0 x θ k = 0) (hind : 𝔞.LowerIndep θ)
    (hnb : Function.Injective 𝔞.nb) (hwnb : ∀ t, W (0, 𝔞.nb t) ≠ 0) (ho : o 0 ≠ 0) :
    𝔞.Cov r (Sum.elim (Sum.elim θ W) o) := by
  set θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ := Sum.elim (Sum.elim θ W) o with hθ₀
  -- the polynomial map `θ ↦ (balances, u_0, a_0)`
  let Q := ((𝔞.layer r 1).κ ⊕ (𝔞.layer r 1).τ) ⊕ Option (Fin n)
  let polys : Q → MvPolynomial ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1) ℝ :=
    Sum.elim ((𝔞.layer r 1).readoutBal r) fun q => Option.elim q
      (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0))
      fun k => rename Sum.inl (rename Sum.inl ((𝔞.a x k).coeff 0))
  let Φ : ((ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ) → Q → ℝ := fun y q => eval y (polys q)
  let Φ' := ContinuousLinearMap.pi fun q => evalFDeriv (polys q) θ₀
  have hΦ : HasStrictFDerivAt Φ Φ' θ₀ :=
    hasStrictFDerivAt_pi.2 fun q => hasStrictFDerivAt_eval (polys q) θ₀
  -- the gradients of the balances are linearly independent
  have hr0 : r ≠ 0 := by omega
  have hbal : LinearIndependent ℝ fun b => grad ((𝔞.layer r 1).readoutBal r b) θ₀ := by
    refine (hind.layer hnb hr0 (V := W) fun t => ⟨0, hwnb t⟩).readoutBal (fun _ _ h => h) hr0
      fun t => ?_
    show o t ≠ 0
    rw [Fin.fin_one_eq_zero t]; exact ho
  -- the derivative is onto
  have hsurj : Φ'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨d₁, hd₁⟩ := exists_sum_mul_eq hbal fun b => y (Sum.inl b)
    obtain ⟨d₂, hd₂b, hd₂u, hd₂a⟩ := hfree.exists_dir (r := r) (W := W) (o := o) hw
      (fun k => y (Sum.inr (some k)) - evalFDeriv (polys (Sum.inr (some k))) θ₀ d₁)
      (y (Sum.inr none) - evalFDeriv (polys (Sum.inr none)) θ₀ d₁)
    refine ⟨d₁ + d₂, funext fun q => ?_⟩
    change evalFDeriv (polys q) θ₀ (d₁ + d₂) = y q
    rw [map_add]
    rcases q with b | _ | k
    · change evalFDeriv _ θ₀ d₁ + evalFDeriv ((𝔞.layer r 1).readoutBal r b) θ₀ d₂ = _
      rw [hd₂b, add_zero, evalFDeriv_apply]
      exact hd₁ b
    · change _ + evalFDeriv (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) θ₀ d₂ = _
      rw [hd₂u]; ring
    · change _ + evalFDeriv (rename Sum.inl (rename Sum.inl ((𝔞.a x k).coeff 0))) θ₀ d₂ = _
      rw [hd₂a]; ring
  have hmap := hΦ.map_nhds_eq_of_surj hsurj
  -- the target point, as a continuous function of `a_0`
  let g : (Fin n → ℝ) → Q → ℝ := fun a =>
    Sum.elim (fun b => Φ θ₀ (Sum.inl b)) fun q => Option.elim q 0 a
  have hg : Continuous g := by
    refine continuous_pi fun q => ?_
    rcases q with b | _ | k
    · exact continuous_const
    · exact continuous_const
    · exact continuous_apply k
  have hgA : g (𝔞.A0 x θ) = Φ θ₀ := by
    funext q
    rcases q with b | _ | k
    · rfl
    · change 0 = eval θ₀ (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0))
      rw [hθ₀, eval_rename_inl, eval_coeff_pre, ← hu]
      rfl
    · change 𝔞.A0 x θ k = eval θ₀ (rename Sum.inl (rename Sum.inl ((𝔞.a x k).coeff 0)))
      rw [hθ₀, eval_rename_inl, eval_rename_inl]
      rfl
  intro U hU
  have hU' : Φ '' U ∈ 𝓝 (g (𝔞.A0 x θ)) := by
    rw [hgA, ← hmap]; exact image_mem_map hU
  refine ⟨𝔞.A0 x θ, mem_interior_iff_mem_nhds.2
    (mem_of_superset (hg.continuousAt.preimage_mem_nhds hU') ?_)⟩
  rintro a ⟨θ', hθ'U, h⟩
  refine ⟨x, θ', hθ'U, fun b => ?_, ?_, funext fun k => ?_⟩
  · exact congrFun h (Sum.inl b)
  · have := congrFun h (Sum.inr none)
    change eval θ' (rename Sum.inl ((𝔞.pre 1 x 0).coeff 0)) = 0 at this
    rwa [eval_rename] at this
  · have := congrFun h (Sum.inr (some k))
    change eval θ' (rename Sum.inl (rename Sum.inl ((𝔞.a x k).coeff 0))) = a k at this
    rw [eval_rename, eval_rename] at this
    exact this.symm

/-- **The constant coefficients cover an open set** (Lemma `app-m-lem:forms`): with
`θ' = θ₀|_ι`, `w_k = θ₀(0, k)`, `o = θ₀(out)`, if the constant coefficients of the activations
move freely at `θ'`, `w` is linearly independent of `a_x(θ')_0`, `u_0 = ⟨w, a_x(θ')_0⟩ = 0`, the
gradients of the balances below the last layer are linearly independent, the neurons of the last
layer with a balance are distinct and their outgoing weights do not vanish, and `o ≠ 0`, then
`𝔞.Cov r θ₀`. -/
theorem cov_of_free {r : ℕ} (hr : 1 ≤ r) {x : 𝒳} {θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ}
    (hfree : 𝔞.Free x (θ₀ ∘ Sum.inl ∘ Sum.inl))
    (hw : LinearIndependent ℝ
      ![fun k => θ₀ (Sum.inl (Sum.inr (0, k))), 𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl)])
    (hu : ∑ k, θ₀ (Sum.inl (Sum.inr (0, k))) * 𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl) k = 0)
    (hind : 𝔞.LowerIndep (θ₀ ∘ Sum.inl ∘ Sum.inl)) (hnb : Function.Injective 𝔞.nb)
    (hwnb : ∀ t, θ₀ (Sum.inl (Sum.inr (0, 𝔞.nb t))) ≠ 0) (ho : θ₀ (Sum.inr 0) ≠ 0) :
    𝔞.Cov r θ₀ := by
  have e : θ₀ = Sum.elim (Sum.elim (θ₀ ∘ Sum.inl ∘ Sum.inl) (θ₀ ∘ Sum.inl ∘ Sum.inr))
      (θ₀ ∘ Sum.inr) := by
    funext j; rcases j with (j | j) | j <;> rfl
  rw [e]
  exact cov_of_free' (W := θ₀ ∘ Sum.inl ∘ Sum.inr) hr hfree hw hu hind hnb hwnb ho

end FeatSys

end Unified

end ConservationLaws
