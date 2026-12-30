/-
Functions whose gradient pairs to a constant with the fields of a polynomial network without
biases.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, "Splitting at a
layer of width one", the case `z₀ ≠ 0`, `q ≥ 2`.

In the case `z₀ ≠ 0` of the splitting, the gradient of the head part of a law satisfies
`⟨π, ∇_ϑ z_ϑ(x)⟩ = β (z_ϑ(x) - z₀)`. After the correction along `W_q` (Euler's identity for the
last layer of the head) one obtains a `C¹` function `K` of the head parameters with
`⟨∇K, ∇_ϑ z_ϑ(x)⟩ = -β z₀`, a constant in `x`. Such a function is not a law of the head, but it is
a law of the coefficient fields of case (S) (equation `pt-top`): those fields are combinations
`∑_q a_q ∇_ϑ z_ϑ(x_q)` with `∑_q a_q = 0`, because they belong to coefficients of `z_ϑ` of
positive degree. So the argument of Subsection `pt-sec`, "The leading part", applies to `K`:

* `Unified.exists_coeff_eq_sum_eval_succ_le`: the coefficient `j` of every polynomial of degree
  at most `n` from its values at `1, …, n + 1`, with weights independent of the polynomial;
* `Unified.coeffFam_towerS_eq_sum_of_lt`: equation `pt-top` with weights of sum zero, for the
  coefficients `j < r^{L+1}`;
* `layered.gradient_eq_sum_zeta_of_const`: if `N = r(r - p) ≤ r^{h-1}` (for example `p = r - 1`),
  near a generic parameter `∇K = ∑ t_v ζ_v` with continuous coefficients which are functions of
  the `Λ_{ℓ,k}`, for every `C¹` function `K` with `⟨∇K, ∇_θ f_θ(x)⟩` independent of `x`.
-/
import ConservationLaws.Poly.LawsOfLambda

set_option linter.unusedSectionVars false

namespace ConservationLaws

open MvPolynomial Module Set Filter
open scoped Classical RealInnerProductSpace Gradient ContDiff Topology

namespace Unified

variable {E : ℕ → ℕ} {L : ℕ}

/-- **The coefficient `j` of a polynomial of degree at most `n` from its values at
`1, …, n + 1`**, with weights `a_0, …, a_n` which do not depend on the polynomial. -/
theorem exists_coeff_eq_sum_eval_succ_le (n j : ℕ) (hj : j ≤ n) :
    ∃ a : Fin (n + 1) → ℝ, ∀ {A : Type} [CommRing A] [Algebra ℝ A] (g : Polynomial A),
      g.natDegree ≤ n → g.coeff j = ∑ s, a s • g.eval (algebraMap ℝ A ((s : ℝ) + 1)) := by
  classical
  let t : Fin (n + 1) → ℝ := fun s => (s : ℝ) + 1
  have ht : Function.Injective t := fun s s' h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.vandermonde t
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ht)
  have hAV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hj' : j < n + 1 := by omega
  refine ⟨fun s => V⁻¹ ⟨j, hj'⟩ s, fun {A} _ _ g hg => ?_⟩
  have hval : ∀ s, g.eval (algebraMap ℝ A (t s))
      = ∑ k : Fin (n + 1), V s k • g.coeff k := by
    intro s
    rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, ← map_pow, mul_comm]
    simp [V, Matrix.vandermonde_apply]
  simp_rw [show ∀ s : Fin (n + 1), ((s : ℝ) + 1) = t s from fun _ => rfl, hval,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hk : ∀ k : Fin (n + 1), ∑ s, V⁻¹ ⟨j, hj'⟩ s * V s k = if k = ⟨j, hj'⟩ then 1 else 0 := by
    intro k
    have := congrFun (congrFun hAV ⟨j, hj'⟩) k
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply]
    simp [eq_comm]
  simp_rw [hk, ite_smul, one_smul, zero_smul]
  simp

/-- **Equation `pt-top` with weights of sum zero**: for a coefficient `j < r^{L+1}` of positive
degree in `x`, the combination of `coeffFam_towerS_eq_sum` can be chosen with `∑_q a_q = 0`. -/
theorem coeffFam_towerS_eq_sum_of_lt (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ}
    (hsr : s.coeff s.natDegree ≠ 0) {n N : ℕ}
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree)
    (hN : N ≤ n) (j : Fin N) (hjR : (j : ℕ) < s.natDegree ^ (L + 1)) :
    ∃ (M : ℕ) (x a : Fin (M + 1) → ℝ), ∑ q, a q = 0 ∧ ∀ θ,
      paramEquivS h0 h1 (coeffFam N (towerS s (hiddenWidths E) L).readout ((), j) θ)
        = ∑ q, a q • ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field
            (paramEquivS h0 h1 θ) (realInputS (x q)) (outO hpos h1) := by
  set R := s.natDegree ^ (L + 1) with hR
  set M := (homReadout s (hiddenWidths E) L).natDegree + R with hM
  obtain ⟨a, ha⟩ := exists_coeff_eq_sum_eval_succ_le M j (by omega)
  set c := leadConst s L
  have hc : c ≠ 0 := leadConst_ne_zero hsr L
  have htq : ∀ q : Fin (M + 1), ((q : ℝ) + 1) ≠ 0 := fun q => by positivity
  let b : Fin (M + 1) → ℝ := fun q => c⁻¹ * a q * ((q : ℝ) + 1) ^ R
  have hpoly : ((towerS s (hiddenWidths E) L).readout ()).coeff j
      = ∑ q, b q • (C (((q : ℝ) + 1) ^ R)⁻¹ *
          (homReadout s (hiddenWidths E) L).eval (C ((q : ℝ) + 1))) := by
    have e := coeff_homReadout (d := hiddenWidths E) hn L (j.isLt.trans_le hN)
    have e' : ((towerS s (hiddenWidths E) L).readout ()).coeff j
        = C c⁻¹ * (homReadout s (hiddenWidths E) L).coeff j := by
      rw [e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rw [e', ha _ (Nat.le_add_right _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MvPolynomial.algebraMap_eq, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← C_mul, ← C_mul]
    congr 2
    have := pow_ne_zero R (htq q)
    simp only [b]
    field_simp
  refine ⟨M, fun q => ((q : ℝ) + 1)⁻¹, b, ?_, fun θ => ?_⟩
  · have hX := ha ((Polynomial.X : Polynomial ℝ) ^ R)
      (by rw [Polynomial.natDegree_X_pow]; exact Nat.le_add_left _ _)
    rw [Polynomial.coeff_X_pow, ite_eq_right (by omega : (j : ℕ) ≠ R)] at hX
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul] at hX
    have e : ∑ q, b q = c⁻¹ * ∑ q, a q * ((q : ℝ) + 1) ^ R := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp only [b]; ring
    rw [e, ← hX, mul_zero]
  show paramEquivS h0 h1 (polyEval (fun i => pderiv i
    (((towerS s (hiddenWidths E) L).readout ()).coeff j)) θ) = _
  rw [hpoly, polyEval_pderiv_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, field_paramEquivS h0 h1 hpos s (htq q)]

/-- **A function whose gradient pairs to a constant with the fields is near a generic parameter a
function of the balances of case (S)** (compare `exists_eq_comp_balS`), when
`N = r(r - p) ≤ r^{L+1}`. -/
theorem exists_eq_comp_balS_of_const (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ} {p : ℕ}
    (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (hd : ∀ i < L, 2 ≤ E (i + 1))
    (hNR : s.natDegree * (s.natDegree - p) ≤ s.natDegree ^ (L + 1)) :
    ∃ g : (towerGraph E (L + 1)).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (towerGraph E (L + 1)).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (towerGraph E (L + 1)).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∃ κ : ℝ, ∀ x o,
          ⟪∇ H θ, ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field θ x o⟫ = κ) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ
            → ℝ), IsOpen W ∧ ∃ Ψ : (_ → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun b => balS h0 h1 s b θ) ∈ W ∧ H θ = Ψ fun b => balS h0 h1 s b θ := by
  have hr0 : s.natDegree ≠ 0 := by omega
  have hN : (s.natDegree - 1) * (s.natDegree - p) < s.natDegree * (s.natDegree - p) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  -- independence of the balances somewhere, and injectivity of `nb`
  have hli0 : (∃ θ, (towerS s (hiddenWidths E) L).LowerIndep θ) ∧
      Function.Injective (towerS s (hiddenWidths E) L).nb := by
    cases L with
    | zero => exact ⟨⟨0, seedSys_lowerIndep _⟩, seedSys_nb_injective⟩
    | succ ℓ =>
      have hg := towerS_good (d := hiddenWidths E) hr hp hsp hgap hN ℓ fun i hi => hd i (by omega)
      exact ⟨⟨_, hg.lowerIndep.choose_spec.layer hg.nb_injective hr0 (V := fun _ => 1)
        fun _ => ⟨⟨0, hpos ⟨ℓ + 2, by omega⟩⟩, one_ne_zero⟩⟩, fun _ _ h => h⟩
  obtain ⟨⟨θl, hθl⟩, hnb⟩ := hli0
  set N := s.natDegree * (s.natDegree - p) with hNdef
  set Φ := paramEquivS h0 h1 with hΦ
  set F := coeffFamily h0 h1 s N with hF
  have hl : 1 ≤ hiddenWidths E L := hpos ⟨L + 1, by omega⟩
  obtain ⟨θ₁, hθ₁⟩ := towerS_complete (d := hiddenWidths E) hr hp hsp hgap hN L hd hl
  obtain ⟨g1, hg1, hg1θ, hg1le⟩ := exists_analytic_le_lieDim (B := F.gens)
    (fun k => analyticOnNhd_coeffFamily_field k.1 k.2) (Φ θ₁)
  obtain ⟨P, hP0, hP⟩ := hθl.exists_poly
  set Q : MvPolynomial (towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L)) ℝ :=
    rename Sum.inl P * ∏ k, X (Sum.inr k) with hQ
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).2 hP0)
      (Finset.prod_ne_zero_iff.2 fun k _ => X_ne_zero _)
  refine ⟨fun η => g1 η * eval (Φ.symm η) Q,
    hg1.mul (AnalyticOnNhd.eval_continuousLinearMap Φ.symm.toContinuousLinearMap Q), ?_, ?_⟩
  · -- a parameter where `g ≠ 0`
    have ho : IsOpen {θ | g1 (Φ θ) ≠ 0} :=
      isOpen_ne_fun (hg1.continuous.comp Φ.continuous) continuous_const
    obtain ⟨θ₂, hθ₂1, hθ₂Q⟩ :=
      (dense_setOf_eval_ne_zero hQ0).inter_open_nonempty _ ho ⟨θ₁, hg1θ⟩
    exact ⟨Φ θ₂, mul_ne_zero hθ₂1 (by rwa [ContinuousLinearEquiv.symm_apply_apply])⟩
  intro θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  -- at a parameter with `g ≠ 0`: the rank is `D - S'` and the balances are independent
  have hcardD : finrank ℝ (towerGraph E (L + 1)).Param
      = Fintype.card (towerIdxS (hiddenWidths E) L) + hiddenWidths E L :=
    finrank_param_towerGraphS h0 h1
  have hgood : ∀ η, g1 η * eval (Φ.symm η) Q ≠ 0 →
      F.lieRank η + Fintype.card ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ) = finrank ℝ (towerGraph E (L + 1)).Param ∧
        LinearIndependent ℝ fun b => ∇ (balS h0 h1 s b) η := by
    intro η hη
    have hQη := right_ne_zero_of_mul hη
    simp only [hQ, map_mul, map_prod, eval_rename, eval_X] at hQη
    have hPη := left_ne_zero_of_mul hQη
    have hwη := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hQη)
    have hli := hP _ hPη
    have e : Sum.elim (Φ.symm η ∘ Sum.inl) (Φ.symm η ∘ Sum.inr) = Φ.symm η :=
      Sum.elim_comp_inl_inr _
    have hup := FeatSys.lieDim_add_card_le (N := N) (towerS_laws _ L) hr0 hnb hli
      (w := Φ.symm η ∘ Sum.inr) fun t => hwη _ (Finset.mem_univ _)
    rw [e] at hup
    have hη' : η = Φ (Φ.symm η) := (ContinuousLinearEquiv.apply_symm_apply Φ η).symm
    have hrk : F.lieRank η = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [hη', lieRank_coeffFamily, ContinuousLinearEquiv.symm_apply_apply]
    have hrk1 : lieDim F.gens (Φ θ₁) = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁ := by
      rw [← Family.lieRank_eq, lieRank_coeffFamily]
    have hrk2 : lieDim F.gens η = lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [← Family.lieRank_eq, hrk]
    have hlow : lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁
        ≤ lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) (Φ.symm η) := by
      rw [← hrk1, ← hrk2]; exact hg1le η (left_ne_zero_of_mul hη)
    refine ⟨?_, ?_⟩
    · rw [hrk, hcardD, Fintype.card_sum]
      have : Fintype.card (towerIdxS (hiddenWidths E) L) + hiddenWidths E L ≤
          lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ₁ + Fintype.card (towerS s (hiddenWidths E) L).κ + Fintype.card (towerS s (hiddenWidths E) L).τ := hθ₁
      omega
    · have hind := (FeatSys.LowerIndep.readoutBal hli hnb hr0 (w := Φ.symm η ∘ Sum.inr)
        fun t => hwη _ (Finset.mem_univ _))
      rw [e] at hind
      have := hind.map' Φ.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
      convert this using 1
      funext b
      exact gradient_balS b η
  obtain ⟨hK0, hli0⟩ := hgood θ₀ hθ₀
  have hO : {η | g1 η * eval (Φ.symm η) Q ≠ 0} ∈ 𝓝 θ₀ :=
    (isOpen_ne_fun (hg1.continuous.mul
      ((AnalyticOnNhd.eval_continuousLinearMap Φ.symm.toContinuousLinearMap Q).continuous))
      continuous_const).mem_nhds hθ₀
  have hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀ := by
    filter_upwards [hO] with θ hθ
    have := (hgood θ hθ).1
    omega
  -- the laws of the real network are laws of the coefficient fields
  have hsr : s.coeff s.natDegree ≠ 0 := coeff_natDegree_ne_zero_of_lt hp
  have hGorth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0 := by
    intro θ hθ x i
    obtain ⟨κ, hκ⟩ := hHorth θ hθ
    obtain ⟨M, xs, a, ha0, hk⟩ := coeffFam_towerS_eq_sum_of_lt h0 h1 hpos hsr (le_of_gap hp hgap)
      le_rfl i (lt_of_lt_of_le i.isLt hNR)
    rw [coeffFamily_field, hk, ContinuousLinearEquiv.apply_symm_apply, inner_sum]
    simp_rw [inner_smul_right, hκ]
    rw [← Finset.sum_mul, ha0, zero_mul]
  exact Family.exists_eq_comp_of_laws (F := F) (fun x i => contDiff_coeffFamily_field x i) hK hU
    hθ₀U (δ := fun b => balS h0 h1 s b) (fun b => ((contDiff_balS b).of_le (by exact_mod_cast le_top)).contDiffOn)
    (fun b θ _ x i => inner_gradient_balS_field b θ i) hli0 hK0 hHc hGorth

/-- The same statement in terms of the `Λ_{ℓ,k}`, `2 ≤ ℓ ≤ L + 1` (compare
`exists_eq_comp_Lambda_towerGraph`). -/
theorem exists_eq_comp_Lambda_towerGraph_of_const (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ} {p : ℕ}
    (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (hd : ∀ i < L, 2 ≤ E (i + 1))
    (hNR : s.natDegree * (s.natDegree - p) ≤ s.natDegree ^ (L + 1)) :
    ∃ g : (towerGraph E (L + 1)).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (towerGraph E (L + 1)).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (towerGraph E (L + 1)).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∃ κ : ℝ, ∀ x o,
          ⟪∇ H θ, ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field θ x o⟫ = κ) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden (layerWidths E (L + 1)) → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden (layerWidths E (L + 1)) → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden (layerWidths E (L + 1)) =>
              Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨g, hg, hg0, hmain⟩ := exists_eq_comp_balS_of_const h0 h1 hpos hr hp hsp hgap hd hNR
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ U hU hθ₀U H hHc hHorth => ?_⟩
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := hmain θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  -- the neuron of each balance
  have hb : ∀ b, ∃ v : UpperHidden (layerWidths E (L + 1)), ∀ η,
      balS h0 h1 s b η = Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 η := by
    intro b
    obtain ⟨v, hv2, hvl, hv⟩ := eval_readoutBal_towerS h0 h1 s b
    refine ⟨⟨v, hv2, by omega⟩, fun η => ?_⟩
    have := hv ((paramEquivS h0 h1).symm η)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at this
  choose vb hvb using hb
  let ρ : (UpperHidden (layerWidths E (L + 1)) → ℝ) →L[ℝ]
      ((towerS s (hiddenWidths E) L).κ ⊕ (towerS s (hiddenWidths E) L).τ → ℝ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (vb b)
  refine ⟨V, hV, ρ ⁻¹' W, hW.preimage ρ.continuous, Ψ ∘ ρ,
    hΨ.comp ρ.contDiff.contDiffOn (fun _ h => h), fun θ hθ => ?_⟩
  have e : ρ (fun v : UpperHidden (layerWidths E (L + 1)) =>
      Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) = fun b => balS h0 h1 s b θ :=
    funext fun b => (hvb b θ).symm
  refine ⟨?_, ?_⟩
  · show ρ _ ∈ W
    rw [e]; exact (hVW θ hθ).1
  · show H θ = Ψ (ρ _)
    rw [e]; exact (hVW θ hθ).2

end Unified

namespace layered

variable {h : ℕ}

/-- **A function whose gradient pairs to a constant with the fields is near a generic parameter a
function of the `Λ_{ℓ,k}`** (compare `exists_eq_comp_Lambda_of_poly`), for `r(r - p) ≤ r^{h-1}`. -/
theorem exists_eq_comp_Lambda_of_poly_of_const (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hNR : s.natDegree * (s.natDegree - p) ≤ s.natDegree ^ (h - 1)) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∃ κ : ℝ, ∀ x o,
          ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = κ) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden d → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden d → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden d => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 + 1 := ⟨h - 2, by omega⟩
  set E : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1 with hE
  have hEi : ∀ i (hi : i < L + 1 + 1 + 1), E i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have e : d = Unified.layerWidths E (L + 1) := funext fun ℓ => (hEi ℓ ℓ.isLt).symm
  have h0 : E 0 = 1 := (hEi 0 (by omega)).trans hfirst
  have h1 : E (L + 2) = 1 := (hEi (L + 2) (by omega)).trans hlast
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths E (L + 1) ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have hd' : ∀ i < L, 2 ≤ E (i + 1) := fun i hi => by
    rw [hEi (i + 1) (by omega)]
    exact hd _ (by simp) (by simp; omega)
  have key : ∀ d' : Fin (L + 1 + 1 + 1) → ℕ, d' = Unified.layerWidths E (L + 1) →
      ∃ g : (layered d' False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d' False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d' False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∃ κ : ℝ, ∀ x o,
          ⟪∇ H θ, ((layered d' False).family (fun z => s.eval z) ∅).field θ x o⟫ = κ) →
        ∃ V ∈ 𝓝 θ₀, ∃ W : Set (UpperHidden d' → ℝ), IsOpen W ∧
          ∃ Ψ : (UpperHidden d' → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
          ∀ θ ∈ V, (fun v : UpperHidden d' => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            H θ = Ψ fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ := by
    rintro _ rfl
    exact Unified.exists_eq_comp_Lambda_towerGraph_of_const h0 h1 hpos' hr hp hsp hgap hd'
      (by simpa using hNR)
  exact key d e

/-- **The gradient of a function whose gradient pairs to a constant with the fields** (compare
`gradient_eq_sum_zeta_of_poly`): near a generic parameter, `∇K = ∑_v T_v(Λ) ζ_v` over the hidden
neurons of the layers `2, …, h - 1`, with `T_v` continuous. -/
theorem gradient_eq_sum_zeta_of_const (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hNR : s.natDegree * (s.natDegree - p) ≤ s.natDegree ^ (h - 1)) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → ∀ U : Set (layered d False).Param, IsOpen U → θ₀ ∈ U →
      ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
        (∀ θ ∈ U, ∃ κ : ℝ, ∀ x o,
          ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = κ) →
        ∃ V : Set (layered d False).Param, IsOpen V ∧ θ₀ ∈ V ∧ V ⊆ U ∧
          ∃ W : Set (UpperHidden d → ℝ), IsOpen W ∧
          ∃ T : UpperHidden d → (UpperHidden d → ℝ) → ℝ, (∀ v, ContinuousOn (T v) W) ∧
          ∀ θ ∈ V, (fun v : UpperHidden d => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) ∈ W ∧
            ∇ H θ = ∑ v : UpperHidden d,
              T v (fun v => Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 θ) •
                Graph.zeta 1 0 (s.natDegree : ℝ) v.1 θ := by
  obtain ⟨g, hg, hg0, hmain⟩ := exists_eq_comp_Lambda_of_poly_of_const hh d hfirst hlast hpos hd hr hp hsp hgap hNR
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ U hU hθ₀U H hHc hHorth => ?_⟩
  obtain ⟨V, hV, W, hW, Ψ, hΨ, hVW⟩ := hmain θ₀ hθ₀ U hU hθ₀U H hHc hHorth
  obtain ⟨V₀, hV₀V, hV₀o, hθ₀V₀⟩ := mem_nhds_iff.1 (Filter.inter_mem hV (hU.mem_nhds hθ₀U))
  refine ⟨V₀, hV₀o, hθ₀V₀, fun θ hθ => (hV₀V hθ).2, W, hW,
    fun v w => fderiv ℝ Ψ w (Pi.single v 1), fun v => ?_, fun θ hθ => ⟨(hVW θ (hV₀V hθ).1).1, ?_⟩⟩
  · exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single v 1)).continuous.comp_continuousOn
      (hΨ.continuousOn_fderiv_of_isOpen hW le_rfl))
  · exact Graph.gradient_eq_sum_zeta_of_eq_comp (fun v : UpperHidden d => v.1) _ hW hΨ
      (Filter.mem_of_superset (hV₀o.mem_nhds hθ) fun θ' h => (hV₀V h).1)
      fun θ' h => hVW θ' h

end layered

end ConservationLaws
