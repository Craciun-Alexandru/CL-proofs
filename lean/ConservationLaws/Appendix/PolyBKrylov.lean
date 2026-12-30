/-
Lemmas `app-bias-lem:krylov` and `app-bias-lem:E` at a generic slow point.
Paper: Appendix E (`appendix/e-polynomial.tex`), Section `app-bias-sec`.

For a network with one input, one output, biases and `h + 1 ≥ 2` layers, with polynomial
activation `σ = P` of degree `≥ 2`, the slow point is `y = (b, ϑ)` (biases of the first layer and
the parameter of the tail `G`), and the fast fields are `(P_t, Q_t)` with
`P_t = t ∇_z F(t v; y)` (`PolyFrame.aux`, `PolyNet.gN`, `PolyNet.qN`).

* `PolyBKrylov.krylov`: **Lemma `app-bias-lem:krylov`**: there is a real-analytic function `g ≢ 0`
  of `y` such that wherever `g(y) ≠ 0` the Lie algebra of the frozen fields contains fields
  `V_i = (∂_{v_i}, g_i)` with `g_i` linear in `v`, and `∇_z F(0; y) ≠ 0`.
* `PolyBKrylov.lemmaE`: **Lemma `app-bias-lem:E`** at the points where the same kind of function
  does not vanish: for `λ = (β, κ)` orthogonal to `E_F(y)`, if `σ` is not of the form
  `a (z - z_0)^r + c`, then `β = 0` and `⟨κ, ∇_ϑ G(A; ϑ)⟩ = 0` for all `A`; if `σ = a z^r + c`,
  then `β_i = μ_i b_i` and `r Σ_i μ_i (A_i - c) ∂_{A_i} G + ⟨κ, ∇_ϑ G⟩ = 0`.

The genericity: the Krylov condition and the nondegeneracy conditions of the proof of Lemma
`app-bias-lem:E` hold at the witness `app-bias-eq:chain` (`PolyWitness.exists_witness`); each of
them follows from the nonvanishing of an analytic function of `y` which does not vanish there
(a Krylov determinant and values `G_i(A; ϑ)`, `G_i + G_k` at fixed inputs `A`).
-/
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.ReadingPower
import ConservationLaws.Poly.BiasStep
import ConservationLaws.Poly.IsoScale

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.PolyBKrylov

open PolySplit PolyFrame PolyLine PolyNet PolyRead Graph Finset Module _root_.Polynomial Set Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}
variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-! ### Analyticity in the slow point -/

/-- The partial derivative `D_v g(0, y)` is analytic in `y`. -/
theorem analyticAt_partial {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : V × Y → V} (hg : AnalyticOnNhd ℝ g univ) (y : Y) :
    AnalyticAt ℝ (fun y => fderiv ℝ (fun w => g (w, y)) 0) y := by
  have e : (fun y => fderiv ℝ (fun w => g (w, y)) 0) =
      fun y => (fderiv ℝ g (0, y)).comp (ContinuousLinearMap.inl ℝ V Y) := by
    funext y
    have h1 : HasFDerivAt (fun w : V => (w, y)) (ContinuousLinearMap.inl ℝ V Y) 0 :=
      (hasFDerivAt_id (0 : V)).prodMk (hasFDerivAt_const y 0)
    exact ((hg (0, y) (mem_univ _)).differentiableAt.hasFDerivAt.comp 0 h1).fderiv
  rw [e]
  have hf : AnalyticAt ℝ (fun y : Y => fderiv ℝ g (0, y)) y :=
    (hg.fderiv (0, y) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)
  exact ((ContinuousLinearMap.compL ℝ V (V × Y) V).flip
    (ContinuousLinearMap.inl ℝ V Y)).analyticAt _ |>.comp hf

/-- The Krylov vectors `(-L)^j e`, `e = g(0, y)`, `L = D_v g(0, y)`, are analytic in `y`. -/
theorem analyticAt_krylov {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : V × Y → V} (hg : AnalyticOnNhd ℝ g univ) (j : ℕ) (y : Y) :
    AnalyticAt ℝ (fun y => ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j) (g (0, y))) y := by
  have hL : AnalyticAt ℝ (fun y => (-fderiv ℝ (fun w => g (w, y)) 0) ^ j) y :=
    (analyticAt_partial hg y).fun_neg.fun_pow j
  have he : AnalyticAt ℝ (fun y : Y => g (0, y)) y :=
    (hg (0, y) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)
  have hb := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).analyticAt_bilinear
    ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j, g (0, y))
  exact AnalyticAt.comp (g := fun q : (V →L[ℝ] V) × V => q.1 q.2)
    (f := fun y => ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j, g (0, y))) hb (hL.prod he)

theorem analyticAt_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℝ} {x : X} (hM : ∀ i j, AnalyticAt ℝ (fun x => M x i j) x) :
    AnalyticAt ℝ (fun x => (M x).det) x := by
  have e : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℝ) * ∏ i, M x (σ i) i :=
    funext fun x => Matrix.det_apply' _
  rw [e]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  exact AnalyticAt.fun_mul analyticAt_const
    (Finset.analyticAt_fun_prod (f := fun i x => M x (σ i) i) Finset.univ fun i _ => hM _ _)

/-- **Spanning is generic**: if vectors `u_j(y) ∈ ℝ^m`, analytic in `y`, span `ℝ^m` at `y₁`, there
is an analytic function of `y`, nonzero at `y₁`, wherever it does not vanish they span. -/
theorem exists_analytic_span {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
    {u : Y → ℕ → (Fin m → ℝ)} (hu : ∀ j y, AnalyticAt ℝ (fun y => u y j) y) {y₁ : Y}
    (h1 : Submodule.span ℝ (range (u y₁)) = ⊤) :
    ∃ gK : Y → ℝ, AnalyticOnNhd ℝ gK univ ∧ gK y₁ ≠ 0 ∧
      ∀ y, gK y ≠ 0 → Submodule.span ℝ (range (u y)) = ⊤ := by
  obtain ⟨F, hli, -⟩ := TwoScale.exists_fin_linearIndependent (u y₁)
  have hn : finrank ℝ (Submodule.span ℝ (range (u y₁))) = m := by
    rw [h1, finrank_top, Module.finrank_fin_fun]
  let G : Fin m → ℕ := fun k => F (Fin.cast hn.symm k)
  let M : Y → Matrix (Fin m) (Fin m) ℝ := fun y => Matrix.of fun k i => u y (G k) i
  have hdet : ∀ y, LinearIndependent ℝ (fun k => u y (G k)) ↔ (M y).det ≠ 0 := by
    intro y
    have e : (M y).row = fun k => u y (G k) := rfl
    rw [← e, Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  refine ⟨fun y => (M y).det, fun y _ => analyticAt_det fun k i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).analyticAt _).comp
      (hu (G k) y), ?_, fun y hy => ?_⟩
  · exact (hdet y₁).1 (hli.comp (Fin.cast hn.symm) (Fin.cast_injective _))
  · have htop := ((hdet y).2 hy).span_eq_top_of_card_eq_finrank' (by simp)
    refine eq_top_iff.mpr (htop.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨G k, rfl⟩

/-- **The Krylov condition is generic**: if it holds at one slow point, there is an analytic
function of `y`, nonzero at this point, wherever it does not vanish the condition holds. -/
theorem exists_analytic_kry {y₁ : Yt d wb} (hK : Kry hd hd0 hh P y₁) :
    ∃ gK : Yt d wb → ℝ, AnalyticOnNhd ℝ gK univ ∧ gK y₁ ≠ 0 ∧
      ∀ y, gK y ≠ 0 → Kry hd hd0 hh P y :=
  exists_analytic_span (u := fun y j =>
    ((-fderiv ℝ (fun w => gN hd hd0 hh (σP P) (w, y)) 0) ^ j) (gN hd hd0 hh (σP P) (0, y)))
    (fun j y => analyticAt_krylov (analyticOnNhd_gN (wb := wb) hd hd0 hh P) j y) hK

theorem analyticAt_Gi (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) (ϑ : (layered (dt d) wb).Param) :
    AnalyticAt ℝ (fun ϑ => Gi hd (σP P) ϑ (tin A) i) ϑ := by
  have hσ' : AnalyticOnNhd ℝ (deriv (σP P)) univ := by
    have : deriv (σP P) = fun z => (derivative P).eval z := funext fun z => Polynomial.deriv P
    rw [this]; exact analyticOnNhd_poly _
  unfold Gi
  refine Finset.analyticAt_fun_sum _ fun t _ => AnalyticAt.fun_mul ?_
    (Graph.analyticAt_back (analyticOnNhd_poly P) hσ' _ _ _ ϑ)
  rw [weight_eq_weightL]
  exact (weightL (G := layered (dt d) wb) _ t).analyticAt ϑ

/-- **The nondegeneracy conditions are generic.** -/
theorem exists_analytic_gne {ϑ₁ : (layered (dt d) wb).Param} (hG : Gne hd P ϑ₁) :
    ∃ gG : (layered (dt d) wb).Param → ℝ, AnalyticOnNhd ℝ gG univ ∧ gG ϑ₁ ≠ 0 ∧
      ∀ ϑ, gG ϑ ≠ 0 → Gne hd P ϑ := by
  choose A hA using hG.1
  have hB : ∀ p : Fin (dt d 0) × Fin (dt d 0), ∃ B : Fin (dt d 0) → ℝ,
      P.natDegree = 2 → p.1 ≠ p.2 →
        Gi hd (σP P) ϑ₁ (tin B) p.1 + Gi hd (σP P) ϑ₁ (tin B) p.2 ≠ 0 := by
    intro p
    by_cases h2 : P.natDegree = 2
    · by_cases hne : p.1 ≠ p.2
      · obtain ⟨B, hB⟩ := hG.2 h2 p.1 p.2 hne
        exact ⟨B, fun _ _ => hB⟩
      · exact ⟨0, fun _ h => absurd h hne⟩
    · exact ⟨0, fun h => absurd h h2⟩
  choose B hBs using hB
  let f2 : Fin (dt d 0) × Fin (dt d 0) → (layered (dt d) wb).Param → ℝ := fun p ϑ =>
    if P.natDegree = 2 ∧ p.1 ≠ p.2 then
      Gi hd (σP P) ϑ (tin (B p)) p.1 + Gi hd (σP P) ϑ (tin (B p)) p.2 else 1
  refine ⟨fun ϑ => (∏ i, Gi hd (σP P) ϑ (tin (A i)) i) * ∏ p, f2 p ϑ, fun ϑ _ => ?_, ?_,
    fun ϑ hϑ => ⟨fun i => ⟨A i, ?_⟩, fun h2 i k hik => ⟨B (i, k), ?_⟩⟩⟩
  · refine (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_Gi hd P _ _ ϑ).mul
      (Finset.analyticAt_fun_prod _ fun p _ => ?_)
    by_cases hc : P.natDegree = 2 ∧ p.1 ≠ p.2
    · simp only [f2, hc, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      exact (analyticAt_Gi hd P _ _ ϑ).add (analyticAt_Gi hd P _ _ ϑ)
    · simp only [f2, hc, ↓reduceIte]
      exact analyticAt_const
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hA i)
      (Finset.prod_ne_zero_iff.2 fun p _ => ?_)
    by_cases hc : P.natDegree = 2 ∧ p.1 ≠ p.2
    · simp only [f2, hc, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      exact hBs p hc.1 hc.2
    · simp only [f2, hc, ↓reduceIte]
      exact one_ne_zero
  · exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hϑ) i (Finset.mem_univ _)
  · have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hϑ) (i, k) (Finset.mem_univ _)
    simpa only [f2, h2, ne_eq, hik, not_false_eq_true, and_self, ↓reduceIte] using this

/-- A generic slow point satisfies the Krylov condition and the nondegeneracy conditions. -/
theorem exists_analytic_generic (hwb : wb) (hn2 : 2 ≤ P.natDegree) :
    ∃ g : Yt d wb → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ y, g y ≠ 0) ∧
      ∀ y, g y ≠ 0 → Kry hd hd0 hh P y ∧ Gne hd P y.2 := by
  obtain ⟨y₁, hK, hG⟩ := PolyWitness.exists_witness hd hd0 hh P hwb hn2
  obtain ⟨gK, hgKa, hgK1, hgK⟩ := exists_analytic_kry hd hd0 hh P hK
  obtain ⟨gG, hgGa, hgG1, hgG⟩ := exists_analytic_gne hd P hG
  refine ⟨fun y => gK y * gG y.2, fun y _ => (hgKa y (mem_univ _)).mul
    ((hgGa y.2 (mem_univ _)).comp analyticAt_snd), ⟨y₁, mul_ne_zero hgK1 hgG1⟩,
    fun y hy => ⟨hgK y (left_ne_zero_of_mul hy), hgG y.2 (right_ne_zero_of_mul hy)⟩⟩

/-! ### The two lemmas -/

/-- From a constant frame `(c_j, Ω_j v)` to the fields `(∂_{v_i}, g_i)` with `g_i` linear. -/
theorem frame_std {y : Yt d wb} (hF : Frm hd hd0 hh P y) :
    ∃ Ωs : Fin (dt d 0) → Vt d →L[ℝ] Yt d wb, ∀ i,
      LieSpan (aux (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) y)
        fun p => (Pi.single i 1, Ωs i p.1) := by
  obtain ⟨n, c, Ω, hC⟩ := hF
  have : Nonempty (Fin (dt d 0)) := ⟨⟨0, hd 1⟩⟩
  have : Nonempty (Fin n) := c.index_nonempty
  refine ⟨fun i => ∑ j, c.repr (Pi.single i 1) j • Ω j, fun i => ?_⟩
  have h := LieSpan.sum Finset.univ Finset.univ_nonempty fun j _ =>
    (hC j).smul (c.repr (Pi.single i 1) j)
  convert h using 1
  funext p
  simp only [Finset.sum_apply, Pi.smul_apply, ConstFrame.frameField]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst]
    exact (c.sum_repr (Pi.single i 1)).symm
  · simp [Prod.snd_sum]

/-- **Lemma `app-bias-lem:krylov`.** For the fast fields `(P_t, Q_t)` of a network with one input,
one output, biases and at least two layers, with a polynomial activation of degree `≥ 2`, there is
a real-analytic function `g ≢ 0` of the slow point `y` such that for every `y` with `g(y) ≠ 0` the
Lie algebra of the fields `(P_t(·, y), Q_t(·, y))` contains fields `V_i = (∂_{v_i}, g_i)` with
`g_i` linear in `v`, and `∇_z F(0; y) ≠ 0`. -/
theorem krylov (hwb : wb) (hn2 : 2 ≤ P.natDegree) :
    ∃ g : Yt d wb → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ y, g y ≠ 0) ∧
      ∀ y, g y ≠ 0 →
        (∃ Ωs : Fin (dt d 0) → Vt d →L[ℝ] Yt d wb, ∀ i,
          LieSpan (aux (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) y)
            fun p => (Pi.single i 1, Ωs i p.1)) ∧
        gN hd hd0 hh (σP P) (0, y) ≠ 0 := by
  obtain ⟨g, hga, hg0, hg⟩ := exists_analytic_generic hd hd0 hh P hwb hn2
  refine ⟨g, hga, hg0, fun y hy => ⟨frame_std hd hd0 hh P (frm_of_kry hd hd0 hh P y (hg y hy).1),
    PolyBias.gN_ne_zero_of_kry hd hd0 hh P y (hg y hy).1⟩⟩

/-- **Lemma `app-bias-lem:E`.** For a network with one input, one output, biases and at least two
layers, with a polynomial activation `σ = P` of degree `r ≥ 2`, there is a real-analytic function
`g ≢ 0` of the slow point `y = (b, ϑ)` such that for every `y` with `g(y) ≠ 0` and every
`λ = (β, κ)` vanishing on `E_F(y)`:
* if `σ` is not of the form `a (z - z_0)^r + c`, then `β = 0` and `⟨κ, ∇_ϑ G(A; ϑ)⟩ = 0` for all
  `A`;
* if `σ = a z^r + c`, there are numbers `μ_i` with `β_i = μ_i b_i` and
  `r Σ_i μ_i (A_i - c) ∂_{A_i} G(A; ϑ) + ⟨κ, ∇_ϑ G(A; ϑ)⟩ = 0` for all `A`. -/
theorem lemmaE (hwb : wb) (hn2 : 2 ≤ P.natDegree) :
    ∃ g : Yt d wb → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ y, g y ≠ 0) ∧
      ∀ y, g y ≠ 0 → ∀ lam : Yt d wb →L[ℝ] ℝ,
        (∀ η ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y,
          lam η = 0) →
        ((∀ z₀, P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)) →
          (∀ r : FB d wb, lam (Pi.single r 1, 0) = 0) ∧
            ∀ A, lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A)
              (outT hd hh)) = 0) ∧
        (∀ a c : ℝ, P = C a * X ^ P.natDegree + C c →
          ∃ μ : Fin (dt d 0) → ℝ, (∀ r : FB d wb, lam (Pi.single r 1, 0) = μ r.1 * bfull y.1 r.1) ∧
            ∀ A, ∑ i, (P.natDegree : ℝ) * μ i * (A i - c) * Gi hd (σP P) y.2 (tin A) i
              + lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A)
                (outT hd hh)) = 0) := by
  obtain ⟨g, hga, hg0, hg⟩ := exists_analytic_generic hd hd0 hh P hwb hn2
  refine ⟨g, hga, hg0, fun y hy lam hlam => ⟨fun hnot => ?_, fun a c hP => ?_⟩⟩
  · exact lam_targets hd hd0 hh P hn2 (fun z₀ _ => hnot z₀) y
      (frm_of_kry hd hd0 hh P y (hg y hy).1) (hg y hy).2 lam hlam
  · exact lam_targets_power hd hd0 hh P hn2 hP y (frm_of_kry hd hd0 hh P y (hg y hy).1)
      (hg y hy).2 lam hlam

end ConservationLaws.Appendix.PolyBKrylov
