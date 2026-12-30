/-
Section `an-minimal` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
without biases and with `q ≠ 0`: the data of the activation for every power `k ≠ 1`.

"If `1, σ, σ^k` are independent over `ℂ(z)` this contradicts Lemma `an-dil` after using (2).
Otherwise `σ^k = Aσ + B` ... without biases and `q ≠ 0`, the identity for `B` fixes `a, b`.
Hence (4) applies to `R(A - a)` ... Without biases we get `czσ' = σ^k - aσ`. For `k = 0`
Taylor expansion yields a polynomial. Otherwise `c ≠ 0` and `σ^{1-k}` solves a linear Euler
equation with constant forcing ... Thus `σ'/σ` is rational, contradicting `q ≠ 0`."
-/
import ConservationLaws.Algebraic.NetU
import ConservationLaws.Algebraic.Class
import ConservationLaws.Algebraic.NonLaurent

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation
  ConservationLaws.AnalyticStatement

/-! ### Tools -/

/-- A continuous function with values in the roots of a nonzero polynomial is constant. -/
theorem const_of_poly_root {σ : ℝ → ℝ} (hσ : Continuous σ) {Q : ℝ[X]} (hQ : Q ≠ 0)
    (h : ∀ z, Q.eval (σ z) = 0) : ∀ z, σ z = σ 0 := by
  intro z
  by_contra hne
  have hiv := intermediate_value_uIcc (a := 0) (b := z) hσ.continuousOn
  have hinf : (Set.uIcc (σ 0) (σ z)).Infinite := by
    rw [Set.uIcc]
    exact Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne))
  apply hQ
  apply eq_zero_of_infinite_isRoot
  refine hinf.mono fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := hiv hy
  exact h x

/-- **The Euler equation with constant forcing.** A real-analytic solution of
`a z f' + b f = e` on the line is a constant plus one power: it is rational. -/
theorem euler_isRat {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {a b e : ℝ}
    (h0 : a ≠ 0 ∨ b ≠ 0) (h : ∀ z, a * z * deriv f z + b * f z = e) : IsRat f := by
  have hfc := continuous_of_analytic hf
  by_cases hb : b = 0
  · have ha : a ≠ 0 := h0.resolve_right (not_not.mpr hb)
    have he : e = 0 := by
      have := h 0
      rw [hb] at this
      simpa using this.symm
    have hd : ∀ z, deriv f z = 0 :=
      eq_zero_of_Ioo hf.deriv (a := 1) (b := 2) (by norm_num) (fun z hz => by
        have := h z
        rw [hb, he, zero_mul, add_zero] at this
        have hz0 : z ≠ 0 := by
          have := hz.1
          intro h0
          rw [h0] at this
          linarith
        exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha hz0))
    exact isRat_of_const (r := f 0) fun z =>
      is_const_of_deriv_eq_zero (fun x => (hf x trivial).differentiableAt) hd z 0
  · obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ z, g z = f z - e / b := ⟨fun z => f z - e / b, fun _ => rfl⟩
    have hge : g = fun z => f z - e / b := funext hg
    have hga : AnalyticOnNhd ℝ g Set.univ := by
      rw [hge]
      exact hf.sub analyticOnNhd_const
    have hgd : ∀ z, deriv g z = deriv f z := fun z => by
      rw [hge]
      exact deriv_sub_const _
    have e1 : b * (e / b) = e := mul_div_cancel₀ e hb
    have hode : ∀ z, a * z * deriv g z = -b * g z := by
      intro z
      rw [hgd, hg]
      linear_combination h z - e1
    have hconst : (∀ z, g z = 0) → IsRat f := fun hz =>
      isRat_of_const (r := e / b) fun z => by
        have := hz z
        rw [hg] at this
        linarith
    by_cases ha : a = 0
    · refine hconst fun z => ?_
      have := hode z
      rw [ha, zero_mul, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (neg_ne_zero.mpr hb)
    by_cases hz : ∀ᶠ z in 𝓝 (0 : ℝ), g z = 0
    · exact hconst fun z => hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) hz (Set.mem_univ z)
    obtain ⟨n, hn, -⟩ := order_eq (hga 0 trivial) (H := fun _ => -b / a) continuousAt_const
      (Eventually.of_forall fun z => by
        rw [sub_zero, div_mul_eq_mul_div, eq_div_iff ha]
        linear_combination hode z) hz
    have hbn : -b = n * a := (div_eq_iff ha).mp hn
    have hz' : ∀ z, z * deriv g z = n * g z := fun z =>
      mul_left_cancel₀ ha (by linear_combination hode z + g z * hbn)
    obtain ⟨K, hK⟩ := wronskian_const (y := g) (y₀ := fun z => z ^ n) (a := 1) (b := 2)
      (fun z _ => (hga z trivial).differentiableAt)
      (fun z _ => (hasDerivAt_pow n z).differentiableAt)
      (fun z hz => pow_ne_zero n (by
        have := hz.1
        intro h0
        rw [h0] at this
        linarith))
      (fun z hz => by
        have hz0 : z ≠ 0 := by
          have := hz.1
          intro h0
          rw [h0] at this
          linarith
        have e : z * ((n : ℝ) * z ^ (n - 1)) = n * z ^ n := by
          rcases n with _ | m
          · simp
          · rw [Nat.add_sub_cancel]
            ring
        rw [(hasDerivAt_pow n z).deriv]
        apply mul_left_cancel₀ hz0
        linear_combination z ^ n * hz' z - g z * e)
    have hglob := eq_zero_of_Ioo (f := fun z => g z - K * z ^ n)
      (hga.sub (analyticOnNhd_const.mul (analyticOnNhd_id.pow n))) (a := 1) (b := 2)
      (by norm_num) (fun z hz => by
        have := hK z hz
        linarith)
    refine isRat_of_mul_eq hfc (A := 1) one_ne_zero (B := C (e / b) + C K * X ^ n) fun z => ?_
    have := hglob z
    rw [hg] at this
    simp only [eval_one, one_mul, eval_add, eval_C, eval_mul, eval_pow, eval_X]
    linarith

/-- If `q ≠ 0` in `R σ' = σ - q`, no power `σ^{n+1}` is rational ("Thus `σ'/σ` is rational,
contradicting `q ≠ 0`"). -/
theorem pow_not_isRat {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP0 : P0 ≠ 0)
    (n : ℕ) : ¬ IsRat (fun z => σ z ^ (n + 1)) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  have hσc := continuous_of_analytic hσ
  have hval : ∀ z, Q.eval z * σ z ^ (n + 1) = P.eval z := fun z => by
    have h1 : σ z ^ (n + 1) = P.eval z / Q.eval z := congrFun hPQ z
    rw [h1]
    exact mul_div_cancel₀ _ (hQ z)
  have hder : ∀ z, (derivative Q).eval z * σ z ^ (n + 1)
      + Q.eval z * (((n + 1 : ℕ) : ℝ) * σ z ^ n * deriv σ z) = (derivative P).eval z := by
    intro z
    have h1 := (Q.hasDerivAt z).mul ((hσ z trivial).differentiableAt.hasDerivAt.pow (n + 1))
    have h3 : HasDerivAt (fun y => Q.eval y * σ y ^ (n + 1)) ((derivative P).eval z) z :=
      (P.hasDerivAt z).congr_of_eventuallyEq (Eventually.of_forall hval)
    have h4 := h1.unique h3
    simp only [Nat.add_sub_cancel] at h4
    exact h4
  obtain ⟨h1, h2⟩ := lin_zero hσc hnr
    (U := C ((n + 1 : ℕ) : ℝ) * Q * P * P1 + P2 * (Q * derivative P - derivative Q * P))
    (W := C ((n + 1 : ℕ) : ℝ) * Q * P * P0) (fun z => by
      have r := hrel z
      have h4 := hder z
      have hv := hval z
      simp only [eval_mul, eval_add, eval_sub, eval_C]
      linear_combination (((n + 1 : ℕ) : ℝ) * Q.eval z * P.eval z) * r
        - (P2.eval z * Q.eval z * σ z) * h4
        + (P2.eval z * (((n + 1 : ℕ) : ℝ) * Q.eval z * deriv σ z
          + (derivative Q).eval z * σ z)) * hv)
  have hQ0 : Q ≠ 0 := fun h => hQ 0 (by rw [h, eval_zero])
  have hN : C ((n + 1 : ℕ) : ℝ) ≠ (0 : ℝ[X]) :=
    C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hP : P = 0 := by
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero hN hQ0)
      · exact h4
    · exact absurd h3 hP0
  exact hnr (isRat_of_const (r := 0) fun z => by
    have := hval z
    rw [hP, eval_zero] at this
    exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp
      ((mul_eq_zero.mp this).resolve_left (hQ z)))

/-- **Lemma `an-dil` for generic scales**, for the three functions `1, σ^i, σ^j`. -/
theorem sep3g {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {i j : ℕ}
    (h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ j + p1.eval z * σ z ^ i + p0.eval z = 0) →
      p0 = 0 ∧ p1 = 0 ∧ p2 = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (s1 : ℝ) :
    ∀ᶠ s in 𝓝[≠] s1, ∀ w0 ∈ E, ∀ w1 ∈ E, ∀ w2 ∈ E,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        w0 x + w1 x * σ (s * g x) ^ i + w2 x * σ (s * g x) ^ j = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, w0 x = 0 ∧ w2 x = 0 := by
  have e3 : ∀ (a : Fin 3 → ℝ) (y : ℝ),
      ∑ t : Fin 3, a t * y ^ ((![0, i, j] : Fin 3 → ℕ) t) = a 0 + a 1 * y ^ i + a 2 * y ^ j :=
    fun a y => by
      rw [Fin.sum_univ_three]
      simp
  have hsep := sep_dense_gen (q := 3) (f := fun t z => σ z ^ ((![0, i, j] : Fin 3 → ℕ) t))
    (fun t => hσ.pow _)
    (fun P hP => by
      have e := fun t => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P t)
      have hF : AnalyticOnNhd ℝ
          (fun z => (P 0).eval z + (P 1).eval z * σ z ^ i + (P 2).eval z * σ z ^ j) Set.univ :=
        ((e 0).add ((e 1).mul (hσ.pow i))).add ((e 2).mul (hσ.pow j))
      have h0 : (fun z => (P 0).eval z + (P 1).eval z * σ z ^ i + (P 2).eval z * σ z ^ j)
          =ᶠ[𝓝 0] 0 := by
        filter_upwards [hP] with z hz
        rw [e3 (fun t => (P t).eval z) (σ z)] at hz
        exact hz
      have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) h0
      obtain ⟨h0', h1', h2'⟩ := h3 (P 0) (P 1) (P 2) fun z => by
        have := hall (Set.mem_univ z)
        simp only [Pi.zero_apply] at this
        linarith
      funext t
      fin_cases t
      · exact h0'
      · exact h1'
      · exact h2') hg hgc E hE s1
  filter_upwards [hsep] with s hs w0 hw0 w1 hw1 w2 hw2 hrel
  have key := hs ![w0, w1, w2]
    (fun t => by
      fin_cases t
      · exact hw0
      · exact hw1
      · exact hw2)
    (fun x hx => by
      rw [e3 (fun t => ![w0, w1, w2] t x) (σ (s * g x))]
      exact hrel x hx)
  exact fun x hx => ⟨key 0 x hx, key 2 x hx⟩

/-! ### The power `k = 0` -/

/-- (5) for the power `0`: `1 = c σ(u) + v σ'(u)` gives `R(u) ∈ V`. -/
theorem base_zero {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hP2 : P2 ≠ 0) (hR : P1 * RN = -(P2 * RD)) : BaseP σ 0 RN RD := by
  intro g hg hgc V _ hV
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = P0.natDegree + P1.natDegree + P2.natDegree := ⟨_, rfl⟩
  have hsep := sep_dense hσ (indep2_of_not_isRat hσ hnr) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := AnalyticOnNhd.continuousOn hg
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-(P2.eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x) - P0.eval (s * g x) * δ x)
      + (P2.eval (s * g x) * (fun _ : ℝ => c) x - P1.eval (s * g x) * δ x)
        * σ (s * g x) = 0 := by
    intro x hx
    have e1 := (powEq_nonneg le_rfl).mp (hprem x hx)
    have e2 := hrel (s * g x)
    simp only [Int.toNat_zero, pow_zero] at e1
    linear_combination (-P2.eval (s * g x)) * e1 - δ x * e2
  have hv := hs
    (fun x => -(P2.eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x) - P0.eval (s * g x) * δ x)
    (Submodule.sub_mem _ (Submodule.neg_mem _
      (eval_scale_mem s P2 (by omega) (const_mem_withOne V 1)))
      (eval_scale_mem s P0 (by omega) hδW))
    (fun x => P2.eval (s * g x) * (fun _ : ℝ => c) x - P1.eval (s * g x) * δ x)
    (Submodule.sub_mem _ (eval_scale_mem s P2 (by omega) (const_mem_withOne V c))
      (eval_scale_mem s P1 (by omega) hδW))
    hrel'
  have hP1ne : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, P1.eval (s * g x) = 0 := fun h0 =>
    hP1 (poly_zero_of_vals hgcont hgc hs0 P1 h0)
  have hP1c : ContinuousOn (fun x => P1.eval (s * g x)) (Set.Icc (0 : ℝ) 1) :=
    AnalyticOnNhd.continuousOn (eval_comp_mem_An P1 hsg)
  have hc0 : c ≠ 0 := by
    intro hc0
    have hδ0 := cancel_An (hV hδ) hP1c (fun x hx => by
      have := hv x hx
      beta_reduce at this
      rw [hc0, mul_zero] at this
      linarith) hP1ne
    exact hP2 (poly_zero_of_vals hgcont hgc hs0 P2 fun x hx => by
      have h1 := hrel' x hx
      have h2 := hv x hx
      beta_reduce at h1 h2
      rw [h2, zero_mul, add_zero, hδ0 x hx] at h1
      linarith)
  refine ⟨(-1 / c) • δ, Submodule.smul_mem _ _ hδ, ?_⟩
  have hf : (fun x => RN.eval (s * g x)
      - RD.eval (s * g x) * ((-1 / c) • δ) x) ∈ An (Set.Icc (0 : ℝ) 1) :=
    Submodule.sub_mem _ (eval_comp_mem_An RN hsg)
      ((mem_An.mp (eval_comp_mem_An RD hsg)).mul (hV (Submodule.smul_mem _ _ hδ)))
  have hz := cancel_An hf hP1c (fun x hx => by
    have e1 := hv x hx
    have e2 := congrArg (eval (s * g x)) hR
    simp only [eval_mul, eval_neg] at e2
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination c * e2 - RD.eval (s * g x) * e1) hP1ne
  intro x hx
  linarith [hz x hx]

/-! ### The separated form of (5) -/

/-- The separated form of (5) for the power `k`, when `σ^k` is a combination of `1, σ` (or,
for `k < 0`, `σ^{1-k}` is one of `1, σ^{-k}`) over the rational functions: a solution `(c, δ)`
at a generic scale gives `δ = (P₂ (a' + c b)/(b P₁))(s g)` and the identity
`P₀ (a' + c b) = P₁ e` ("separation gives `v = R(u)(A(u) - a)`,
`B(u) = b - (A(u) - a) q(u)`"). -/
def CoreP (σ : ℝ → ℝ) (k : ℤ) (P0 P1 P2 a' b e : ℝ[X]) : Prop :=
  ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ c : ℝ, ∀ δ ∈ V,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        PowEq (σ (s * g x)) k (c * σ (s * g x) + deriv σ (s * g x) * δ x)) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (b * P1).eval (s * g x) * δ x = (P2 * (a' + C c * b)).eval (s * g x)) ∧
      P0 * (a' + C c * b) = P1 * e

/-- "The identity for `B` fixes `a`. Hence (4) applies to `R(A - a)`": from the separated form
to the one-neuron property `BaseP` with a rational function which is not proportional to
`z`. -/
theorem base_finish {σ : ℝ → ℝ} {k : ℤ} {P0 P1 P2 RN RD a' b e : ℝ[X]} (hP0 : P0 ≠ 0)
    (hP1 : P1 ≠ 0) (hb : b ≠ 0) (hRcop : IsCoprime RN RD) (hRD : RD ≠ 0)
    (hRna : ∀ a : ℝ, RN ≠ C a * X * RD) (hcore : CoreP σ k P0 P1 P2 a' b e)
    (hnz : ∀ c a : ℝ, P0 * (a' + C c * b) = P1 * e →
      P2 * (a' + C c * b) ≠ C a * X * (b * P1)) :
    ∃ TN TD : ℝ[X], IsCoprime TN TD ∧ TD ≠ 0 ∧ (∀ a : ℝ, TN ≠ C a * X * TD) ∧
      BaseP σ k TN TD := by
  by_cases hex : ∃ c : ℝ, P0 * (a' + C c * b) = P1 * e
  · obtain ⟨c₀, hc₀⟩ := hex
    obtain ⟨G, TN, TD, hG, hN, hD, hcop, hTD⟩ :=
      lowest_terms (P2 * (a' + C c₀ * b)) (b * P1) (mul_ne_zero hb hP1)
    refine ⟨TN, TD, hcop, hTD, fun a ha => hnz c₀ a hc₀ ?_, ?_⟩
    · rw [hN, hD, ha]
      ring
    · intro g hg hgc V _ hV
      have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
        (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
      filter_upwards [hcore g hg hgc V hV, hne0] with s hs hs0 c δ hδ hall
      obtain ⟨h1, h2⟩ := hs c δ hδ hall
      have hcc : c = c₀ := by
        have h3 : P0 * b * C (c - c₀) = 0 := by
          rw [C_sub]
          linear_combination h2 - hc₀
        have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hP0 hb)
        exact sub_eq_zero.mp (C_eq_zero.mp h4)
      subst hcc
      have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := AnalyticOnNhd.continuousOn hg
      have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hz := cancel_An (f := fun x => TN.eval (s * g x) - TD.eval (s * g x) * δ x)
        (g := fun x => G.eval (s * g x))
        (Submodule.sub_mem _ (eval_comp_mem_An TN hsg)
          ((mem_An.mp (eval_comp_mem_An TD hsg)).mul (hV hδ)))
        (AnalyticOnNhd.continuousOn (eval_comp_mem_An G hsg))
        (fun x hx => by
          have e1 := h1 x hx
          rw [hN, hD] at e1
          simp only [eval_mul] at e1
          linear_combination -e1)
        (fun h0 => hG (poly_zero_of_vals hgcont hgc hs0 G h0)) x hx
      linarith
  · refine ⟨RN, RD, hRcop, hRD, hRna, ?_⟩
    intro g hg hgc V _ hV
    filter_upwards [hcore g hg hgc V hV] with s hs c δ hδ hall
    exact absurd ⟨c, (hs c δ hδ hall).2⟩ hex

/-! ### The powers `k ≥ 2` -/

theorem core_pos {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) {n : ℕ}
    (hq : ∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0) (hP2 : P2 ≠ 0) :
    CoreP σ (n : ℤ) P0 P1 P2 p1 p2 p0 := by
  intro g hg hgc V _ hV
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P2 * p0).natDegree + (P2 * p1).natDegree
    + (P2 * p2).natDegree + (p2 * P0).natDegree + (p2 * P1).natDegree := ⟨_, rfl⟩
  have hsep := sep_dense hσ (indep2_of_not_isRat hσ hnr) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((P2 * p0).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x - (p2 * P0).eval (s * g x) * δ x)
      + ((P2 * p1).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => c) x - (p2 * P1).eval (s * g x) * δ x)
        * σ (s * g x) = 0 := by
    intro x hx
    have e1 := (powEq_nonneg (Int.natCast_nonneg n)).mp (hprem x hx)
    rw [Int.toNat_natCast] at e1
    have e2 := hrel (s * g x)
    have e3 := hq (s * g x)
    simp only [eval_mul]
    linear_combination P2.eval (s * g x) * e3
      - P2.eval (s * g x) * p2.eval (s * g x) * e1 - p2.eval (s * g x) * δ x * e2
  have hv := hs
    (fun x => (P2 * p0).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        - (p2 * P0).eval (s * g x) * δ x)
    (Submodule.sub_mem _ (eval_scale_mem s _ (by omega) (const_mem_withOne V 1))
      (eval_scale_mem s _ (by omega) hδW))
    (fun x => (P2 * p1).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => c) x - (p2 * P1).eval (s * g x) * δ x)
    (Submodule.sub_mem _ (Submodule.add_mem _
      (eval_scale_mem s _ (by omega) (const_mem_withOne V 1))
      (eval_scale_mem s _ (by omega) (const_mem_withOne V c)))
      (eval_scale_mem s _ (by omega) hδW))
    hrel'
  have hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, (P2 * p0).eval (s * g x)
      - (p2 * P0).eval (s * g x) * δ x = 0 := fun x hx => by
    have h1 := hrel' x hx
    have h2 := hv x hx
    beta_reduce at h1 h2
    rw [h2, zero_mul, add_zero] at h1
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · have h2 := hv x hx
    simp only [eval_mul, eval_add, eval_C] at h2 ⊢
    linarith
  · have hPi : P2 * (P0 * (p1 + C c * p2) - P1 * p0) = 0 :=
      poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ fun x hx => by
        have h1 := hw x hx
        have h2 := hv x hx
        simp only [eval_mul, eval_add, eval_sub, eval_C] at h1 h2 ⊢
        linear_combination P0.eval (s * g x) * h2 - P1.eval (s * g x) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hPi).resolve_left hP2)

/-- "Without biases we get `czσ' = σ^k - aσ` ... `σ'/σ` is rational, contradicting `q ≠ 0`",
for `k ≥ 2`. -/
theorem not_prop_pos {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hq : ∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0) (hp2 : p2 ≠ 0)
    {c a : ℝ} (hS : P0 * (p1 + C c * p2) = P1 * p0)
    (hT : P2 * (p1 + C c * p2) = C a * X * (p2 * P1)) : False := by
  have hσc := continuous_of_analytic hσ
  have hpt : ∀ z, (P1 * p2).eval z * (a * z * deriv σ z + c * σ z - σ z ^ n) = 0 := by
    intro z
    have r := hrel z
    have q := hq z
    have hTz := congrArg (eval z) hT
    have hSz := congrArg (eval z) hS
    simp only [eval_mul, eval_add, eval_C, eval_X] at hTz hSz ⊢
    linear_combination (p1.eval z + c * p2.eval z) * r - deriv σ z * hTz - hSz
      - P1.eval z * q
  obtain ⟨z₁, hz₁⟩ := exists_eval_ne (mul_ne_zero hP1 hp2)
  obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => (P1 * p2).eval z)
    (Polynomial.continuous _) hz₁
  have hode := eq_zero_of_Ioo
    (f := fun z => a * z * deriv σ z + c * σ z - σ z ^ n)
    ((((analyticOnNhd_const.mul analyticOnNhd_id).mul hσ.deriv).add
      (analyticOnNhd_const.mul hσ)).sub (hσ.pow n)) hαγ
    (fun z hz => (mul_eq_zero.mp (hpt z)).resolve_left (hJ z hz))
  by_cases ha : a = 0
  · have hQ : (X ^ n - C c * X : ℝ[X]) ≠ 0 :=
      (monic_X_pow_sub ((degree_C_mul_X_le c).trans_lt
        (by exact_mod_cast (by omega : 1 < n)))).ne_zero
    have hconst := const_of_poly_root hσc hQ (fun z => by
      have := hode z
      rw [ha] at this
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      linarith)
    exact hnr (isRat_of_const hconst)
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have e : a / ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) = a := div_mul_cancel₀ a hj
    refine hNR j
      (riccati_affine (σ := fun z => σ z ^ (j + 1)) (hσ.pow (j + 1))
        (a := a / ((j + 1 : ℕ) : ℝ)) (b := 0) (c := c) (β := 0) (div_ne_zero ha hj)
        fun z => ?_)
    have hd := ((hσ z trivial).differentiableAt.hasDerivAt.pow (j + 1)).deriv
    simp only [Nat.add_sub_cancel] at hd
    have hd' : deriv (fun y => σ y ^ (j + 1)) z
        = ((j + 1 : ℕ) : ℝ) * σ z ^ j * deriv σ z := hd
    rw [hd']
    have h1 := hode z
    linear_combination (z * σ z ^ j * deriv σ z) * e + σ z ^ j * h1

/-- If `1, σ, σ^n` are independent over the rational functions, (5) for the power `n` and one
neuron has no solution at a generic scale ("this contradicts Lemma `an-dil` after using (2)"),
so the one-neuron property holds for every `TN/TD`. -/
theorem base_pos_indep {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 TN TD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP2 : P2 ≠ 0) {n : ℕ}
    (h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0) → p2 = 0) :
    BaseP σ (n : ℤ) TN TD := by
  have hσc := continuous_of_analytic hσ
  intro g hg hgc V _ hV
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = P0.natDegree + P1.natDegree + P2.natDegree := ⟨_, rfl⟩
  have hsep := sep3g hσ (i := 1) (j := n)
    (fun p0 p1 p2 h => by
      have h' : ∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0 := fun z => by
        have := h z
        rw [pow_one] at this
        exact this
      have hp2 := h3 p0 p1 p2 h'
      obtain ⟨h1, h2⟩ := lin_zero hσc hnr (U := p1) (W := p0) (fun z => by
        have := h' z
        rw [hp2, eval_zero, zero_mul, zero_add] at this
        linarith)
      exact ⟨h2, h1, hp2⟩) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  exfalso
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have key := hs
    (fun x => P0.eval (s * g x) * δ x)
    (eval_scale_mem s P0 (by omega) hδW)
    (fun x => P1.eval (s * g x) * δ x - P2.eval (s * g x) * (fun _ : ℝ => c) x)
    (Submodule.sub_mem _ (eval_scale_mem s P1 (by omega) hδW)
      (eval_scale_mem s P2 (by omega) (const_mem_withOne V c)))
    (fun x => P2.eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x)
    (eval_scale_mem s P2 (by omega) (const_mem_withOne V 1))
    (fun x hx => by
      have e1 := (powEq_nonneg (Int.natCast_nonneg n)).mp (hprem x hx)
      rw [Int.toNat_natCast] at e1
      have e2 := hrel (s * g x)
      linear_combination P2.eval (s * g x) * e1 + δ x * e2)
  exact hP2 (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 P2 fun x hx => by
    have := (key x hx).2
    simpa using this)

/-- The case `q = 0` (`P₀ = 0`), power `n ≥ 2`: if `σ^{n-1}` is not rational, (5) for the
power `n` and one neuron has no solution at a generic scale. -/
theorem base_pos_q0 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 TN TD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP0 : P0 = 0)
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (hW : ¬ IsRat (fun z => σ z ^ (n - 1))) : BaseP σ (n : ℤ) TN TD := by
  have hσc := continuous_of_analytic hσ
  by_cases h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0) → p2 = 0
  · exact base_pos_indep hσ hnr hrel hP2 h3
  · push Not at h3
    obtain ⟨p0, p1, p2, hq, hp2⟩ := h3
    by_cases hp0 : p0 = 0
    · -- `σ^{n-1}` is rational
      exfalso
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      have hz1 : ∃ z₁, σ z₁ ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hnr (isRat_of_const hno)
      obtain ⟨z₁, hz₁⟩ := hz1
      obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne hσc hz₁
      have hlin := eq_zero_of_Ioo (f := fun z => p2.eval z * σ z ^ (j + 1) + p1.eval z)
        (((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p2).mul (hσ.pow (j + 1))).add
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p1)) hαγ
        (fun z hz => by
          have := hq z
          rw [hp0, eval_zero, add_zero] at this
          have h2 : σ z * (p2.eval z * σ z ^ (j + 1) + p1.eval z) = 0 := by
            linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (hJ z hz))
      have hW' : ¬ IsRat (fun z => σ z ^ (j + 1)) := by simpa using hW
      exact hW' (isRat_of_mul_eq (hσc.pow (j + 1)) (A := p2) (B := -p1) hp2 fun z => by
        rw [eval_neg]
        linarith [hlin z])
    · intro g hg hgc V _ hV
      filter_upwards [core_pos hσ hnr hrel hq hP2 g hg hgc V hV] with s hs c δ hδ hall
      have h2 := (hs c δ hδ hall).2
      rw [hP0, zero_mul] at h2
      exact ((mul_eq_zero.mp h2.symm).elim hP1 hp0).elim

/-- The one-neuron property for a power `n ≥ 2`. -/
theorem base_pos {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hRcop : IsCoprime RN RD) (hRD : RD ≠ 0)
    (hRna : ∀ a : ℝ, RN ≠ C a * X * RD) {n : ℕ} (hn : 2 ≤ n) :
    ∃ TN TD : ℝ[X], IsCoprime TN TD ∧ TD ≠ 0 ∧ (∀ a : ℝ, TN ≠ C a * X * TD) ∧
      BaseP σ (n : ℤ) TN TD := by
  by_cases hP0 : P0 = 0
  · refine ⟨RN, RD, hRcop, hRD, hRna, base_pos_q0 hσ hnr hrel hP0 hP1 hP2 hn ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    exact hNR j
  by_cases h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ n + p1.eval z * σ z + p0.eval z = 0) → p2 = 0
  · exact ⟨RN, RD, hRcop, hRD, hRna, base_pos_indep hσ hnr hrel hP2 h3⟩
  · push Not at h3
    obtain ⟨p0, p1, p2, hq, hp2⟩ := h3
    exact base_finish hP0 hP1 hp2 hRcop hRD hRna (core_pos hσ hnr hrel hq hP2)
      (fun c a hS hT => not_prop_pos hσ hnr hrel hNR hP1 hn hq hp2 hS hT)

/-! ### The powers `k < 0` -/

theorem core_neg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) {k : ℤ}
    (hk : ¬ 0 ≤ k) (hnrm : ¬ IsRat (fun z => σ z ^ (-k).toNat))
    (hq : ∀ z, p2.eval z * σ z ^ ((-k).toNat + 1) + p1.eval z * σ z ^ (-k).toNat
      + p0.eval z = 0) (hP2 : P2 ≠ 0) (hp2 : p2 ≠ 0) :
    CoreP σ k P0 P1 P2 p2 p0 p1 := by
  intro g hg hgc V _ hV
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (-k).toNat := ⟨_, rfl⟩
  rw [← hm] at hq hnrm
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (p2 * P2).natDegree + (p0 * P2).natDegree
    + (p0 * P1).natDegree + (p2 * P0).natDegree + (p1 * P2).natDegree
    + (p1 * P1).natDegree := ⟨_, rfl⟩
  have hsep := sep_dense (σ := fun z => σ z ^ m) (hσ.pow m)
    (indep2_of_not_isRat (hσ.pow m) hnrm) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-((p2 * P2).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x)
        - (p0 * P2).eval (s * g x) * (fun _ : ℝ => c) x + (p0 * P1).eval (s * g x) * δ x)
      + (-((p2 * P0).eval (s * g x) * δ x)
        - (p1 * P2).eval (s * g x) * (fun _ : ℝ => c) x + (p1 * P1).eval (s * g x) * δ x)
        * σ (s * g x) ^ m = 0 := by
    intro x hx
    have e1 := (powEq_neg hk).mp (hprem x hx)
    rw [← hm] at e1
    have e2 := hrel (s * g x)
    have e3 := hq (s * g x)
    simp only [eval_mul]
    linear_combination (p2.eval (s * g x) * P2.eval (s * g x)) * e1
      - (p2.eval (s * g x) * σ (s * g x) ^ m * δ x) * e2
      - (c * P2.eval (s * g x) - δ x * P1.eval (s * g x)) * e3
  have hv := hs
    (fun x => -((p2 * P2).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x)
        - (p0 * P2).eval (s * g x) * (fun _ : ℝ => c) x + (p0 * P1).eval (s * g x) * δ x)
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _
      (eval_scale_mem s _ (by omega) (const_mem_withOne V 1)))
      (eval_scale_mem s _ (by omega) (const_mem_withOne V c)))
      (eval_scale_mem s _ (by omega) hδW))
    (fun x => -((p2 * P0).eval (s * g x) * δ x)
        - (p1 * P2).eval (s * g x) * (fun _ : ℝ => c) x + (p1 * P1).eval (s * g x) * δ x)
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _
      (eval_scale_mem s _ (by omega) hδW))
      (eval_scale_mem s _ (by omega) (const_mem_withOne V c)))
      (eval_scale_mem s _ (by omega) hδW))
    hrel'
  have hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, -((p2 * P2).eval (s * g x))
      - (p0 * P2).eval (s * g x) * c + (p0 * P1).eval (s * g x) * δ x = 0 := fun x hx => by
    have h1 := hrel' x hx
    have h2 := hv x hx
    beta_reduce at h1 h2
    rw [h2, zero_mul, add_zero] at h1
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 := hw x hx
    simp only [eval_mul, eval_add, eval_C] at h1 ⊢
    linarith
  · have hPi : P2 * p2 * (P1 * p1 - P0 * (p2 + C c * p0)) = 0 :=
      poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ fun x hx => by
        have h1 := hw x hx
        have h2 := hv x hx
        simp only [eval_mul, eval_add, eval_sub, eval_C] at h1 h2 ⊢
        linear_combination
          (-(p1.eval (s * g x) * P1.eval (s * g x) - p2.eval (s * g x) * P0.eval (s * g x)))
            * h1 + (p0.eval (s * g x) * P1.eval (s * g x)) * h2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hPi).resolve_left (mul_ne_zero hP2 hp2))).symm

/-- "`σ^{1-k}` solves a linear Euler equation with constant forcing ... Thus `σ'/σ` is
rational, contradicting `q ≠ 0`", for `k < 0`. -/
theorem not_prop_neg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) {m : ℕ}
    (hq : ∀ z, p2.eval z * σ z ^ (m + 1) + p1.eval z * σ z ^ m + p0.eval z = 0)
    (hp0 : p0 ≠ 0) {c a : ℝ} (hS : P0 * (p2 + C c * p0) = P1 * p1)
    (hT : P2 * (p2 + C c * p0) = C a * X * (p0 * P1)) : False := by
  have hpt : ∀ z, (P1 * p0).eval z
      * (a * z * (σ z ^ m * deriv σ z) + c * σ z ^ (m + 1) - 1) = 0 := by
    intro z
    have r := hrel z
    have q := hq z
    have hTz := congrArg (eval z) hT
    have hSz := congrArg (eval z) hS
    simp only [eval_mul, eval_add, eval_C, eval_X] at hTz hSz ⊢
    linear_combination (σ z ^ m * (p2.eval z + c * p0.eval z)) * r
      - (σ z ^ m * deriv σ z) * hTz - σ z ^ m * hSz - P1.eval z * q
  obtain ⟨z₁, hz₁⟩ := exists_eval_ne (mul_ne_zero hP1 hp0)
  obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => (P1 * p0).eval z)
    (Polynomial.continuous _) hz₁
  have hode := eq_zero_of_Ioo
    (f := fun z => a * z * (σ z ^ m * deriv σ z) + c * σ z ^ (m + 1) - 1)
    ((((analyticOnNhd_const.mul analyticOnNhd_id).mul ((hσ.pow m).mul hσ.deriv)).add
      (analyticOnNhd_const.mul (hσ.pow (m + 1)))).sub analyticOnNhd_const) hαγ
    (fun z hz => (mul_eq_zero.mp (hpt z)).resolve_left (hJ z hz))
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h0 : a ≠ 0 ∨ ((m + 1 : ℕ) : ℝ) * c ≠ 0 := by
    by_contra hno
    push Not at hno
    have hc : c = 0 := (mul_eq_zero.mp hno.2).resolve_left hm1
    have := hode 0
    rw [hno.1, hc] at this
    norm_num at this
  refine hNR m
    (euler_isRat (f := fun z => σ z ^ (m + 1)) (hσ.pow (m + 1)) (a := a)
      (b := ((m + 1 : ℕ) : ℝ) * c) (e := ((m + 1 : ℕ) : ℝ)) h0 fun z => ?_)
  have hd := ((hσ z trivial).differentiableAt.hasDerivAt.pow (m + 1)).deriv
  simp only [Nat.add_sub_cancel] at hd
  have hd' : deriv (fun y => σ y ^ (m + 1)) z
      = ((m + 1 : ℕ) : ℝ) * σ z ^ m * deriv σ z := hd
  rw [hd']
  linear_combination ((m + 1 : ℕ) : ℝ) * hode z

/-- If `1, σ^m, σ^{m+1}` are independent over the rational functions, (5) for the power
`k = -m < 0` and one neuron has no solution at a generic scale, so the one-neuron property
holds for every `TN/TD`. -/
theorem base_neg_indep {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    {P0 P1 P2 TN TD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP2 : P2 ≠ 0)
    {k : ℤ} (hk : ¬ 0 ≤ k) {m : ℕ} (hm : m = (-k).toNat)
    (hnrm : ¬ IsRat (fun z => σ z ^ m))
    (h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ (m + 1) + p1.eval z * σ z ^ m + p0.eval z = 0) → p2 = 0) :
    BaseP σ k TN TD := by
  have hσc := continuous_of_analytic hσ
  have hσmc : Continuous fun z => σ z ^ m := hσc.pow m
  intro g hg hgc V _ hV
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = P0.natDegree + P1.natDegree + P2.natDegree := ⟨_, rfl⟩
  have hsep := sep3g hσ (i := m) (j := m + 1)
    (fun p0 p1 p2 h => by
      have hp2 := h3 p0 p1 p2 h
      obtain ⟨h1, h2⟩ := lin_zero hσmc hnrm (U := p1) (W := p0) (fun z => by
        have := h z
        rw [hp2, eval_zero, zero_mul, zero_add] at this
        linarith)
      exact ⟨h2, h1, hp2⟩) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  exfalso
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have key := hs
    (fun x => -(P2.eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x))
    (Submodule.neg_mem _ (eval_scale_mem s P2 (by omega) (const_mem_withOne V 1)))
    (fun x => -(P0.eval (s * g x) * δ x))
    (Submodule.neg_mem _ (eval_scale_mem s P0 (by omega) hδW))
    (fun x => P2.eval (s * g x) * (fun _ : ℝ => c) x - P1.eval (s * g x) * δ x)
    (Submodule.sub_mem _ (eval_scale_mem s P2 (by omega) (const_mem_withOne V c))
      (eval_scale_mem s P1 (by omega) hδW))
    (fun x hx => by
      have e1 := (powEq_neg hk).mp (hprem x hx)
      rw [← hm] at e1
      have e2 := hrel (s * g x)
      linear_combination P2.eval (s * g x) * e1
        - (δ x * σ (s * g x) ^ m) * e2)
  exact hP2 (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 P2 fun x hx => by
    have := (key x hx).1
    simpa using this)

/-- The case `q = 0` (`P₀ = 0`), power `k = -m < 0`, when `σ^m` is rational: (5) for the power
`k` and one neuron has no solution at a generic scale, by the separation of `1, σ(u)`. -/
theorem base_neg_rat {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 TN TD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP0 : P0 = 0)
    (hP2 : P2 ≠ 0) {k : ℤ} (hk : ¬ 0 ≤ k)
    (hrat : IsRat (fun z => σ z ^ (-k).toNat)) : BaseP σ k TN TD := by
  obtain ⟨A, B, hB, hAB⟩ := hrat
  have hBA : ∀ z, B.eval z * σ z ^ (-k).toNat = A.eval z := fun z => by
    have h1 : σ z ^ (-k).toNat = A.eval z / B.eval z := congrFun hAB z
    rw [h1, mul_div_cancel₀ _ (hB z)]
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact hB 0 (by simp)
  intro g hg hgc V _ hV
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (B * P2).natDegree + (A * P2).natDegree
    + (A * P1).natDegree := ⟨_, rfl⟩
  have hsep := sep_dense hσ (indep2_of_not_isRat hσ hnr) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 c δ hδ hprem
  exfalso
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (-((B * P2).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x))
      + ((A * P2).eval (s * g x) * (fun _ : ℝ => c) x - (A * P1).eval (s * g x) * δ x)
        * σ (s * g x) = 0 := by
    intro x hx
    have e1 := (powEq_neg hk).mp (hprem x hx)
    have e2 := hrel (s * g x)
    rw [hP0, eval_zero, add_zero] at e2
    have e3 := hBA (s * g x)
    simp only [eval_mul]
    linear_combination B.eval (s * g x) * P2.eval (s * g x) * e1
      - σ (s * g x) ^ (-k).toNat * B.eval (s * g x) * δ x * e2
      - (P2.eval (s * g x) * c * σ (s * g x) - P1.eval (s * g x) * δ x * σ (s * g x)) * e3
  have hv := hs
    (fun x => -((B * P2).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x))
    (Submodule.neg_mem _ (eval_scale_mem s _ (by omega) (const_mem_withOne V 1)))
    (fun x => (A * P2).eval (s * g x) * (fun _ : ℝ => c) x - (A * P1).eval (s * g x) * δ x)
    (Submodule.sub_mem _ (eval_scale_mem s _ (by omega) (const_mem_withOne V c))
      (eval_scale_mem s _ (by omega) hδW))
    hrel'
  exact (mul_ne_zero hB0 hP2) (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _
    fun x hx => by
      have h1 := hrel' x hx
      have h2 := hv x hx
      beta_reduce at h1 h2
      rw [h2, zero_mul, add_zero] at h1
      linarith)

/-- The case `q = 0` (`P₀ = 0`), power `k = -m < 0`: if `σ^{m+1}` is not rational, (5) for
the power `k` and one neuron has no solution at a generic scale. -/
theorem base_neg_q0 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 TN TD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP0 : P0 = 0)
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) {k : ℤ} (hk : ¬ 0 ≤ k)
    (hW : ¬ IsRat (fun z => σ z ^ ((-k).toNat + 1))) : BaseP σ k TN TD := by
  have hσc := continuous_of_analytic hσ
  by_cases hnrm' : IsRat (fun z => σ z ^ (-k).toNat)
  · exact base_neg_rat hσ hnr hrel hP0 hP2 hk hnrm'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (-k).toNat := ⟨_, rfl⟩
  have hnrm : ¬ IsRat (fun z => σ z ^ m) := by rw [hm]; exact hnrm'
  by_cases h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ (m + 1) + p1.eval z * σ z ^ m + p0.eval z = 0) → p2 = 0
  · exact base_neg_indep hσ hrel hP2 hk hm hnrm h3
  · push Not at h3
    obtain ⟨p0, p1, p2, hq, hp2⟩ := h3
    have hq' : ∀ z, p2.eval z * σ z ^ ((-k).toNat + 1) + p1.eval z * σ z ^ (-k).toNat
        + p0.eval z = 0 := by
      rw [← hm]
      exact hq
    by_cases hp1 : p1 = 0
    · -- `σ^{m+1}` is rational
      rw [← hm] at hW
      exact absurd (isRat_of_mul_eq (hσc.pow (m + 1)) (A := p2) (B := -p0) hp2 fun z => by
        have := hq z
        rw [hp1, eval_zero, zero_mul, add_zero] at this
        rw [eval_neg, Pi.pow_apply]
        linarith) hW
    · intro g hg hgc V _ hV
      filter_upwards [core_neg hσ hrel hk (by rw [← hm]; exact hnrm) hq' hP2 hp2
        g hg hgc V hV] with s hs c δ hδ hall
      have h2 := (hs c δ hδ hall).2
      rw [hP0, zero_mul] at h2
      exact ((mul_eq_zero.mp h2.symm).elim hP1 hp1).elim

/-- The one-neuron property for a power `k < 0`. -/
theorem base_neg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hRcop : IsCoprime RN RD) (hRD : RD ≠ 0)
    (hRna : ∀ a : ℝ, RN ≠ C a * X * RD) {k : ℤ} (hk : ¬ 0 ≤ k) :
    ∃ TN TD : ℝ[X], IsCoprime TN TD ∧ TD ≠ 0 ∧ (∀ a : ℝ, TN ≠ C a * X * TD) ∧
      BaseP σ k TN TD := by
  by_cases hP0 : P0 = 0
  · exact ⟨RN, RD, hRcop, hRD, hRna, base_neg_q0 hσ hnr hrel hP0 hP1 hP2 hk (hNR _)⟩
  have hσc := continuous_of_analytic hσ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (-k).toNat := ⟨_, rfl⟩
  have hnrm : ¬ IsRat (fun z => σ z ^ m) := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hj]
    exact hNR j
  by_cases h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ (m + 1) + p1.eval z * σ z ^ m + p0.eval z = 0) → p2 = 0
  · exact ⟨RN, RD, hRcop, hRD, hRna, base_neg_indep hσ hrel hP2 hk hm hnrm h3⟩
  · push Not at h3
    obtain ⟨p0, p1, p2, hq, hp2⟩ := h3
    have hp0 : p0 ≠ 0 := by
      rintro rfl
      have hz1 : ∃ z₁, σ z₁ ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hnr (isRat_of_const hno)
      obtain ⟨z₁, hz₁⟩ := hz1
      obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne hσc hz₁
      have hlin := eq_zero_of_Ioo (f := fun z => p2.eval z * σ z + p1.eval z)
        (((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p2).mul hσ).add
          (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p1)) hαγ
        (fun z hz => by
          have := hq z
          rw [eval_zero, add_zero] at this
          have h2 : σ z ^ m * (p2.eval z * σ z + p1.eval z) = 0 := by
            linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero m (hJ z hz)))
      exact hp2 (lin_zero hσc hnr (U := p2) (W := p1) (fun z => by linarith [hlin z])).1
    have hq' : ∀ z, p2.eval z * σ z ^ ((-k).toNat + 1) + p1.eval z * σ z ^ (-k).toNat
        + p0.eval z = 0 := by
      rw [← hm]
      exact hq
    exact base_finish hP0 hP1 hp0 hRcop hRD hRna
      (core_neg hσ hrel hk (by rw [← hm]; exact hnrm) hq' hP2 hp2)
      (fun c a hS hT => not_prop_neg hσ hnr hrel hNR hP1 hq hp0 hS hT)

/-! ### The data -/

/-- A rational function `TN/TD` which is not proportional to `z` has an exponent `k ≠ 1`, if
it is a Laurent polynomial. -/
theorem exp_ne_one {TN TD : ℝ[X]} (hTD : TD ≠ 0) (hna : ∀ a : ℝ, TN ≠ C a * X * TD) :
    ∃ k : ℤ, k ≠ 1 ∧ ∀ (κ : ℝ) (e : ℕ), TD = C κ * X ^ e →
      ∃ j, TN.coeff j ≠ 0 ∧ (j : ℤ) - e = k := by
  by_cases hL : ∃ (κ : ℝ) (e : ℕ), TD = C κ * X ^ e
  · obtain ⟨κ₀, e₀, h0⟩ := hL
    have hκ₀ : κ₀ ≠ 0 := by
      rintro rfl
      exact hTD (by rw [h0]; simp)
    have hj : ∃ j, TN.coeff j ≠ 0 ∧ j ≠ e₀ + 1 := by
      by_contra hno
      push Not at hno
      apply hna (TN.coeff (e₀ + 1) / κ₀)
      have hTN : TN = C (TN.coeff (e₀ + 1)) * X ^ (e₀ + 1) := by
        ext j
        rw [coeff_C_mul_X_pow]
        split_ifs with hje
        · rw [hje]
        · by_contra hc
          exact hje (hno j hc)
      rw [h0]
      conv_lhs => rw [hTN]
      rw [show C (TN.coeff (e₀ + 1) / κ₀) * X * (C κ₀ * X ^ e₀)
          = C (TN.coeff (e₀ + 1) / κ₀ * κ₀) * X ^ (e₀ + 1) by rw [C_mul]; ring,
        div_mul_cancel₀ _ hκ₀]
    obtain ⟨j, hj0, hj1⟩ := hj
    refine ⟨(j : ℤ) - e₀, by omega, fun κ e he => ⟨j, hj0, ?_⟩⟩
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hTD (by rw [he]; simp)
    have hee : e = e₀ := by
      have h1 := congrArg natDegree he
      rw [h0, natDegree_C_mul_X_pow _ _ hκ₀, natDegree_C_mul_X_pow _ _ hκ] at h1
      exact h1.symm
    rw [hee]
  · exact ⟨0, by norm_num, fun κ e he => absurd ⟨κ, e, he⟩ hL⟩

/-- **The data of `an-minimal` without biases**, for a real-analytic `σ` no power of which is
rational, with `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, and `R = -P₂/P₁` not proportional to `z`. -/
theorem exists_dataU {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) : Nonempty (DataU σ) := by
  have hP2 : P2 ≠ 0 := fun h => hna 0 (by rw [h]; simp)
  obtain ⟨G, RN, RD, hG, hN, hD, hcop, hRD⟩ := lowest_terms (-P2) P1 hP1
  have hR : P1 * RN = -(P2 * RD) := by
    rw [hD]
    linear_combination (-RD) * hN
  have hRna : ∀ a : ℝ, RN ≠ C a * X * RD := by
    intro a ha
    apply hna (-a)
    rw [C_neg]
    linear_combination (-1 : ℝ[X]) * hN - G * ha + (C a * X) * hD
  have hall : ∀ k : ℤ, k ≠ 1 → ∃ TN TD : ℝ[X], IsCoprime TN TD ∧ TD ≠ 0 ∧
      (∀ a : ℝ, TN ≠ C a * X * TD) ∧ BaseP σ k TN TD := by
    intro k hk1
    by_cases hk0 : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · have hn0 : n = 0 := by
          have : n ≠ 1 := fun h => hk1 (by rw [h]; rfl)
          omega
        subst hn0
        exact ⟨RN, RD, hcop, hRD, hRna, base_zero hσ hnr hrel hP1 hP2 hR⟩
      · exact base_pos hσ hnr hrel hNR hP1 hP2 hcop hRD hRna hge
    · exact base_neg hσ hnr hrel hNR hP1 hP2 hcop hRD hRna hk0
  have hstep : ∀ k : {k : ℤ // k ≠ 1}, ∃ (TN TD : ℝ[X]) (k' : {k : ℤ // k ≠ 1}),
      IsCoprime TN TD ∧ TD ≠ 0 ∧ (∀ a : ℝ, TN ≠ C a * X * TD) ∧ BaseP σ k.1 TN TD ∧
      ∀ (κ : ℝ) (e : ℕ), TD = C κ * X ^ e → ∃ j, TN.coeff j ≠ 0 ∧ (j : ℤ) - e = k'.1 := by
    intro k
    obtain ⟨TN, TD, h1, h2, h3, h4⟩ := hall k.1 k.2
    obtain ⟨k', hk', h5⟩ := exp_ne_one h2 h3
    exact ⟨TN, TD, ⟨k', hk'⟩, h1, h2, h3, h4, h5⟩
  obtain ⟨k₀, hk₀, hRexp⟩ := exp_ne_one hRD hRna
  choose TNf TDf nx h1 h2 h3 h4 h5 using hstep
  exact ⟨{
    P0 := P0, P1 := P1, P2 := P2, RN := RN, RD := RD
    kx := fun i => (nx^[i] ⟨k₀, hk₀⟩).1
    TN := fun i => TNf (nx^[i] ⟨k₀, hk₀⟩)
    TD := fun i => TDf (nx^[i] ⟨k₀, hk₀⟩)
    hrel := hrel, hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
    hRexp := hRexp
    hR0 := base_zero hσ hnr hrel hP1 hP2 hR
    hTcop := fun i => h1 _
    hTD := fun i => h2 _
    hTna := fun i => h3 _
    hTexp := fun i κ e he => by
      have := h5 (nx^[i] ⟨k₀, hk₀⟩) κ e he
      rw [Function.iterate_succ_apply']
      exact this
    hbase := fun i => h4 _ }⟩

end Alg

namespace AnalyticStatement

open Polynomial _root_.ConservationLaws.Dilation

/-- **Sections `an-minimal` and `an-rad` (first step) without biases**: every real-analytic `σ`
no power `σ^N`, `N ≥ 1`, of which is rational, with `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, and
`R = -P₂/P₁` not proportional to `z`, has zero tangent kernel at a dense set of parameters
without biases, hence full Lie rank (scalar input and output, any widths). Neither
transcendence nor algebraicity is assumed, and `P₀ = 0` is allowed. -/
theorem fullRankScalar_of_rel_noRatPow {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1)))
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) : FullRankScalar False σ := by
  have hnr : ¬ IsRat σ := fun h => hNR 0 (by simpa using h)
  obtain ⟨A⟩ := Alg.exists_dataU hσ hnr hrel hNR hP1 hna
  exact fullRankScalar_of_dataU hσ (Alg.indep2_of_not_isRat hσ hnr) A

/-- **Section `an-minimal` without biases, `q ≠ 0`**: every real-analytic `σ` which is not
rational, with `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, `P₀ ≠ 0`, and `R = -P₂/P₁` not proportional
to `z`, has zero tangent kernel at a dense set of parameters without biases, hence full Lie
rank (scalar input and output, any widths). Neither transcendence nor algebraicity is
assumed. -/
theorem fullRankScalar_of_rel_unbiased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP0 : P0 ≠ 0)
    (hP1 : P1 ≠ 0) (hna : ∀ a : ℝ, P2 ≠ C a * X * P1) : FullRankScalar False σ :=
  fullRankScalar_of_rel_noRatPow hσ hrel (Alg.pow_not_isRat hσ hnr hrel hP0) hP1 hna

/-- What is left of `algUnbiased`: the radicals of Section `an-rad`, that is a nonrational `σ`
with a rational power `σ^N`, `N ≥ 2`, and `P₂ σ' + P₁ σ = 0` (`q = 0`), where `R = -P₂/P₁` is a
Laurent polynomial which is not proportional to `z`. Statement only. -/
def algRadUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    (∃ N : ℕ, 2 ≤ N ∧ IsRat (fun z => σ z ^ N)) →
    ∀ P1 P2 : ℝ[X], P1 ≠ 0 → (∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) →
      (∃ (e : ℕ) (N : ℝ[X]), X ^ e * P2 = N * P1) → (∀ a : ℝ, P2 ≠ C a * X * P1) →
      FullRankScalar False σ

/-- The class statement `algUnbiased` follows from the radicals of Section `an-rad`. -/
theorem algUnbiased_of_rad (h : algRadUnbiased) : algUnbiased := by
  rintro σ hσ hnr ⟨P, hP1, hrel⟩ halg
  have hglob := rel3_global hσ hrel
  by_cases hprop : ∃ a : ℝ, P 2 = C a * X * P 1
  · obtain ⟨a, ha⟩ := hprop
    exact absurd (Alg.isRat_of_affine_alg hσ hP1 (a := a) (b := 0) (P0 := P 0) (fun z => by
      have := hglob z
      rw [ha] at this
      simp only [eval_mul, eval_C, eval_X] at this
      linarith) halg) hnr
  · have hna : ∀ a : ℝ, P 2 ≠ C a * X * P 1 := fun a ha => hprop ⟨a, ha⟩
    by_cases hNR : ∀ n : ℕ, ¬ IsRat (fun z => σ z ^ (n + 1))
    · exact fullRankScalar_of_rel_noRatPow hσ hglob hNR hP1 hna
    · push Not at hNR
      obtain ⟨n, hn⟩ := hNR
      have hP0 : P 0 = 0 := by
        by_contra hP0
        exact Alg.pow_not_isRat hσ hnr hglob hP0 n hn
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hnr (by simpa using hn)
      by_cases hL : ∃ (e : ℕ) (N : ℝ[X]), X ^ e * P 2 = N * P 1
      · exact h σ hσ hnr ⟨n + 1, by omega, hn⟩ (P 1) (P 2) hP1 (fun z => by
          have := hglob z
          rw [hP0, eval_zero, add_zero] at this
          exact this) hL hna
      · exact fullRankScalar_of_rel_not_laurent hσ hnr hglob hP1
          (fun e N he => hL ⟨e, N, he⟩) False

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the radicals of Section `an-rad`. -/
theorem withoutBiases_of_rad (h1 : polyTwoPowers) (h2 : onePower) (h4 : algRadUnbiased) :
    withoutBiases :=
  withoutBiases_of_two h1 h2 (algUnbiased_of_rad h4)

end AnalyticStatement

end ConservationLaws
