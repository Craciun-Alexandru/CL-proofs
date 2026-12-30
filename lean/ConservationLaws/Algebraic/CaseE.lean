/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients", without biases, for the radicals `σ^m = 1/G(z^m)` whose
`R = σ/σ'` is a Laurent polynomial but `R σ^m = R/G(z^m)` is not ("class E" of the blueprint
blueprint `paths`, Part A). For these the paper's argument ends with
"`zS'/S = L(S)` ... `S = M(z^p)`", which fails, so the tangent kernel is zero.
-/
import ConservationLaws.Algebraic.NetW
import ConservationLaws.Algebraic.CaseEAlg
import ConservationLaws.Algebraic.FamilyDil
import ConservationLaws.Algebraic.CaseA0

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- **Class E.** `σ^m = 1/G(z^m)` with `G(0) ≠ 0`; `R = -P₂/P₁ = -z Ñ(z^m)/z^{m s₀}` with
`deg Ñ = s₀` (the top exponent of `R` is `1`, all exponents are `≡ 1 mod m`) and `R` not
proportional to `z`; and `R σ^m = R/G(z^m)` is not a Laurent polynomial
(`G(X^m) ∤ X Ñ(X^m)`). Example: `σ = ((z²+3)(z⁴-4z²+24)²)^{-1/2}` (`Alg.ExampleE`). -/
structure CaseE (σ : ℝ → ℝ) (P1 P2 : ℝ[X]) : Prop where
  ex : ∃ (G Nt : ℝ[X]) (m s0 : ℕ), 1 ≤ m ∧ G.eval 0 ≠ 0 ∧
    (∀ z, (expand ℝ m G).eval z * σ z ^ m = 1) ∧
    X ^ (m * s0) * P2 = X * expand ℝ m Nt * P1 ∧ Nt.natDegree = s0 ∧
    (∀ a : ℝ, Nt ≠ C a * X ^ s0) ∧ ¬ expand ℝ m G ∣ X * expand ℝ m Nt

section

variable {σ : ℝ → ℝ} {P1 P2 G Nt : ℝ[X]} {m s0 : ℕ}

theorem one_le_natDegree_G (hG0 : G.eval 0 ≠ 0)
    (hnd : ¬ expand ℝ m G ∣ X * expand ℝ m Nt) : 1 ≤ G.natDegree := by
  by_contra h
  apply hnd
  rw [eq_C_of_natDegree_eq_zero (by omega : G.natDegree = 0), expand_C]
  have : G.coeff 0 ≠ 0 := by rwa [coeff_zero_eq_eval_zero]
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)).dvd

theorem Nt_ne_zero (hna : ∀ a : ℝ, Nt ≠ C a * X ^ s0) : Nt ≠ 0 := by
  intro h
  exact hna 0 (by rw [h, C_0, zero_mul])

theorem one_le_s0 (hdeg : Nt.natDegree = s0) (hna : ∀ a : ℝ, Nt ≠ C a * X ^ s0) : 1 ≤ s0 := by
  by_contra h
  have h0 : s0 = 0 := by omega
  apply hna (Nt.coeff 0)
  rw [h0, pow_zero, mul_one]
  exact eq_C_of_natDegree_eq_zero (by omega)

/-- The bad scales of `R`: none if the row has window independence for the window `s₀`. -/
theorem badS_caseE (hm : 1 ≤ m) (hL : X ^ (m * s0) * P2 = X * expand ℝ m Nt * P1)
    (hdeg : Nt.natDegree = s0) (hna : ∀ a : ℝ, Nt ≠ C a * X ^ s0) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) (hI : IndW m s0 V g) :
    BadS V (-(X * expand ℝ m Nt)) (X ^ (m * s0)) g = ∅ := by
  have hs0 := one_le_s0 hdeg hna
  have he : 1 ≤ m * s0 := le_trans hs0 (Nat.le_mul_of_pos_left _ (by omega))
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hs0', v, hv, hveq⟩
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
  have hz := cancel_An (g := fun x => s * g x)
    (f := fun x => (s * g x) ^ (m * s0 - 1) * v x - (-Nt).eval ((s * g x) ^ m))
    (mem_An.mpr ((((mem_An.mp hsg).pow _).mul (hV hv)).sub
      (mem_An.mp (eval_comp_mem_An (-Nt) (mem_An.mpr ((mem_An.mp hsg).pow m))))))
    (mem_An.mp hsg).continuousOn
    (fun x hx => by
      have h1 := hveq x hx
      simp only [eval_neg, eval_mul, eval_X, eval_pow, expand_eval] at h1 ⊢
      have e : (s * g x) ^ (m * s0) = s * g x * (s * g x) ^ (m * s0 - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [e] at h1
      linear_combination -h1)
    (fun h0 => hgc ⟨0, fun x hx => by
      have := h0 x hx
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs0'
      · exact h⟩)
  have hP := indW_smul hI hs0' (-Nt) (by rw [natDegree_neg]; omega)
    ⟨v, hv, fun x hx => by linarith [hz x hx]⟩
  apply hna (Nt.coeff s0)
  ext i
  rw [coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [hi]
  · have := hP i hi
    rwa [coeff_neg, neg_eq_zero] at this

/-- The window form of (5) for one neuron, multiplied out: with `u = s g`,
`N₀(u) · rev(G(u^m)) = G(u^m)^D · (c N₀(u) - u^e δ)`, where `N₀ = X Ñ(X^m)`, `e = m s₀`. -/
theorem key_caseE (hm : 1 ≤ m) (hS : ∀ z, (expand ℝ m G).eval z * σ z ^ m = 1)
    (hL : X ^ (m * s0) * P2 = X * expand ℝ m Nt * P1)
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) (hP1 : P1 ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {P : ℝ[X]} (hP : P.natDegree ≤ 2 * D) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) {s : ℝ} (hs0 : s ≠ 0)
    {c : ℝ} {δ : ℝ → ℝ} (hδ : δ ∈ V)
    (hall : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (s * g x) ^ (m * D - 1) * (c * σ (s * g x) + deriv σ (s * g x) * δ x)
        = (expand ℝ m P).eval (σ (s * g x))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (X * expand ℝ m Nt * (rev2 D P).comp (expand ℝ m G)).eval (s * g x)
        = ((expand ℝ m G) ^ D).eval (s * g x)
          * ((X * expand ℝ m Nt).eval (s * g x) * c - (X ^ (m * s0)).eval (s * g x) * δ x) := by
  set Gm := expand ℝ m G
  set N0 := X * expand ℝ m Nt
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
  have hP1ne : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, P1.eval (s * g x) = 0 := fun h0 =>
    hP1 (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 P1 h0)
  have hf : (fun x => (N0 * (rev2 D P).comp Gm).eval (s * g x)
      - (Gm ^ D).eval (s * g x) * (N0.eval (s * g x) * c - (X ^ (m * s0)).eval (s * g x) * δ x))
      ∈ An (Set.Icc (0 : ℝ) 1) :=
    mem_An.mpr ((mem_An.mp (eval_comp_mem_An _ hsg)).sub
      ((mem_An.mp (eval_comp_mem_An _ hsg)).mul
        (((mem_An.mp (eval_comp_mem_An _ hsg)).mul analyticOnNhd_const).sub
          ((mem_An.mp (eval_comp_mem_An _ hsg)).mul (hV hδ)))))
  have hz := cancel_An hf (g := fun x => P1.eval (s * g x))
    (mem_An.mp (eval_comp_mem_An P1 hsg)).continuousOn (fun x hx => by
      obtain ⟨u, hu⟩ : ∃ u, u = s * g x := ⟨_, rfl⟩
      have E1 := hall x hx
      have E2 := hrel (s * g x)
      have E3 := hS (s * g x)
      have E5 := congrArg (eval (s * g x)) hL
      rw [← hu] at E1 E2 E3 E5 ⊢
      simp only [eval_mul, eval_pow, eval_X] at E5
      rw [expand_eval] at E1
      set y := σ u
      set y' := deriv σ u
      set Gu := Gm.eval u
      have hGu : Gu ≠ 0 := fun h => by rw [h, zero_mul] at E3; exact zero_ne_one E3
      have hy : y ≠ 0 := fun h => by
        rw [h, zero_pow (by omega), mul_zero] at E3
        exact zero_ne_one E3
      have hym : y ^ m = Gu⁻¹ := eq_inv_of_mul_eq_one_right E3
      have hrev : (rev2 D P).eval Gu = Gu ^ (2 * D) * P.eval (y ^ m) := by
        rw [eval_rev2 D hP hGu, hym]
      have hyD : y ^ (m * D - 1) * y = Gu⁻¹ ^ D := by
        rw [← pow_succ, ← hym, ← pow_mul]
        congr 1
        have : m * D ≥ 1 := le_trans hD (Nat.le_mul_of_pos_left _ (by omega))
        omega
      -- (I): Gu^D (c y + y' δ) = y rev(Gu)
      have I1 : Gu ^ D * (c * y + y' * δ x) = y * (rev2 D P).eval Gu := by
        rw [hrev, ← E1]
        have h2 : Gu ^ (2 * D) = Gu ^ D * Gu ^ D := by rw [← pow_add]; ring_nf
        have h3 : Gu ^ D * Gu⁻¹ ^ D = 1 := by rw [← mul_pow, mul_inv_cancel₀ hGu, one_pow]
        linear_combination (-(Gu ^ D) * (c * y + y' * δ x)) * h3
          - (Gu ^ D * Gu ^ D * (c * y + y' * δ x)) * hyD
          - (y * y ^ (m * D - 1) * (c * y + y' * δ x)) * h2
      simp only [Gm, N0, eval_mul, eval_X, eval_pow, eval_comp] at E5 ⊢
      rw [show (expand ℝ m G).eval u = Gu from rfl]
      have I2 : y * (Gu ^ D * (c * P2.eval u - P1.eval u * δ x) - P2.eval u
          * (rev2 D P).eval Gu) = 0 := by
        linear_combination P2.eval u * I1 - Gu ^ D * δ x * E2
      have I3 := (mul_eq_zero.mp I2).resolve_left hy
      linear_combination (-(u ^ (m * s0))) * I3 + (Gu ^ D * c - (rev2 D P).eval Gu) * E5)
    hP1ne
  intro x hx
  linarith [hz x hx]

/-- **The window forms of (5) for one neuron in class E have no solution at a generic scale**,
if the row has window independence for the window `s₀ + D deg G`. -/
theorem noSolG_caseE (hm : 1 ≤ m) (hG0 : G.eval 0 ≠ 0)
    (hS : ∀ z, (expand ℝ m G).eval z * σ z ^ m = 1)
    (hL : X ^ (m * s0) * P2 = X * expand ℝ m Nt * P1) (hdeg : Nt.natDegree = s0)
    (hna : ∀ a : ℝ, Nt ≠ C a * X ^ s0) (hnd : ¬ expand ℝ m G ∣ X * expand ℝ m Nt)
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) (hP1 : P1 ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1))
    (hI : IndW m (s0 + D * G.natDegree) V g) : NoSolG σ (QWin m D) g V := by
  set Gm := expand ℝ m G
  set N0 := X * expand ℝ m Nt
  have hdG := one_le_natDegree_G hG0 hnd
  have hs01 := one_le_s0 hdeg hna
  have hGm0 : Gm ≠ 0 := fun h => hnd (by rw [h]; exact absurd h (by
    intro h'
    have := congrArg (eval 0) h'
    rw [expand_eval, zero_pow (by omega), eval_zero] at this
    exact hG0 this))
  have hGmev : (Gm ^ D).eval 0 ≠ 0 := by
    rw [eval_pow, expand_eval, zero_pow (by omega)]
    exact pow_ne_zero _ hG0
  let 𝒩 : Set ℝ[X] := {Nn | ∃ P : ℝ[X], P.natDegree ≤ 2 * D ∧
    (∃ j, D < j ∧ P.coeff j ≠ 0) ∧ Nn = N0 * (rev2 D P).comp Gm}
  let W := powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) (m * s0 + N0.natDegree)
  have hfin := finite_bad_family (W := W) (mem_An.mp hg).continuousOn hgc hGmev 𝒩
    (fun Nn ⟨P, hP, ⟨j, hj, hPj⟩, hNn⟩ => by rw [hNn]; exact not_dvd_rev2 hnd hGm0 hP hj hPj)
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_notMem_of_finite hfin 1, hne0] with s hsB hs0
  rintro q ⟨P, hP, ⟨j, hj, hPj⟩, rfl⟩ c δ hδ hall
  have key := key_caseE hm hS hL hrel hP1 hD hP hg hgc hV hs0 hδ hall
  by_cases hA : ∃ j, D < j ∧ P.coeff j ≠ 0
  · apply hsB
    have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
    refine ⟨hs0, _, ⟨P, hP, hA, rfl⟩, _,
      Submodule.sub_mem _ (eval_scale_mem s N0 (by omega) (const_mem_withOne V c))
        (eval_scale_mem s (X ^ (m * s0)) (by rw [natDegree_X_pow]; omega) hδW), key⟩
  · push Not at hA
    have hjD : j < D := by
      by_contra h
      exact hPj (hA j (by omega))
    have hrev := rev2_eq_of_low hP hA
    -- the identity without the factor `G(u^m)^D`
    have key2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, (s * g x) ^ (m * (s0 + D * G.natDegree) - 1) * δ x
        = (-(X ^ (D * G.natDegree) * Nt * (rev1 D P - C c).comp G)).eval ((s * g x) ^ m) := by
      intro x hx
      have h1 := key x hx
      obtain ⟨u, hu⟩ : ∃ u, u = s * g x := ⟨_, rfl⟩
      rw [← hu] at h1 ⊢
      rw [hrev] at h1
      simp only [eval_mul, eval_pow, eval_X, eval_comp, expand_eval, eval_neg,
        eval_sub, eval_C] at h1 ⊢
      have hGu : G.eval (u ^ m) ≠ 0 := by
        intro h
        have := hS u
        rw [expand_eval, h, zero_mul] at this
        exact zero_ne_one this
      have h2 : G.eval (u ^ m) ^ D * (u * Nt.eval (u ^ m) * (rev1 D P).eval (G.eval (u ^ m))
          - (u * Nt.eval (u ^ m) * c - u ^ (m * s0) * δ x)) = 0 := by
        linear_combination h1
      have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hGu)
      have e1 : u ^ (m * (s0 + D * G.natDegree) - 1)
          = u ^ (m * (D * G.natDegree) - 1) * u ^ (m * s0) := by
        rw [← pow_add]
        congr 1
        have : m * (D * G.natDegree) ≥ 1 :=
          le_trans (Nat.mul_le_mul hD hdG) (Nat.le_mul_of_pos_left _ (by omega))
        rw [mul_add]
        omega
      have e2 : (u ^ m) ^ (D * G.natDegree) = u ^ (m * (D * G.natDegree) - 1) * u := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        have : m * (D * G.natDegree) ≥ 1 :=
          le_trans (Nat.mul_le_mul hD hdG) (Nat.le_mul_of_pos_left _ (by omega))
        omega
      rw [e1, e2]
      linear_combination u ^ (m * (D * G.natDegree) - 1) * h3
    -- the degree of the right side
    set H := (rev1 D P - C c).comp G
    have hc1 : (rev1 D P - C c).coeff (D - j) ≠ 0 := by
      rw [coeff_sub, coeff_C, if_neg (by omega), sub_zero, coeff_rev1, if_pos (by omega)]
      rwa [show D - (D - j) = j by omega]
    have hr1 : 1 ≤ (rev1 D P - C c).natDegree :=
      le_trans (by omega) (le_natDegree_of_ne_zero hc1)
    have hr2 : (rev1 D P - C c).natDegree ≤ D := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hH : H.natDegree = (rev1 D P - C c).natDegree * G.natDegree := natDegree_comp
    have hH0 : H ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hH
      have := Nat.mul_le_mul hr1 hdG
      omega
    have hNt0 := Nt_ne_zero hna
    have hdegP : (-(X ^ (D * G.natDegree) * Nt * H)).natDegree
        = D * G.natDegree + s0 + H.natDegree := by
      rw [natDegree_neg, natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hNt0) hH0,
        natDegree_mul (pow_ne_zero _ X_ne_zero) hNt0, natDegree_X_pow, hdeg]
    have hP' := indW_smul hI hs0 (-(X ^ (D * G.natDegree) * Nt * H))
      (by
        rw [hdegP, hH]
        have := Nat.mul_le_mul_right G.natDegree hr2
        omega) ⟨δ, hδ, key2⟩ (-(X ^ (D * G.natDegree) * Nt * H)).natDegree (by
        rw [hdegP]
        have := Nat.mul_le_mul hr1 hdG
        omega)
    have hne : (-(X ^ (D * G.natDegree) * Nt * H)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) hNt0) hH0)
    exact (leadingCoeff_ne_zero.mpr hne) hP'

/-- The data `Alg.DataW` of class E: `R = -X Ñ(X^m)/X^{m s₀}`, the windows `D₀ = s₀` and
`Fw D = s₀ + D deg G`. -/
theorem exists_dataW_caseE (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) (hP1 : P1 ≠ 0)
    (hc : CaseE σ P1 P2) : Nonempty (DataW σ) := by
  obtain ⟨G, Nt, m, s0, hm, hG0, hS, hL, hdeg, hna, hnd⟩ := hc.ex
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by rw [eval_zero, add_zero]; exact hrel z
  have hs01 := one_le_s0 hdeg hna
  have hNt0 := Nt_ne_zero hna
  have hP2 : P2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hL
    have hX : (X * expand ℝ m Nt : ℝ[X]) ≠ 0 :=
      mul_ne_zero X_ne_zero (fun h => hNt0 ((expand_eq_zero (by omega)).mp h))
    exact hP1 ((mul_eq_zero.mp hL.symm).resolve_left hX)
  have hR : P1 * -(X * expand ℝ m Nt) = -(P2 * X ^ (m * s0)) := by
    rw [mul_neg, neg_inj, mul_comm P2, hL]
    ring
  exact ⟨{
    P1 := P1, P2 := P2, RN := -(X * expand ℝ m Nt), RD := X ^ (m * s0), m := m, D0 := s0
    Fw := fun D => s0 + D * G.natDegree
    hrel := hrel', hP1 := hP1, hR := hR, hm := hm, hD0 := hs01
    hFw := fun D => le_trans hs01 (Nat.le_add_right _ _)
    hR0 := base_zero hσ hnr hrel' hP1 hP2 hR
    hbad := fun g hg hgc V _ hV hgV hI => by
      rw [badS_caseE hm hL hdeg hna hg hgc hV hI]
      exact Set.finite_empty
    hone := fun D hD g hg hgc V _ hV hgV hI =>
      noSolG_caseE hm hG0 hS hL hdeg hna hnd hrel hP1 hD hg hgc hV hI }⟩

end

end Alg

namespace AnalyticStatement

open Polynomial

/-- **Section `an-rad` without biases, class E** ("Allowing moving coefficients": the relation
`zS'/S = L(S)` fails, so the descent never stops): a real-analytic `σ` which is not rational,
with `P₂ σ' + P₁ σ = 0`, `P₁ ≠ 0`, and the hypotheses `Alg.CaseE` (for example
`σ = ((z²+3)(z⁴-4z²+24)²)^{-1/2}`), has zero tangent kernel at a dense set of parameters
without biases, hence full Lie rank (scalar input and output, any widths). -/
theorem fullRankScalar_of_caseE {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0)
    (hP1 : P1 ≠ 0) (hc : Alg.CaseE σ P1 P2) : FullRankScalar False σ := by
  obtain ⟨A⟩ := Alg.exists_dataW_caseE hσ hnr hrel hP1 hc
  exact fullRankScalar_of_dataW hσ (Alg.indep2_of_not_isRat hσ hnr) A

end AnalyticStatement

end ConservationLaws
