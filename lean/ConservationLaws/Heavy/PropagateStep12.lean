/-
Adding a neuron (§6.6): the propagation of (12) (`n = 2`), the Laurent argument.

Blueprint `polynomial-heavy`, §6.6 ("(12), `n = 2`"); paper
`appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

Let `φ` be a rational function in the rotated coordinates with
`∇g_j(φ) + Φ⁻¹T_t(M)_j φ = Φ⁻¹T_t(l)_j`, `M = 4cU/d + e`. With `ω = dφ` the equations (P) of
`ForMathlib/LaurentExpand.lean` and the product rule `coeff_optionLaurent_shape0_mul` give
(`coeff_eq12`), at a degree `e ≤ 0` below which `φ` has no terms:
`X^old φ_e + (2e T^old(L) + T^old(Φ⁻¹M)) φ_e = [e = 0] T^old(l)` over `k(Z')`. Then:
* no pole (`noPole`): at the lowest negative index `k₀`, LOG and the old (11) give
  `2k₀p + 4cq/d = 0` and `(2k₀q − 4cp/d) Z' + e = 0`; `Z'` is a variable, so
  `2k₀q − 4cp/d = 0`, and `p·(first) + q·(second) = 2k₀(p² + q²) = 2k₀ = 0`, a contradiction;
* degree 0: `X^old φ₀ + T^old(4c/D₀ U_old + e') φ₀ = T^old(l)` with `e' = e − (4cp/d) Z'`, and
  the old `(12-rat)[k(Z')]` gives `l = 0`;
* then LOG and the new (11) (in the rotated form, `rotR11rat_of_old`) give `φ = 0`.

Differences from the blueprint: the rationality step is not needed (the statement is the
rational form); the independence of the rows `[[p, q], [q, −p]]` is used in the form
`p·(…) + q·(…) = 2k₀`, which needs only `p² + q² = 1`; the new (11) is taken from
`rotR11rat_of_old` (so the hypotheses `FR` and `(11-rat)[k]` of the new model are not used);
`c ≠ 0` and `d ≠ 0` are explicit (for `c = 0` the statement `(12-rat)` is false: `φ = 1`,
`e = l = 0`).

Main results: `coeff_eq12`, `rotR12rat_of_old`, `propagationStep12_holds`, `R12rat_succ_of_old`.
-/
import ConservationLaws.Heavy.PropagateStep11

set_option linter.unusedSectionVars false

namespace ConservationLaws.Heavy.Model.ColModel
open MvPolynomial Finset Matrix HahnSeries

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (k : Type) [Field k] [Algebra ℝ k]

local notation "kZ'" => kZ d₂ k
local notation "Fo" => FractionRing (MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) (kZ d₂ k))
local notation "𝔽r" => FractionRing (MvPolynomial (RotIdx m d₂ Y) k)
local notation "LL" => optionLaurent (SgIdx m d₂ Y) k
local notation "τ" => towerHom (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k
local notation "tP" => towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k

variable (N : ColModel (m + 1) d₂ Y) {p q : ℝ}

/-- **The coefficient equations of (12)** (§6.6): for `φ` in the rotated coordinates with
`∇g_j(φ) + Φ⁻¹T_t(M)_j φ = Φ⁻¹T_t(l)_j`, at a degree `e ≤ 0` below which the Laurent
coefficients `φ_a` of `φ` vanish (`a ≤ e − n + 1`), pushed to the old model over `k(Z')`:
`X^old_j φ_e + n (e − n + 2) φ_{e−n+2} T^old_j(p U_old + q Z') + T^old_j(Φ⁻¹M) φ_e
  = [e = 0] T^old_j(Φ⁻¹ l)`. -/
theorem coeff_eq12 (hp : N.D0 * p = N.c) (hq : N.D0 * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
    (hn : 1 ≤ N.n) (φ : 𝔽r)
    (Lm Ll : Fin d₂ → MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k)
    (Lm' Ll' : Fin d₂ → MvPolynomial (SgIdx m d₂ Y) k)
    (hLm : ∀ a, linSub (rotK p q k)ᵀ (Lm a) = rename some (Lm' a))
    (hLl : ∀ a, linSub (rotK p q k)ᵀ (Ll a) = rename some (Ll' a))
    (heq : ∀ j, fieldDeriv (fracGrad (algebraMap _ 𝔽r (N.rotOut p q k j))) φ +
        algebraMap _ 𝔽r (N.rotT p q k Lm j) * φ = algebraMap _ 𝔽r (N.rotT p q k Ll j))
    (e : ℤ) (he : e ≤ 0) (hΦ : ∀ a ≤ e - N.n + 1, (LL φ).coeff a = 0) (j : ℕ) :
    fieldDeriv (Xo k N.old j) (τ ((LL φ).coeff e)) +
        (N.n : Fo) * ((e - N.n + 2 : ℤ) : Fo) * τ ((LL φ).coeff (e - N.n + 2)) *
          Tz k N.old (lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a) (algebraMap ℝ kZ' p)) j +
        Tz k N.old (fun a => tP (Lm' a)) j * τ ((LL φ).coeff e) =
      if e = 0 then Tz k N.old (fun a => tP (Ll' a)) j else 0 := by
  obtain ⟨H, hH⟩ := N.rotOut_shape k hp hq hpq hn j
  obtain ⟨Hm, hHm⟩ := N.rotT_shape k hp hq hpq Lm Lm' hLm j
  obtain ⟨Hl, hHl⟩ := N.rotT_shape k hp hq hpq Ll Ll' hLl j
  have hω : ∀ s, ∀ a ≤ e - N.n, (LL (fracGrad φ s)).coeff a = 0 := by
    intro s a ha
    rcases s with _ | x
    · rw [fracGrad_apply, coeff_optionLaurent_fracPderiv_none, hΦ (a + 1) (by omega)]; simp
    · rw [fracGrad_apply, coeff_optionLaurent_fracPderiv_some, hΦ a (by omega), map_zero]
  have h := congrArg (fun f => τ ((LL f).coeff e)) (heq j)
  rw [← fracGrad_dotProduct, hH, hHm, hHl, map_add, coeff_add,
    coeff_optionLaurent_dotProduct_fracGrad (fracGrad φ) _ _ H e hω,
    coeff_optionLaurent_shape0_mul _ Hm φ e (fun a ha => hΦ a (by omega))] at h
  have hr : τ ((LL (algebraMap _ 𝔽r (rename some ((oldTT N.old (embO k) Ll').coeff j) +
      X none ^ N.n * Hl))).coeff e) = if e = 0 then Tz k N.old (fun a => tP (Ll' a)) j else 0 := by
    split_ifs with h0
    · subst h0
      rw [coeff_zero_optionLaurent_shape0 hn, towerHom_algebraMap, towerPoly_oldTT]; rfl
    · rw [coeff_optionLaurent_algebraMap_of_neg _ (lt_of_le_of_ne he h0), map_zero]
  rw [hr] at h
  rw [← h, map_add, map_add, map_sum, Fintype.sum_sum_type]
  have hinr : ∀ a : Fin d₂, τ ((LL (fracGrad φ (some (Sum.inr a)))).coeff e *
      algebraMap (MvPolynomial (SgIdx m d₂ Y) k) _
        (pderiv (Sum.inr a) (embO k (N.old.core.fCoef j)))) = 0 := by
    intro a; rw [pderiv_inr_embO, map_zero, mul_zero, map_zero]
  rw [Finset.sum_congr rfl fun a _ => hinr a, Finset.sum_const_zero, add_zero]
  congr 1
  · congr 1
    · rw [fieldDeriv_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, towerHom_algebraMap, towerPoly_pderiv_embO, fracGrad_apply,
        coeff_optionLaurent_fracPderiv_some, towerHom_fracPderiv, mul_comm]
      rfl
    · rw [map_mul, map_mul, map_natCast, towerHom_algebraMap, towerPoly_oldTT,
        show (fun a => tP (Lsg p q k a)) =
          lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a) (algebraMap ℝ kZ' p) from
          funext (towerPoly_Lsg p q k), fracGrad_apply, coeff_optionLaurent_fracPderiv_none,
        zsmul_eq_mul, map_mul, map_intCast, show e - (N.n : ℤ) + 1 + 1 = e - N.n + 2 by ring]
      simp only [Tz]; ring
  · rw [map_mul, towerHom_algebraMap, towerPoly_oldTT]
    rfl


theorem Tz_neg (M : ColModel m d₂ Y) (l1 : Fin d₂ → kZ') (α1 : kZ') (j : ℕ) :
    Tz k M (lin kZ' (-l1) (-α1)) j = -Tz k M (lin kZ' l1 α1) j := by
  have := Tz_lin_sub k M l1 0 α1 0 1 j
  simp only [one_smul, one_mul, zero_sub, map_one, Tz_zero] at this
  rw [this]

theorem Tcoef_neg {m' : ℕ} (M : ColModel m' d₂ Y) (L : Fin d₂ → MvPolynomial (Idx m' d₂ (Fin d₂ ⊕ Y)) k)
    (j : ℕ) : M.core.Tcoef k (fun a => -L a) j = -M.core.Tcoef k L j := by
  have := Tt_sub_C_mul M k L 0 1 j
  simp only [Pi.zero_apply, map_one, one_mul, zero_sub] at this
  rw [this]
  have h0 : M.core.Tcoef k 0 j = 0 := by simp [Core.Tcoef, Core.Tt]
  rw [h0, zero_sub]

theorem rotT_neg_Mvec (e : Fin d₂ → k) (j : ℕ) :
    N.rotT p q k (lin k (-e) (-algebraMap ℝ k (4 * N.c / N.d))) j = -N.rotT p q k (N.Mvec k e) j := by
  have : lin (m := m + 1) (d₂ := d₂) (Y := Y) k (-e) (-algebraMap ℝ k (4 * N.c / N.d)) =
      fun a => -N.Mvec k e a := by
    funext a; simp only [lin, Mvec, Pi.neg_apply, map_neg]; ring
  rw [rotT, rotT, this, Tcoef_neg, map_neg]

theorem rotT_const_zero (j : ℕ) :
    N.rotT p q k (fun a => C ((0 : Fin d₂ → k) a)) j = 0 := by
  simp [rotT, Core.Tcoef, Core.Tt]

/-- **§6.6, propagation of (12)** (`n = 2`, rotated form): `FR`, `(11-rat)[k(Z')]` and
`(12-rat)[k(Z')]` of the old model give `(12-rat)[k]` of the new model in the rotated coordinates
(`c ≠ 0`, `d ≠ 0`). -/
theorem rotR12rat_of_old (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : N.n = 2) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat kZ') (h12o : N.old.R12rat kZ') :
    N.RotR12rat (N.c / N.D0) (N.d / N.D0) k := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have : CharZero kZ' := charZero_of_injective_algebraMap (algebraMap ℝ kZ').injective
  have : CharZero Fo := charZero_of_injective_algebraMap (algebraMap ℝ Fo).injective
  obtain ⟨hp, hq, hpq⟩ := N.D0_data hd
  set p := N.c / N.D0 with hpdef
  set q := N.d / N.D0 with hqdef
  have hD0 : N.D0 ≠ 0 := (N.D0_pos hd).ne'
  intro φ e l heq
  rcases Nat.eq_zero_or_pos d₂ with hd2 | hd2
  · subst hd2; exact absurd h11o (R11rat_false_of_d2 _ _)
  set Φ := LL φ with hΦdef
  set β := algebraMap ℝ k (4 * N.c / N.d) with hβ
  set P := algebraMap ℝ kZ' p
  set Q := algebraMap ℝ kZ' q
  have ce := fun e' he' hΦ' j => N.coeff_eq12 k hp hq hpq (by omega : 1 ≤ N.n) φ (N.Mvec k e)
    (fun a => C (l a)) (Lgen p q k β e) (Lgen p q k 0 l) (linSub_Mvec p q k N e)
    (linSub_const p q k l) heq e' he' hΦ' j
  have hMg : (fun a => tP (Lgen p q k β e a)) = lin kZ' (fun a => algebraMap k kZ' (e a) -
      algebraMap k kZ' β * P * Zc k a) (algebraMap k kZ' β * Q) :=
    funext (towerPoly_Lgen p q k β e)
  have hlg : (fun a => tP (Lgen p q k 0 l a)) = lin kZ' (fun a => algebraMap k kZ' (l a) -
      algebraMap k kZ' 0 * P * Zc k a) (algebraMap k kZ' 0 * Q) :=
    funext (towerPoly_Lgen p q k 0 l)
  -- Step 1: `φ` has no pole along `v = 0`
  have noPole : ∀ a < 0, Φ.coeff a = 0 := by
    by_contra hA
    push_neg at hA
    obtain ⟨a, ha, hΦa⟩ := hA
    have hΦ0 : Φ ≠ 0 := fun h => hΦa (by rw [h]; rfl)
    have hoa : Φ.order ≤ a := order_le_of_coeff_ne_zero hΦa
    have hΦo : Φ.coeff Φ.order ≠ 0 := fun h => hΦ0 (coeff_order_eq_zero.1 h)
    have hlow : ∀ b < Φ.order, Φ.coeff b = 0 := fun b hb => coeff_eq_zero_of_lt_order hb
    set o := Φ.order with ho
    set ψ := τ (Φ.coeff o) with hψ
    have hψ0 : ψ ≠ 0 := fun h0 => hΦo ((map_eq_zero_iff _ (RingHom.injective _)).1 h0)
    have e0 := ce o (by omega) (fun b hb => hlow b (by omega))
    have key : ∀ j, logGrad ψ ⬝ᵥ Xo k N.old j +
        algebraMap kZ' Fo (2 * (o : kZ')) * Tz k N.old (lin kZ' (fun a => Q * Zc k a) P) j =
          Tz k N.old (lin kZ' (-(fun a => algebraMap k kZ' (e a) - algebraMap k kZ' β * P * Zc k a))
            (-(algebraMap k kZ' β * Q))) j := by
      intro j
      have := e0 j
      rw [if_neg (by omega), show o - (N.n : ℤ) + 2 = o by rw [hn]; push_cast; ring, hMg, hn] at this
      push_cast at this
      have hfd : fieldDeriv (Xo k N.old j) ψ = -(2 * (o : Fo) *
          Tz k N.old (lin kZ' (fun a => Q * Zc k a) P) j + Tz k N.old (lin kZ'
            (fun a => algebraMap k kZ' (e a) - algebraMap k kZ' β * P * Zc k a)
            (algebraMap k kZ' β * Q)) j) * ψ := by
        linear_combination this
      rw [Tz_neg, logGrad_dotProduct, hfd, mul_comm _ ψ, inv_mul_cancel_left₀ hψ0, map_mul,
        map_intCast, map_ofNat]
      ring
    obtain ⟨hl, hα⟩ := old11_apply k N.old h11o (isClosedForm_logGrad ψ) _ _ _ _ _ key
    -- the `Z'`-coefficient and the `U_old`-coefficient
    have h1 := congrFun hl ⟨0, hd2⟩
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hy : algebraMap k kZ' (e ⟨0, hd2⟩) = algebraMap k kZ'
        (β * algebraMap ℝ k p - 2 * (o : k) * algebraMap ℝ k q) * Zc k ⟨0, hd2⟩ := by
      simp only [map_sub, map_mul, map_ofNat, map_intCast, ← IsScalarTower.algebraMap_apply]
      linear_combination -h1
    have hy0 := (eq_zero_of_algebraMap_eq_mul_Zc k hy).2
    have hα' : algebraMap k kZ' (-(β * algebraMap ℝ k q)) =
        algebraMap k kZ' (2 * (o : k) * algebraMap ℝ k p) := by
      simp only [map_neg, map_mul, map_ofNat, map_intCast, ← IsScalarTower.algebraMap_apply]
      exact hα
    have hα'' := (algebraMap k kZ').injective hα'
    have hpq' : algebraMap ℝ k p ^ 2 + algebraMap ℝ k q ^ 2 = 1 := by
      rw [← map_pow, ← map_pow, ← map_add, hpq, map_one]
    have h2o : (2 * (o : k)) = 0 := by
      linear_combination (-algebraMap ℝ k p) * hα'' + (-algebraMap ℝ k q) * hy0 +
        (-(2 * (o : k))) * hpq'
    have : (o : k) = 0 := by
      rcases mul_eq_zero.1 h2o with h | h
      · exact absurd h two_ne_zero
      · exact h
    have : o = 0 := by exact_mod_cast this
    omega
  -- Step 2: degree 0 and the old `(12-rat)[k(Z')]`
  have e3 := ce 0 le_rfl (fun b hb => noPole b (by omega))
  have hMold : lin kZ' (fun a => algebraMap k kZ' (e a) - algebraMap k kZ' β * P * Zc k a)
      (algebraMap k kZ' β * Q) = N.old.Mvec kZ'
        (fun a => algebraMap k kZ' (e a) - algebraMap k kZ' β * P * Zc k a) := by
    funext a
    have hβQ : algebraMap k kZ' β * Q = algebraMap ℝ kZ' (4 * N.old.c / N.old.d) := by
      rw [hβ, ← IsScalarTower.algebraMap_apply, ← map_mul]
      congr 1
      simp only [ColModel.old, withD, hqdef]
      field_simp
    simp only [lin, Mvec, hβQ]
    ring
  have key12 : ∀ j, fieldDeriv (polyField (mapField kZ' (N.old.core.field j))) (τ (Φ.coeff 0)) +
      algebraMap _ Fo (N.old.core.Tcoef kZ' (N.old.Mvec kZ'
        (fun a => algebraMap k kZ' (e a) - algebraMap k kZ' β * P * Zc k a)) j) * τ (Φ.coeff 0) =
      algebraMap _ Fo (N.old.core.Tcoef kZ' (fun a => C (algebraMap k kZ' (l a))) j) := by
    intro j
    have := e3 j
    rw [if_pos rfl, hMg, hMold, hlg, hn] at this
    have hl0 : lin (m := m) (d₂ := d₂) (Y := Y) kZ' (fun a => algebraMap k kZ' (l a) -
        algebraMap k kZ' 0 * P * Zc k a) (algebraMap k kZ' 0 * Q) =
        fun a => C (algebraMap k kZ' (l a)) := by
      funext a; simp [lin]
    rw [hl0] at this
    rw [show algebraMap _ Fo (N.old.core.Tcoef kZ' (fun a => C (algebraMap k kZ' (l a))) j) =
      Tz k N.old (fun a => C (algebraMap k kZ' (l a))) j from rfl, ← this]
    simp only [Xo, Tz]
    push_cast
    ring
  obtain ⟨hl0, -⟩ := h12o (τ (Φ.coeff 0)) _ _ key12
  have hl : l = 0 := funext fun a => (algebraMap k kZ').injective (by
    simpa using congrFun hl0 a)
  refine ⟨hl, ?_⟩
  -- Step 3: `φ = 0` by LOG and the new (11)
  by_contra hφ
  have h11 := N.rotR11rat_of_old k hc hd (by omega) hFRo h11o
  obtain ⟨-, hα⟩ := h11 (logGrad φ) (-e) (-β) (isClosedForm_logGrad φ) fun j => by
    have := heq j
    rw [hl, rotT_const_zero, map_zero] at this
    rw [logGrad_dotProduct, rotT_neg_Mvec, map_neg,
      show fieldDeriv (fracGrad (algebraMap _ 𝔽r (N.rotOut p q k j))) φ =
        -(algebraMap _ 𝔽r (N.rotT p q k (N.Mvec k e) j) * φ) by linear_combination this,
      mul_neg, mul_comm _ φ, inv_mul_cancel_left₀ hφ]
  have : (4 * N.c / N.d : ℝ) = 0 := (algebraMap ℝ k).injective (by rw [map_zero]; exact neg_eq_zero.1 hα)
  rcases div_eq_zero_iff.1 this with h | h
  · exact hc (by linarith)
  · exact hd h


/-- **`PropagationStep12` holds** (blueprint §6.6, (12)), for `c ≠ 0`, `d ≠ 0`, `n = 2`. The
hypotheses `FR` and `(11-rat)[k]` of the new model are not used (the rotated `(11-rat)[k]` comes
from `rotR11rat_of_old`). -/
theorem propagationStep12_holds (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : N.n = 2) :
    N.PropagationStep12 k := fun hFRo h11o h12o _ _ =>
  N.rotR12rat_of_old k hc hd hn hFRo h11o h12o

/-- **§6.6, (12)** (paper `an-onepower`, "Adding a neuron", `n = 2`), unconditional: `FR`,
`(11-rat)[k(Z')]` and `(12-rat)[k(Z')]` of the old model `M_h(m, D₀)` give `(12-rat)[k]` of the
model with `m + 1` neurons (`c ≠ 0`, `d ≠ 0`). -/
theorem R12rat_succ_of_old (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : N.n = 2) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat kZ') (h12o : N.old.R12rat kZ') : N.R12rat k :=
  N.R12rat_of_rot _ _ k (N.D0_data hd).2.2 (N.rotR12rat_of_old k hc hd hn hFRo h11o h12o)

end ConservationLaws.Heavy.Model.ColModel
