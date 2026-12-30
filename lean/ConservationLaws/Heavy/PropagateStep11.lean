/-
Adding a neuron (§6.6): the propagation of (11), the Laurent argument.

Blueprint `polynomial-heavy`, §6.6 ("(11), `n > 2`" and "(11), `n = 2`");
paper `appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

Let `ω` be a closed form in the rotated coordinates `(v, θ_old, Z')` with
`ω(∇g_j) = Φ⁻¹ T_t(l + αU)_j`. Expand in `v` over `K = k(θ_old, Z')` (`optionLaurent`), write
`ρ = ω_v` and `ω'_e` for the Laurent coefficients of the other components, and push everything to
the old model over `k(Z')` by the tower map (`oldPart`, `Xo`, `Tz`). Then:
* `coeff_eq` (equations (P)): if the coefficients of `ω` vanish at the indices `≤ e − n`
  (`e ≤ 0`), then `ω'_e(X^old_j) + n ρ_{e−n+1} T^old_j(p U_old + q Z') = [e = 0] T^old_j(Φ⁻¹(l + αU))`;
* Claim A (`ρ_a = 0` for `a < 1 − n`): at the lowest term `k₀ = ord ρ + 1 < 2 − n`,
  - `n > 2`: `X^old φ_{k₀} = 0`, so `φ_{k₀} ∈ k(Z')` (FR and CONST), and the degree `k₀ + n − 2 < 0`
    gives a closed form with values `−n k₀ φ_{k₀} T^old(p U_old + q Z')`, against the old (11)
    since `p ≠ 0`;
  - `n = 2`: LOG gives a closed form with values `−2 k₀ T^old(p U_old + q Z')`, against the old (11);
* Claim B: `ρ_{1−n} ∈ k(Z')` (`n = 2`: LAU-1 (iv); `n > 2`: degree `2 − n` and FR);
* degree 0 and the old (11) give `l = (α/p) Z'` with `l, α ∈ k`, so `α = 0` and `l = 0`.

Differences from the blueprint: the blueprint only says "if `k₀ + n − 2 < 0`"; here the lowest
term is taken among all `k₀ < 2 − n`, which makes `k₀ + n − 2 < 0` automatic, and the case
`2 − n ≤ k₀ < 0` is absorbed in Claim B and degree 0 (the blueprint's `γ`). The hypotheses
`c ≠ 0` (so `p ≠ 0`, used by the blueprint) and `n ≥ 2` are explicit; `FR` of the new model is
not needed; `d₂ = 0` is vacuous (the old `(11-rat)` is then false, `R11rat_false_of_d2`).

Main results: `rotR11rat_of_old`, `propagationStep11_holds`, `R11rat_succ_of_old`.
-/
import ConservationLaws.Heavy.PropagateExpand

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

/-- The `θ_old`-part of the Laurent coefficient `ω'_e` of a 1-form in the rotated coordinates,
pushed to `k(Z')(θ_old)`. -/
noncomputable def oldPart (ω : RotIdx m d₂ Y → 𝔽r) (e : ℤ) : Idx m d₂ (Fin d₂ ⊕ Y) → Fo :=
  fun i => τ ((LL (ω (some (Sum.inl i)))).coeff e)

/-- The fields of a model with `m` neurons over `k(Z')`. -/
noncomputable def Xo (M : ColModel m d₂ Y) (j : ℕ) : Idx m d₂ (Fin d₂ ⊕ Y) → Fo :=
  polyField (mapField kZ' (M.core.field j))

/-- `T_t(L)_j` of a model with `m` neurons over `k(Z')`, in the fraction field. -/
noncomputable def Tz (M : ColModel m d₂ Y) (L : Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) kZ')
    (j : ℕ) : Fo :=
  algebraMap _ Fo (M.core.Tcoef kZ' L j)

theorem isClosedForm_oldPart {ω : RotIdx m d₂ Y → 𝔽r} (hω : IsClosedForm ω) (e : ℤ) :
    IsClosedForm (oldPart k ω e) :=
  (hω.laurent_coeff_closed e).tower

theorem oldPart_eq_fracGrad [CharZero k] {ω : RotIdx m d₂ Y → 𝔽r} (hω : IsClosedForm ω) {e : ℤ}
    (he : e ≠ 0) :
    oldPart k ω e = fracGrad (τ ((LL (ω none)).coeff (e - 1) /
      (e : FractionRing (MvPolynomial (SgIdx m d₂ Y) k)))) := by
  funext i
  have := congrFun (hω.laurent_coeff_eq_grad he) (Sum.inl i)
  simp only [fracGrad_apply] at this ⊢
  rw [oldPart, this, towerHom_fracPderiv]

variable (N : ColModel (m + 1) d₂ Y) {p q : ℝ}

/-- **The coefficient equations (P)** (§6.6) for a 1-form `ω` in the rotated coordinates with
`ω(∇g_j) = Φ⁻¹ T_t(L)_j`, at a degree `e ≤ 0` below which all Laurent coefficients of `ω`
vanish (indices `≤ e − n`), pushed to the old model over `k(Z')`:
`ω'_e(X^old_j) + n ρ_{e−n+1} T^old_j(p U_old + q Z') = [e = 0] T^old_j(Φ⁻¹ L)`. -/
theorem coeff_eq (hp : N.D0 * p = N.c) (hq : N.D0 * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
    (hn : 1 ≤ N.n) (ω : RotIdx m d₂ Y → 𝔽r)
    (L : Fin d₂ → MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k)
    (L' : Fin d₂ → MvPolynomial (SgIdx m d₂ Y) k)
    (hL : ∀ a, linSub (rotK p q k)ᵀ (L a) = rename some (L' a))
    (heq : ∀ j, ω ⬝ᵥ fracGrad (algebraMap _ 𝔽r (N.rotOut p q k j)) =
      algebraMap _ 𝔽r (N.rotT p q k L j))
    (e : ℤ) (he : e ≤ 0) (hω : ∀ s, ∀ a ≤ e - N.n, (LL (ω s)).coeff a = 0) (j : ℕ) :
    oldPart k ω e ⬝ᵥ Xo k N.old j + (N.n : Fo) * τ ((LL (ω none)).coeff (e - N.n + 1)) *
      Tz k N.old (lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a) (algebraMap ℝ kZ' p)) j =
    if e = 0 then Tz k N.old (fun a => tP (L' a)) j else 0 := by
  obtain ⟨H, hH⟩ := N.rotOut_shape k hp hq hpq hn j
  obtain ⟨H', hH'⟩ := N.rotT_shape k hp hq hpq L L' hL j
  have h := congrArg (fun f => τ ((LL f).coeff e)) (heq j)
  rw [hH, hH', coeff_optionLaurent_dotProduct_fracGrad ω _ _ H e hω] at h
  have hr : τ ((LL (algebraMap _ 𝔽r (rename some ((oldTT N.old (embO k) L').coeff j) +
      X none ^ N.n * H'))).coeff e) = if e = 0 then Tz k N.old (fun a => tP (L' a)) j else 0 := by
    split_ifs with h0
    · subst h0
      rw [coeff_zero_optionLaurent_shape0 hn, towerHom_algebraMap, towerPoly_oldTT]; rfl
    · rw [coeff_optionLaurent_algebraMap_of_neg _ (lt_of_le_of_ne he h0), map_zero]
  rw [hr] at h
  rw [← h, map_add, map_sum, Fintype.sum_sum_type]
  have hinr : ∀ a : Fin d₂, τ ((LL (ω (some (Sum.inr a)))).coeff e *
      algebraMap (MvPolynomial (SgIdx m d₂ Y) k) _ (pderiv (Sum.inr a) (embO k (N.old.core.fCoef j)))) = 0 := by
    intro a; rw [pderiv_inr_embO, map_zero, mul_zero, map_zero]
  rw [Finset.sum_congr rfl fun a _ => hinr a, Finset.sum_const_zero, add_zero]
  congr 1
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, towerHom_algebraMap, towerPoly_pderiv_embO]
    rfl
  · rw [map_mul, map_mul, map_natCast, towerHom_algebraMap, towerPoly_oldTT,
      show (fun a => tP (Lsg p q k a)) =
        lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a) (algebraMap ℝ kZ' p) from
        funext (towerPoly_Lsg p q k)]
    rfl


/-! ### Linearity of `T_t` and the consumer of the old `(11-rat)[k(Z')]` -/

theorem Tt_sub_C_mul {m' : ℕ} (M : ColModel m' d₂ Y) (K : Type) [Field K] [Algebra ℝ K]
    (L1 L2 : Fin d₂ → MvPolynomial (Idx m' d₂ (Fin d₂ ⊕ Y)) K) (c : K) (j : ℕ) :
    M.core.Tcoef K (fun a => L2 a - C c * L1 a) j =
      M.core.Tcoef K L2 j - C c * M.core.Tcoef K L1 j := by
  have : M.core.Tt K (fun a => L2 a - C c * L1 a) =
      M.core.Tt K L2 - Polynomial.C (C c) * M.core.Tt K L1 := by
    rw [Core.Tt, Core.Tt, Core.Tt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sub, map_mul]
    ring
  rw [Core.Tcoef, this, Polynomial.coeff_sub, Polynomial.coeff_C_mul]; rfl

theorem Tz_lin_sub (M : ColModel m d₂ Y) (l1 l2 : Fin d₂ → kZ') (α1 α2 c : kZ') (j : ℕ) :
    Tz k M (lin kZ' (l2 - c • l1) (α2 - c * α1)) j =
      Tz k M (lin kZ' l2 α2) j - algebraMap kZ' Fo c * Tz k M (lin kZ' l1 α1) j := by
  have : lin (m := m) (d₂ := d₂) (Y := Y) kZ' (l2 - c • l1) (α2 - c * α1) =
      fun a => lin kZ' l2 α2 a - C c * lin kZ' l1 α1 a := by
    funext a; simp only [lin, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]; ring
  rw [Tz, this, Tt_sub_C_mul, map_sub, map_mul, Tz, Tz,
    IsScalarTower.algebraMap_apply kZ' (MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) kZ') Fo,
    algebraMap_eq]

theorem Tz_zero (M : ColModel m d₂ Y) (j : ℕ) : Tz k M (lin kZ' 0 0) j = 0 := by
  simp [Tz, Core.Tcoef, Core.Tt, lin]

/-- **The consumer of the old `(11-rat)[k(Z')]`**: a closed form with
`ω̃(X^old_j) + c T^old_j(l₁ + α₁ U_old) = T^old_j(l₂ + α₂ U_old)` (`c ∈ k(Z')`) forces
`l₂ = c l₁` and `α₂ = c α₁`. -/
theorem old11_apply (M : ColModel m d₂ Y) (h11o : M.R11rat kZ') {ω : Idx m d₂ (Fin d₂ ⊕ Y) → Fo}
    (hω : IsClosedForm ω) (c : kZ') (l1 l2 : Fin d₂ → kZ') (α1 α2 : kZ')
    (h : ∀ j, ω ⬝ᵥ Xo k M j + algebraMap kZ' Fo c * Tz k M (lin kZ' l1 α1) j =
      Tz k M (lin kZ' l2 α2) j) :
    l2 = c • l1 ∧ α2 = c * α1 := by
  obtain ⟨hl, hα⟩ := h11o ω (l2 - c • l1) (α2 - c * α1) hω fun j => by
    show ω ⬝ᵥ Xo k M j = Tz k M _ j
    rw [Tz_lin_sub, ← h j]; ring
  exact ⟨sub_eq_zero.1 hl, sub_eq_zero.1 hα⟩

/-- `Z'_a` is transcendental over `k`: `x = y Z'_a` with `x, y ∈ k` forces `x = y = 0`. -/
theorem eq_zero_of_algebraMap_eq_mul_Zc {x y : k} {a : Fin d₂}
    (h : algebraMap k kZ' x = algebraMap k kZ' y * Zc k a) : x = 0 ∧ y = 0 := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d₂) k) kZ',
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d₂) k) kZ', Zc, ← map_mul] at h
  have h' := IsFractionRing.injective (MvPolynomial (Fin d₂) k) kZ' h
  rw [algebraMap_eq] at h'
  have h0 := congrArg (fun P : MvPolynomial (Fin d₂) k => P.coeff 0) h'
  have h1 := congrArg (fun P : MvPolynomial (Fin d₂) k => P.coeff (Finsupp.single a 1)) h'
  classical
  simp only [coeff_C, coeff_C_mul, coeff_X] at h0 h1
  refine ⟨?_, ?_⟩
  · simpa [eq_comm (a := (0 : Fin d₂ →₀ ℕ))] using h0
  · simp at h1; exact h1.symm


/-- With `d₂ = 0` the statement `(11-rat)` is false (`T_t = 0`, take `ω = 0`, `α = 1`). -/
theorem R11rat_false_of_d2 (M : ColModel m 0 Y) (K : Type) [Field K] [Algebra ℝ K] :
    ¬ M.R11rat K := fun h => by
  have := (h 0 0 1 isClosedForm_zero fun j => by
    simp [Core.Tcoef, Core.Tt]).2
  exact one_ne_zero this

/-- **§6.6, propagation of (11)** (rotated form): `FR` and `(11-rat)[k(Z')]` of the old model
`M_h(m, D₀)` give `(11-rat)[k]` of the new model in the rotated coordinates. Assumes `c ≠ 0`
(`p ≠ 0`; the blueprint uses `p ≠ 0`), `d ≠ 0` and `n ≥ 2`. -/
theorem rotR11rat_of_old (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : 2 ≤ N.n) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat kZ') : N.RotR11rat (N.c / N.D0) (N.d / N.D0) k := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have : CharZero kZ' := charZero_of_injective_algebraMap (algebraMap ℝ kZ').injective
  have : CharZero (FractionRing (MvPolynomial (SgIdx m d₂ Y) k)) :=
    charZero_of_injective_algebraMap (algebraMap ℝ _).injective
  have : CharZero Fo := charZero_of_injective_algebraMap (algebraMap ℝ Fo).injective
  obtain ⟨hp, hq, hpq⟩ := N.D0_data hd
  set p := N.c / N.D0 with hpdef
  set q := N.d / N.D0 with hqdef
  have hp0 : p ≠ 0 := div_ne_zero hc (N.D0_pos hd).ne'
  have hP0 : algebraMap ℝ kZ' p ≠ 0 := (map_ne_zero _).2 hp0
  intro ω l α hω heq
  -- the case `d₂ = 0` is vacuous
  rcases Nat.eq_zero_or_pos d₂ with hd2 | hd2
  · subst hd2; exact absurd h11o (R11rat_false_of_d2 _ _)
  set ρ := LL (ω none) with hρdef
  have hFR := hFRo.fieldFullRank kZ'
  set T1 := fun j => Tz k N.old (lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a)
    (algebraMap ℝ kZ' p)) j with hT1
  have ce := fun e he hω' j => N.coeff_eq k hp hq hpq (by omega : 1 ≤ N.n) ω (lin k l α)
    (Lgen p q k α l) (linSub_lin p q k l α) heq e he hω' j
  -- vanishing of all Laurent coefficients from that of `ρ`
  have van : ∀ e : ℤ, e ≤ 0 → (∀ a ≤ e - N.n, ρ.coeff a = 0) →
      ∀ s, ∀ a ≤ e - N.n, (LL (ω s)).coeff a = 0 := by
    intro e he hρ s a ha
    rcases s with _ | x
    · exact hρ a ha
    · have ha0 : a ≠ 0 := by omega
      have := congrFun (hω.laurent_coeff_eq_grad ha0) x
      rw [this, fracGrad_apply, ← hρdef, hρ (a - 1) (by omega), zero_div, map_zero]
  have use := fun {ω' : Idx m d₂ (Fin d₂ ⊕ Y) → Fo} (hω' : IsClosedForm ω') c l1 l2 α1 α2 h =>
    old11_apply k N.old h11o hω' c l1 l2 α1 α2 h
  -- Claim A: `ρ` has no terms below `1 - n`
  have claimA : ∀ a < 1 - (N.n : ℤ), ρ.coeff a = 0 := by
    by_contra hA
    push_neg at hA
    obtain ⟨a, ha, hρa⟩ := hA
    have hρ0 : ρ ≠ 0 := fun h => hρa (by rw [h]; rfl)
    have hoa : ρ.order ≤ a := order_le_of_coeff_ne_zero hρa
    have hρo : ρ.coeff ρ.order ≠ 0 := fun h => hρ0 (coeff_order_eq_zero.1 h)
    have hlow : ∀ b < ρ.order, ρ.coeff b = 0 := fun b hb => coeff_eq_zero_of_lt_order hb
    set o := ρ.order with ho
    have hk0 : o + 1 ≠ 0 := by omega
    set ψ := τ (ρ.coeff (o + 1 - 1) / ((o + 1 : ℤ) : FractionRing (MvPolynomial (SgIdx m d₂ Y) k)))
      with hψ
    have hgrad := oldPart_eq_fracGrad k hω hk0
    rw [← hρdef, ← hψ] at hgrad
    have hτρ : τ (ρ.coeff o) = ((o + 1 : ℤ) : Fo) * ψ := by
      rw [hψ, map_div₀, map_intCast, add_sub_cancel_right, mul_div_cancel₀]
      exact_mod_cast hk0
    have hψ0 : ψ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hτρ
      exact hρo ((map_eq_zero_iff _ (RingHom.injective _)).1 hτρ)
    have e0 := ce (o + 1) (by omega) (van (o + 1) (by omega) fun b hb => hlow b (by omega))
    rcases (show N.n = 2 ∨ 2 < N.n by omega) with h2 | h2
    · -- `n = 2`: the lowest term and LOG
      have key : ∀ j, logGrad ψ ⬝ᵥ Xo k N.old j +
          algebraMap kZ' Fo (2 * ((o + 1 : ℤ) : kZ')) * T1 j = Tz k N.old (lin kZ' 0 0) j := by
        intro j
        have := e0 j
        rw [if_neg hk0, hgrad, fracGrad_dotProduct,
          show o + 1 - (N.n : ℤ) + 1 = o by rw [h2]; push_cast; ring, hτρ, h2] at this
        push_cast at this
        have hfd : fieldDeriv (Xo k N.old j) ψ = -(2 * ((o : Fo) + 1) * T1 j) * ψ := by
          rw [hT1]; linear_combination this
        rw [Tz_zero, logGrad_dotProduct, map_mul, map_intCast, map_ofNat, hfd, mul_comm _ ψ,
          inv_mul_cancel_left₀ hψ0]
        push_cast; ring
      obtain ⟨-, hα⟩ := use (isClosedForm_logGrad ψ) _ _ _ _ _ key
      have : (2 * ((o + 1 : ℤ) : kZ')) * algebraMap ℝ kZ' p = 0 := hα.symm
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact two_ne_zero h'
        · exact hk0 (by exact_mod_cast h')
      · exact hP0 h
    · -- `n > 2`: the lowest term is constant, then degree `k₀ + n − 2`
      obtain ⟨c, hc⟩ := hFR.exists_eq_algebraMap (φ := ψ) fun j => by
        have := e0 j
        rw [if_neg hk0, hlow _ (by omega), map_zero, mul_zero, zero_mul, add_zero, hgrad,
          fracGrad_dotProduct] at this
        exact this
      have e1 := ce (o + 1 + N.n - 2) (by omega)
        (van _ (by omega) fun b hb => hlow b (by omega))
      have key : ∀ j, oldPart k ω (o + 1 + N.n - 2) ⬝ᵥ Xo k N.old j +
          algebraMap kZ' Fo ((N.n : kZ') * ((o + 1 : ℤ) : kZ') * c) * T1 j =
            Tz k N.old (lin kZ' 0 0) j := by
        intro j
        have := e1 j
        rw [if_neg (by omega), show o + 1 + (N.n : ℤ) - 2 - N.n + 1 = o by ring, hτρ, ← hc]
          at this
        rw [Tz_zero, ← this, map_mul, map_mul, map_natCast, map_intCast]
        ring
      obtain ⟨-, hα⟩ := use (isClosedForm_oldPart k hω _) _ _ _ _ _ key
      have h0 : (N.n : kZ') * ((o + 1 : ℤ) : kZ') * c * algebraMap ℝ kZ' p = 0 := hα.symm
      have hn0 : (N.n : kZ') ≠ 0 := by exact_mod_cast (show N.n ≠ 0 by omega)
      have hk0' : ((o + 1 : ℤ) : kZ') ≠ 0 := by exact_mod_cast hk0
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · rcases mul_eq_zero.1 h' with h'' | h''
            · exact absurd h'' hn0
            · exact absurd h'' hk0'
          · exact h'
        · exact absurd h hP0
      exact hψ0 (by rw [← hc, hc0, map_zero])
  -- Claim B: `ρ_{1−n}` is a constant of `k(Z')(θ_old)`
  have claimB : ∃ cB : kZ', τ (ρ.coeff (1 - N.n)) = algebraMap kZ' Fo cB := by
    rcases (show N.n = 2 ∨ 2 < N.n by omega) with h2 | h2
    · obtain ⟨lam, hlam⟩ := hω.laurent_log_coeff
      refine ⟨algebraMap k kZ' lam, ?_⟩
      rw [h2, show (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 by norm_num, hρdef, ← hlam,
        IsScalarTower.algebraMap_apply k (MvPolynomial (SgIdx m d₂ Y) k), towerHom_algebraMap,
        AlgHom.commutes, IsScalarTower.algebraMap_apply k kZ' (MvPolynomial _ kZ'),
        ← IsScalarTower.algebraMap_apply kZ' (MvPolynomial _ kZ') Fo]
    · have hk : (2 - N.n : ℤ) ≠ 0 := by omega
      have e2 := ce (2 - N.n) (by omega) (van _ (by omega) fun b hb => claimA b (by omega))
      have hgrad := oldPart_eq_fracGrad k hω hk
      rw [← hρdef] at hgrad
      obtain ⟨c, hc⟩ := hFR.exists_eq_algebraMap
          (φ := τ (ρ.coeff (2 - N.n - 1) /
            ((2 - N.n : ℤ) : FractionRing (MvPolynomial (SgIdx m d₂ Y) k)))) fun j => by
        have := e2 j
        rw [if_neg hk, claimA _ (by omega), map_zero, mul_zero, zero_mul, add_zero, hgrad,
          fracGrad_dotProduct] at this
        exact this
      refine ⟨((2 - N.n : ℤ) : kZ') * c, ?_⟩
      have hk' : ((2 - N.n : ℤ) : Fo) ≠ 0 := by exact_mod_cast hk
      rw [map_mul, map_intCast, hc, map_div₀, map_intCast,
        show (2 : ℤ) - N.n - 1 = 1 - N.n by ring, mul_div_cancel₀ _ hk']
  -- degree 0
  obtain ⟨cB, hcB⟩ := claimB
  have e3 := ce 0 le_rfl (van 0 le_rfl fun b hb => claimA b (by omega))
  have hLg : (fun a => tP (Lgen p q k α l a)) = lin kZ' (fun a => algebraMap k kZ' (l a) -
      algebraMap k kZ' α * algebraMap ℝ kZ' p * Zc k a)
      (algebraMap k kZ' α * algebraMap ℝ kZ' q) := funext (towerPoly_Lgen p q k α l)
  have key : ∀ j, oldPart k ω 0 ⬝ᵥ Xo k N.old j + algebraMap kZ' Fo ((N.n : kZ') * cB) * T1 j =
      Tz k N.old (lin kZ' (fun a => algebraMap k kZ' (l a) -
        algebraMap k kZ' α * algebraMap ℝ kZ' p * Zc k a)
        (algebraMap k kZ' α * algebraMap ℝ kZ' q)) j := by
    intro j
    have := e3 j
    rw [if_pos rfl, show (0 : ℤ) - N.n + 1 = 1 - N.n by ring, hcB, hLg] at this
    rw [← this, map_mul, map_natCast, hT1]
  obtain ⟨hl, hα⟩ := use (isClosedForm_oldPart k hω 0) _ _ _ _ _ key
  have hPQ : algebraMap ℝ kZ' p ^ 2 + algebraMap ℝ kZ' q ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, hpq, map_one]
  have hla : ∀ a, algebraMap k kZ' (l a * algebraMap ℝ k p) = algebraMap k kZ' α * Zc k a := by
    intro a
    have h1 := congrFun hl a
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    linear_combination algebraMap ℝ kZ' p * h1 - algebraMap ℝ kZ' q * Zc k a * hα +
      algebraMap k kZ' α * Zc k a * hPQ
  have hα0 : α = 0 := (eq_zero_of_algebraMap_eq_mul_Zc k (hla ⟨0, hd2⟩)).2
  refine ⟨funext fun a => ?_, hα0⟩
  have := (eq_zero_of_algebraMap_eq_mul_Zc k (hla a)).1
  exact (mul_eq_zero.1 this).resolve_right ((map_ne_zero _).2 hp0)


/-- **`PropagationStep11` holds** (blueprint §6.6, (11)), for `c ≠ 0`, `d ≠ 0`, `n ≥ 2`. The
hypothesis `FR` of the new model is not used. -/
theorem propagationStep11_holds (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : 2 ≤ N.n) :
    N.PropagationStep11 k := fun hFRo h11o _ => N.rotR11rat_of_old k hc hd hn hFRo h11o

/-- **§6.6, (11)** (paper `an-onepower`, "Adding a neuron"), unconditional: `FR` and
`(11-rat)[k(Z')]` of the old model `M_h(m, D₀)` give `(11-rat)[k]` of the model with `m + 1`
neurons (`c ≠ 0`, `d ≠ 0`, `n ≥ 2`). -/
theorem R11rat_succ_of_old (hc : N.c ≠ 0) (hd : N.d ≠ 0) (hn : 2 ≤ N.n) (hFRo : N.old.core.FR)
    (h11o : N.old.R11rat kZ') : N.R11rat k :=
  N.R11rat_of_rot _ _ k (N.D0_data hd).2.2 (N.rotR11rat_of_old k hc hd hn hFRo h11o)

end ConservationLaws.Heavy.Model.ColModel
