/-
Adding a neuron (§6.6), step (i): the expansion in `v` of the rotated output and forcing.

Blueprint `polynomial-heavy`, §6.6 ("The expansion"); paper
`appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

In the rotated coordinates `θ_rot = (v, θ_old, Z')` (`RotIdx`, `v = none`) the output of the model
`N` with `m + 1` neurons is `F(Z_old + t vⁿ L; y)` with `L = p U_old + q Z'`
(`rot_subst_rename`, from `map_Zt_rot`). With the first-order Taylor formula modulo `(vⁿ)²`:
* `rotOut_shape`: `g_j = f_old,j + vⁿ T_old,j(L) + vⁿ⁺¹ H` (`A + rⁿ B + rⁿ⁺¹ H` in the notation of
  `ForMathlib/LaurentExpand.lean`);
* `rotT_shape`: `Φ⁻¹ T_t(L')_j = T_old,j(Φ⁻¹ L') + vⁿ H` when `Φ⁻¹ L'` is free of `v`
  (`linSub_lin`, `linSub_Mvec`, `linSub_const`: the forcings of (11) and (12), with
  `U = q U_old − p Z'`).
The pieces are written over `k[θ_old, Z']` (`embO`, `oldTT`), and the tower map
`k[θ_old, Z'] → k(Z')[θ_old]` turns them into the old model over `k(Z')`
(`towerPoly_pderiv_embO`, `towerPoly_oldTT`, `towerPoly_Lsg`, `towerPoly_Lgen`).
-/
import ConservationLaws.Heavy.Propagate
import ConservationLaws.ForMathlib.LaurentExpand
import ConservationLaws.ForMathlib.FracTower

set_option linter.unusedSectionVars false

namespace ConservationLaws.Heavy.Model.ColModel
open MvPolynomial Finset Matrix

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (p q : ℝ) (k : Type) [Field k] [Algebra ℝ k]

/-- The images of the original variables in the rotated coordinates. -/
noncomputable def rotX : Idx (m + 1) d₂ (Fin d₂ ⊕ Y) → MvPolynomial (RotIdx m d₂ Y) k
  | Sum.inl i => Fin.lastCases (X none) (fun i => X (some (Sum.inl (iv i)))) i
  | Sum.inr (Sum.inl (i, a)) => Fin.lastCases
      (C (algebraMap ℝ k p) * X (some (Sum.inl (iU a))) + C (algebraMap ℝ k q) * X (some (Sum.inr a)))
      (fun i => X (some (Sum.inl (iW i a)))) i
  | Sum.inr (Sum.inr (Sum.inl a)) =>
      C (algebraMap ℝ k q) * X (some (Sum.inl (iU a))) - C (algebraMap ℝ k p) * X (some (Sum.inr a))
  | Sum.inr (Sum.inr (Sum.inr y)) => X (some (Sum.inl (iy y)))

theorem linSub_rotK_X (s : Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) :
    linSub (rotK p q k)ᵀ (X s) = rotX p q k s := by
  rw [linSub_X]
  simp only [Matrix.transpose_apply, rotK, rotMat, Matrix.map_apply]
  rcases s with i | ⟨i, a⟩ | a | y
  · induction i using Fin.lastCases with
    | last => simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]
    | cast i => simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]
  · induction i using Fin.lastCases with
    | last =>
      simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]
      simp only [apply_ite (algebraMap ℝ k), apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    | cast i =>
      simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]
      rw [Fintype.sum_eq_single (i, a)]
      · simp
      · intro x hx; rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd (Prod.ext h1 h2) hx
  · simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]
    simp only [apply_ite (algebraMap ℝ k), apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · simp [rotX, rhoVec, rho, Fintype.sum_option, Fintype.sum_sum_type, Pi.single_apply, iv, iW, iU, iq, iy]


/-- The rotation `Φ⁻¹` on real polynomials, as an `ℝ`-algebra map into the rotated coordinates. -/
noncomputable def rotHom :
    MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) ℝ →ₐ[ℝ] MvPolynomial (RotIdx m d₂ Y) k :=
  aeval (rotX p q k)

theorem linSub_map_eq_rotHom (P : MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) ℝ) :
    linSub (rotK p q k)ᵀ (map (algebraMap ℝ k) P) = rotHom p q k P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [rotHom, linSub, MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | mul_X P s h => rw [map_mul, map_mul, h, map_X, linSub_rotK_X, map_mul, rotHom, aeval_X]

/-- The old variables in the rotated coordinates. -/
noncomputable def oldAlg :
    MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ →ₐ[ℝ] MvPolynomial (RotIdx m d₂ Y) k :=
  aeval fun i => X (some (Sum.inl i))

/-- The coordinates `(θ_old, Z')` (all rotated coordinates but `v`). -/
abbrev SgIdx (m d₂ : ℕ) (Y : Type) := Idx m d₂ (Fin d₂ ⊕ Y) ⊕ Fin d₂

/-- The old variables in `k[θ_old, Z']`. -/
noncomputable def embO : MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ →+* MvPolynomial (SgIdx m d₂ Y) k :=
  (rename Sum.inl).toRingHom.comp (MvPolynomial.map (algebraMap ℝ k))

theorem rename_some_embO (P : MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ) :
    rename some (embO k P) = oldAlg k P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [embO, oldAlg, MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P s h => simp only [map_mul, h, embO, oldAlg] at *; simp

theorem rename_some_comp_embO :
    (rename (R := k) (some : SgIdx m d₂ Y → RotIdx m d₂ Y)).toRingHom.comp (embO k) =
      (oldAlg (m := m) (d₂ := d₂) (Y := Y) k : _ →+* _) :=
  RingHom.ext fun P => rename_some_embO k P

theorem polynomial_map_aeval {ι A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (g : ι → Polynomial A) (G : MvPolynomial ι ℝ) :
    Polynomial.map f.toRingHom (aeval g G) = aeval (fun i => Polynomial.map f.toRingHom (g i)) G := by
  have := MvPolynomial.comp_aeval_apply (f := g) (Polynomial.mapAlgHom f) G
  simpa [Polynomial.coe_mapAlgHom] using this

variable (N : ColModel (m + 1) d₂ Y)

/-- `L = p U_old + q Z'` in `k[θ_old, Z']`. -/
noncomputable def Lsg (a : Fin d₂) : MvPolynomial (SgIdx m d₂ Y) k :=
  C (algebraMap ℝ k p) * X (Sum.inl (iU a)) + C (algebraMap ℝ k q) * X (Sum.inr a)

/-- The arguments of the rest `F` in the old model: `Z_old(t)` and `y`. -/
noncomputable def argOld : Fin d₂ ⊕ Y → Polynomial (MvPolynomial (RotIdx m d₂ Y) k) :=
  Sum.elim (fun a => Polynomial.map (oldAlg (m := m) (d₂ := d₂) (Y := Y) k).toRingHom (N.old.core.Zt a))
    (fun y => Polynomial.C (X (some (Sum.inl (iy y)))))

/-- The shift `t vⁿ L` of the arguments. -/
noncomputable def argShift : Fin d₂ ⊕ Y → Polynomial (MvPolynomial (RotIdx m d₂ Y) k) :=
  Sum.elim (fun a => Polynomial.C (X none ^ N.n * rename some (Lsg p q k a)) * Polynomial.X) 0

theorem old_subst_rename (G : MvPolynomial (Fin d₂ ⊕ Y) ℝ) :
    Polynomial.map (oldAlg (m := m) (d₂ := d₂) (Y := Y) k).toRingHom (N.old.core.subst (rename (Sum.map id Sum.inr) G)) =
      aeval (argOld k N) G := by
  rw [Core.subst, aeval_rename, polynomial_map_aeval]
  refine congrArg (fun g => aeval g G) (funext fun b => ?_)
  rcases b with a | y
  · rfl
  · simp [argOld, oldAlg, iy]

section rot

variable {p q} (hp : N.D0 * p = N.c) (hq : N.D0 * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
include hp hq hpq

theorem map_Zt_rot (a : Fin d₂) :
    Polynomial.map (rotHom (m := m) (d₂ := d₂) (Y := Y) p q k).toRingHom (N.core.Zt a) = argOld k N (Sum.inl a) +
      argShift p q k N (Sum.inl a) := by
  simp only [Core.Zt, argOld, argShift, Sum.elim_inl, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum,
    Fin.sum_univ_castSucc]
  simp [rotHom, oldAlg, rotX, ColModel.core, ColModel.old, withD, Lsg, iv, iW, iU, iq]
  set ψ : ℝ → Polynomial (MvPolynomial (RotIdx m d₂ Y) k) := fun r => Polynomial.C (C (algebraMap ℝ k r))
    with hψ
  have hm : ∀ r s, ψ (r * s) = ψ r * ψ s := fun r s => by simp [hψ]
  have hp' : ψ N.D0 * ψ p = ψ N.c := by rw [← hm, hp]
  have hq' : ψ N.D0 * ψ q = ψ N.d := by rw [← hm, hq]
  have hpq' : ψ p ^ 2 + ψ q ^ 2 = 1 := by simp only [hψ, ← map_pow, ← map_add, hpq, map_one]
  simp only [hψ] at hp' hq' hpq'
  linear_combination
    (-(Polynomial.C (C ((algebraMap ℝ k) q)) * Polynomial.C (X (some (Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))))) -
      Polynomial.C (C ((algebraMap ℝ k) p)) * Polynomial.C (X (some (Sum.inr a)) : MvPolynomial (RotIdx m d₂ Y) k))) * hq' +
    (-(Polynomial.C (C ((algebraMap ℝ k) p)) * Polynomial.C (X (some (Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))))) +
      Polynomial.C (C ((algebraMap ℝ k) q)) * Polynomial.C (X (some (Sum.inr a)) : MvPolynomial (RotIdx m d₂ Y) k))) * hp' +
    (Polynomial.C (C ((algebraMap ℝ k) N.D0)) *
      Polynomial.C (X (some (Sum.inl (Sum.inr (Sum.inr (Sum.inl a))))) : MvPolynomial (RotIdx m d₂ Y) k)) * hpq'

theorem rot_subst_rename (G : MvPolynomial (Fin d₂ ⊕ Y) ℝ) :
    Polynomial.map (rotHom (m := m) (d₂ := d₂) (Y := Y) p q k).toRingHom
      (N.core.subst (rename (Sum.map id Sum.inr) G)) = aeval (argOld k N + argShift p q k N) G := by
  rw [Core.subst, aeval_rename, polynomial_map_aeval]
  refine congrArg (fun g => aeval g G) (funext fun b => ?_)
  rcases b with a | y
  · exact N.map_Zt_rot k hp hq hpq a
  · simp [argOld, argShift, rotHom, rotX, iy, iq]

end rot

theorem argShift_mem (b : Fin d₂ ⊕ Y) :
    argShift p q k N b ∈ Ideal.span {Polynomial.C (X none ^ N.n)} := by
  rcases b with a | y
  · refine Ideal.mem_span_singleton'.2 ⟨Polynomial.C (rename some (Lsg p q k a)) * Polynomial.X, ?_⟩
    simp only [argShift, Sum.elim_inl, map_mul]; ring
  · simp [argShift]

/-- `X_t T_t(L)` written with a general embedding `ε` of the coefficients: the polynomial
`t Σ_a ε(∂_a F(Z(t); y)) L_a`. -/
noncomputable def oldTT {m' : ℕ} (M : ColModel m' d₂ Y) {R : Type*} [CommRing R]
    (ε : MvPolynomial (Idx m' d₂ (Fin d₂ ⊕ Y)) ℝ →+* R) (L : Fin d₂ → R) : Polynomial R :=
  Polynomial.X * ∑ a, Polynomial.map ε (M.core.subst (pderiv (Sum.inl a) M.core.F)) *
    Polynomial.C (L a)

theorem map_oldTT {m' : ℕ} (M : ColModel m' d₂ Y) {R R' : Type*} [CommRing R] [CommRing R']
    (ε : MvPolynomial (Idx m' d₂ (Fin d₂ ⊕ Y)) ℝ →+* R) (L : Fin d₂ → R) (f : R →+* R') :
    Polynomial.map f (oldTT M ε L) = oldTT M (f.comp ε) (f ∘ L) := by
  simp only [oldTT, Polynomial.map_mul, Polynomial.map_X]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  simp [Polynomial.map_map]

theorem Tt_eq_oldTT {m' : ℕ} (M : ColModel m' d₂ Y) (L : Fin d₂ → MvPolynomial (Idx m' d₂ (Fin d₂ ⊕ Y)) k) :
    M.core.Tt k L = oldTT M (MvPolynomial.map (algebraMap ℝ k)) L := rfl

theorem pderiv_coreF {m' : ℕ} (M : ColModel m' d₂ Y) (a : Fin d₂) :
    pderiv (Sum.inl a) M.core.F = rename (Sum.map id Sum.inr) (pderiv (Sum.inl a) M.F) := by
  have := pderiv_rename (R := ℝ) (f := Sum.map (id : Fin d₂ → Fin d₂) (Sum.inr : Y → Fin d₂ ⊕ Y))
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) (Sum.inl a) M.F
  rw [show M.core.F = rename (Sum.map id Sum.inr) M.F from rfl]
  simpa using this

variable {p q}

/-- **(i) The expansion of the rotated output in `v`**: the coefficient of `t^j` of
`F(Z_old + t vⁿ L; y)` is `f_old,j + vⁿ T_old,j(L) + O(vⁿ⁺¹)`. -/
theorem rotOut_shape (hp : N.D0 * p = N.c) (hq : N.D0 * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
    (hn : 1 ≤ N.n) (j : ℕ) :
    ∃ H, N.rotOut p q k j = rename some (embO k (N.old.core.fCoef j)) +
      X none ^ N.n * rename some ((oldTT N.old (embO k) (Lsg p q k)).coeff j) +
      X none ^ (N.n + 1) * H := by
  have hT := aeval_add_sub_sub_mem_sq (Ideal.span {Polynomial.C (X none ^ N.n)})
    (x := argOld k N) (h := argShift p q k N) (argShift_mem p q k N) N.F
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hT
  obtain ⟨s, hs⟩ := hT
  have h1 : N.rotOut p q k j = (aeval (argOld k N + argShift p q k N) N.F).coeff j := by
    rw [rotOut, linSub_map_eq_rotHom, Core.fCoef, ← rot_subst_rename k N hp hq hpq N.F,
      Polynomial.coeff_map]
    rfl
  have h2 : (aeval (argOld k N) N.F).coeff j = rename some (embO k (N.old.core.fCoef j)) := by
    rw [← old_subst_rename, Polynomial.coeff_map, rename_some_embO]; rfl
  have h3 : ∑ b, argShift p q k N b * aeval (argOld k N) (pderiv b N.F) =
      Polynomial.C (X none ^ N.n) *
        Polynomial.map (rename some).toRingHom (oldTT N.old (embO k) (Lsg p q k)) := by
    rw [map_oldTT, rename_some_comp_embO, Fintype.sum_sum_type]
    simp only [argShift, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, oldTT, Finset.mul_sum, pderiv_coreF]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e := old_subst_rename k N (pderiv (Sum.inl a) N.F)
    simp only [AlgHom.toRingHom_eq_coe] at e
    rw [show N.old.F = N.F from rfl, e]
    ring
  have hs' : aeval (argOld k N + argShift p q k N) N.F = aeval (argOld k N) N.F +
      ∑ b, argShift p q k N b * aeval (argOld k N) (pderiv b N.F) +
      s * Polynomial.C ((X none ^ N.n) ^ 2) := by
    rw [map_pow]; linear_combination -hs
  obtain ⟨n', hn'⟩ : ∃ n', N.n = n' + 1 := ⟨N.n - 1, by omega⟩
  refine ⟨X none ^ n' * s.coeff j, ?_⟩
  rw [h1, hs', Polynomial.coeff_add, Polynomial.coeff_add, h2, h3, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, Polynomial.coeff_mul_C, hn']
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

/-- **(i) The expansion of the rotated forcing in `v`**: if `Φ⁻¹ L` is free of `v`, then the
coefficient of `t^j` of `T_t(L)` is `T_old,j(Φ⁻¹ L) + O(vⁿ)`. -/
theorem rotT_shape (hp : N.D0 * p = N.c) (hq : N.D0 * q = N.d) (hpq : p ^ 2 + q ^ 2 = 1)
    (L : Fin d₂ → MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k)
    (L' : Fin d₂ → MvPolynomial (SgIdx m d₂ Y) k)
    (hL : ∀ a, linSub (rotK p q k)ᵀ (L a) = rename some (L' a)) (j : ℕ) :
    ∃ H, N.rotT p q k L j = rename some ((oldTT N.old (embO k) L').coeff j) + X none ^ N.n * H := by
  have hz : ∀ a, ∃ s, s * Polynomial.C (X none ^ N.n) =
      aeval (argOld k N + argShift p q k N) (pderiv (Sum.inl a) N.F) -
        aeval (argOld k N) (pderiv (Sum.inl a) N.F) := fun a =>
    Ideal.mem_span_singleton'.1 (aeval_add_sub_mem _ (argShift_mem p q k N) _)
  choose s hs using hz
  have hlin : (linSub (rotK p q k)ᵀ).toRingHom.comp (MvPolynomial.map (algebraMap ℝ k)) =
      (rotHom (m := m) (d₂ := d₂) (Y := Y) p q k).toRingHom :=
    RingHom.ext fun P => linSub_map_eq_rotHom p q k P
  have h1 : N.rotT p q k L j = (oldTT N (rotHom (m := m) (d₂ := d₂) (Y := Y) p q k).toRingHom
      (fun a => rename some (L' a))).coeff j := by
    rw [rotT, Core.Tcoef, Tt_eq_oldTT, ← hlin]
    rw [show (linSub (rotK p q k)ᵀ) ((N.oldTT (MvPolynomial.map (algebraMap ℝ k)) L).coeff j) =
      (Polynomial.map (linSub (rotK p q k)ᵀ).toRingHom
        (N.oldTT (MvPolynomial.map (algebraMap ℝ k)) L)).coeff j from
      (Polynomial.coeff_map _ _).symm, map_oldTT]
    rw [show (⇑(linSub (rotK p q k)ᵀ).toRingHom ∘ L) = fun a => rename some (L' a) from
      funext fun a => hL a]
  have h2 : oldTT N (rotHom (m := m) (d₂ := d₂) (Y := Y) p q k).toRingHom
      (fun a => rename some (L' a)) =
      Polynomial.map (rename some).toRingHom (oldTT N.old (embO k) L') +
        Polynomial.C (X none ^ N.n) *
          (Polynomial.X * ∑ a, s a * Polynomial.C (rename some (L' a))) := by
    rw [map_oldTT, rename_some_comp_embO]
    simp only [oldTT, pderiv_coreF, rot_subst_rename k N hp hq hpq,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e := old_subst_rename k N (pderiv (Sum.inl a) N.F)
    simp only [AlgHom.toRingHom_eq_coe] at e
    rw [show N.old.F = N.F from rfl, e]
    linear_combination (Polynomial.X * Polynomial.C (rename some (L' a))) * (hs a).symm
  refine ⟨(Polynomial.X * ∑ a, s a * Polynomial.C (rename some (L' a))).coeff j, ?_⟩
  rw [h1, h2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  rfl


/-! ### The forcing vectors in the rotated coordinates -/

variable (p q)

/-- `γ + β U` with `U = q U_old − p Z'`, in `k[θ_old, Z']`. -/
noncomputable def Lgen (β : k) (γ : Fin d₂ → k) (a : Fin d₂) : MvPolynomial (SgIdx m d₂ Y) k :=
  C (γ a) + C β * (C (algebraMap ℝ k q) * X (Sum.inl (iU a)) -
    C (algebraMap ℝ k p) * X (Sum.inr a))

theorem linSub_rotK_U (a : Fin d₂) :
    linSub (rotK p q k)ᵀ (X (iU a) : MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k) =
      C (algebraMap ℝ k q) * X (some (Sum.inl (iU a))) -
        C (algebraMap ℝ k p) * X (some (Sum.inr a)) := by
  rw [linSub_rotK_X]; rfl

theorem linSub_lin (l : Fin d₂ → k) (α : k) (a : Fin d₂) :
    linSub (rotK p q k)ᵀ (lin (m := m + 1) (d₂ := d₂) (Y := Y) k l α a) =
      rename some (Lgen (m := m) (Y := Y) p q k α l a) := by
  simp only [lin, Lgen, map_add, map_mul, algHom_C, linSub_rotK_U, map_sub, rename_X, algebraMap_eq]

theorem linSub_Mvec (e : Fin d₂ → k) (a : Fin d₂) :
    linSub (rotK p q k)ᵀ (N.Mvec k e a) =
      rename some (Lgen (m := m) (Y := Y) p q k (algebraMap ℝ k (4 * N.c / N.d)) e a) := by
  simp only [Mvec, Lgen, map_add, map_mul, algHom_C, linSub_rotK_U, map_sub, rename_X, algebraMap_eq]
  ring

theorem linSub_const (l : Fin d₂ → k) (a : Fin d₂) :
    linSub (rotK p q k)ᵀ (C (l a) : MvPolynomial (Idx (m + 1) d₂ (Fin d₂ ⊕ Y)) k) =
      rename some (Lgen (m := m) (Y := Y) p q k 0 l a) := by
  simp [Lgen]

/-! ### The tower map `k(θ_old, Z') → k(Z')(θ_old)` on the pieces -/

local notation "kZ'" => kZ d₂ k

/-- The variables `Z'` as constants of `k(Z')`. -/
noncomputable def Zc (a : Fin d₂) : kZ' := algebraMap (MvPolynomial (Fin d₂) k) kZ' (X a)

theorem towerPoly_comp_embO :
    (towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k).toRingHom.comp (embO k) =
      MvPolynomial.map (algebraMap ℝ kZ') := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [embO, IsScalarTower.algebraMap_apply ℝ k kZ', towerPoly]
  · simp [embO]

theorem towerPoly_oldTT (M : ColModel m d₂ Y) (L' : Fin d₂ → MvPolynomial (SgIdx m d₂ Y) k) (j : ℕ) :
    towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k ((oldTT M (embO k) L').coeff j) =
      M.core.Tcoef kZ' (fun a => towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k (L' a)) j := by
  have := congrArg (fun P : Polynomial _ => P.coeff j)
    (map_oldTT M (embO k) L' (towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k).toRingHom)
  simp only [Polynomial.coeff_map, towerPoly_comp_embO] at this
  rw [Core.Tcoef, Tt_eq_oldTT]
  exact this

theorem towerPoly_Lsg (a : Fin d₂) :
    towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k (Lsg p q k a) =
      lin kZ' (fun a => algebraMap ℝ kZ' q * Zc k a) (algebraMap ℝ kZ' p) a := by
  simp [Lsg, lin, Zc, IsScalarTower.algebraMap_apply ℝ k kZ', iU]
  ring

theorem towerPoly_Lgen (β : k) (γ : Fin d₂ → k) (a : Fin d₂) :
    towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k (Lgen p q k β γ a) =
      lin kZ' (fun a => algebraMap k kZ' (γ a) - algebraMap k kZ' β * algebraMap ℝ kZ' p * Zc k a)
        (algebraMap k kZ' β * algebraMap ℝ kZ' q) a := by
  simp [Lgen, lin, Zc, IsScalarTower.algebraMap_apply ℝ k kZ', iU]
  ring

theorem pderiv_inr_embO (a : Fin d₂) (P : MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ) :
    pderiv (Sum.inr a) (embO k P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [embO]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P i h =>
    rw [map_mul, Derivation.leibniz, h]
    simp [embO]

theorem towerPoly_pderiv_embO (M : ColModel m d₂ Y) (i : Idx m d₂ (Fin d₂ ⊕ Y)) (j : ℕ) :
    towerPoly (Idx m d₂ (Fin d₂ ⊕ Y)) (Fin d₂) k (pderiv (Sum.inl i) (embO k (M.core.fCoef j))) =
      mapField kZ' (M.core.field j) i := by
  rw [towerPoly_pderiv]
  have := RingHom.congr_fun (towerPoly_comp_embO (m := m) (Y := Y) k) (M.core.fCoef j)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this, mapField, Core.field, pderiv_map]

end ConservationLaws.Heavy.Model.ColModel
