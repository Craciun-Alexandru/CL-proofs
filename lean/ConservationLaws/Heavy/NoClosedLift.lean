/-
**`NoClosedLift`** (blueprint `polynomial-heavy` §4.5, second part of the proof of L(G)), and with it
the statement `polyShiftedPowerBiased` without hypothesis.

Let `ω` be a closed rational form over `ℝ(ϑ)` with `ω(∇_ϑ G(A)) = ∑_i lv_i G_i(A)` for all `A`,
and `lv_i ≠ 0`. At `A = s e_i` (`Heavy/NoClosedLiftNet.lean`) the fields `∇_ϑ G(s e_i)` are the
AN-fields `X_s` of the next tail `F` (multipliers `1, 1`) in the variables
`(B, D, y) = (W_{:,i}, first biases, rest)`, and vanish in the other first-layer weights
`W_o = (W_{m,j})_{j ≠ i}`; and `∑_j lv_j G_j(s e_i) = J(D + sB)·V` with
`V_m = lv_i B_m + ∑_{j ≠ i} lv_j W_{m,j}`. Moving `ω` to the constant field `k = ℝ(W_o)`
(`IsClosedForm.towerEquiv`) and extending the identity from `s ∈ ℝ` to `s ∈ k`
(`anField_of_infinite`), Lemma AN (ii) (`an_primitive`, `U = 0`) gives `lv_i J(D; y) = 0`, and
NZ (`nz_tailPoly`) gives `lv_i = 0`. FAST is `fast_tailPoly`.

Only `σ = P` with `deg P ≥ 2` and depth `h ≥ 2` are used: the hypotheses `d_{h+1} = 1`,
`c ≠ 0` of `NCL` are not needed for `NoClosedLift`.
-/
import ConservationLaws.Heavy.NoClosedLiftNet
import ConservationLaws.Heavy.LiftTail
import ConservationLaws.Heavy.FastBridgeChain
import ConservationLaws.Heavy.PrimitiveCor
import ConservationLaws.ForMathlib.FracTowerEquiv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace HeavyLG

open MvPolynomial PolySplit PolyRead Graph Finset Heavy AnVar
open scoped Classical

variable {N : ℕ} {d : Fin (N + 1 + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (i : Fin (dt d 0))

/-- The other tail parameters `W_o` (the first-layer weights `W_{m,j}`, `j ≠ i`). -/
abbrev Wo : Type := {l : TY d True // l ∉ Set.range (jv hd i)}

/-- The tail parameters as `(B, D, y) ⊕ W_o`. -/
noncomputable def πv : TY d True ≃ AnVar (Fin (dt (dd d) 0)) (TY (dd d) True) ⊕ Wo hd i :=
  (Equiv.sumCompl (fun l => l ∈ Set.range (jv hd i))).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective _ (jv_injective hd i)).symm (Equiv.refl _))

theorem πv_symm_inl (a : AnVar (Fin (dt (dd d) 0)) (TY (dd d) True)) :
    (πv hd i).symm (Sum.inl a) = jv hd i a := by
  simp [πv]

theorem πv_symm_inr (r : Wo hd i) : (πv hd i).symm (Sum.inr r) = r.1 := by
  simp [πv]

/-- The constant field `k = ℝ(W_o)`. -/
abbrev kW : Type := FractionRing (MvPolynomial (Wo hd i) ℝ)

/-- The substitution `ℝ[ϑ] → k[B, D, y]`. -/
noncomputable abbrev Ψ :
    MvPolynomial (TY d True) ℝ →ₐ[ℝ] MvPolynomial (AnVar (Fin (dt (dd d) 0)) (TY (dd d) True))
      (kW hd i) :=
  towerEquivPoly (πv hd i)

theorem Ψ_C (r : ℝ) : Ψ hd i (C r) = C (algebraMap ℝ (kW hd i) r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply]

theorem Ψ_rename (q : MvPolynomial (AnVar (Fin (dt (dd d) 0)) (TY (dd d) True)) ℝ) :
    Ψ hd i (rename (jv hd i) q) = map (algebraMap ℝ (kW hd i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [rename_C, Ψ_C, map_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p a hp =>
    rw [map_mul, rename_X, map_mul, hp, ← πv_symm_inl, towerEquivPoly_X_symm_inl, map_mul, map_X]

theorem pderiv_Ψ_eW (n : Fin (dt (dd d) 0)) (i' : Fin (dt d 0)) (m : Fin (dt (dd d) 0)) :
    pderiv (B n) (Ψ hd i (X (eW i' m))) = if i' = i ∧ m = n then 1 else 0 := by
  by_cases hi : i' = i
  · subst hi
    rw [← jv_B hd i', ← πv_symm_inl, towerEquivPoly_X_symm_inl, pderiv_X]
    by_cases hm : m = n
    · subst hm; simp
    · simp [hm]
  · rw [show eW i' m = (πv hd i).symm (Sum.inr ⟨eW i' m, eW_not_mem hd i hi m⟩) from
      (πv_symm_inr hd i ⟨eW i' m, eW_not_mem hd i hi m⟩).symm, towerEquivPoly_X_symm_inr,
      pderiv_C]
    simp [hi]

/-- **`NoClosedLift`** for the biased tails of depth `h = N + 1 ≥ 2` and `deg σ ≥ 2`
(blueprint `polynomial-heavy` §4.5, Lemma AN at `A = s e_i`). -/
theorem noClosedLift (hN : 0 < N) (P : Polynomial ℝ) (hn2 : 2 ≤ P.natDegree) :
    NoClosedLift hd P := by
  intro w hw lv hid
  by_contra hlv
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hlv
  simp only [Pi.zero_apply] at hi
  set k := kW hd i
  set F : MvPolynomial (Fin (dt (dd d) 0) ⊕ TY (dd d) True) k :=
    map (algebraMap ℝ k) (Ft hd P) with hF
  set V : Fin (dt (dd d) 0) → MvPolynomial (AnVar (Fin (dt (dd d) 0)) (TY (dd d) True)) k :=
    fun m => ∑ i', C (algebraMap ℝ k (lv i')) * Ψ hd i (X (eW i' m)) with hV
  have h0 : ∀ s : ℝ, ∀ r, Xp hd P (Pi.single i s) ((πv hd i).symm (Sum.inr r)) = 0 :=
    fun s r => by rw [πv_symm_inr]; exact Xp_single_of_not_mem hd i P hN s r.2
  set ω := fun t => towerEquivHom (πv hd i) (w ((πv hd i).symm (Sum.inl t))) with hω
  have hωc : IsClosedForm ω := (IsClosedForm.towerEquiv (πv hd i) hw (h0 0) (hid _)).1
  -- the identity for `s ∈ ℝ`
  have hfield : ∀ (s : ℝ) t, towerEquivPoly (πv hd i)
      (Xp hd P (Pi.single i s) ((πv hd i).symm (Sum.inl t))) =
        anField F 1 1 (algebraMap ℝ k s) t := by
    intro s t
    rw [πv_symm_inl, Xp_single_jv hd i P hN, Ψ_rename, ← pderiv_map, map_shiftAt,
      pderiv_shiftAt]
  have hrhs : ∀ s : ℝ, towerEquivPoly (πv hd i) (∑ i', C (lv i') * Gp hd P i' (Pi.single i s)) =
      anRhs F 0 V (algebraMap ℝ k s) := by
    intro s
    simp only [Gp_single hd i P hN, map_sum, map_mul, Ψ_rename, pderiv_shiftAt]
    simp only [Ψ_C, anField, anRhs, Sum.elim_inl, Sum.elim_inr, map_one, one_mul, Pi.zero_apply,
      mul_zero, zero_add, hV, mul_sum, map_shiftAt, hF, Jg, pderiv_map]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => sum_congr rfl fun i' _ => ?_
    ring
  have hreal : ∀ s : ℝ, ω ⬝ᵥ polyField (anField F 1 1 (algebraMap ℝ k s)) =
      algebraMap _ _ (anRhs F 0 V (algebraMap ℝ k s)) := by
    intro s
    have := (IsClosedForm.towerEquiv (πv hd i) hw (h0 s) (hid _)).2
    simp only [hfield, hrhs] at this
    exact this
  have hall := anField_of_infinite (S := Set.range (algebraMap ℝ k))
    (Set.infinite_range_of_injective (algebraMap ℝ k).injective)
    (fun s ⟨r, hr⟩ => hr ▸ hreal r)
  -- Lemma AN (ii) at `U = 0`, with FAST and NZ
  have hfast : Fast F := fast_tailPoly (wb := True) (dd_pos hd) dd_zero hN P hn2 k
  set n : Fin (dt (dd d) 0) := ⟨0, dd_pos hd (Fin.succ 0)⟩
  have hAN := (an_primitive (bs := (1 : k)) (ds := 1) (U := 0) (V := V) one_ne_zero hfast hωc
    (fun m l => by simp) hall).2.2 n
  have hVn : ∀ m, pderiv (B n) (V m) = if m = n then C (algebraMap ℝ k (lv i)) else 0 := by
    intro m
    simp only [hV, map_sum, pderiv_C_mul]
    rw [sum_congr rfl fun i' _ => congrArg _ (pderiv_Ψ_eW hd i n i' m)]
    by_cases hm : m = n <;> simp [hm]
  simp only [Pi.zero_apply, map_zero, zero_mul, sum_const_zero, mul_zero, hVn, map_one,
    one_mul] at hAN
  rw [sum_eq_single n (fun m _ hm => by simp [hm]) (by simp), if_pos rfl, scaleZero_C',
    eq_comm, mul_eq_zero] at hAN
  rcases hAN with h | h
  · apply hi
    have := (C_injective _ _) (h.trans (map_zero C).symm)
    exact (algebraMap ℝ k).injective (this.trans (map_zero _).symm)
  · exact nz_tailPoly (wb := True) (dd_pos hd) dd_zero hN P hn2 k n h

/-- **`NCL` holds**: no closed rational lift for the biased tails of depth `≥ 2` and
`σ = a z^n + c`, `a ≠ 0`, `n ≥ 2` (blueprint `polynomial-heavy` §4.5). -/
theorem ncl_holds : NCL := by
  intro h d hd a c n h2 _ ha _ hn2
  obtain ⟨N, rfl⟩ : ∃ N, h = N + 1 := ⟨h - 1, by omega⟩
  refine noClosedLift hd (by omega) _ ?_
  rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow n a ha]
  exact hn2

end HeavyLG

/-- **The biased shifted powers** (`AnalyticStatement.polyShiftedPowerBiased`), without
hypothesis: L(G) holds by `NoClosedLift` (blueprint `polynomial-heavy` §4.5). -/
theorem polyShiftedPowerBiased_holds : AnalyticStatement.polyShiftedPowerBiased :=
  HeavyLG.polyShiftedPowerBiased_of_NCL HeavyLG.ncl_holds

/-- **Theorem `an-main` with biases, without hypothesis**: every real-analytic nonconstant `σ`
without property (H) has full Lie rank at some parameter of every layered architecture with
biases of depth `≥ 2` (`AnalyticStatement.withBiases`). -/
theorem withBiases_holds : AnalyticStatement.withBiases :=
  AnalyticStatement.withBiases_of_shiftedPower polyShiftedPowerBiased_holds

end ConservationLaws
