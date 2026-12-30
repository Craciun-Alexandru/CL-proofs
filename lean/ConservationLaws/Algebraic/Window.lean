/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"Allowing moving coefficients": the property (6) of the paper, `V ∩ ℂ[u, u⁻¹] = ℂ u`, in a
finite window of exponents `1 + m i`, `|i| ≤ D`, and its stability when one weight of a row
varies ("Specialize the incoming weights of `g` to one predecessor. The rank drop persists").
-/
import ConservationLaws.Algebraic.Rows
import ConservationLaws.Dilation.Points
import Mathlib.RingTheory.MatrixPolynomialAlgebra

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation

/-- **Window independence** (the property (6) of the paper in the window of exponents
`1 + m i`, `|i| ≤ D`): if `∑_i p_{i+D} u^{1+mi}` lies in `V` on `[0, 1]` (written as
`u^{mD-1} v = P(u^m)` with `deg P ≤ 2D`), then only the coefficient of `u` (`i = 0`) can be
nonzero. -/
def IndW (m D : ℕ) (V : Submodule ℝ (ℝ → ℝ)) (u : ℝ → ℝ) : Prop :=
  ∀ P : ℝ[X], P.natDegree ≤ 2 * D →
    (∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ (m * D - 1) * v x = P.eval (u x ^ m)) →
    ∀ j, j ≠ D → P.coeff j = 0

theorem coeff_scl (p : ℝ[X]) (t : ℝ) (j : ℕ) : (scl p t).coeff j = t ^ j * p.coeff j := by
  unfold scl
  rw [comp_C_mul_X_coeff]
  ring

/-- Window independence does not depend on the scale of `u`. -/
theorem indW_smul {m D : ℕ} {V : Submodule ℝ (ℝ → ℝ)} {u : ℝ → ℝ} (h : IndW m D V u) {l : ℝ}
    (hl : l ≠ 0) : IndW m D V (fun x => l * u x) := by
  intro P hP ⟨v, hv, hveq⟩ j hj
  have h1 := h (scl P (l ^ m)) (by rw [natDegree_scl (pow_ne_zero _ hl)]; exact hP)
    ⟨l ^ (m * D - 1) • v, V.smul_mem _ hv, fun x hx => by
      have := hveq x hx
      simp only [Pi.smul_apply, smul_eq_mul, eval_scl]
      rw [← mul_pow, ← this, mul_pow]
      ring⟩ j hj
  rw [coeff_scl] at h1
  exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ hl))

/-- A smaller window. -/
theorem indW_mono {m D D' : ℕ} (hm : 1 ≤ m) (hD' : 1 ≤ D') (hle : D' ≤ D)
    {V : Submodule ℝ (ℝ → ℝ)} {u : ℝ → ℝ} (h : IndW m D V u) : IndW m D' V u := by
  intro P hP ⟨v, hv, hveq⟩ j hj
  have h1 := h (X ^ (D - D') * P) (by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      omega)
    ⟨v, hv, fun x hx => by
      have := hveq x hx
      rw [eval_mul, eval_pow, eval_X, ← this, ← mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      have : m * D' ≥ 1 := le_trans hD' (Nat.le_mul_of_pos_left _ (by omega))
      have : m * D = m * (D - D') + m * D' := by rw [← mul_add]; congr 1; omega
      omega⟩ (j + (D - D')) (by omega)
  rwa [coeff_X_pow_mul] at h1

/-- In the first layer (`V = ℝ x`, `u = w x`) window independence holds. -/
theorem indW_level_one {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) {w : ℝ} (hw : w ≠ 0) :
    IndW m D (Submodule.span ℝ {fun x : ℝ => x}) (fun x => w * x) := by
  refine indW_smul ?_ hw
  intro P hP ⟨v, hv, hveq⟩ j hj
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h1 : C α * X ^ (m * D) - expand ℝ m P = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (Set.Icc_infinite (zero_lt_one' ℝ)).mono fun x hx => ?_
    have := hveq x hx
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
      expand_eval]
    rw [← this]
    have e : x ^ (m * D) = x ^ (m * D - 1) * x := by
      rw [← pow_succ]
      congr 1
      have : m * D ≥ 1 := le_trans hD (Nat.le_mul_of_pos_left _ (by omega))
      omega
    rw [e]
    ring
  have h2 := congrArg (fun p : ℝ[X] => p.coeff (j * m)) h1
  simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_expand_mul (by omega : 0 < m),
    coeff_zero] at h2
  have hne : j * m ≠ m * D := by
    intro h
    apply hj
    rw [mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [if_neg hne, mul_zero, zero_sub, neg_eq_zero] at h2
  exact h2

/-! ### Varying one weight of a row -/

/-- The restriction to `[0, 1]` (extension by zero). -/
noncomputable def resI : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := Set.indicator (Set.Icc (0 : ℝ) 1) f
  map_add' f g := by
    funext x
    simp only [Set.indicator, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext x
    simp only [Set.indicator, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem resI_apply_of_mem {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    resI f x = f x := Set.indicator_of_mem hx f

/-- The index set of the window family: the exponents `j ≠ D` and a basis of `V`. -/
abbrev WIdx (D r : ℕ) := {j : Fin (2 * D + 1) // j.val ≠ D} ⊕ Fin r

/-- The window family: `u^{mj}` (`j ≠ D`) and `u^{mD-1} b_l`. -/
noncomputable def wfam (m D : ℕ) {r : ℕ} (u : ℝ → ℝ) (b : Fin r → ℝ → ℝ) (x : ℝ) :
    WIdx D r → ℝ :=
  Sum.elim (fun j => u x ^ (m * j.1.val)) (fun l => u x ^ (m * D - 1) * b l x)

theorem eval_split {D : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ 2 * D) (y : ℝ) :
    P.eval y = P.coeff D * y ^ D
      + ∑ j : {j : Fin (2 * D + 1) // j.val ≠ D}, P.coeff j.1.val * y ^ j.1.val := by
  rw [eval_eq_sum_range' (n := 2 * D + 1) (by omega), Finset.sum_range
    (fun i => P.coeff i * y ^ i)]
  rw [← Finset.add_sum_erase _ _ (mem_univ (⟨D, by omega⟩ : Fin (2 * D + 1)))]
  congr 1
  exact Finset.sum_subtype _ (fun j => by simp [Fin.ext_iff]) _

theorem indW_of_indep {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) {V : Submodule ℝ (ℝ → ℝ)}
    {r : ℕ} (b : Basis (Fin r) ℝ (V.map resI)) {u : ℝ → ℝ} (hu : u ∈ V)
    (h : ∀ c : WIdx D r → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ α, wfam m D u (fun l => (b l : ℝ → ℝ)) x α * c α = 0) → c = 0) :
    IndW m D V u := by
  intro P hP ⟨v, hv, hveq⟩ j hj
  have hrep : ∀ (f : ℝ → ℝ) (hf : f ∈ V) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      f x = ∑ l, b.repr ⟨resI f, Submodule.mem_map_of_mem hf⟩ l * (b l : ℝ → ℝ) x := by
    intro f hf x hx
    have e := congrArg (fun w : V.map resI => (w : ℝ → ℝ) x)
      (b.sum_repr ⟨resI f, Submodule.mem_map_of_mem hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at e
    rw [e]
    exact (resI_apply_of_mem hx).symm
  have hc := h (Sum.elim (fun j => P.coeff j.1.val)
    (fun l => P.coeff D * b.repr ⟨resI u, Submodule.mem_map_of_mem hu⟩ l
      - b.repr ⟨resI v, Submodule.mem_map_of_mem hv⟩ l)) (fun x hx => by
    rw [Fintype.sum_sum_type]
    simp only [wfam, Sum.elim_inl, Sum.elim_inr]
    have e1 := hveq x hx
    rw [eval_split hP] at e1
    have e2 := hrep u hu x hx
    have e3 := hrep v hv x hx
    have e4 : ∀ l, u x ^ (m * D - 1) * (b l : ℝ → ℝ) x
        * (P.coeff D * b.repr ⟨resI u, Submodule.mem_map_of_mem hu⟩ l
          - b.repr ⟨resI v, Submodule.mem_map_of_mem hv⟩ l)
        = u x ^ (m * D - 1) * (P.coeff D *
          (b.repr ⟨resI u, Submodule.mem_map_of_mem hu⟩ l * (b l : ℝ → ℝ) x)
          - b.repr ⟨resI v, Submodule.mem_map_of_mem hv⟩ l * (b l : ℝ → ℝ) x) := fun l => by
      ring
    rw [Finset.sum_congr rfl fun l _ => e4 l, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← e2, ← e3]
    have e5 : ∀ j : {j : Fin (2 * D + 1) // j.val ≠ D},
        u x ^ (m * j.1.val) * P.coeff j.1.val = P.coeff j.1.val * (u x ^ m) ^ j.1.val :=
      fun j => by rw [← pow_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e5 j]
    have e6 : u x ^ (m * D - 1) * u x = (u x ^ m) ^ D := by
      rw [← pow_succ, ← pow_mul]
      congr 1
      have : m * D ≥ 1 := le_trans hD (Nat.le_mul_of_pos_left _ (by omega))
      omega
    linear_combination (-1 : ℝ) * e1 + P.coeff D * e6)
  by_cases hjD : j ≤ 2 * D
  · have := congrFun hc (Sum.inl ⟨⟨j, by omega⟩, hj⟩)
    simpa using this
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem indep_of_indW {m D : ℕ} {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An (Set.Icc (0 : ℝ) 1))
    {r : ℕ} (b : Basis (Fin r) ℝ (V.map resI)) {u : ℝ → ℝ} (hu : u ∈ An (Set.Icc (0 : ℝ) 1))
    (hu0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0) (h : IndW m D V u)
    (c : WIdx D r → ℝ) (hc : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ α, wfam m D u (fun l => (b l : ℝ → ℝ)) x α * c α = 0) : c = 0 := by
  obtain ⟨v, hv, hvw⟩ := Submodule.mem_map.mp
    (∑ l, c (Sum.inr l) • b l : V.map resI).2
  let P : ℝ[X] := ∑ j : {j : Fin (2 * D + 1) // j.val ≠ D},
    C (c (Sum.inl j)) * X ^ j.1.val
  have hPc : ∀ j : {j : Fin (2 * D + 1) // j.val ≠ D}, P.coeff j.1.val = c (Sum.inl j) := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [if_neg (fun h => hi (Subtype.ext (Fin.ext h.symm)))]) (by simp)]
    simp
  have hPD : P.natDegree ≤ 2 * D := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine natDegree_C_mul_X_pow_le _ _ |>.trans ?_
    have := j.1.isLt
    omega
  have hcoe : ∀ x, ((∑ l, c (Sum.inr l) • b l : V.map resI) : ℝ → ℝ) x
      = ∑ l, c (Sum.inr l) * (b l : ℝ → ℝ) x := fun x => by
    simp [Finset.sum_apply]
  have hrel : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ^ (m * D - 1) * (-v) x = P.eval (u x ^ m) := by
    intro x hx
    have e1 := hc x hx
    rw [Fintype.sum_sum_type] at e1
    simp only [wfam, Sum.elim_inl, Sum.elim_inr] at e1
    have e2 : v x = ∑ l, c (Sum.inr l) * (b l : ℝ → ℝ) x := by
      rw [← hcoe, ← hvw, resI_apply_of_mem hx]
    have e3 : ∑ l, u x ^ (m * D - 1) * (b l : ℝ → ℝ) x * c (Sum.inr l)
        = u x ^ (m * D - 1) * v x := by
      rw [e2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e4 : ∀ j : {j : Fin (2 * D + 1) // j.val ≠ D},
        u x ^ (m * j.1.val) * c (Sum.inl j) = c (Sum.inl j) * (u x ^ m) ^ j.1.val :=
      fun j => by rw [← pow_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => e4 j, e3] at e1
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Pi.neg_apply]
    linear_combination -e1
  have hP := h P hPD ⟨-v, V.neg_mem hv, hrel⟩
  have hinl : ∀ j, c (Sum.inl j) = 0 := fun j => by
    rw [← hPc j]
    exact hP _ j.2
  have hP0 : P = 0 := by
    simp only [P, hinl, C_0, zero_mul, Finset.sum_const_zero]
  have hv0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = 0 := by
    have hvn : (-v) ∈ An (Set.Icc (0 : ℝ) 1) := hV (V.neg_mem hv)
    have := cancel_An hvn (g := fun x => u x ^ (m * D - 1))
      ((mem_An.mp hu).pow _).continuousOn
      (fun x hx => by rw [hrel x hx, hP0, eval_zero])
      (fun h0 => hu0 fun x hx => by
        by_contra hx0
        exact pow_ne_zero _ hx0 (h0 x hx))
    intro x hx
    simpa using this x hx
  have hw0 : (∑ l, c (Sum.inr l) • b l : V.map resI) = 0 := by
    apply Subtype.ext
    funext x
    rw [← hvw]
    simp only [resI, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator, Submodule.coe_zero,
      Pi.zero_apply]
    split_ifs with hx
    · exact hv0 x hx
    · rfl
  have hinr := Fintype.linearIndependent_iff.mp b.linearIndependent _ hw0
  funext α
  cases α with
  | inl j => exact hinl j
  | inr l => exact hinr l

/-- **Varying one weight of a row, window version.** If the window property holds for `a`, it
holds for `g + τ a` for all but finitely many `τ` (`g, a ∈ V`). Evaluation minors: the
determinant at suitable points is a polynomial in `t` for `a + t g`, nonzero at `t = 0`. -/
theorem finite_indW_tau {m D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) {V : Submodule ℝ (ℝ → ℝ)}
    [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) {g a : ℝ → ℝ} (hg : g ∈ V)
    (ha : a ∈ V) (ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0) (h : IndW m D V a) :
    {τ : ℝ | ¬ IndW m D V (fun x => g x + τ * a x)}.Finite := by
  let b := Module.finBasis ℝ (V.map resI)
  let bf : Fin (finrank ℝ (V.map resI)) → ℝ → ℝ := fun l => (b l : ℝ → ℝ)
  obtain ⟨pts, hpts, hdet⟩ := exists_det_ne_zero (Set.Icc (0 : ℝ) 1) (wfam m D a bf)
    (indep_of_indW hV b (hV ha) ha0 h)
  let Mp : Matrix (WIdx D (finrank ℝ (V.map resI))) (WIdx D (finrank ℝ (V.map resI))) ℝ[X] :=
    Matrix.of fun α β => Sum.elim
      (fun j => (C (a (pts α)) + X * C (g (pts α))) ^ (m * j.1.val))
      (fun l => (C (a (pts α)) + X * C (g (pts α))) ^ (m * D - 1) * C (bf l (pts α))) β
  have hev : ∀ t : ℝ, Mp.det.eval t
      = (Matrix.of fun α β => wfam m D (fun x => a x + t * g x) bf (pts α) β).det := by
    intro t
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext α β
    cases β <;> simp [Mp, wfam, mul_comm (g _) t]
  have hne : Mp.det ≠ 0 := by
    intro h0
    apply hdet
    have := hev 0
    rw [h0, eval_zero] at this
    rw [this]
    congr 1
    ext α β
    simp
  refine ((Set.finite_singleton (0 : ℝ)).union
    ((finite_setOfPred_isRoot hne).image fun t => t⁻¹)).subset ?_
  intro τ hτ
  by_cases hτ0 : τ = 0
  · exact Or.inl hτ0
  right
  refine ⟨τ⁻¹, ?_, inv_inv τ⟩
  by_contra hroot
  apply hτ
  have hu : (fun x => a x + τ⁻¹ * g x) ∈ V := V.add_mem ha (V.smul_mem _ hg)
  have hI := indW_of_indep hm hD b hu (fun c hc => by
    have hd : (Matrix.of fun α β => wfam m D (fun x => a x + τ⁻¹ * g x) bf (pts α) β).det
        ≠ 0 := by
      rw [← hev]
      exact hroot
    refine Matrix.eq_zero_of_mulVec_eq_zero hd ?_
    funext α
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact hc _ (hpts α))
  have e : (fun x => g x + τ * a x) = fun x => τ * (a x + τ⁻¹ * g x) := by
    funext x
    field_simp
    ring
  rw [e]
  exact indW_smul hI hτ0

end Alg

end ConservationLaws
