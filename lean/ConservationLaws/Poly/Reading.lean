/-
Lemma R of the blueprint `polynomial` ("reading the identity").

Paper: `sections/appendix/c2-analytic.tex`, Section `an-fast`, paragraph "Reading the polynomial
identity" (and its use in Section `an-bias`).

Setting. `σ` a real polynomial of degree `n ≥ 2`, biases `b`, a symmetric matrix `M`, a vector
`β`, and functions `G_i`, `R` on `ℝ^d` which are polynomial in each variable separately
(`SepPoly`). The identity (8') of the blueprint is
`∑_i ((M z)_i + β_i) σ'(z_i + b_i) G_i(A) + R(A) = 0` for all `z`, with `A = σ(z + b)`.
-/
import ConservationLaws.ForMathlib.PolynomialResidue
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace ConservationLaws

namespace Reading

open Polynomial Finset Function
open scoped Matrix

variable {d : ℕ}

/-- A function on `ℝ^d` which is a polynomial in each variable when the others are fixed. -/
def SepPoly (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (A : Fin d → ℝ) (i : Fin d), ∃ p : ℝ[X], ∀ x, f (update A i x) = p.eval x

/-- **Extension from products of infinite sets.** A separately polynomial function vanishing on
a product of infinite sets vanishes everywhere. -/
theorem eq_zero_of_sepPoly {f : (Fin d → ℝ) → ℝ} (hf : SepPoly f) (S : Fin d → Set ℝ)
    (hS : ∀ l, (S l).Infinite) (h : ∀ A, (∀ l, A l ∈ S l) → f A = 0) (A : Fin d → ℝ) :
    f A = 0 := by
  classical
  suffices H : ∀ T : Finset (Fin d), ∀ A : Fin d → ℝ, (∀ l ∉ T, A l ∈ S l) → f A = 0 from
    H univ A fun l hl => absurd (mem_univ l) hl
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun A hA => h A fun l => hA l (Finset.notMem_empty l)
  | insert i T hi ih =>
    intro A hA
    obtain ⟨p, hp⟩ := hf A i
    have hp0 : p = 0 := by
      refine p.eq_zero_of_infinite_isRoot ((hS i).mono fun x hx => ?_)
      show p.eval x = 0
      rw [← hp]
      refine ih _ fun l hl => ?_
      by_cases hli : l = i
      · subst hli; simpa using hx
      · rw [update_of_ne hli]
        exact hA l fun h' => (Finset.mem_insert.mp h').elim hli hl
    have := hp (A i)
    rwa [update_eq_self, hp0, eval_zero] at this

/-- A nonconstant real polynomial takes infinitely many values. -/
theorem infinite_range_eval {σ : ℝ[X]} (hσ : 0 < σ.natDegree) (b : ℝ) :
    (Set.range fun u => σ.eval (u + b)).Infinite := by
  intro hfin
  set p := σ.comp (X + C b) with hpdef
  have hp : p.natDegree = σ.natDegree := by simp [hpdef, natDegree_comp]
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ c ∈ Set.range (fun u => σ.eval (u + b)),
      {u | p.eval u = (C c).eval u} := by
    intro u _
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨u, rfl⟩, by simp [hpdef, eval_comp]⟩
  have : ∃ c ∈ Set.range (fun u => σ.eval (u + b)), {u | p.eval u = (C c).eval u}.Infinite := by
    by_contra hne
    push Not at hne
    have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
    exact Set.infinite_univ ((hfin.biUnion fun c hc => hne c hc).subset hcover)
  obtain ⟨c, -, hc⟩ := this
  have := eq_of_infinite_eval_eq p (C c) hc
  rw [this, natDegree_C] at hp
  omega

/-- `X s' - n s` has degree `< n` when `s` has degree `n ≥ 1`. -/
theorem natDegree_X_mul_derivative_sub_lt {s : ℝ[X]} {n : ℕ} (hn : s.natDegree = n)
    (hn0 : 0 < n) : (X * derivative s - C (n : ℝ) * s).natDegree < n := by
  have : (X * derivative s - C (n : ℝ) * s).natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    rcases eq_or_lt_of_le (show n ≤ k + 1 by omega) with h | h
    · subst h; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (hn ▸ h)]; ring
  omega

/-- `σ(· + c)` as a polynomial. -/
noncomputable def sh (σ : ℝ[X]) (c : ℝ) : ℝ[X] := σ.comp (X + C c)

theorem natDegree_sh (σ : ℝ[X]) (c : ℝ) : (sh σ c).natDegree = σ.natDegree := by
  simp [sh, natDegree_comp]

theorem eval_sh (σ : ℝ[X]) (c u : ℝ) : (sh σ c).eval u = σ.eval (u + c) := by
  simp [sh, eval_comp]

theorem eval_derivative_sh (σ : ℝ[X]) (c u : ℝ) :
    (derivative (sh σ c)).eval u = (derivative σ).eval (u + c) := by
  simp [sh, derivative_comp, eval_comp]

/-- The point `A = σ(z + b)`. -/
noncomputable def Sv (σ : ℝ[X]) (b z : Fin d → ℝ) : Fin d → ℝ := fun l => σ.eval (z l + b l)

/-- The identity (8') of the blueprint:
`∑_i ((M z)_i + β_i) σ'(z_i + b_i) G_i(A) + R(A) = 0` for all `z`, `A = σ(z + b)`. -/
def Ident (σ : ℝ[X]) (b β : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (G : Fin d → (Fin d → ℝ) → ℝ) (R : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ z : Fin d → ℝ, ∑ i, ((M *ᵥ z) i + β i) * (derivative σ).eval (z i + b i) * G i (Sv σ b z)
    + R (Sv σ b z) = 0

theorem mulVec_update (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i k : Fin d) (u : ℝ) :
    (M *ᵥ update z i u) k = (M *ᵥ update z i 0) k + M k i * u := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ l, M k l * update z i u l
      = ∑ l, (M k l * update z i 0 l + M k l * (Pi.single i u : Fin d → ℝ) l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
    _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']

theorem Sv_update (σ : ℝ[X]) (b z : Fin d → ℝ) (i : Fin d) (u : ℝ) :
    Sv σ b (update z i u) = update (Sv σ b z) i ((sh σ (b i)).eval u) := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [Sv, eval_sh]
  · simp [Sv, update_of_ne hl]

variable {σ : ℝ[X]} {b β : Fin d → ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
  {G : Fin d → (Fin d → ℝ) → ℝ} {R : (Fin d → ℝ) → ℝ} {n : ℕ}

/-- **Reading the identity in the coordinate `z_i`** (first part of the proof of Lemma R).
With `s(u) = σ(u + b_i)`, `c_i = (M z⁰)_i + β_i` (`z⁰ = z` with `z_i = 0`) and
`rem = (M_ii X + c_i) s' - n M_ii s` (degree `< n`), for every `1 ≤ j < n` and every `a`:
`rem_j G_i(A[i := a]) + [j = 1] ∑_{k ≠ i} M_ki σ'(z_k + b_k) G_k(A[i := a]) = 0`. -/
theorem read_coord (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) (i : Fin d) (z : Fin d → ℝ) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n) (a : ℝ) :
    ((C (M i i) * X + C ((M *ᵥ update z i 0) i + β i)) * derivative (sh σ (b i))
        - C (n * M i i) * sh σ (b i)).coeff j * G i (update (Sv σ b z) i a)
      + ∑ k ∈ univ.erase i, (if j = 1 then M k i * (derivative σ).eval (z k + b k) else 0)
        * G k (update (Sv σ b z) i a) = 0 := by
  classical
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  set s := sh σ (b i) with hsdef
  have hs : s.natDegree = n := by rw [hsdef, natDegree_sh, hn]
  set z0 := update z i 0 with hz0
  set A := Sv σ b z with hA
  choose P hP using fun k => hG k A i
  obtain ⟨PR, hPR⟩ := hR A i
  set c := (M *ᵥ z0) i + β i with hc
  set rem := (C (M i i) * X + C c) * derivative s - C (n * M i i) * s with hrem
  have hremdeg : rem.natDegree < n := by
    have e : rem = C (M i i) * (X * derivative s - C (n : ℝ) * s) + C c * derivative s := by
      rw [hrem, C_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
        (natDegree_X_mul_derivative_sub_lt hs (by omega))
    · refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (natDegree_derivative_le s)
        (by omega))
  set dk : Fin d → ℝ := fun k => (derivative σ).eval (z k + b k) with hdk
  let p : Fin 3 ⊕ Fin d → ℝ[X] := Sum.elim ![rem, 1, 1]
    fun k => C (M k i * dk k) * X + C (((M *ᵥ z0) k + β k) * dk k)
  let H : Fin 3 ⊕ Fin d → ℝ[X] := Sum.elim ![P i, C ((n : ℝ) * M i i) * X * P i, PR] P
  have hp : ∀ t ∈ (univ : Finset (Fin 3)).disjSum (univ.erase i), (p t).natDegree < n := by
    rintro (t | k) _
    · fin_cases t
      · exact hremdeg
      · simp [p]; omega
      · simp [p]; omega
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)
      · rw [natDegree_C]; omega
  have hu : ∀ u, ∑ t ∈ (univ : Finset (Fin 3)).disjSum (univ.erase i),
      (p t).eval u * (H t).eval (s.eval u) = 0 := by
    intro u
    have h := hid (update z i u)
    have hMv : ∀ k, (M *ᵥ update z i u) k = (M *ᵥ z0) k + M k i * u := fun k =>
      mulVec_update M z i k u
    rw [Sv_update, ← Finset.add_sum_erase _ _ (mem_univ i)] at h
    simp only [hMv, update_self] at h
    rw [← eval_derivative_sh σ (b i) u, ← hA, ← hsdef] at h
    rw [Finset.sum_disjSum, Fin.sum_univ_three]
    simp only [p, H, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eval_one, one_mul, eval_mul,
      eval_C, eval_X, eval_add, ← hP, ← hPR]
    have hsum : ∑ k ∈ univ.erase i, ((M *ᵥ z0) k + M k i * u + β k)
          * (derivative σ).eval (update z i u k + b k) * G k (update A i (s.eval u))
        = ∑ k ∈ univ.erase i, (M k i * dk k * u + ((M *ᵥ z0) k + β k) * dk k)
          * G k (update A i (s.eval u)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hk)]
      ring
    rw [hsum] at h
    have hremu : rem.eval u = (M i i * u + c) * (derivative s).eval u
        - n * M i i * s.eval u := by
      simp [hrem]
    rw [hremu]
    linear_combination h
  have key := sum_coeff_mul_eval_eq_zero hs (by omega) _ p H hp hu hjn a
  rw [Finset.sum_disjSum, Fin.sum_univ_three] at key
  simp only [p, H, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, coeff_one, coeff_add,
    coeff_C_mul_X, coeff_C, ← hP] at key
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ite_false, zero_mul, add_zero] at key
  exact key

theorem SepPoly.lin {f g : (Fin d → ℝ) → ℝ} (hf : SepPoly f) (hg : SepPoly g) (c₁ c₂ : ℝ) :
    SepPoly fun A => c₁ * f A + c₂ * g A := by
  intro A i
  obtain ⟨p, hp⟩ := hf A i
  obtain ⟨q, hq⟩ := hg A i
  exact ⟨C c₁ * p + C c₂ * q, fun x => by simp [hp, hq]⟩

theorem leadingCoeff_sh (σ : ℝ[X]) (c : ℝ) : (sh σ c).leadingCoeff = σ.leadingCoeff := by
  rw [sh, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero)]
  simp

/-- Every point whose coordinates outside `{i, k}` are values of `σ(· + b_l)` is of the form
`σ(z + b)` with the coordinates `i`, `k` replaced. -/
theorem exists_Sv_update (σ : ℝ[X]) (b : Fin d → ℝ) (i k : Fin d) (A : Fin d → ℝ)
    (hA : ∀ l, l ≠ i → l ≠ k → A l ∈ Set.range fun u => σ.eval (u + b l)) :
    ∃ z, update (update (Sv σ b z) i (A i)) k (A k) = A := by
  classical
  choose y hy using hA
  refine ⟨fun l => if h : l ≠ i ∧ l ≠ k then y l h.1 h.2 else 0, funext fun l => ?_⟩
  by_cases hlk : l = k
  · subst hlk; simp
  by_cases hli : l = i
  · subst hli; simp [update_of_ne hlk]
  · simp [Sv, hli, hlk, hy]

/-- **Lemma R, off-diagonal part, the identity** (blueprint: "M diagonal"): reading the
`u^1`-equation of `read_coord` in a second coordinate `z_k` at the power `n - 1`. -/
theorem read_offDiag (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) {i k : Fin d} (hik : i ≠ k) (z : Fin d → ℝ)
    (a x : ℝ) :
    (if n = 2 then (derivative (sh σ (b i))).coeff 1 * M i k else 0)
        * G i (update (update (Sv σ b z) i a) k x)
      + M k i * (n * σ.leadingCoeff) * G k (update (update (Sv σ b z) i a) k x) = 0 := by
  classical
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  set sk := sh σ (b k) with hsk
  have hskn : sk.natDegree = n := by rw [hsk, natDegree_sh, hn]
  set si := sh σ (b i) with hsi
  set B := update (Sv σ b z) i a with hB
  choose Q hQ using fun l => hG l B k
  set w := update (update z i 0) k 0 with hw
  set α := M i i * (derivative si).coeff 0 + ((M *ᵥ w) i + β i) * (derivative si).coeff 1
    - n * M i i * si.coeff 1 with hα
  set dl : Fin d → ℝ := fun l => (derivative σ).eval (z l + b l) with hdl
  let T := (univ : Finset (Fin 2)).disjSum ((univ.erase i).erase k)
  let p : Fin 2 ⊕ Fin d → ℝ[X] :=
    Sum.elim ![C α + C ((derivative si).coeff 1 * M i k) * X, C (M k i) * derivative sk]
      fun l => C (M l i * dl l)
  let H : Fin 2 ⊕ Fin d → ℝ[X] := Sum.elim ![Q i, Q k] Q
  have hp : ∀ t ∈ T, (p t).natDegree < n := by
    rintro (t | l) _
    · fin_cases t
      · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · rw [natDegree_C]; omega
        · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by omega)
      · exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_derivative_le sk))
          (by omega)
    · simp only [p, Sum.elim_inr, natDegree_C]; omega
  have hu : ∀ v, ∑ t ∈ T, (p t).eval v * (H t).eval (sk.eval v) = 0 := by
    intro v
    have h := read_coord hn hn2 hG hR hid i (update z k v) (j := 1) le_rfl (by omega) a
    have hc : (M *ᵥ update (update z k v) i 0) i = (M *ᵥ w) i + M i k * v := by
      rw [update_comm hik.symm, mulVec_update]
    have hrem : ∀ c : ℝ, ((C (M i i) * X + C c) * derivative si - C (n * M i i) * si).coeff 1
        = M i i * (derivative si).coeff 0 + c * (derivative si).coeff 1
          - n * M i i * si.coeff 1 := by
      intro c
      have e : (C (M i i) * X + C c) * derivative si - C (n * M i i) * si
          = C (M i i) * (X * derivative si) + C c * derivative si - C (n * M i i) * si := by ring
      rw [e, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul]
    rw [← hsi, hrem, hc, Sv_update, update_comm hik.symm, ← hB,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hik.symm, mem_univ k⟩)] at h
    simp only [ite_true, update_self] at h
    rw [← eval_derivative_sh σ (b k) v, ← hsk] at h
    have hsum : ∑ l ∈ (univ.erase i).erase k, M l i * (derivative σ).eval (update z k v l + b l)
          * G l (update B k (sk.eval v))
        = ∑ l ∈ (univ.erase i).erase k, M l i * dl l * G l (update B k (sk.eval v)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [hsum] at h
    simp only [T, Finset.sum_disjSum, Fin.sum_univ_two, p, H, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, eval_add, eval_mul, eval_C,
      eval_X, ← hQ]
    linear_combination h
  have key := sum_coeff_mul_eval_eq_zero hskn (by omega) T p H hp hu (j := n - 1) (by omega) x
  simp only [T, Finset.sum_disjSum, Fin.sum_univ_two, p, H, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, coeff_add, coeff_C, coeff_C_mul_X, ← hQ] at key
  rw [coeff_C_mul, coeff_derivative sk (n - 1)] at key
  have hn1 : n - 1 ≠ 0 := by omega
  have hn1' : n - 1 + 1 = n := by omega
  have hlead : sk.coeff n = σ.leadingCoeff := by
    rw [← hskn, ← leadingCoeff, hsk, leadingCoeff_sh]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  simp only [hn1, ite_false, zero_add, zero_mul, Finset.sum_const_zero, add_zero, hn1', hlead,
    hcast] at key
  by_cases h2 : n = 2
  · have h21 : n - 1 = 1 := by omega
    simp only [h21, h2, ite_true] at key ⊢
    linear_combination key
  · have h21 : n - 1 ≠ 1 := by omega
    simp only [h21, h2, ite_false] at key ⊢
    linear_combination key

/-- **Lemma R, `M` is diagonal.** Under the nondegeneracy assumptions `G_i ≢ 0` and, for
`n = 2`, `G_i + G_k ≢ 0` (`i ≠ k`), and `M` symmetric, the identity (8') forces `M_ki = 0` for
`i ≠ k`. -/
theorem offDiag_eq_zero (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) (hsymm : ∀ i k, M i k = M k i)
    (hGne : ∀ i, ∃ A, G i A ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, G i A + G k A ≠ 0) {i k : Fin d} (hik : i ≠ k) :
    M k i = 0 := by
  classical
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have hσ : 0 < σ.natDegree := by omega
  set c1 := if n = 2 then (derivative (sh σ (b i))).coeff 1 * M i k else 0 with hc1
  set c2 := M k i * (n * σ.leadingCoeff) with hc2
  have hF : ∀ A, c1 * G i A + c2 * G k A = 0 := by
    refine eq_zero_of_sepPoly ((hG i).lin (hG k) c1 c2)
      (fun l => if l = i ∨ l = k then Set.univ else Set.range fun u => σ.eval (u + b l))
      (fun l => ?_) fun A hA => ?_
    · split_ifs
      · exact Set.infinite_univ
      · exact infinite_range_eval hσ _
    · obtain ⟨z, hz⟩ := exists_Sv_update σ b i k A fun l hli hlk => by
        simpa [hli, hlk] using hA l
      rw [← hz]
      exact read_offDiag hn hn2 hG hR hid hik z (A i) (A k)
  have hlead : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hσ)
  by_cases h2 : n = 2
  · have hdeg : (sh σ (b i)).natDegree = 2 := by rw [natDegree_sh, hn, h2]
    have hd : (derivative (sh σ (b i))).coeff 1 = 2 * σ.leadingCoeff := by
      rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, ← hdeg, coeff_natDegree,
        leadingCoeff_sh]
      norm_num
      ring
    obtain ⟨A, hA⟩ := hGne2 h2 i k hik
    have h := hF A
    simp only [hc1, hc2, h2, ite_true, hd, hsymm i k] at h
    have h' : (2 * σ.leadingCoeff * M k i) * (G i A + G k A) = 0 := by
      push_cast at h; linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · rcases mul_eq_zero.mp h'' with h3 | h3
      · exact absurd h3 (mul_ne_zero two_ne_zero hlead)
      · exact h3
    · exact absurd h'' hA
  · obtain ⟨A, hA⟩ := hGne k
    have h := hF A
    simp only [hc1, hc2, h2, ite_false, zero_mul, zero_add] at h
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h3 | h3
      · exact h3
      · exact absurd h3 (mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) hlead)
    · exact absurd h' hA

/-- **Lemma R, diagonal part.** If moreover `M` is diagonal, then for each `i`: `M_ii = 0`
forces `β_i = 0`, and `M_ii ≠ 0` forces `σ = a (X - u₀)^n + c` with `u₀ = b_i - β_i / M_ii`. -/
theorem diag (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) (hoff : ∀ i k, i ≠ k → M i k = 0)
    (hGne : ∀ i, ∃ A, G i A ≠ 0) (i : Fin d) :
    (M i i = 0 → β i = 0) ∧ (M i i ≠ 0 → σ = C σ.leadingCoeff * (X - C (b i - β i / M i i)) ^ n
      + C (σ.eval (b i - β i / M i i))) := by
  classical
  have : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  have hσ : 0 < σ.natDegree := by omega
  set s := sh σ (b i) with hsdef
  have hs : s.natDegree = n := by rw [hsdef, natDegree_sh, hn]
  set rem := (C (M i i) * X + C (β i)) * derivative s - C (n * M i i) * s with hrem
  have hc : ∀ z : Fin d → ℝ, (M *ᵥ update z i 0) i + β i = β i := by
    intro z
    simp only [Matrix.mulVec, dotProduct, add_eq_right]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = i
    · subst hl; simp
    · rw [hoff i l (Ne.symm hl), zero_mul]
  have hremj : ∀ j, 1 ≤ j → j < n → rem.coeff j = 0 := by
    intro j hj1 hjn
    have hF : ∀ A, rem.coeff j * G i A + 0 * G i A = 0 := by
      refine eq_zero_of_sepPoly ((hG i).lin (hG i) _ 0)
        (fun l => if l = i then Set.univ else Set.range fun u => σ.eval (u + b l))
        (fun l => ?_) fun A hA => ?_
      · split_ifs
        · exact Set.infinite_univ
        · exact infinite_range_eval hσ _
      · obtain ⟨z, hz⟩ := exists_Sv_update σ b i i A fun l hli _ => by simpa [hli] using hA l
        rw [update_idem] at hz
        have h := read_coord hn hn2 hG hR hid i z hj1 hjn (A i)
        rw [hc z, hz] at h
        have hsum : ∑ k ∈ univ.erase i, (if j = 1 then M k i * (derivative σ).eval (z k + b k)
            else 0) * G k A = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [hoff k i (Finset.ne_of_mem_erase hk)]
          simp
        rw [hsum, add_zero] at h
        rw [zero_mul, add_zero]
        exact h
    obtain ⟨A, hA⟩ := hGne i
    have h := hF A
    rw [zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hA
  have hremdeg : rem.natDegree < n := by
    have e : rem = C (M i i) * (X * derivative s - C (n : ℝ) * s) + C (β i) * derivative s := by
      rw [hrem, C_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
        (natDegree_X_mul_derivative_sub_lt hs (by omega))
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (natDegree_derivative_le s)
        (by omega))
  have hremC : rem = C (rem.coeff 0) := by
    ext j
    rw [coeff_C]
    split_ifs with hj
    · subst hj; rfl
    · rcases lt_or_ge j n with hjn | hjn
      · exact hremj j (by omega) hjn
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hlead : σ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hσ)
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · have h := congrArg (fun p => p.coeff (n - 1)) hremC
    simp only [hrem, hM, map_zero, zero_mul, zero_add, mul_zero, sub_zero, coeff_C_mul,
      coeff_C, coeff_derivative] at h
    rw [if_neg (show n - 1 ≠ 0 by omega), show n - 1 + 1 = n by omega, ← hs, coeff_natDegree, hsdef,
      leadingCoeff_sh] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exfalso
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact hlead h''
      · exact absurd h'' (by positivity)
  · set u := -(β i / M i i) with hu
    have hE : (X - C u) * derivative s - C (n : ℝ) * s = C (rem.coeff 0 / M i i) := by
      have e : rem = C (M i i) * ((X - C u) * derivative s - C (n : ℝ) * s) := by
        rw [hrem, hu, C_neg, sub_neg_eq_add, C_mul]
        have : C (M i i) * C (β i / M i i) = C (β i) := by
          rw [← C_mul, mul_div_cancel₀ _ hM]
        linear_combination (-(derivative s)) * this
      have h2 := congrArg (fun p => C (M i i)⁻¹ * p) (e.symm.trans hremC)
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hM, C_1, one_mul] at h2
      rw [h2, div_eq_inv_mul]
    have hEu := eq_C_mul_X_sub_C_pow_add_C_of_euler hs (by omega) hE
    rw [hsdef, leadingCoeff_sh, eval_sh] at hEu
    have hσs : σ = (sh σ (b i)).comp (X - C (b i)) := by
      rw [sh, Polynomial.comp_assoc]; simp
    conv_lhs => rw [hσs, hEu]
    simp only [add_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp]
    have e1 : u + b i = b i - β i / M i i := by rw [hu]; ring
    rw [← e1, C_add]
    ring

/-- **Lemma R and its corollary** (blueprint §4, Step N4 and "Corollary (P1, P2)"; paper:
"Reading the polynomial identity"). If the identity (8') holds with `M` symmetric, under the
nondegeneracy assumptions `G_i ≢ 0` and (for `n = 2`) `G_i + G_k ≢ 0`, and `σ` is not of the
form `a (X - u₀)^n + c` with `u₀ = b_i - β_i / M_ii` for any `i` with `M_ii ≠ 0`, then
`M = 0`, `β = 0` and `R ≡ 0`. -/
theorem reading (hn : σ.natDegree = n) (hn2 : 2 ≤ n) (hG : ∀ k, SepPoly (G k))
    (hR : SepPoly R) (hid : Ident σ b β M G R) (hsymm : ∀ i k, M i k = M k i)
    (hGne : ∀ i, ∃ A, G i A ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, G i A + G k A ≠ 0)
    (hnot : ∀ i, M i i ≠ 0 → σ ≠ C σ.leadingCoeff * (X - C (b i - β i / M i i)) ^ n
      + C (σ.eval (b i - β i / M i i))) :
    M = 0 ∧ β = 0 ∧ ∀ A, R A = 0 := by
  classical
  have hoff : ∀ i k, i ≠ k → M i k = 0 := fun i k hik =>
    offDiag_eq_zero (i := k) (k := i) hn hn2 hG hR hid hsymm hGne hGne2 hik.symm
  have hdiag : ∀ i, M i i = 0 := fun i => by
    by_contra hM
    exact hnot i hM ((diag hn hn2 hG hR hid hoff hGne i).2 hM)
  have hM : M = 0 := by
    ext i k
    by_cases hik : i = k
    · subst hik; exact hdiag i
    · exact hoff i k hik
  have hβ : β = 0 := funext fun i => (diag hn hn2 hG hR hid hoff hGne i).1 (hdiag i)
  refine ⟨hM, hβ, ?_⟩
  have hσ : 0 < σ.natDegree := by omega
  refine eq_zero_of_sepPoly hR (fun l => Set.range fun u => σ.eval (u + b l))
    (fun l => infinite_range_eval hσ _) fun A hA => ?_
  choose y hy using hA
  have hz : Sv σ b y = A := funext fun l => hy l
  have h := hid y
  simp only [hM, hβ, Matrix.zero_mulVec, Pi.zero_apply, add_zero, zero_mul,
    Finset.sum_const_zero, zero_add, hz] at h
  exact h

end Reading

end ConservationLaws
