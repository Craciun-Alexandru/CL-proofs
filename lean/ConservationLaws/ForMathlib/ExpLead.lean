/-
**Exponential sums with a leading term, and extraction of the leading coefficient.**

For a set `E ⊆ ℝ` let `Real.expSpan E` be the space of real functions spanned by
`s ↦ exp (e * s)`, `e ∈ E`. A function `f` *has the leading term `A exp (M s)` with lower
exponents in `E`* (`Real.HasExpLead E M A f`) if every element of `E` is smaller than `M` and
`f s - A exp (M s)` lies in `expSpan E`.

This class is closed under sums, scalar multiples, products and powers, with lower exponent sets
which depend only on the exponent data and not on the functions (`HasExpLead.add`,
`HasExpLead.sum`, `HasExpLead.mul`, `HasExpLead.pow`). For a finite `E`, the leading coefficient
`A` is a fixed linear combination of the values `f 0, f 1, …, f (n - 1)`, with coefficients
which depend only on `E` and `M` (`HasExpLead.exists_extract`): this is the invertibility of the
Vandermonde matrix of the distinct nodes `exp e`.

In the project this replaces the polynomial interpolation in the proof of Lemma
`dag-lem:leading` (sections/appendix/h-dag.tex) when the weights `ω` are real numbers: scaling
the inputs by `exp (ω_i s)` turns the `ω`-weight into an exponent of `exp s`.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

open Set Pointwise

namespace Real

/-- The span of the exponentials `s ↦ exp (e * s)`, `e ∈ E`, in the space of real functions. -/
noncomputable def expSpan (E : Set ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ((fun e s => exp (e * s)) '' E)

theorem expSpan_mono {E F : Set ℝ} (h : E ⊆ F) : expSpan E ≤ expSpan F :=
  Submodule.span_mono (image_mono h)

theorem exp_mem_expSpan {E : Set ℝ} {e : ℝ} (he : e ∈ E) : (fun s => exp (e * s)) ∈ expSpan E :=
  Submodule.subset_span ⟨e, he, rfl⟩

/-- The product of two exponential sums is an exponential sum with the sums of exponents. -/
theorem mul_mem_expSpan {E F : Set ℝ} {f g : ℝ → ℝ} (hf : f ∈ expSpan E) (hg : g ∈ expSpan F) :
    f * g ∈ expSpan (E + F) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [expSpan, expSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨e', he', rfl⟩, rfl⟩
  exact ⟨e + e', add_mem_add he he', by funext s; simp [add_mul, exp_add]⟩

/-- `f` has the leading term `A exp (M s)`, and its other terms are exponentials
`exp (e * s)` with `e ∈ E`, all smaller than `M`. -/
def HasExpLead (E : Finset ℝ) (M A : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ e ∈ E, e < M) ∧ (fun s => f s - A * exp (M * s)) ∈ expSpan E

namespace HasExpLead

theorem exp (M A : ℝ) : HasExpLead ∅ M A (fun s => A * Real.exp (M * s)) :=
  ⟨by simp, by simp only [sub_self]; exact zero_mem _⟩

theorem congr {E : Finset ℝ} {M A : ℝ} {f g : ℝ → ℝ} (h : HasExpLead E M A f)
    (hfg : ∀ s, f s = g s) : HasExpLead E M A g := by
  have : f = g := funext hfg
  exact this ▸ h

theorem add {E F : Finset ℝ} {M A B : ℝ} {f g : ℝ → ℝ} (hf : HasExpLead E M A f)
    (hg : HasExpLead F M B g) : HasExpLead (E ∪ F) M (A + B) (fun s => f s + g s) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases Finset.mem_union.mp he with h | h
    exacts [hf.1 e h, hg.1 e h]
  · have h := add_mem (expSpan_mono (E := E) (F := ↑(E ∪ F)) (by simp) hf.2)
      (expSpan_mono (E := F) (F := ↑(E ∪ F)) (by simp) hg.2)
    convert h using 1
    funext s; simp only [Pi.add_apply]; ring

theorem const_mul {E : Finset ℝ} {M A : ℝ} {f : ℝ → ℝ} (hf : HasExpLead E M A f) (c : ℝ) :
    HasExpLead E M (c * A) (fun s => c * f s) := by
  refine ⟨hf.1, ?_⟩
  convert Submodule.smul_mem _ c hf.2 using 1
  funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- A function with a smaller leading exponent has leading coefficient `0`. -/
theorem of_lt {E : Finset ℝ} {N M A : ℝ} {f : ℝ → ℝ} (hf : HasExpLead E N A f) (hNM : N < M) :
    HasExpLead (insert N E) M 0 f := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases Finset.mem_insert.mp he with h | h
    · exact h ▸ hNM
    · exact (hf.1 e h).trans hNM
  · have h := add_mem (expSpan_mono (E := E) (F := ↑(insert N E)) (by simp) hf.2)
      (Submodule.smul_mem _ A (exp_mem_expSpan (E := ↑(insert N E)) (e := N) (by simp)))
    convert h using 1
    funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem zero (M : ℝ) : HasExpLead ∅ M 0 (fun _ => 0) :=
  (exp M 0).congr fun s => by simp

theorem sum {ι : Type*} (s : Finset ι) {E : ι → Finset ℝ} {M : ℝ} {A : ι → ℝ}
    {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, HasExpLead (E i) M (A i) (f i)) :
    HasExpLead (s.biUnion E) M (∑ i ∈ s, A i) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero M
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact h1.congr fun t => by rw [Finset.sum_insert ha]

/-- The product of two functions with leading terms. -/
theorem mul {E F : Finset ℝ} {M N A B : ℝ} {f g : ℝ → ℝ} (hf : HasExpLead E M A f)
    (hg : HasExpLead F N B g) :
    HasExpLead (({M} + F) ∪ (E + {N}) ∪ (E + F)) (M + N) (A * B) (fun s => f s * g s) := by
  classical
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_add, Finset.mem_singleton] at he
    rcases he with (⟨a, rfl, b, hb, rfl⟩ | ⟨a, ha, b, rfl, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
    · linarith [hg.1 b hb]
    · linarith [hf.1 a ha]
    · linarith [hf.1 a ha, hg.1 b hb]
  · set U : Finset ℝ := ({M} + F) ∪ (E + {N}) ∪ (E + F)
    have hM : (fun s => Real.exp (M * s)) ∈ expSpan ((({M} : Finset ℝ)) : Set ℝ) :=
      exp_mem_expSpan (by simp)
    have hN : (fun s => Real.exp (N * s)) ∈ expSpan ((({N} : Finset ℝ)) : Set ℝ) :=
      exp_mem_expSpan (by simp)
    have k1 := mul_mem_expSpan hM hg.2
    have k2 := mul_mem_expSpan hf.2 hN
    have k3 := mul_mem_expSpan hf.2 hg.2
    rw [← Finset.coe_add] at k1 k2 k3
    have h1 : _ ∈ expSpan (U : Set ℝ) := expSpan_mono (Finset.coe_subset.mpr (by
      intro x hx; show x ∈ ({M} + F) ∪ (E + {N}) ∪ (E + F)
      simp only [Finset.mem_union]; exact Or.inl (Or.inl hx))) k1
    have h2 : _ ∈ expSpan (U : Set ℝ) := expSpan_mono (Finset.coe_subset.mpr (by
      intro x hx; show x ∈ ({M} + F) ∪ (E + {N}) ∪ (E + F)
      simp only [Finset.mem_union]; exact Or.inl (Or.inr hx))) k2
    have h3 : _ ∈ expSpan (U : Set ℝ) := expSpan_mono (Finset.coe_subset.mpr (by
      intro x hx; show x ∈ ({M} + F) ∪ (E + {N}) ∪ (E + F)
      simp only [Finset.mem_union]; exact Or.inr hx)) k3
    have h := add_mem (add_mem (Submodule.smul_mem _ A h1) (Submodule.smul_mem _ B h2)) h3
    convert h using 1
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [add_mul, Real.exp_add]
    ring

/-- Powers: the lower exponents of `f ^ k` depend only on `E`, `M` and `k`. -/
theorem pow (E : Finset ℝ) (M : ℝ) (k : ℕ) : ∃ F : Finset ℝ, ∀ (A : ℝ) (f : ℝ → ℝ),
    HasExpLead E M A f → HasExpLead F (k * M) (A ^ k) (fun s => f s ^ k) := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, fun A f _ => ?_⟩
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact (exp 0 1).congr fun s => by simp
  | succ k ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨({(k : ℝ) * M} + E) ∪ (F + {M}) ∪ (F + E), fun A f hf => ?_⟩
    have h := (hF A f hf).mul hf
    have e : (k : ℝ) * M + M = ((k + 1 : ℕ) : ℝ) * M := by push_cast; ring
    rw [e, ← pow_succ] at h
    exact h.congr fun s => by rw [pow_succ]

/-- For distinct real nodes `y`, some linear combination of the columns of the Vandermonde
matrix is the unit vector at `k`. -/
theorem _root_.Matrix.exists_sum_mul_pow_eq_ite {n : ℕ} {y : Fin n → ℝ}
    (hy : Function.Injective y) (k : Fin n) :
    ∃ c : Fin n → ℝ, ∀ i, ∑ j : Fin n, c j * y i ^ (j : ℕ) = if i = k then 1 else 0 := by
  set V := Matrix.vandermonde y
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  refine ⟨fun j => V⁻¹ j k, fun i => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv V hV) i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [V, Matrix.vandermonde_apply]
  ring

/-- **Extraction of the leading coefficient.** For a finite set `E` of exponents smaller than
`M` there are coefficients `c_0, …, c_{n-1}`, depending only on `E` and `M`, such that
`∑_j c_j f(j) = A` for every `f` with leading term `A exp (M s)` and lower exponents in `E`. -/
theorem exists_extract (E : Finset ℝ) (M : ℝ) : ∃ (n : ℕ) (c : Fin n → ℝ),
    ∀ (A : ℝ) (f : ℝ → ℝ), HasExpLead E M A f → ∑ j : Fin n, c j * f j = A := by
  classical
  set T : Finset ℝ := insert M E
  set eqv := T.equivFin
  set y : Fin T.card → ℝ := fun i => Real.exp (eqv.symm i)
  have hy : Function.Injective y := fun i j h =>
    eqv.symm.injective (Subtype.ext (Real.exp_injective h))
  obtain ⟨c, hc⟩ := Matrix.exists_sum_mul_pow_eq_ite hy (eqv ⟨M, Finset.mem_insert_self M E⟩)
  refine ⟨T.card, c, fun A f hf => ?_⟩
  -- the linear functional `L g = ∑ c_j g(j)`
  set L : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ j : Fin T.card, c j * g j
      map_add' := fun g h => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hval : ∀ t (ht : t ∈ T), L (fun s => Real.exp (t * s)) = if t = M then 1 else 0 := by
    intro t ht
    have h := hc (eqv ⟨t, ht⟩)
    simp only [y, Equiv.symm_apply_apply, ← Real.exp_natCast_mul] at h
    have e : (eqv ⟨t, ht⟩ = eqv ⟨M, Finset.mem_insert_self M E⟩) ↔ t = M := by
      rw [eqv.apply_eq_iff_eq, Subtype.mk.injEq]
    simp only [e] at h
    rw [← h]
    show ∑ j : Fin T.card, c j * Real.exp (t * (j : ℕ)) = _
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm t]
  have hker : expSpan (E : Set ℝ) ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, he, rfl⟩
    have hne : e ≠ M := (hf.1 e he).ne
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    rw [hval e (Finset.mem_insert_of_mem he)]
    simp [hne]
  have h0 : L (fun s => f s - A * Real.exp (M * s)) = 0 := hker hf.2
  have hdec : f = (fun s => f s - A * Real.exp (M * s)) + A • (fun s => Real.exp (M * s)) := by
    funext s; simp
  show L f = A
  rw [hdec, map_add, map_smul, h0, hval M (Finset.mem_insert_self M E)]
  simp

end HasExpLead

end Real
