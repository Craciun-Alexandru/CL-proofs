import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Generic rank of polynomial vectors (Lemma BR)

blueprint `polynomial-b2` §6.1. Let `u_a, w ∈ k[x]^m` be polynomial vectors with `w` in the
span of the `u_a` over the fraction field `𝕃 = k(x)`. At every point `x₀` where the rank of the
evaluated vectors `u_a(x₀)` equals the generic rank (the rank over `𝕃`), `w(x₀)` lies in the span
of the `u_a(x₀)` (`MvPolynomial.evalVec_mem_span_of_evRank_eq`).

The companion facts: the evaluated rank never exceeds the generic rank (`evRank_le_genRank`), it is
attained off the zero set of a nonzero polynomial (`exists_ne_zero_evRank_eq`, hence at some point,
`exists_evRank_eq`), and over `ℝ` the set where it is attained is open (`isOpen_setOf_evRank_eq`).

Instead of minors, the proofs use the following criterion: the columns of `M` are linearly
independent iff `det (L * M) ≠ 0` for some matrix `L`
(`Matrix.linearIndependent_col_of_det_mul_ne_zero`, `Matrix.exists_det_mul_ne_zero`).
-/

open Module Submodule Set

namespace Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- If `det (L * M) ≠ 0` for some `L`, the columns of `M` are linearly independent. -/
theorem linearIndependent_col_of_det_mul_ne_zero (L : Matrix n m K) (M : Matrix m n K)
    (h : (L * M).det ≠ 0) : LinearIndependent K M.col := by
  rw [← mulVec_injective_iff]
  have hinj : Function.Injective (L * M).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  intro v w hvw
  apply hinj
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg _ hvw

/-- If the columns of `M` are linearly independent, then `det (L * M) ≠ 0` for some `L`
(a left inverse). -/
theorem exists_det_mul_ne_zero {M : Matrix m n K} (h : LinearIndependent K M.col) :
    ∃ L : Matrix n m K, (L * M).det ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective M.mulVecLin
    (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr h))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have key : ∀ x, (LinearMap.toMatrix' g * M) *ᵥ x = x := fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← mulVecLin_apply, ← LinearMap.comp_apply,
      hg, LinearMap.id_apply]
  have hinj : Function.Injective (LinearMap.toMatrix' g * M).mulVec := fun v w hvw => by
    rwa [key, key] at hvw
  exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj)).ne_zero

end Matrix

namespace MvPolynomial

universe u

variable {k : Type*} [Field k] {σ : Type*} {m : Type*} [Fintype m] {ι : Type u}

local notation "𝕃" => FractionRing (MvPolynomial σ k)

/-- A polynomial vector evaluated at a point. -/
def evalVec (x : σ → k) (u : m → MvPolynomial σ k) : m → k := fun c => eval x (u c)

/-- A polynomial vector as a vector over the fraction field. -/
noncomputable def fracVec (u : m → MvPolynomial σ k) : m → 𝕃 := fun c => algebraMap _ 𝕃 (u c)

/-- The generic rank of a family of polynomial vectors: its rank over the fraction field. -/
noncomputable def genRank (u : ι → m → MvPolynomial σ k) : ℕ :=
  finrank 𝕃 (span 𝕃 (range fun a => fracVec (u a)))

/-- The rank of a family of polynomial vectors evaluated at a point. -/
noncomputable def evRank (x : σ → k) (u : ι → m → MvPolynomial σ k) : ℕ :=
  finrank k (span k (range fun a => evalVec x (u a)))

theorem eval_det_mul {n : Type*} [Fintype n] [DecidableEq n] (x : σ → k)
    (L : Matrix n m (MvPolynomial σ k)) (M : Matrix m n (MvPolynomial σ k)) :
    eval x (L * M).det = (L.map (eval x) * M.map (eval x)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]

/-- If the evaluations at one point of finitely many polynomial vectors are linearly independent,
the vectors are linearly independent over the fraction field. -/
theorem linearIndependent_fracVec {κ : Type*} [Fintype κ] (V : κ → m → MvPolynomial σ k)
    (x : σ → k) (h : LinearIndependent k fun i => evalVec x (V i)) :
    LinearIndependent 𝕃 fun i => fracVec (V i) := by
  classical
  let Vp : Matrix m κ (MvPolynomial σ k) := Matrix.of fun c i => V i c
  obtain ⟨L, hL⟩ := Matrix.exists_det_mul_ne_zero (M := Vp.map (eval x)) h
  have hLC : (L.map (C (σ := σ))).map (eval x) = L := by ext; simp
  have hne : ((L.map (C (σ := σ))) * Vp).det ≠ 0 := fun h0 => hL (by
    rw [← hLC, ← eval_det_mul, h0, map_zero])
  have hne' : ((L.map (C (σ := σ))).map (algebraMap _ 𝕃) * Vp.map (algebraMap _ 𝕃)).det ≠ 0 := by
    rw [← Matrix.map_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 => hne (IsFractionRing.injective (MvPolynomial σ k) 𝕃 (by rw [h0, map_zero]))
  exact Matrix.linearIndependent_col_of_det_mul_ne_zero _ _ hne'

theorem card_le_evRank {κ : Type*} [Fintype κ] (u : ι → m → MvPolynomial σ k) (a : κ → ι)
    (x : σ → k) (h : LinearIndependent k fun i => evalVec x (u (a i))) :
    Fintype.card κ ≤ evRank x u := by
  rw [evRank, ← finrank_span_eq_card h]
  exact Submodule.finrank_mono (span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩))

theorem card_le_genRank {κ : Type*} [Fintype κ] (u : ι → m → MvPolynomial σ k) (a : κ → ι)
    (h : LinearIndependent 𝕃 fun i => fracVec (u (a i))) :
    Fintype.card κ ≤ genRank u := by
  rw [genRank, ← finrank_span_eq_card h]
  exact Submodule.finrank_mono (span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩))

omit [Fintype m] in
/-- A basis of the span of the evaluated vectors, chosen among them. -/
theorem exists_evBasis [Finite ι] (u : ι → m → MvPolynomial σ k) (x : σ → k) :
    ∃ (κ : Type u) (_ : Fintype κ) (a : κ → ι), Fintype.card κ = evRank x u ∧
      span k (range fun i => evalVec x (u (a i))) = span k (range fun a => evalVec x (u a)) ∧
      LinearIndependent k fun i => evalVec x (u (a i)) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k (fun a => evalVec x (u a))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  refine ⟨κ, this, a, ?_, hsp, hli⟩
  rw [evRank, ← hsp, finrank_span_eq_card hli]

/-- The evaluated rank never exceeds the generic rank. -/
theorem evRank_le_genRank [Finite ι] (u : ι → m → MvPolynomial σ k) (x : σ → k) :
    evRank x u ≤ genRank u := by
  obtain ⟨κ, _, a, hcard, -, hli⟩ := exists_evBasis u x
  rw [← hcard]
  exact card_le_genRank u a (linearIndependent_fracVec (fun i => u (a i)) x hli)

/-- **Lemma BR (rank bridge)**, blueprint `polynomial-b2` §6.1: if `w` lies in the span of the `u_a` over
the fraction field, then at every point where the evaluated rank equals the generic rank, `w(x₀)`
lies in the span of the `u_a(x₀)`. -/
theorem evalVec_mem_span_of_evRank_eq [Finite ι] (u : ι → m → MvPolynomial σ k)
    (w : m → MvPolynomial σ k) (hw : fracVec w ∈ span 𝕃 (range fun a => fracVec (u a)))
    (x : σ → k) (hx : evRank x u = genRank u) :
    evalVec x w ∈ span k (range fun a => evalVec x (u a)) := by
  by_contra hnot
  obtain ⟨κ, _, a, hcard, hsp, hli⟩ := exists_evBasis u x
  let V : Option κ → m → MvPolynomial σ k := fun o => Option.casesOn' o w fun i => u (a i)
  have hliV : LinearIndependent k fun o => evalVec x (V o) := by
    have := hli.option (x := evalVec x w) (by rwa [hsp])
    convert this using 2 with o
    cases o <;> rfl
  have hli𝕃 := linearIndependent_fracVec V x hliV
  have hle : span 𝕃 (range fun o => fracVec (V o)) ≤ span 𝕃 (range fun a => fracVec (u a)) := by
    rw [span_le]
    rintro _ ⟨o, rfl⟩
    cases o
    · exact hw
    · exact subset_span ⟨_, rfl⟩
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli𝕃, Fintype.card_option] at this
  rw [genRank] at hx
  omega

/-- The generic rank is attained off the zero set of a nonzero polynomial. -/
theorem exists_ne_zero_evRank_eq [Finite ι] (u : ι → m → MvPolynomial σ k) :
    ∃ P : MvPolynomial σ k, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → evRank x u = genRank u := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' 𝕃 (fun a => fracVec (u a))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = genRank u := by
    rw [genRank, ← hsp, finrank_span_eq_card hli]
  let Vp : Matrix m κ (MvPolynomial σ k) := Matrix.of fun c i => u (a i) c
  obtain ⟨L, hL⟩ := Matrix.exists_det_mul_ne_zero (M := Vp.map (algebraMap _ 𝕃)) hli
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (S := 𝕃) (nonZeroDivisors (MvPolynomial σ k))
    (fun p : κ × m => L p.1 p.2)
  choose Lp hLp using hb
  let Lq : Matrix κ m (MvPolynomial σ k) := Matrix.of fun i c => Lp (i, c)
  have hLq : Lq.map (algebraMap _ 𝕃) = (algebraMap _ 𝕃 (b : MvPolynomial σ k)) • L := by
    ext i c; simp [Lq, hLp (i, c), Algebra.smul_def]
  have hb0 : algebraMap _ 𝕃 (b : MvPolynomial σ k) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨(Lq * Vp).det, fun h0 => ?_, fun x hx => ?_⟩
  · have := congrArg (algebraMap _ 𝕃) h0
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hLq,
      Matrix.smul_mul, Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ hb0) hL this
  · rw [eval_det_mul] at hx
    have hli' := Matrix.linearIndependent_col_of_det_mul_ne_zero _ _ hx
    exact le_antisymm (evRank_le_genRank u x) (hcard ▸ card_le_evRank u a x hli')

/-- The generic rank is attained at some point (over an infinite field). -/
theorem exists_evRank_eq [Infinite k] [Finite ι] (u : ι → m → MvPolynomial σ k) :
    ∃ x, evRank x u = genRank u := by
  obtain ⟨P, hP, hx⟩ := exists_ne_zero_evRank_eq u
  by_contra h
  push Not at h
  exact hP (MvPolynomial.funext fun x => by
    by_contra hne
    exact h x (hx x (by simpa using hne)))

/-- Over `ℝ`, the set of points where the generic rank is attained is open. -/
theorem isOpen_setOf_evRank_eq [Finite ι] (u : ι → m → MvPolynomial σ ℝ) :
    IsOpen {x : σ → ℝ | evRank x u = genRank u} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  obtain ⟨κ, _, a, hcard, -, hli⟩ := exists_evBasis u x₀
  let Vp : Matrix m κ (MvPolynomial σ ℝ) := Matrix.of fun c i => u (a i) c
  obtain ⟨L, hL⟩ := Matrix.exists_det_mul_ne_zero (M := Vp.map (eval x₀)) hli
  have hLC : ∀ x, (L.map (C (σ := σ))).map (eval x) = L := fun x => by ext; simp
  let P := ((L.map (C (σ := σ))) * Vp).det
  refine ⟨{x | eval x P ≠ 0}, fun x hx => ?_,
    isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const, ?_⟩
  · simp only [mem_setOf_eq, P, eval_det_mul, hLC] at hx ⊢
    have hli' := Matrix.linearIndependent_col_of_det_mul_ne_zero _ _ hx
    have := card_le_evRank u a x hli'
    have := evRank_le_genRank u x
    simp only [mem_setOf_eq] at hx₀
    omega
  · simp only [mem_setOf_eq, P, eval_det_mul, hLC]
    exact hL

end MvPolynomial
