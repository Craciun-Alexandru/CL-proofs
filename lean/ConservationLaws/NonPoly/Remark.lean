/-
The remark at the beginning of Subsection `app-sec:laws` (sections/appendix/c-no-laws.tex):
"Let `g` and `V` be as in Lemma `an-dil` and let `f` be meromorphic on `ℝ` with `f(s g) ∈ V` for
all `s` in an interval. Then `f` is a Laurent polynomial, and `g^e ∈ V` for every exponent `e` of
`f`."

Here for a function `f` which is analytic on `ℝ` (the case used in Lemma `na-lem:several`), with
an additional analytic factor `m`: if `f(s g) m ∈ V` on a set `S` of inputs for `s` in a set
which accumulates at some point (for instance a dense subset of an interval), then
`f^{(n)}(0) g^n m ∈ V` for all `n` (`Remark.mem_of_frequently`), and if `g` takes infinitely
many values where `m ≠ 0`, then `f` is a polynomial whose exponents `n` satisfy `g^n m ∈ V`
(`NonPoly.exists_poly_of_frequently`).

* `MemOn W S F`: the function `F` agrees on `S` with an element of `W`.
* `exists_lagrange`: for a finite-dimensional space `W` of functions, membership on `S` is the
  linear condition `F(x) = ∑_j F(x_j) ℓ_j(x)` for finitely many points `x_j ∈ S` and functions
  `ℓ_j ∈ W` (the relations between values of the paper's proof).
* `memOn_of_frequently`: a family `F_s`, analytic in `s`, which lies in `W` on `S` for `s` in a
  set accumulating at a point lies in `W` on `S` for all `s`, and so do its derivatives in `s`.
-/
import ConservationLaws.Dilation.Points
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Roots

namespace ConservationLaws

namespace NonPoly

open scoped Topology ContDiff
open Set Module Filter Polynomial

/-- The function `F` agrees on `S` with an element of the space `W`. -/
def MemOn (W : Submodule ℝ (ℝ → ℝ)) (S : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ w ∈ W, ∀ x ∈ S, F x = w x

/-- **Membership in a finite-dimensional space of functions is a linear condition on values.** -/
theorem exists_lagrange (W : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ W] (S : Set ℝ) :
    ∃ (N : ℕ) (pts : Fin N → ℝ) (ℓ : Fin N → ℝ → ℝ), (∀ j, pts j ∈ S) ∧ (∀ j, ℓ j ∈ W) ∧
      ∀ F : ℝ → ℝ, MemOn W S F ↔ ∀ x ∈ S, F x = ∑ j, F (pts j) * ℓ j x := by
  classical
  let ρ : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v x => (v : ℝ → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Module.finBasis ℝ (LinearMap.range ρ)
  have hb : ∀ k, ∃ e : W, ρ e = b k := fun k => (b k).2
  choose e he using hb
  have hex : ∀ v ∈ W, ∃ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      ∀ x ∈ S, v x = ∑ k, c k * (e k : ℝ → ℝ) x := by
    intro v hv
    refine ⟨fun k => b.repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩ k, fun x hx => ?_⟩
    have h1 := b.sum_repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun u : LinearMap.range ρ => (u : S → ℝ) ⟨x, hx⟩) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← he] at h2
    exact h2.symm
  have hli : ∀ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      (∀ x ∈ S, ∑ k, (e k : ℝ → ℝ) x * c k = 0) → c = 0 := by
    intro c hc
    have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← he, Submodule.coe_zero, Pi.zero_apply]
      rw [← hc x.1 x.2]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  obtain ⟨pts, hpts, hdet⟩ := Dilation.exists_det_ne_zero S (fun x k => (e k : ℝ → ℝ) x) hli
  set M : Matrix (Fin (finrank ℝ (LinearMap.range ρ))) (Fin (finrank ℝ (LinearMap.range ρ))) ℝ :=
    Matrix.of fun j k => (e k : ℝ → ℝ) (pts j) with hM
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨_, pts, fun j => ∑ k, M⁻¹ k j • (e k : ℝ → ℝ), hpts,
    fun j => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2, fun F => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hFw⟩ x hx
    obtain ⟨c, hc⟩ := hex w hw
    have hpj : ∀ j, F (pts j) = (M.mulVec c) j := fun j => by
      rw [hFw _ (hpts j), hc _ (hpts j)]
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hpj]
    rw [hFw x hx, hc x hx]
    set a := M.mulVec c with ha
    have h3 : ∀ k', (M⁻¹.mulVec a) k' = c k' := fun k' => by
      rw [ha, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    calc ∑ k, c k * (e k : ℝ → ℝ) x
        = ∑ k', (M⁻¹.mulVec a) k' * (e k' : ℝ → ℝ) x := by simp_rw [h3]
      _ = ∑ k', ∑ j, M⁻¹ k' j * a j * (e k' : ℝ → ℝ) x := by
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      _ = ∑ j, ∑ k', a j * (M⁻¹ k' j * (e k' : ℝ → ℝ) x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => ?_
        ring
      _ = ∑ j, a j * (∑ k, M⁻¹ k j • (e k : ℝ → ℝ)) x := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
  · intro hF
    refine ⟨∑ j, F (pts j) • ∑ k, M⁻¹ k j • (e k : ℝ → ℝ),
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2), fun x hx => ?_⟩
    rw [hF x hx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The `n`-th derivative of a finite combination of smooth functions with constant
coefficients. -/
theorem iteratedDeriv_sum_mul_const {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (c : ι → ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u => ∑ i ∈ s, f i u * c i) t = ∑ i ∈ s, iteratedDeriv n (f i) t * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have e : (fun u => ∑ j ∈ insert i s, f j u * c j)
        = (fun u => f i u * c i) + fun u => ∑ j ∈ s, f j u * c j := by
      funext u; simp [Finset.sum_insert hi]
    rw [e, iteratedDeriv_add, iteratedDeriv_mul_const_field, ih, Finset.sum_insert hi]
    · exact ((hf i).mul contDiff_const).contDiffAt.of_le (by exact_mod_cast le_top)
    · exact (ContDiff.sum fun j _ => (hf j).mul contDiff_const).contDiffAt.of_le
        (by exact_mod_cast le_top)

/-- **Continuation in the scale.** A family `F_s` of functions which is analytic in `s` and
lies in `W` on `S` for `s` in a set accumulating at `s₀` lies in `W` on `S` for all `s`, and so
do all its derivatives in `s`. -/
theorem memOn_of_frequently {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {S : Set ℝ}
    {F : ℝ → ℝ → ℝ} (hF : ∀ x, AnalyticOnNhd ℝ (fun s => F s x) univ) {s₀ : ℝ}
    (hfreq : ∃ᶠ s in 𝓝[≠] s₀, MemOn W S (F s)) :
    (∀ s, MemOn W S (F s)) ∧
      ∀ n s₁, MemOn W S (fun x => iteratedDeriv n (fun s => F s x) s₁) := by
  obtain ⟨N, pts, ℓ, hpts, hℓ, hiff⟩ := exists_lagrange W S
  have hzero : ∀ x ∈ S, ∀ s, F s x = ∑ j, F s (pts j) * ℓ j x := by
    intro x hx
    have han : AnalyticOnNhd ℝ (fun s => F s x - ∑ j, F s (pts j) * ℓ j x) univ :=
      (hF x).sub (Finset.analyticOnNhd_fun_sum _ fun j _ => (hF (pts j)).mul analyticOnNhd_const)
    have hfr : ∃ᶠ s in 𝓝[≠] s₀, F s x - ∑ j, F s (pts j) * ℓ j x = 0 := by
      refine hfreq.mono fun s hs => ?_
      rw [(hiff (F s)).mp hs x hx, sub_self]
    have h := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ s₀) hfr
    intro s
    exact sub_eq_zero.mp (h (mem_univ s))
  refine ⟨fun s => (hiff (F s)).mpr fun x hx => hzero x hx s, fun n s₁ => ?_⟩
  have hsm : ∀ j, ContDiff ℝ ∞ (fun s => F s (pts j)) := fun j =>
    (hF (pts j)).contDiff
  refine ⟨∑ j, iteratedDeriv n (fun s => F s (pts j)) s₁ • ℓ j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hℓ j), fun x hx => ?_⟩
  have e : (fun s => F s x) = fun s => ∑ j, F s (pts j) * ℓ j x := funext (hzero x hx)
  show iteratedDeriv n (fun s => F s x) s₁ = _
  rw [e, iteratedDeriv_sum_mul_const _ (fun j s => F s (pts j)) hsm]
  simp [Finset.sum_apply, smul_eq_mul]

/-- **The remark of `app-sec:laws`, analytic case.** Let `f` be analytic on `ℝ`, and let
`x ↦ f(s g(x)) m(x)` lie in `W` on `S` for `s` in a set accumulating at some point. Then
`x ↦ f^{(n)}(0) g(x)^n m(x)` lies in `W` on `S` for every `n`. -/
theorem mem_of_frequently {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {S : Set ℝ}
    {f g m : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {s₀ : ℝ}
    (hfreq : ∃ᶠ s in 𝓝[≠] s₀, MemOn W S (fun x => f (s * g x) * m x)) (n : ℕ) :
    MemOn W S (fun x => iteratedDeriv n f 0 * g x ^ n * m x) := by
  have hF : ∀ x, AnalyticOnNhd ℝ (fun s => f (s * g x) * m x) univ := by
    intro x s _
    refine AnalyticAt.mul ?_ analyticAt_const
    exact AnalyticAt.comp (g := f) (f := fun s => s * g x) (hf _ (mem_univ _))
      (analyticAt_id.mul analyticAt_const)
  obtain ⟨w, hw, hwx⟩ := (memOn_of_frequently (F := fun s x => f (s * g x) * m x) hF hfreq).2 n 0
  refine ⟨w, hw, fun x hx => ?_⟩
  rw [← hwx x hx]
  have e : (fun s => f (s * g x) * m x) = fun s => f (g x * s) * m x := by
    funext s; rw [mul_comm s]
  have hcd : ContDiff ℝ ∞ f := hf.contDiff
  simp only [e, iteratedDeriv_mul_const_field]
  rw [iteratedDeriv_comp_const_mul (hcd.of_le (by exact_mod_cast le_top)) (g x)]
  simp only [mul_zero]
  ring

/-- The derivatives of a polynomial function. -/
theorem iteratedDeriv_eval (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) = fun z => (derivative^[n] P).eval z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Function.iterate_succ_apply', Polynomial.deriv]

/-- An analytic function on `ℝ` whose derivatives at `0` vanish for all `n ∉ s`, `s` finite, is
a polynomial. -/
theorem eq_poly_of_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (s : Finset ℕ)
    (hs : ∀ n ∉ s, iteratedDeriv n f 0 = 0) :
    ∀ z, f z = (∑ n ∈ s, C (iteratedDeriv n f 0 / n.factorial) * X ^ n).eval z := by
  classical
  set P : ℝ[X] := ∑ n ∈ s, C (iteratedDeriv n f 0 / n.factorial) * X ^ n with hPdef
  have hcoeff : ∀ n, P.coeff n = if n ∈ s then iteratedDeriv n f 0 / n.factorial else 0 := by
    intro n
    rw [hPdef, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hPd : ∀ n, iteratedDeriv n (fun z => P.eval z) 0 = iteratedDeriv n f 0 := by
    intro n
    rw [iteratedDeriv_eval]
    show eval 0 _ = _
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, hcoeff]
    split_ifs with hn
    · rw [nsmul_eq_mul]
      field_simp
    · rw [hs n hn, smul_zero]
  have hP : AnalyticOnNhd ℝ (fun z => P.eval z) univ := AnalyticOnNhd.eval_polynomial P
  have hg : AnalyticOnNhd ℝ (fun z => f z - P.eval z) univ := hf.sub hP
  have hgd : ∀ n, iteratedDeriv n (fun z => f z - P.eval z) 0 = 0 := by
    intro n
    rw [iteratedDeriv_fun_sub ((hf.contDiff (n := ∞)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hP.contDiff (n := ∞)).contDiffAt.of_le (by exact_mod_cast le_top)), hPd, sub_self]
  have htop : analyticOrderAt (fun z => f z - P.eval z) 0 = ⊤ := by
    refine ENat.eq_of_forall_natCast_le_iff fun n => ⟨fun _ => le_top, fun _ => ?_⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg 0 (mem_univ _))).mpr
      fun i _ => hgd i
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ), f z - P.eval z = 0 := analyticOrderAt_eq_top.mp htop
  have h0 := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ (0 : ℝ)) hev
  intro z
  exact sub_eq_zero.mp (h0 (mem_univ z))

/-- **The remark of `app-sec:laws`, analytic case, polynomial conclusion.** If moreover `g`
takes infinitely many values at points of `S` where `m ≠ 0`, then `f` is a polynomial `T` and
`x ↦ g(x)^n m(x)` lies in `W` on `S` for every exponent `n` of `T`. -/
theorem exists_poly_of_frequently {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {S : Set ℝ}
    {f g m : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {s₀ : ℝ}
    (hfreq : ∃ᶠ s in 𝓝[≠] s₀, MemOn W S (fun x => f (s * g x) * m x))
    (hgm : (g '' {x | x ∈ S ∧ m x ≠ 0}).Infinite) :
    ∃ T : ℝ[X], (∀ z, f z = T.eval z) ∧
      ∀ n, T.coeff n ≠ 0 → MemOn W S (fun x => g x ^ n * m x) := by
  classical
  have hmem := mem_of_frequently hf hfreq
  -- the exponents with a nonzero derivative
  have hfin : {n | iteratedDeriv n f 0 ≠ 0}.Finite := by
    by_contra hinf
    let ρ : W →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun v x => (v : ℝ → ℝ) x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    set D := finrank ℝ (LinearMap.range ρ)
    obtain ⟨t, htsub, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
    have hgn : ∀ n ∈ t, ∃ w ∈ W, ∀ x ∈ S, g x ^ n * m x = w x := by
      intro n hn
      obtain ⟨w, hw, hwx⟩ := hmem n
      have hne : iteratedDeriv n f 0 ≠ 0 := htsub hn
      refine ⟨(iteratedDeriv n f 0)⁻¹ • w, Submodule.smul_mem _ _ hw, fun x hx => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← hwx x hx]
      field_simp
    choose! w hw hwx using hgn
    let vec : t → LinearMap.range ρ := fun n =>
      ⟨ρ ⟨w n, hw n n.2⟩, LinearMap.mem_range_self _ _⟩
    have hli : LinearIndependent ℝ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc n
      -- the polynomial `∑ c_n X^n` vanishes at infinitely many points
      set Q : ℝ[X] := ∑ k : t, C (c k) * X ^ (k : ℕ)
      have hQ : ∀ x ∈ S, m x ≠ 0 → Q.eval (g x) = 0 := by
        intro x hx hmx
        have h1 := congrArg (fun u : LinearMap.range ρ => (u : S → ℝ) ⟨x, hx⟩) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, vec] at h1
        have h2 : (∑ k : t, c k * (g x ^ (k : ℕ) * m x)) = 0 := by
          rw [← h1]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hwx k k.2 x hx]
          rfl
        have h3 : Q.eval (g x) * m x = 0 := by
          rw [← h2]
          simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        exact (mul_eq_zero.mp h3).resolve_right hmx
      have hQ0 : Q = 0 := by
        by_contra hQne
        apply hgm
        refine (Q.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨x, ⟨hx, hmx⟩, rfl⟩
        simp [Multiset.mem_toFinset, mem_roots hQne, IsRoot, hQ x hx hmx]
      have hc' := congrArg (fun P : ℝ[X] => P.coeff (n : ℕ)) hQ0
      simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc'
      rw [Finset.sum_eq_single n] at hc'
      · simpa using hc'
      · intro k _ hk
        have : (n : ℕ) ≠ k := fun h' => hk (Subtype.ext h'.symm)
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, htcard] at hcard
    omega
  set s := hfin.toFinset
  have hs : ∀ n ∉ s, iteratedDeriv n f 0 = 0 := by
    intro n hn
    by_contra h'
    exact hn (hfin.mem_toFinset.mpr h')
  refine ⟨_, eq_poly_of_iteratedDeriv hf s hs, fun n hn => ?_⟩
  have hns : n ∈ s := by
    by_contra h'
    apply hn
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero]
    intro k hk
    split_ifs with hnk
    · subst hnk; exact absurd hk h'
    · rfl
  have hne : iteratedDeriv n f 0 ≠ 0 := hfin.mem_toFinset.mp hns
  obtain ⟨w, hw, hwx⟩ := hmem n
  refine ⟨(iteratedDeriv n f 0)⁻¹ • w, Submodule.smul_mem _ _ hw, fun x hx => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hwx x hx]
  field_simp

end NonPoly

end ConservationLaws
