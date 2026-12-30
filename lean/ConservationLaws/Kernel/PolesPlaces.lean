/-
The points of the Riemann sphere as valuations of the field `ℂ(X)` of complex rational functions,
for the proof of Theorem `app-thm:kernel` (d) by poles (sections/appendix/c-no-laws.tex, "Proof
of Theorem `app-thm:kernel` (d)": "All functions of `x` below are rational and we consider them
on the Riemann sphere").

For a finite point `a` the order of `f = p / q` is the multiplicity of `a` as a root of `p` minus
its multiplicity as a root of `q`; at the point `∞` it is `-(deg p - deg q)`. Both are additive
valuations with values in `WithTop ℤ` (`Poles.place`), which vanish on the nonzero constants
(`Poles.place_const`). A rational function which is regular at every point of the sphere is
constant (`Poles.exists_eq_const_of_regular`).
-/
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Valuation.Basic

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

open scoped Classical

/-- The order of a complex rational function at the finite point `a`. -/
def ordAtFun (a : ℂ) (f : RatFunc ℂ) : WithTop ℤ :=
  if f = 0 then ⊤ else
    (((f.num.rootMultiplicity a : ℤ) - (f.denom.rootMultiplicity a : ℤ) : ℤ) : WithTop ℤ)

/-- The order at `a` may be computed from any representation `p / q`. -/
theorem ordAtFun_div (a : ℂ) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ordAtFun a (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      (((p.rootMultiplicity a : ℤ) - (q.rootMultiplicity a : ℤ) : ℤ) : WithTop ℤ) := by
  set f := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q with hf
  have hf0 : f ≠ 0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
  have h := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have h1 := congrArg (rootMultiplicity a) h
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hf0) hq),
    rootMultiplicity_mul (mul_ne_zero hp (RatFunc.denom_ne_zero f))] at h1
  simp only [ordAtFun, hf0, ite_false]
  congr 1
  omega

theorem eq_div_num_denom (f : RatFunc ℂ) :
    f = algebraMap ℂ[X] (RatFunc ℂ) f.num / algebraMap ℂ[X] (RatFunc ℂ) f.denom :=
  (RatFunc.num_div_denom f).symm

theorem ordAtFun_of_ne_zero (a : ℂ) {f : RatFunc ℂ} (hf : f ≠ 0) :
    ordAtFun a f =
      (((f.num.rootMultiplicity a : ℤ) - (f.denom.rootMultiplicity a : ℤ) : ℤ) : WithTop ℤ) := by
  simp [ordAtFun, hf]

theorem ordAtFun_mul (a : ℂ) (f g : RatFunc ℂ) :
    ordAtFun a (f * g) = ordAtFun a f + ordAtFun a g := by
  by_cases hf : f = 0
  · simp [ordAtFun, hf]
  by_cases hg : g = 0
  · simp [ordAtFun, hg]
  have e : f * g = algebraMap ℂ[X] (RatFunc ℂ) (f.num * g.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (f.denom * g.denom) :=
    (RatFunc.num_mul_eq_mul_denom_iff
      (mul_ne_zero f.denom_ne_zero g.denom_ne_zero)).mp (RatFunc.num_denom_mul f g)
  have hn := mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg)
  have hd := mul_ne_zero f.denom_ne_zero g.denom_ne_zero
  rw [e, ordAtFun_div a hn hd, ordAtFun_of_ne_zero a hf, ordAtFun_of_ne_zero a hg,
    rootMultiplicity_mul hn,
    rootMultiplicity_mul hd, ← WithTop.coe_add]
  congr 1
  push_cast
  ring

theorem ordAtFun_add (a : ℂ) (f g : RatFunc ℂ) :
    min (ordAtFun a f) (ordAtFun a g) ≤ ordAtFun a (f + g) := by
  by_cases hfg : f + g = 0
  · simp [ordAtFun, hfg]
  by_cases hf : f = 0
  · simp [ordAtFun, hf]
  by_cases hg : g = 0
  · simp [ordAtFun, hg]
  have hN := RatFunc.num_mul_denom_add_denom_mul_num_ne_zero hfg
  have hd := mul_ne_zero f.denom_ne_zero g.denom_ne_zero
  have e : f + g = algebraMap ℂ[X] (RatFunc ℂ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (f.denom * g.denom) :=
    (RatFunc.num_mul_eq_mul_denom_iff hd).mp (RatFunc.num_denom_add f g)
  have hadd := rootMultiplicity_add a hN
  have hf' := mul_ne_zero (RatFunc.num_ne_zero hf) g.denom_ne_zero
  have hg' := mul_ne_zero f.denom_ne_zero (RatFunc.num_ne_zero hg)
  rw [rootMultiplicity_mul hf', rootMultiplicity_mul hg'] at hadd
  rw [e, ordAtFun_div a hN hd, ordAtFun_of_ne_zero a hf, ordAtFun_of_ne_zero a hg,
    rootMultiplicity_mul hd,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  omega

/-- The valuation of `ℂ(X)` at the finite point `a`. -/
def ordAt (a : ℂ) : AddValuation (RatFunc ℂ) (WithTop ℤ) :=
  AddValuation.of (ordAtFun a) (by simp [ordAtFun])
    (by simp [ordAtFun, RatFunc.num_one, RatFunc.denom_one]) (ordAtFun_add a) (ordAtFun_mul a)

theorem ordAt_apply (a : ℂ) (f : RatFunc ℂ) : ordAt a f = ordAtFun a f := rfl

/-- The order of a complex rational function at `∞`. -/
def ordInfFun (f : RatFunc ℂ) : WithTop ℤ :=
  if f = 0 then ⊤ else ((-f.intDegree : ℤ) : WithTop ℤ)

theorem ordInfFun_mul (f g : RatFunc ℂ) :
    ordInfFun (f * g) = ordInfFun f + ordInfFun g := by
  by_cases hf : f = 0
  · simp [ordInfFun, hf]
  by_cases hg : g = 0
  · simp [ordInfFun, hg]
  simp only [ordInfFun, hf, hg, mul_ne_zero hf hg, ite_false, RatFunc.intDegree_mul hf hg,
    ← WithTop.coe_add]
  congr 1
  ring

theorem ordInfFun_add (f g : RatFunc ℂ) :
    min (ordInfFun f) (ordInfFun g) ≤ ordInfFun (f + g) := by
  by_cases hfg : f + g = 0
  · simp [ordInfFun, hfg]
  by_cases hf : f = 0
  · simp [ordInfFun, hf]
  by_cases hg : g = 0
  · simp [ordInfFun, hg]
  have h := RatFunc.intDegree_add_le hfg
  simp only [ordInfFun, hf, hg, hfg, ite_false, ← WithTop.coe_min, WithTop.coe_le_coe]
  omega

/-- The valuation of `ℂ(X)` at the point `∞`. -/
def ordInf : AddValuation (RatFunc ℂ) (WithTop ℤ) :=
  AddValuation.of ordInfFun (by simp [ordInfFun]) (by simp [ordInfFun]) ordInfFun_add
    ordInfFun_mul

theorem ordInf_apply (f : RatFunc ℂ) : ordInf f = ordInfFun f := rfl

/-- The points of the Riemann sphere: `none` is `∞`. -/
def place : Option ℂ → AddValuation (RatFunc ℂ) (WithTop ℤ)
  | none => ordInf
  | some a => ordAt a

theorem place_const (x : Option ℂ) {c : ℂ} (hc : c ≠ 0) :
    place x (algebraMap ℂ (RatFunc ℂ) c) = 0 := by
  have hc' : (algebraMap ℂ (RatFunc ℂ) c) ≠ 0 := by simpa using hc
  have e : algebraMap ℂ (RatFunc ℂ) c =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) / algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  cases x with
  | none =>
    simp only [place, ordInf_apply, ordInfFun, hc', ite_false]
    rw [e, map_one, div_one, RatFunc.intDegree_polynomial, natDegree_C]
    rfl
  | some a =>
    simp only [place, ordAt_apply]
    rw [e, ordAtFun_div a (by simpa using hc) one_ne_zero, rootMultiplicity_C]
    simp

theorem place_X_sub (a : ℂ) :
    place (some a) (RatFunc.X - algebraMap ℂ (RatFunc ℂ) a) = 1 := by
  have e : RatFunc.X - algebraMap ℂ (RatFunc ℂ) a =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a) /
        algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    rw [map_one, div_one, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      RatFunc.algebraMap_X]
  simp only [place, ordAt_apply]
  have h1 : rootMultiplicity a (1 : ℂ[X]) = 0 := by rw [← C_1, rootMultiplicity_C]
  rw [e, ordAtFun_div a (X_sub_C_ne_zero a) one_ne_zero, rootMultiplicity_X_sub_C_self, h1]
  rfl

theorem place_X_none : place none RatFunc.X = -1 := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  simp only [place, ordInf_apply, ordInfFun, hX, ite_false, RatFunc.intDegree_X]
  rfl

/-- **Liouville's theorem for rational functions.** A rational function which is regular at
every point of the Riemann sphere is constant. -/
theorem exists_eq_const_of_regular {f : RatFunc ℂ} (hf : ∀ x, 0 ≤ place x f) :
    ∃ c : ℂ, f = algebraMap ℂ (RatFunc ℂ) c := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hd : f.denom = 1 := by
    by_contra hd1
    have hdeg : f.denom.degree ≠ 0 := by
      intro h0
      exact hd1 (eq_one_of_monic_natDegree_zero (RatFunc.monic_denom f)
        (natDegree_eq_of_degree_eq_some h0))
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f.denom hdeg
    have hnum : ¬ f.num.IsRoot a := by
      intro hn
      obtain ⟨A, B, hAB⟩ := RatFunc.isCoprime_num_denom f
      have := congrArg (eval a) hAB
      simp only [eval_add, eval_mul, eval_one, hn.eq_zero, ha.eq_zero, mul_zero,
        add_zero] at this
      exact zero_ne_one this
    have h1 := hf (some a)
    have hpos := (rootMultiplicity_pos f.denom_ne_zero).mpr ha
    simp only [place, ordAt_apply, ordAtFun, hf0, ite_false,
      rootMultiplicity_eq_zero hnum] at h1
    have h2 := WithTop.coe_le_coe.mp h1
    omega
  have e : f = algebraMap ℂ[X] (RatFunc ℂ) f.num := by
    conv_lhs => rw [eq_div_num_denom f, hd]
    rw [map_one, div_one]
  have h1 := hf none
  simp only [place, ordInf_apply, ordInfFun, hf0, ite_false] at h1
  rw [e, RatFunc.intDegree_polynomial] at h1
  have h2 := WithTop.coe_le_coe.mp h1
  have hn : f.num.natDegree = 0 := by omega
  have hc : f.num = Polynomial.C (f.num.coeff 0) := eq_C_of_natDegree_eq_zero hn
  refine ⟨f.num.coeff 0, ?_⟩
  conv_lhs => rw [e, hc]
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

end

end Poles

end ConservationLaws
