/-
Values of complex rational functions at points where they are regular, for the proof of
Theorem `app-thm:kernel` (d) by poles (sections/appendix/c-no-laws.tex): the real
pre-activations and their variations are the values at real points of rational functions.

`Poles.ev a F` is the value of `F` at `a`. At points where the order (`Poles.place (some a)`)
is nonnegative, `ev a` is additive and multiplicative and commutes with `σ(u)` and `σ'(u)`
(`Poles.ev_comp`, `Poles.ev_compDeriv`), and a rational function which vanishes at infinitely
many regular points is zero (`Poles.eq_zero_of_ev`).
-/
import ConservationLaws.Kernel.PolesSphere

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

/-- The value of a complex rational function at `a` (zero at the poles). -/
def ev (a : ℂ) (F : RatFunc ℂ) : ℂ := RatFunc.eval (RingHom.id ℂ) a F

/-- `F` is regular at the finite point `a`. -/
def Reg (a : ℂ) (F : RatFunc ℂ) : Prop := 0 ≤ place (some a) F

theorem place_some_nonneg_iff (a : ℂ) {F : RatFunc ℂ} (hF : F ≠ 0) :
    0 ≤ place (some a) F ↔
      (F.denom.rootMultiplicity a : ℤ) ≤ (F.num.rootMultiplicity a : ℤ) := by
  simp only [place, ordAt_apply, ordAtFun_of_ne_zero a hF]
  rw [← WithTop.coe_zero, WithTop.coe_le_coe]
  omega

theorem Reg.denom_ne {a : ℂ} {F : RatFunc ℂ} (h : Reg a F) :
    F.denom.eval₂ (RingHom.id ℂ) a ≠ 0 := by
  by_cases hF : F = 0
  · simp [hF]
  intro hd
  have hd' : F.denom.IsRoot a := hd
  have hnum : ¬ F.num.IsRoot a := by
    intro hn
    obtain ⟨A, B, hAB⟩ := RatFunc.isCoprime_num_denom F
    have := congrArg (eval a) hAB
    simp only [eval_add, eval_mul, eval_one, hn.eq_zero, hd'.eq_zero, mul_zero,
      add_zero] at this
    exact zero_ne_one this
  have h1 := (place_some_nonneg_iff a hF).mp h
  have hpos := (rootMultiplicity_pos F.denom_ne_zero).mpr hd'
  rw [rootMultiplicity_eq_zero hnum] at h1
  omega

theorem ev_eq_zero_of_pos {a : ℂ} {F : RatFunc ℂ} (h : 0 < place (some a) F) : ev a F = 0 := by
  by_cases hF : F = 0
  · simp [ev, hF]
  have h1 : (F.denom.rootMultiplicity a : ℤ) < (F.num.rootMultiplicity a : ℤ) := by
    simp only [place, ordAt_apply, ordAtFun_of_ne_zero a hF] at h
    have := WithTop.coe_lt_coe.mp h
    omega
  have hroot : F.num.IsRoot a := by
    have : 0 < F.num.rootMultiplicity a := by omega
    exact ((rootMultiplicity_pos (RatFunc.num_ne_zero hF)).mp this)
  have : F.num.eval₂ (RingHom.id ℂ) a = 0 := hroot
  simp [ev, RatFunc.eval, this]

theorem Reg.add {a : ℂ} {F F' : RatFunc ℂ} (h : Reg a F) (h' : Reg a F') : Reg a (F + F') :=
  le_trans (le_min h h') ((place (some a)).map_add _ _)

theorem Reg.mul {a : ℂ} {F F' : RatFunc ℂ} (h : Reg a F) (h' : Reg a F') : Reg a (F * F') := by
  unfold Reg
  rw [(place (some a)).map_mul]
  exact add_nonneg h h'

theorem reg_const (a c : ℂ) : Reg a (algebraMap ℂ (RatFunc ℂ) c) :=
  val_const_nonneg (place (some a)) (fun _ hc => place_const _ hc) c

theorem reg_X (a : ℂ) : Reg a RatFunc.X := by
  unfold Reg
  rw [← RatFunc.algebraMap_X]
  exact place_some_polynomial_nonneg a _

theorem ev_add {a : ℂ} {F F' : RatFunc ℂ} (h : Reg a F) (h' : Reg a F') :
    ev a (F + F') = ev a F + ev a F' :=
  RatFunc.eval_add (hx := h.denom_ne) (hy := h'.denom_ne)

theorem ev_mul {a : ℂ} {F F' : RatFunc ℂ} (h : Reg a F) (h' : Reg a F') :
    ev a (F * F') = ev a F * ev a F' :=
  RatFunc.eval_mul (hx := h.denom_ne) (hy := h'.denom_ne)

theorem ev_const (a c : ℂ) : ev a (algebraMap ℂ (RatFunc ℂ) c) = c := by
  simp [ev, RatFunc.algebraMap_eq_C, RatFunc.eval_C]

theorem ev_X (a : ℂ) : ev a RatFunc.X = a := by
  simp [ev]

theorem ev_aeval {a : ℂ} {U : RatFunc ℂ} (hU : Reg a U) (r : ℂ[X]) :
    Reg a (aeval U r) ∧ ev a (aeval U r) = r.eval (ev a U) := by
  have hν : ∀ c : ℂ, c ≠ 0 → place (some a) (algebraMap ℂ (RatFunc ℂ) c) = 0 :=
    fun _ hc => place_const _ hc
  refine ⟨val_aeval_nonneg (place (some a)) hν hU r, ?_⟩
  refine Polynomial.induction_on r (fun c => ?_) (fun f g hf hg => ?_) (fun n c _ => ?_)
  · rw [aeval_C, ev_const, eval_C]
  · rw [map_add, ev_add (val_aeval_nonneg (place (some a)) hν hU f)
      (val_aeval_nonneg (place (some a)) hν hU g), hf, hg, eval_add]
  · have hpow : ∀ m : ℕ, Reg a (U ^ m) ∧ ev a (U ^ m) = ev a U ^ m := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · unfold Reg
          rw [pow_zero, (place (some a)).map_one]
        · simp [ev]
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact ⟨ih.1.mul hU, by rw [ev_mul ih.1 hU, ih.2]⟩
    rw [map_mul, aeval_C, map_pow, aeval_X, ev_mul (reg_const a c) (hpow _).1, ev_const,
      (hpow _).2, eval_mul, eval_C, eval_pow, eval_X]

theorem place_eq_zero_of_ev_ne {a : ℂ} {F : RatFunc ℂ} (h : Reg a F) (hev : ev a F ≠ 0) :
    place (some a) F = 0 :=
  le_antisymm (not_lt.mp fun hlt => hev (ev_eq_zero_of_pos hlt)) h

/-- A quotient of regular functions with a nonvanishing denominator. -/
theorem ev_div {a : ℂ} {F G : RatFunc ℂ} (hF : Reg a F) (hG : Reg a G) (hev : ev a G ≠ 0) :
    Reg a (F / G) ∧ ev a (F / G) = ev a F / ev a G := by
  have hG0 : G ≠ 0 := by
    rintro rfl
    exact hev (by simp [ev])
  have h0 := place_eq_zero_of_ev_ne hG hev
  have e : F / G * G = F := div_mul_cancel₀ F hG0
  have hreg : Reg a (F / G) := by
    unfold Reg
    have := congrArg (place (some a)) e
    rw [(place (some a)).map_mul, h0, add_zero] at this
    rw [this]
    exact hF
  refine ⟨hreg, ?_⟩
  have := congrArg (ev a) e
  rw [ev_mul hreg hG] at this
  rw [← this, mul_div_cancel_right₀ _ hev]

theorem ev_comp {a : ℂ} {U : RatFunc ℂ} (hU : Reg a U) (p q : ℂ[X])
    (hq : q.eval (ev a U) ≠ 0) :
    Reg a (comp p q U) ∧ ev a (comp p q U) = p.eval (ev a U) / q.eval (ev a U) := by
  obtain ⟨hp1, hp2⟩ := ev_aeval hU p
  obtain ⟨hq1, hq2⟩ := ev_aeval hU q
  obtain ⟨h1, h2⟩ := ev_div hp1 hq1 (by rw [hq2]; exact hq)
  exact ⟨h1, by rw [comp, h2, hp2, hq2]⟩

theorem ev_compDeriv {a : ℂ} {U : RatFunc ℂ} (hU : Reg a U) (p q : ℂ[X])
    (hq : q.eval (ev a U) ≠ 0) :
    Reg a (compDeriv p q U) ∧ ev a (compDeriv p q U) =
      (derivative p * q - p * derivative q).eval (ev a U) / q.eval (ev a U) ^ 2 := by
  obtain ⟨hp1, hp2⟩ := ev_aeval hU (derivative p * q - p * derivative q)
  obtain ⟨hq1, hq2⟩ := ev_aeval hU q
  have hq1' : Reg a (aeval U q ^ 2) := by
    rw [pow_two]
    exact hq1.mul hq1
  have hq2' : ev a (aeval U q ^ 2) = q.eval (ev a U) ^ 2 := by
    rw [pow_two, ev_mul hq1 hq1, hq2, pow_two]
  obtain ⟨h1, h2⟩ := ev_div hp1 hq1' (by rw [hq2']; exact pow_ne_zero 2 hq)
  exact ⟨h1, by rw [compDeriv, h2, hp2, hq2']⟩

/-- **The identity principle.** A rational function which vanishes at infinitely many points
where it is regular is zero. -/
theorem eq_zero_of_ev {S : Set ℂ} (hS : S.Infinite) {F : RatFunc ℂ}
    (h : ∀ a ∈ S, Reg a F ∧ ev a F = 0) : F = 0 := by
  by_contra hF
  have hnum : F.num = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hS.mono fun a ha => ?_)
    obtain ⟨hr, he⟩ := h a ha
    have hd := hr.denom_ne
    have : F.num.eval₂ (RingHom.id ℂ) a / F.denom.eval₂ (RingHom.id ℂ) a = 0 := he
    exact (div_eq_zero_iff.mp this).resolve_right hd
  exact hF (RatFunc.num_eq_zero_iff.mp hnum)

end

end Poles

end ConservationLaws
