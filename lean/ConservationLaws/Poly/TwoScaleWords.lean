/-
Lemma TS of the blueprint `polynomial`, part (a): the words of the two-scale fields.

Paper: `sections/appendix/c2-analytic.tex`, Section `an-fast`, equation (7) and the paragraph
"Freezing the slow parameters": "each Lie word in (7) has leading fast part the frozen projection
and leading slow part `ε²` times the frozen translation".

For smooth `P_k : V × Y → V`, `Q_k : V × Y → Y` and `T ∈ ℝ` put `Z^T_k(p) = (P_k(p), T Q_k(p))`.
Every word `w` of the `Z^T_k` is `p ↦ (f_w(T, p), T g_w(T, p))` with `f_w`, `g_w` jointly smooth
in `(T, p)`, also at `T = 0` (`isSplit_word`), and at `T = 0` the pair
`(f_w(0, (v, y)), g_w(0, (v, y)))` is the word `w` of the *auxiliary system*
`A^y_k(v, η) = (P_k(v, y), Q_k(v, y))` (which does not depend on `η`), at any `η`.
-/
import ConservationLaws.Poly.ConstFrame
import ConservationLaws.FunctionMultiple

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoScale

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {I : Type*}

/-- The fields `Z^T_k(p) = (P_k(p), T Q_k(p))`. -/
def zField (P : I → V × Y → V) (Q : I → V × Y → Y) (T : ℝ) (k : I) : V × Y → V × Y :=
  fun p => (P k p, T • Q k p)

/-- The auxiliary (frozen) system at `y`: `A^y_k(v, η) = (P_k(v, y), Q_k(v, y))`. -/
def auxField (P : I → V × Y → V) (Q : I → V × Y → Y) (y : Y) (k : I) : V × Y → V × Y :=
  fun q => (P k (q.1, y), Q k (q.1, y))

/-- A family of fields `W T` which is `p ↦ (f(T, p), T g(T, p))` with `f, g` smooth in `(T, p)`,
and whose value at `T = 0`, read in the auxiliary coordinates, is the field `Waux y`. -/
def IsSplit (W : ℝ → V × Y → V × Y) (Waux : Y → V × Y → V × Y) : Prop :=
  ∃ (f : ℝ × (V × Y) → V) (g : ℝ × (V × Y) → Y), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    (∀ T p, W T p = (f (T, p), T • g (T, p))) ∧
    ∀ y q, Waux y q = (f (0, (q.1, y)), g (0, (q.1, y)))

/-- The partial derivative in `p` of a function of `(T, p)`, applied to a vector depending on
`(T, p)`, is smooth in `(T, p)`. -/
theorem contDiff_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (V × Y) → F} (hf : ContDiff ℝ ∞ f) {a : ℝ × (V × Y) → V × Y}
    (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x : ℝ × (V × Y) => fderiv ℝ (fun p => f (x.1, p)) x.2 (a x) := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (x : ℝ × (V × Y)) (p : V × Y) => f (x.1, p)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (h1.fderiv contDiff_snd (by simp)).clm_apply ha

/-- The derivative in `p` of `p ↦ (f(T, p), T g(T, p))`. -/
theorem fderiv_split {f : ℝ × (V × Y) → V} {g : ℝ × (V × Y) → Y} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (T : ℝ) (p a : V × Y) :
    fderiv ℝ (fun p => (f (T, p), T • g (T, p))) p a
      = (fderiv ℝ (fun p => f (T, p)) p a, T • fderiv ℝ (fun p => g (T, p)) p a) := by
  have df : DifferentiableAt ℝ (fun p => f (T, p)) p :=
    ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) p
  have dg : DifferentiableAt ℝ (fun p => g (T, p)) p :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) p
  have H : HasFDerivAt (fun p => (f (T, p), T • g (T, p)))
      ((fderiv ℝ (fun p => f (T, p)) p).prod (T • fderiv ℝ (fun p => g (T, p)) p)) p :=
    df.hasFDerivAt.prodMk (dg.hasFDerivAt.const_smul T)
  rw [H.fderiv]
  rfl

/-- The derivative at `(v, y)` of a function of `p`, in a direction `(a, 0)`, is the derivative
in `v`. -/
theorem fderiv_inl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : V × Y → F}
    (hh : Differentiable ℝ h) (v : V) (y : Y) (a : V) :
    fderiv ℝ h (v, y) (a, 0) = fderiv ℝ (fun v => h (v, y)) v a := by
  have hc : HasFDerivAt (fun v : V => (v, y)) (ContinuousLinearMap.inl ℝ V Y) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const y v)
  have H : HasFDerivAt (fun v => h (v, y))
      ((fderiv ℝ h (v, y)).comp (ContinuousLinearMap.inl ℝ V Y)) v :=
    (hh (v, y)).hasFDerivAt.comp v hc
  rw [H.fderiv]
  rfl

variable {P : I → V × Y → V} {Q : I → V × Y → Y}

theorem isSplit_gen (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hQ : ∀ k, ContDiff ℝ ∞ (Q k)) (k : I) :
    IsSplit (fun T => zField P Q T k) (fun y => auxField P Q y k) :=
  ⟨fun x => P k x.2, fun x => Q k x.2, (hP k).comp contDiff_snd, (hQ k).comp contDiff_snd,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Brackets of split families are split.** -/
theorem IsSplit.bracket {W₁ W₂ : ℝ → V × Y → V × Y} {A₁ A₂ : Y → V × Y → V × Y}
    (h₁ : IsSplit W₁ A₁) (h₂ : IsSplit W₂ A₂) :
    IsSplit (fun T => lieBracket ℝ (W₁ T) (W₂ T)) (fun y => lieBracket ℝ (A₁ y) (A₂ y)) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, e₁, a₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, e₂, a₂⟩ := h₂
  set u₁ : ℝ × (V × Y) → V × Y := fun x => (f₁ x, x.1 • g₁ x) with hu₁
  set u₂ : ℝ × (V × Y) → V × Y := fun x => (f₂ x, x.1 • g₂ x) with hu₂
  have hu₁s : ContDiff ℝ ∞ u₁ := hf₁.prodMk (contDiff_fst.smul hg₁)
  have hu₂s : ContDiff ℝ ∞ u₂ := hf₂.prodMk (contDiff_fst.smul hg₂)
  refine ⟨fun x => fderiv ℝ (fun p => f₂ (x.1, p)) x.2 (u₁ x)
      - fderiv ℝ (fun p => f₁ (x.1, p)) x.2 (u₂ x),
    fun x => fderiv ℝ (fun p => g₂ (x.1, p)) x.2 (u₁ x)
      - fderiv ℝ (fun p => g₁ (x.1, p)) x.2 (u₂ x),
    (contDiff_fderiv_apply hf₂ hu₁s).sub (contDiff_fderiv_apply hf₁ hu₂s),
    (contDiff_fderiv_apply hg₂ hu₁s).sub (contDiff_fderiv_apply hg₁ hu₂s), ?_, ?_⟩
  · intro T p
    have eW₁ : W₁ T = fun p => (f₁ (T, p), T • g₁ (T, p)) := funext (e₁ T)
    have eW₂ : W₂ T = fun p => (f₂ (T, p), T • g₂ (T, p)) := funext (e₂ T)
    show lieBracket ℝ (W₁ T) (W₂ T) p = _
    simp only [lieBracket_eq, eW₁, eW₂]
    rw [fderiv_split hf₂ hg₂, fderiv_split hf₁ hg₁]
    simp only [hu₁, hu₂, smul_sub, Prod.mk_sub_mk]
  · intro y q
    have dA : ∀ {f : ℝ × (V × Y) → V} {g : ℝ × (V × Y) → Y}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        Differentiable ℝ fun q : V × Y => (f (0, (q.1, y)), g (0, (q.1, y))) := by
      intro f g hf hg
      have hc : ContDiff ℝ ∞ fun q : V × Y => ((0 : ℝ), (q.1, y)) :=
        contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
      exact ((hf.comp hc).prodMk (hg.comp hc)).differentiable (by simp)
    have eA₁ : A₁ y = fun q => (f₁ (0, (q.1, y)), g₁ (0, (q.1, y))) := funext (a₁ y)
    have eA₂ : A₂ y = fun q => (f₂ (0, (q.1, y)), g₂ (0, (q.1, y))) := funext (a₂ y)
    show lieBracket ℝ (A₁ y) (A₂ y) q = _
    rw [eA₁, eA₂, lieBracket_fstOnly (dA hf₁ hg₁) (dA hf₂ hg₂) (fun _ _ => rfl) (fun _ _ => rfl)
      0 q]
    simp only [hu₁, hu₂, zero_smul]
    have d0 : ContDiff ℝ ∞ fun p : V × Y => ((0 : ℝ), p) := contDiff_const.prodMk contDiff_id
    have df₁ : Differentiable ℝ fun p : V × Y => f₁ (0, p) :=
      (hf₁.comp d0).differentiable (by simp)
    have df₂ : Differentiable ℝ fun p : V × Y => f₂ (0, p) :=
      (hf₂.comp d0).differentiable (by simp)
    have dg₁ : Differentiable ℝ fun p : V × Y => g₁ (0, p) :=
      (hg₁.comp d0).differentiable (by simp)
    have dg₂ : Differentiable ℝ fun p : V × Y => g₂ (0, p) :=
      (hg₂.comp d0).differentiable (by simp)
    rw [fderiv_inl df₁, fderiv_inl df₂, fderiv_inl dg₁, fderiv_inl dg₂]
    simp only [lieBracket_eq, Function.comp_def]

/-- **The words of `Z^T` are split** (part (a) of Lemma TS): `word (Z^T) w = (f_w(T, ·), T g_w(T, ·))`
with `f_w, g_w` smooth in `(T, p)`, and at `T = 0` the pair `(f_w, g_w)` is the word `w` of the
auxiliary system. -/
theorem isSplit_word (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hQ : ∀ k, ContDiff ℝ ∞ (Q k)) :
    ∀ (w : List I), w ≠ [] →
      IsSplit (fun T => word (zField P Q T) w) (fun y => word (auxField P Q y) w)
  | [], h => absurd rfl h
  | [k], _ => isSplit_gen hP hQ k
  | k :: k' :: w, _ => by
    simp only [word_cons_cons]
    exact (isSplit_gen hP hQ k).bracket (isSplit_word hP hQ (k' :: w) (List.cons_ne_nil _ _))

/-! ### Lemma LS: smooth combinations -/

/-- **Lemma LS** of the blueprint. If every field `C k` is on the open set `U` a combination of
elements of `Lie{B}` with coefficient functions smooth on `U`, then
`ev_p Lie{C} ⊆ ev_p Lie{B}` for `p ∈ U`. (Generalizes `lieEval_le_of_eq_smul_on`.) -/
theorem lieEval_le_of_locSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J K : Type*} {B : J → E → E} {C : K → E → E} (hB : ∀ k, ContDiff ℝ ∞ (B k)) {U : Set E}
    (hU : IsOpen U) (hC : ∀ k, LocSpan B U (C k)) {p : E} (hp : p ∈ U) :
    lieEval C p ≤ lieEval B p := by
  have key : ∀ {Y : E → E}, LieSpan C Y → LocSpan B U Y := by
    intro Y hY
    induction hY with
    | gen k => exact hC k
    | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂ fun _ _ => rfl
    | smul c _ ih => exact ih.const_smul c
    | bracket _ _ ih₁ ih₂ => exact ih₁.bracket hB hU ih₂
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨Y, hY, rfl⟩
  exact (key hY).mem_lieEval hp

end TwoScale

end ConservationLaws
