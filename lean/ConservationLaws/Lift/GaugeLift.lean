/-
**Lifted families: translation lifts, gauged lifts, limits of coordinate scalings**
(blueprint `polynomial-heavy`, §2.5 Lemma GL, §2.7 Lemma LIM; paper
`sections/appendix/c2-analytic.tex`, Section `an-onepower`, the lifts in the proof of (11)).

For fields `X_k` on `E` and functions `φ_k : E → F`:

* `transLift X φ k (b, τ) = (X_k(b), φ_k(b))` on `E × F` (the translation lift);
* `gaugeLift X φ g k (b, τ) = (X_k(b), g(τ) φ_k(b))` on `E × ℝ` (`φ_k` real-valued).

Results:

* `word_gaugeLift`: every word of the gauged lift is `(A(b), g(τ) c(b))`, where `(A(b), c(b))` is
  the same word of the translation lift (Lemma GL; the `τ`-component of the bracket of
  `(Y, g c)` and `(Y', g c')` is `g (Y c' − Y' c) + g g' (c c' − c' c)`, the last term vanishes);
* `lieDim_gaugeLift_eq`: **Lemma GL**, `lieDim (gaugeLift X φ g) (b, τ) =
  lieDim (transLift X φ) (b, τ)` when `g(τ) ≠ 0`;
* `exists_le_lieDim_of_limit`: **Lemma LIM**, the limit `ε → 0` of a family of fields which for
  `ε ≠ 0` are the fields `X` in affine coordinates.
-/
import ConservationLaws.Lift
import ConservationLaws.FieldLemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Type*}

/-- **The translation lift** `X̃_k(b, τ) = (X_k(b), φ_k(b))` on `E × F`. -/
def transLift (X : I → E → E) (φ : I → E → F) (k : I) : E × F → E × F :=
  fun q => (X k q.1, φ k q.1)

/-- **The gauged lift** `X̃_k(b, τ) = (X_k(b), g(τ) φ_k(b))` on `E × ℝ`. -/
def gaugeLift (X : I → E → E) (φ : I → E → ℝ) (g : ℝ → ℝ) (k : I) : E × ℝ → E × ℝ :=
  fun q => (X k q.1, g q.2 * φ k q.1)

/-- The derivative of `(b, τ) ↦ g(τ) c(b)`. -/
theorem fderiv_gauge {g : ℝ → ℝ} {c : E → ℝ} (hg : Differentiable ℝ g)
    (hc : Differentiable ℝ c) (p v : E × ℝ) :
    fderiv ℝ (fun q : E × ℝ => g q.2 * c q.1) p v
      = g p.2 * fderiv ℝ c p.1 v.1 + c p.1 * (deriv g p.2 * v.2) := by
  have h1 : HasFDerivAt (fun q : E × ℝ => g q.2)
      (deriv g p.2 • ContinuousLinearMap.snd ℝ E ℝ) p :=
    (hg p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have h2 : HasFDerivAt (fun q : E × ℝ => c q.1)
      ((fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) p :=
    (hc p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h3 : HasFDerivAt (fun q : E × ℝ => g q.2 * c q.1) _ p := h1.mul h2
  rw [h3.fderiv]
  simp

/-- The bracket of two gauged fields `(A(b), g(τ) c(b))`, `(A'(b), g(τ) c'(b))`. -/
theorem lieBracket_gauge {g : ℝ → ℝ} {A A' : E → E} {c c' : E → ℝ} (hg : Differentiable ℝ g)
    (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (hc : Differentiable ℝ c)
    (hc' : Differentiable ℝ c') (p : E × ℝ) :
    lieBracket ℝ (fun q : E × ℝ => (A q.1, g q.2 * c q.1))
        (fun q : E × ℝ => (A' q.1, g q.2 * c' q.1)) p
      = (lieBracket ℝ A A' p.1,
          g p.2 * (fderiv ℝ c' p.1 (A p.1) - fderiv ℝ c p.1 (A' p.1))) := by
  have dP : ∀ {c : E → ℝ}, Differentiable ℝ c →
      Differentiable ℝ fun q : E × ℝ => g q.2 * c q.1 := fun hc =>
    (hg.comp differentiable_snd).mul (hc.comp differentiable_fst)
  rw [lieBracket_prod hA hA' (dP hc) (dP hc') p, fderiv_gauge hg hc', fderiv_gauge hg hc]
  refine Prod.ext rfl ?_
  simp only
  ring

/-- The pair `(A, c)` of a word: the word of the gauged lift is `(A(b), g(τ) c(b))` and the
word of the translation lift (with `F = ℝ`) is `(A(b), c(b))`. -/
theorem word_gaugeLift {X : I → E → E} {φ : I → E → ℝ} {g : ℝ → ℝ}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (hg : Differentiable ℝ g) :
    ∀ w : List I, w ≠ [] → ∃ (A : E → E) (c : E → ℝ), ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ c ∧
      (word (gaugeLift X φ g) w = fun q => (A q.1, g q.2 * c q.1)) ∧
      word (transLift X φ) w = fun q => (A q.1, c q.1)
  | [], h => absurd rfl h
  | [k], _ => ⟨X k, φ k, hX k, hφ k, rfl, rfl⟩
  | k :: k' :: w, _ => by
    obtain ⟨A, c, hA, hc, h1, h2⟩ := word_gaugeLift hX hφ hg (k' :: w) (List.cons_ne_nil _ _)
    have hd : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → ∀ {V : E → E}, ContDiff ℝ ∞ V →
        ContDiff ℝ ∞ fun b => fderiv ℝ f b (V b) := fun hf _ hV =>
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply hV
    refine ⟨lieBracket ℝ (X k) A, fun b => fderiv ℝ c b (X k b) - fderiv ℝ (φ k) b (A b),
      (hX k).lieBracket_vectorField hA (by simp), (hd hc (hX k)).sub (hd (hφ k) hA), ?_, ?_⟩
    · rw [word_cons_cons, h1]
      funext p
      exact lieBracket_gauge hg (hX k).differentiable_top hA.differentiable_top
        (hφ k).differentiable_top hc.differentiable_top p
    · rw [word_cons_cons, h2]
      funext p
      have e : ∀ {f : E → ℝ}, (fun q : E × ℝ => (f q.1 : ℝ))
          = fun q : E × ℝ => (fun _ : ℝ => (1 : ℝ)) q.2 * f q.1 := fun {f} => by
        funext q; simp
      have h := lieBracket_gauge (g := fun _ : ℝ => (1 : ℝ)) (differentiable_const _)
        (hX k).differentiable_top hA.differentiable_top (hφ k).differentiable_top
        hc.differentiable_top p
      simp only [one_mul] at h
      exact h

/-- **Lemma GL (gauged lifts).** If `g(τ) ≠ 0`, the gauged lift and the translation lift have
the same Lie dimension at `(b, τ)`. -/
theorem lieDim_gaugeLift_eq [FiniteDimensional ℝ E] {X : I → E → E} {φ : I → E → ℝ}
    {g : ℝ → ℝ} (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hg : ContDiff ℝ ∞ g) {b : E} {τ : ℝ} (hgτ : g τ ≠ 0) :
    lieDim (gaugeLift X φ g) (b, τ) = lieDim (transLift X φ) (b, τ) := by
  classical
  have hG : ∀ k, ContDiff ℝ ∞ (gaugeLift X φ g k) := fun k =>
    ((hX k).comp contDiff_fst).prodMk ((hg.comp contDiff_snd).mul ((hφ k).comp contDiff_fst))
  have hT : ∀ k, ContDiff ℝ ∞ (transLift X φ k) := fun k =>
    ((hX k).comp contDiff_fst).prodMk ((hφ k).comp contDiff_fst)
  let L : E × ℝ →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ E ℝ).prod (g τ • LinearMap.snd ℝ E ℝ)
  have hL : Function.Injective L := by
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp [L] at h1 h2
    exact Prod.ext h1 (h2.resolve_right hgτ)
  have heq : lieEval (gaugeLift X φ g) (b, τ) = (lieEval (transLift X φ) (b, τ)).map L := by
    rw [lieEval_eq_span_word hG, lieEval_eq_span_word hT, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨A, c, -, -, h1, h2⟩ := word_gaugeLift hX hφ hg.differentiable_top w hw
      refine ⟨word (transLift X φ) w (b, τ), ⟨w, hw, rfl⟩, ?_⟩
      rw [h1, h2]
      simp [L, smul_eq_mul]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨A, c, -, -, h1, h2⟩ := word_gaugeLift hX hφ hg.differentiable_top w hw
      refine ⟨w, hw, ?_⟩
      rw [h1, h2]
      simp [L, smul_eq_mul]
  unfold lieDim
  rw [heq]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL _).symm

/-- **Lemma LIM (limits of coordinate scalings).** Let `W ε k` be jointly smooth in `(ε, p)`,
and for `ε ≠ 0` let `W ε` be the fields `X` in the affine coordinates `p ↦ π ε p + c ε`. Then
for every `p` and all small `ε ≠ 0`, `lieDim (W 0) p ≤ lieDim X (π ε p + c ε)`. -/
theorem exists_le_lieDim_of_limit [FiniteDimensional ℝ E] {W : ℝ → I → E → E}
    (hW : ∀ k, ContDiff ℝ ∞ fun q : ℝ × E => W q.1 k q.2) {X : I → E → E}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (π : ℝ → E ≃L[ℝ] E) (c : ℝ → E)
    (h : ∀ ε, ε ≠ 0 → ∀ k p, π ε (W ε k p) = X k (π ε p + c ε)) (p : E) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), lieDim (W 0) p ≤ lieDim X (π ε p + c ε) := by
  filter_upwards [(eventually_lieDim_le hW 0 p).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with ε hε hne
  rw [lieDim_eq_of_equiv (π ε) (c ε) (contDiff_param hW ε) hX (h ε hne) p]
  exact hε

/-- Lemma LIM in the form of the blueprint: some `ε ≠ 0` works. -/
theorem exists_ne_le_lieDim_of_limit [FiniteDimensional ℝ E] {W : ℝ → I → E → E}
    (hW : ∀ k, ContDiff ℝ ∞ fun q : ℝ × E => W q.1 k q.2) {X : I → E → E}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (π : ℝ → E ≃L[ℝ] E) (c : ℝ → E)
    (h : ∀ ε, ε ≠ 0 → ∀ k p, π ε (W ε k p) = X k (π ε p + c ε)) (p : E) :
    ∃ ε ≠ 0, lieDim (W 0) p ≤ lieDim X (π ε p + c ε) := by
  obtain ⟨ε, hε, hne⟩ :=
    ((exists_le_lieDim_of_limit hW hX π c h p).and self_mem_nhdsWithin).exists
  exact ⟨ε, hne, hε⟩

end LiftTL

end ConservationLaws
