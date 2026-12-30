/-
Adding a neuron (§6.5), the limit step: full rank of the rotated model from `(11-lift)`
(`n > 2`), respectively `(12-lift)[0]` (`n = 2`), of the old model.

Blueprint `polynomial-heavy`, §6.5 ("Adding a neuron: full rank"); paper
`appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

**The rotated model.** The old column model `M` (`m` neurons, column coefficient `D₀ = M.d`) and
the new neuron `(v, W_{m+1})`, written in the rotated coordinates `(U_old, Z')`, with
`L = p U_old + q Z'`. Its parameter space is `E = ℝ^{Ix} × ℝ^{Option (Fin d₂)}` (`none = v`,
`some a = Z'_a`). With `Λ := t v^n L` the new preactivation is `Z_old + Λ`, and the gradient of
`F(Z_old + Λ; y)` is (`rotSys`):
* old components: the old gradient formula with `J` at `Z_old + Λ`, plus `p t v^n J_a` at `U_a`;
* `v`: `n v^{n-1} t J·L`;  `Z'_a`: `q t v^n J_a`.

**The limit** (`limSys a₀ ε`): `v = ε a₀ + ε^{n-1} u` (`a₀ = 1` for `n > 2`, `a₀ = 0` for
`n = 2`, where `v = ε u`), `Z' = ε^n z`, the vertical components divided by `ε^{n-1}`, `ε^n`.
At `ε = 0` it is the `(11-lift)` system of the old model with the vertical scaled by `(n p, q)`
(`n > 2`), respectively `Σ_0` with `z` scaled by `q` (`n = 2`, `p = c / D₀`). Here `Z'_0 = 0`
(the blueprint allows any `Z'_0`). LIM transfers full rank to some `ε ≠ 0`.
-/
import ConservationLaws.Heavy.AddNeuronGrad

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial Finset Module
open scoped ContDiff

/-- The diagonal scaling `x ↦ (g i x_i)_i`, `g i ≠ 0`. -/
noncomputable def diagEquiv {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, g i ≠ 0) :
    (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => g i * x i
      invFun := fun x i => (g i)⁻¹ * x i
      map_add' := fun x y => by funext i; simp [mul_add]
      map_smul' := fun c x => by funext i; simp; ring
      left_inv := fun x => by funext i; simp [hg i]
      right_inv := fun x => by funext i; simp [hg i] }

@[simp] theorem diagEquiv_apply {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, g i ≠ 0)
    (x : ι → ℝ) (i : ι) : diagEquiv g hg x i = g i * x i := rfl

/-- `id × diag g`. -/
noncomputable def prodDiag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, g i ≠ 0) :
    (E × (ι → ℝ)) ≃L[ℝ] (E × (ι → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    ((LinearEquiv.refl ℝ E).prodCongr (diagEquiv g hg).toLinearEquiv)

@[simp] theorem prodDiag_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, g i ≠ 0)
    (P : E × (ι → ℝ)) : prodDiag g hg P = (P.1, fun i => g i * P.2 i) := rfl

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (M : ColModel m d₂ Y) (p q : ℝ)

/-- `L_a = p U_a + q Z'_a`. -/
def Lv (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (Z : Fin d₂ → ℝ) (a : Fin d₂) : ℝ :=
  p * x (iU a) + q * Z a

/-- The shift `Λ = t v^n L` of the preactivation. -/
def shift (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (v : ℝ) (Z : Fin d₂ → ℝ) : Fin d₂ → ℝ :=
  fun a => t * v ^ M.n * Lv p q x Z a

/-- The old components of the rotated gradient. -/
noncomputable def rotOld (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (v : ℝ) (Z : Fin d₂ → ℝ) :
    Idx m d₂ (Fin d₂ ⊕ Y) → ℝ := fun i =>
  M.grad t x (M.shift p q t x v Z) i +
    match i with
    | Sum.inr (Sum.inr (Sum.inl a)) =>
        p * (t * v ^ M.n) * M.J t x (M.shift p q t x v Z) (Sum.inl a)
    | _ => 0

/-- `t J·L` at `Z_old + Λ`. -/
noncomputable def JL (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (v : ℝ) (Z : Fin d₂ → ℝ) : ℝ :=
  t * ∑ a, M.J t x (M.shift p q t x v Z) (Sum.inl a) * Lv p q x Z a

/-- The new components of the rotated gradient: `v` at `none`, `Z'_a` at `some a`. -/
noncomputable def rotVert (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (v : ℝ) (Z : Fin d₂ → ℝ) :
    Option (Fin d₂) → ℝ
  | none => M.n * v ^ (M.n - 1) * M.JL p q t x v Z
  | some a => q * (t * v ^ M.n) * M.J t x (M.shift p q t x v Z) (Sum.inl a)

/-- **The rotated model** (15): its gradient fields at fixed `t` on `ℝ^{Ix} × ℝ^{Option}`. -/
noncomputable def rotSys (t : ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) →
      (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) :=
  fun P => (M.rotOld p q t P.1 (P.2 none) fun a => P.2 (some a),
    M.rotVert p q t P.1 (P.2 none) fun a => P.2 (some a))

/-- `s = a₀ + ε^{n-2} u`, so that `v = ε s`. -/
def sv (a₀ ε : ℝ) (P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) : ℝ :=
  a₀ + ε ^ (M.n - 2) * P.2 none

/-- `Z' = ε^n z`. -/
def zv (ε : ℝ) (P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) : Fin d₂ → ℝ :=
  fun a => ε ^ M.n * P.2 (some a)

/-- **The limit family** `W_ε` (polynomial in `ε`). -/
noncomputable def limSys (a₀ ε t : ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) →
      (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) :=
  fun P => (M.rotOld p q t P.1 (ε * M.sv a₀ ε P) (M.zv ε P), fun o =>
    match o with
    | none => M.n * M.sv a₀ ε P ^ (M.n - 1) * M.JL p q t P.1 (ε * M.sv a₀ ε P) (M.zv ε P)
    | some a => q * (t * M.sv a₀ ε P ^ M.n) *
        M.J t P.1 (M.shift p q t P.1 (ε * M.sv a₀ ε P) (M.zv ε P)) (Sum.inl a))

/-- The weights of the scaling `π_ε` (`1` at `ε = 0`, where it is not used). -/
noncomputable def wt (ε : ℝ) : Option (Fin d₂) → ℝ
  | none => if ε = 0 then 1 else ε ^ (M.n - 1)
  | some _ => if ε = 0 then 1 else ε ^ M.n

theorem wt_ne (ε : ℝ) (o : Option (Fin d₂)) : M.wt ε o ≠ 0 := by
  by_cases h : ε = 0 <;> cases o <;> simp [wt, h]

/-- The translation `c_ε = ε a₀` in `v`. -/
def cv (a₀ ε : ℝ) : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) :=
  (0, fun o => match o with
    | none => ε * a₀
    | some _ => 0)

/-- **The relation of LIM**: `π_ε W_ε = X ∘ (π_ε + c_ε)` for `ε ≠ 0` (`n ≥ 2`). -/
theorem limSys_rel (hn : 2 ≤ M.n) (a₀ ε : ℝ) (hε : ε ≠ 0) (t : ℝ)
    (P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :
    prodDiag (M.wt ε) (M.wt_ne ε) (M.limSys p q a₀ ε t P) =
      M.rotSys p q t (prodDiag (M.wt ε) (M.wt_ne ε) P + cv (m := m) (d₂ := d₂) (Y := Y) a₀ ε) := by
  have h1 : ε ^ (M.n - 1) = ε * ε ^ (M.n - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hv : ε ^ (M.n - 1) * P.2 none + ε * a₀ = ε * M.sv a₀ ε P := by
    rw [sv, h1]; ring
  have hZ : (fun a => ε ^ M.n * P.2 (some a) + 0) = M.zv ε P := by
    funext a; simp [zv]
  simp only [prodDiag_apply, rotSys, limSys, cv, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    wt, hε, ite_false, add_zero]
  rw [hv, show (fun a => ε ^ M.n * P.2 (some a)) = M.zv ε P from funext fun a => rfl]
  refine Prod.ext rfl ?_
  funext o
  cases o with
  | none =>
    simp only [rotVert, mul_pow, h1]
    ring
  | some a =>
    simp only [rotVert, mul_pow]
    ring

section smooth

variable (t : ℝ)

theorem contDiff_J (b : Fin d₂ ⊕ Y) :
    ContDiff ℝ ∞ fun r : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Fin d₂ → ℝ) => M.J t r.1 r.2 b := by
  refine (contDiff_eval _).comp (contDiff_pi.2 fun b' => ?_)
  cases b' with
  | inl a => simp only [Sum.elim_inl, Zv]; fun_prop
  | inr y => simp only [Sum.elim_inr]; fun_prop

theorem contDiff_grad (i : Idx m d₂ (Fin d₂ ⊕ Y)) :
    ContDiff ℝ ∞ fun r : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Fin d₂ → ℝ) => M.grad t r.1 r.2 i := by
  have hJ := M.contDiff_J t
  rcases i with k | ⟨k, a⟩ | a | y
  · simp only [grad]
    refine ContDiff.sum fun a _ => ?_
    exact (hJ _).mul (by fun_prop)
  · exact (hJ _).mul (by fun_prop)
  · exact (hJ _).mul (by fun_prop)
  · exact hJ _

/-- The triple space `(x, v, Z')`. -/
abbrev Trip (m d₂ : ℕ) (Y : Type) := (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ × (Fin d₂ → ℝ)

theorem contDiff_shiftPt :
    ContDiff ℝ ∞ fun r : Trip m d₂ Y =>
      ((r.1, M.shift p q t r.1 r.2.1 r.2.2) :
        (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Fin d₂ → ℝ)) := by
  refine ContDiff.prodMk contDiff_fst (contDiff_pi.2 fun a => ?_)
  simp only [shift, Lv]
  fun_prop

theorem contDiff_J' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → Idx m d₂ (Fin d₂ ⊕ Y) → ℝ} {g : G → Fin d₂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (b : Fin d₂ ⊕ Y) : ContDiff ℝ ∞ fun r => M.J t (f r) (g r) b := by
  have h1 := hf.prodMk hg
  have h2 := M.contDiff_J t b
  exact ContDiff.comp (g := fun r : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Fin d₂ → ℝ) => M.J t r.1 r.2 b)
    (f := fun x => (f x, g x)) h2 h1

theorem contDiff_grad' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → Idx m d₂ (Fin d₂ ⊕ Y) → ℝ} {g : G → Fin d₂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (i : Idx m d₂ (Fin d₂ ⊕ Y)) :
    ContDiff ℝ ∞ fun r => M.grad t (f r) (g r) i := by
  have h1 := hf.prodMk hg
  have h2 := M.contDiff_grad t i
  exact ContDiff.comp
    (g := fun r : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Fin d₂ → ℝ) => M.grad t r.1 r.2 i)
    (f := fun x => (f x, g x)) h2 h1

theorem contDiff_shiftJ (b : Fin d₂ ⊕ Y) :
    ContDiff ℝ ∞ fun r : Trip m d₂ Y => M.J t r.1 (M.shift p q t r.1 r.2.1 r.2.2) b :=
  M.contDiff_J' t contDiff_fst (M.contDiff_shiftPt p q t).snd b

theorem contDiff_rotOld (i : Idx m d₂ (Fin d₂ ⊕ Y)) :
    ContDiff ℝ ∞ fun r : Trip m d₂ Y => M.rotOld p q t r.1 r.2.1 r.2.2 i := by
  have hg : ContDiff ℝ ∞ fun r : Trip m d₂ Y =>
      M.grad t r.1 (M.shift p q t r.1 r.2.1 r.2.2) i :=
    M.contDiff_grad' t contDiff_fst (M.contDiff_shiftPt p q t).snd i
  unfold rotOld
  refine hg.add ?_
  rcases i with k | ⟨k, a⟩ | a | y
  · exact contDiff_const
  · exact contDiff_const
  · exact ContDiff.mul (by fun_prop) (M.contDiff_shiftJ p q t _)
  · exact contDiff_const

theorem contDiff_JL :
    ContDiff ℝ ∞ fun r : Trip m d₂ Y => M.JL p q t r.1 r.2.1 r.2.2 := by
  unfold JL
  refine contDiff_const.mul (ContDiff.sum fun a _ => (M.contDiff_shiftJ p q t _).mul ?_)
  simp only [Lv]; fun_prop

section comp

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : G → Idx m d₂ (Fin d₂ ⊕ Y) → ℝ} {v : G → ℝ} {Z : G → Fin d₂ → ℝ}
  (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) (hZ : ContDiff ℝ ∞ Z)
include hf hv hZ

theorem contDiff_rotOld' (i : Idx m d₂ (Fin d₂ ⊕ Y)) :
    ContDiff ℝ ∞ fun r => M.rotOld p q t (f r) (v r) (Z r) i :=
  ContDiff.comp (g := fun r : Trip m d₂ Y => M.rotOld p q t r.1 r.2.1 r.2.2 i)
    (f := fun r => ((f r, v r, Z r) : Trip m d₂ Y)) (M.contDiff_rotOld p q t i)
    (hf.prodMk (hv.prodMk hZ))

theorem contDiff_JL' : ContDiff ℝ ∞ fun r => M.JL p q t (f r) (v r) (Z r) :=
  ContDiff.comp (g := fun r : Trip m d₂ Y => M.JL p q t r.1 r.2.1 r.2.2)
    (f := fun r => ((f r, v r, Z r) : Trip m d₂ Y)) (M.contDiff_JL p q t)
    (hf.prodMk (hv.prodMk hZ))

theorem contDiff_shiftJ' (b : Fin d₂ ⊕ Y) :
    ContDiff ℝ ∞ fun r => M.J t (f r) (M.shift p q t (f r) (v r) (Z r)) b :=
  ContDiff.comp (g := fun r : Trip m d₂ Y => M.J t r.1 (M.shift p q t r.1 r.2.1 r.2.2) b)
    (f := fun r => ((f r, v r, Z r) : Trip m d₂ Y)) (M.contDiff_shiftJ p q t b)
    (hf.prodMk (hv.prodMk hZ))

end comp

theorem contDiff_limSys (a₀ : ℝ) :
    ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.limSys p q a₀ Q.1 t Q.2 := by
  have hs : ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.sv a₀ Q.1 Q.2 := by unfold sv; fun_prop
  have hf : ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      Q.2.1 := by fun_prop
  have hv : ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      Q.1 * M.sv a₀ Q.1 Q.2 := contDiff_fst.mul hs
  have hZ : ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.zv Q.1 Q.2 := by
    refine contDiff_pi.2 fun a => ?_
    unfold zv; fun_prop
  refine ContDiff.prodMk (contDiff_pi.2 fun i => M.contDiff_rotOld' p q t hf hv hZ i)
    (contDiff_pi.2 fun o => ?_)
  cases o with
  | none =>
    exact (contDiff_const.mul (hs.pow _)).mul (M.contDiff_JL' p q t hf hv hZ)
  | some a =>
    exact (contDiff_const.mul (contDiff_const.mul (hs.pow _))).mul
      (M.contDiff_shiftJ' p q t hf hv hZ _)

theorem contDiff_rotSys :
    ContDiff ℝ ∞ (M.rotSys p q t) := by
  have hf : ContDiff ℝ ∞ fun P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) =>
      P.1 := contDiff_fst
  have hv : ContDiff ℝ ∞ fun P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) =>
      P.2 none := by fun_prop
  have hZ : ContDiff ℝ ∞ fun P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) =>
      fun a => P.2 (some a) := contDiff_pi.2 fun a => by fun_prop
  refine ContDiff.prodMk (contDiff_pi.2 fun i => M.contDiff_rotOld' p q t hf hv hZ i)
    (contDiff_pi.2 fun o => ?_)
  cases o with
  | none =>
    exact (contDiff_const.mul (hv.pow _)).mul (M.contDiff_JL' p q t hf hv hZ)
  | some a =>
    exact (contDiff_const.mul (contDiff_const.mul (hv.pow _))).mul
      (M.contDiff_shiftJ' p q t hf hv hZ _)

end smooth

section limit

theorem contDiff_sys11 (t : ℝ) : ContDiff ℝ ∞ (M.sys11 t) := by
  have hf : ContDiff ℝ ∞ fun P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) =>
      P.1 := contDiff_fst
  have h0 : ContDiff ℝ ∞ fun _ : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) =>
      (0 : Fin d₂ → ℝ) := contDiff_const
  refine ContDiff.prodMk (contDiff_pi.2 fun i => M.contDiff_grad' t hf h0 i)
    (contDiff_pi.2 fun o => ?_)
  cases o with
  | none =>
    exact contDiff_const.mul (ContDiff.sum fun a _ =>
      (M.contDiff_J' t hf h0 _).mul (by fun_prop))
  | some a => exact contDiff_const.mul (M.contDiff_J' t hf h0 _)

theorem contDiff_sys12 (e : Fin d₂ → ℝ) (t : ℝ) : ContDiff ℝ ∞ (M.sys12 e t) := by
  have hf : ContDiff ℝ ∞ fun P : (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ) =>
      P.1 ∘ some := contDiff_pi.2 fun i => by simp only [Function.comp]; fun_prop
  have h0 : ContDiff ℝ ∞ fun _ : (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ) =>
      (0 : Fin d₂ → ℝ) := contDiff_const
  refine ContDiff.prodMk (contDiff_pi.2 fun o => ?_) (contDiff_pi.2 fun a => ?_)
  · cases o with
    | none =>
      exact ContDiff.mul (by fun_prop) (contDiff_const.mul (ContDiff.sum fun a _ =>
        (M.contDiff_J' t hf h0 _).mul (by fun_prop)))
    | some i => exact M.contDiff_grad' t hf h0 i
  · exact ContDiff.mul (by fun_prop) (contDiff_const.mul (M.contDiff_J' t hf h0 _))

theorem contDiff_limSys_zero (a₀ t : ℝ) : ContDiff ℝ ∞ (M.limSys p q a₀ 0 t) := by
  have := ContDiff.comp
    (g := fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.limSys p q a₀ Q.1 t Q.2)
    (f := fun P => ((0 : ℝ), P)) (M.contDiff_limSys p q t a₀) (contDiff_const.prodMk contDiff_id)
  exact this

theorem shift_zero (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (Z : Fin d₂ → ℝ) (hn : M.n ≠ 0) :
    M.shift p q t x 0 Z = 0 := by
  funext a; simp [shift, zero_pow hn]

theorem rotOld_zero (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (Z : Fin d₂ → ℝ) (hn : M.n ≠ 0) :
    M.rotOld p q t x 0 Z = M.grad t x 0 := by
  funext i
  rcases i with k | ⟨k, a⟩ | a | y <;> simp [rotOld, M.shift_zero p q t x Z hn, zero_pow hn]

/-- The vertical weights `(n p, q)` of the limit for `n > 2`. -/
noncomputable def g11 : Option (Fin d₂) → ℝ
  | none => M.n * p
  | some _ => q

theorem card_E : finrank ℝ ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =
    Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, add_assoc]

/-- **§6.5, `n > 2`, the rotated model**: `(11-lift)` of the old model (`m` neurons, column
coefficient `D₀ = M.d`) gives full rank of the rotated model with `m + 1` neurons, for
`p, q ≠ 0`. -/
theorem rotFull_of_R11lift (hn : 2 < M.n) (hp : p ≠ 0) (hq : q ≠ 0) (h : M.R11lift) :
    ∃ P, lieDim (M.rotSys p q) P = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
  obtain ⟨P₀, hP₀⟩ := h
  have hn0 : M.n ≠ 0 := by omega
  have hg : ∀ o, M.g11 p q o ≠ 0 := by
    intro o; cases o <;> simp [g11, hp, hq, hn0]
  have hrel : ∀ t P, prodDiag (M.g11 p q) hg (M.sys11 t P) =
      M.limSys p q 1 0 t (prodDiag (M.g11 p q) hg P + 0) := by
    intro t P
    have hs : ∀ P', M.sv 1 0 P' = 1 := by
      intro P'; simp [sv, zero_pow (show M.n - 2 ≠ 0 by omega)]
    have hz : ∀ P', M.zv 0 P' = 0 := by
      intro P'; funext a; simp [zv, zero_pow hn0]
    simp only [limSys, hs, hz, mul_one, add_zero, M.rotOld_zero p q _ _ _ hn0,
      M.shift_zero p q _ _ _ hn0, prodDiag_apply, sys11]
    refine Prod.ext rfl ?_
    funext o
    cases o with
    | none =>
      simp only [T11, g11, JL, Lv, one_pow, mul_one, Pi.zero_apply, mul_zero, add_zero,
        Finset.mul_sum, M.shift_zero p q t P.1 0 hn0]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    | some a => simp [T11, g11]; ring
  have h1 : lieDim (M.limSys p q 1 0) (prodDiag (M.g11 p q) hg P₀ + 0) =
      Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
    rw [lieDim_eq_of_equiv (B := M.sys11) (B' := M.limSys p q 1 0)
      (prodDiag (M.g11 p q) hg) 0 (M.contDiff_sys11) (M.contDiff_limSys_zero p q 1) hrel P₀,
      lieDim_sys11, hP₀]
  have hW : ∀ t, ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.limSys p q 1 Q.1 t Q.2 := fun t => M.contDiff_limSys p q t 1
  have hrel' : ∀ ε, ε ≠ 0 → ∀ t P, prodDiag (M.wt ε) (M.wt_ne ε) (M.limSys p q 1 ε t P) =
      M.rotSys p q t (prodDiag (M.wt ε) (M.wt_ne ε) P + cv (m := m) (d₂ := d₂) (Y := Y) 1 ε) :=
    fun ε hε t P => M.limSys_rel p q (by omega) 1 ε hε t P
  obtain ⟨ε, -, hε⟩ := LiftTL.exists_ne_le_lieDim_of_limit (W := fun ε => M.limSys p q 1 ε)
    (X := M.rotSys p q) (π := fun ε => prodDiag (M.wt ε) (M.wt_ne ε))
    (c := fun ε => cv (m := m) (d₂ := d₂) (Y := Y) 1 ε) hW (M.contDiff_rotSys p q) hrel'
    (prodDiag (M.g11 p q) hg P₀ + 0)
  rw [h1] at hε
  refine ⟨_, le_antisymm ?_ hε⟩
  rw [← card_E (m := m) (d₂ := d₂) (Y := Y)]
  exact Submodule.finrank_le _

/-- The change of coordinates `(X, z) ↦ (X ∘ some, (X none, q z))` from the space of
`Σ_e` to `ℝ^{Ix} × ℝ^{Option}`. -/
noncomputable def pi12 (hq : q ≠ 0) :
    ((Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ)) ≃L[ℝ]
      ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun P => (fun i => P.1 (some i), fun o => match o with
        | none => P.1 none
        | some a => q * P.2 a)
      invFun := fun P => (fun o => match o with
        | none => P.2 none
        | some i => P.1 i, fun a => q⁻¹ * P.2 (some a))
      map_add' := fun P P' => by
        refine Prod.ext rfl ?_; funext o; cases o <;> simp [mul_add]
      map_smul' := fun c P => by
        refine Prod.ext rfl ?_; funext o; cases o <;> simp; ring
      left_inv := fun P => by
        refine Prod.ext ?_ ?_
        · funext o; cases o <;> rfl
        · funext a; simp [hq]
      right_inv := fun P => by
        refine Prod.ext rfl ?_
        funext o; cases o <;> simp [hq] }

/-- **§6.5, `n = 2`, the rotated model**: `(12-lift)[0]` of the old model gives full rank of
the rotated model, for `p = c / D₀` and `q ≠ 0`. -/
theorem rotFull_of_R12lift (hn : M.n = 2) (hp : p = M.c / M.d) (hq : q ≠ 0)
    (h : M.R12lift 0) :
    ∃ P, lieDim (M.rotSys p q) P = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
  obtain ⟨X₀, z₀, -, hP₀⟩ := h
  have hn0 : M.n ≠ 0 := by omega
  have hrel : ∀ t P, (pi12 (m := m) (d₂ := d₂) (Y := Y) q hq) (M.sys12 0 t P) =
      M.limSys p q 0 0 t ((pi12 (m := m) (d₂ := d₂) (Y := Y) q hq) P + 0) := by
    intro t P
    have hs : ∀ P', M.sv 0 0 P' = P'.2 none := by
      intro P'; simp [sv, hn]
    have hz : ∀ P', M.zv 0 P' = 0 := by
      intro P'; funext a; simp [zv, zero_pow hn0]
    simp only [limSys, hs, hz, zero_mul, M.rotOld_zero p q _ _ _ hn0,
      M.shift_zero p q _ _ _ hn0]
    refine Prod.ext ?_ ?_
    · funext i
      simp [pi12, sys12, base12, Function.comp_def]
    · funext o
      cases o with
      | none =>
        simp only [pi12, sys12, base12, JL, Lv, hn, LinearEquiv.coe_toContinuousLinearEquiv',
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          add_zero, Pi.zero_apply, mul_zero, Finset.mul_sum, hp]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Function.comp_def, M.shift_zero _ _ _ _ _ hn0]
        ring
      | some a =>
        simp [pi12, sys12, hn, Function.comp_def]
        ring
  have h1 : lieDim (M.limSys p q 0 0) ((pi12 (m := m) (d₂ := d₂) (Y := Y) q hq) (X₀, z₀) + 0) =
      Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1 := by
    rw [lieDim_eq_of_equiv (B := M.sys12 0) (B' := M.limSys p q 0 0)
      (pi12 (m := m) (d₂ := d₂) (Y := Y) q hq) 0 (M.contDiff_sys12 0)
      (M.contDiff_limSys_zero p q 0) hrel,
      lieDim_sys12, hP₀]
    omega
  have hW : ∀ t, ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.limSys p q 0 Q.1 t Q.2 := fun t => M.contDiff_limSys p q t 0
  have hrel' : ∀ ε, ε ≠ 0 → ∀ t P, prodDiag (M.wt ε) (M.wt_ne ε) (M.limSys p q 0 ε t P) =
      M.rotSys p q t (prodDiag (M.wt ε) (M.wt_ne ε) P + cv (m := m) (d₂ := d₂) (Y := Y) 0 ε) :=
    fun ε hε t P => M.limSys_rel p q (by omega) 0 ε hε t P
  obtain ⟨ε, -, hε⟩ := LiftTL.exists_ne_le_lieDim_of_limit (W := fun ε => M.limSys p q 0 ε)
    (X := M.rotSys p q) (π := fun ε => prodDiag (M.wt ε) (M.wt_ne ε))
    (c := fun ε => cv (m := m) (d₂ := d₂) (Y := Y) 0 ε) hW (M.contDiff_rotSys p q) hrel'
    ((pi12 (m := m) (d₂ := d₂) (Y := Y) q hq) (X₀, z₀) + 0)
  rw [h1] at hε
  refine ⟨_, le_antisymm ?_ hε⟩
  rw [← card_E (m := m) (d₂ := d₂) (Y := Y)]
  exact Submodule.finrank_le _

end limit

end ColModel

end Model

end Heavy

end ConservationLaws
