/-
The chain `(1, 1, …, 1)` with biases and the activation `c z^r`.
Paper: proof of Theorem `app-m-thm:ext` (ii), paragraph "The narrow network"
(sections/appendix/e-monomial-proof.tex).

The network is the graph `CG h = layered (1, …, 1) True` (`h ≥ 1` layers, every neuron of the
layers `1, …, h` carries a bias, the output included), with the activation
`sig cc s = fun z => cc * z ^ (s + 2)` (`r = s + 2`). It has `2h` parameters `w_ℓ`, `β_ℓ` and
`h - 1` hidden neurons.

* `θstar h`: the parameter `θ_*` (all weights `1`, all biases `0`).
* `Cc`, `Gc`: the constants `C_ℓ`, `G_ℓ` of the paper.
* `act_star`, `pre_star`, `back_star`: the forward and the backward pass at `θ_*`.
* `X`, `Xc`: the fields `X_x` and their coefficient fields (coefficients of the powers of `x`).
* `chain_span`, `finrank_lieEval_Xc`, `lieRank_star`: the analog of Proposition
  `app-m-prop:narrow` with words of length one.
-/
import ConservationLaws.Narrow
import ConservationLaws.SubNetwork
import ConservationLaws.PropertyH

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module VectorField

namespace ChainBias

/-! ### The graph -/

/-- The widths `(1, 1, …, 1)`. -/
def cd (h : ℕ) : Fin (h + 1) → ℕ := fun _ => 1

theorem cd_pos (h : ℕ) (ℓ : Fin (h + 1)) : 0 < cd h ℓ := Nat.one_pos

/-- The vertices of the chain. -/
abbrev CV (h : ℕ) : Type := LayeredVertex (cd h)

/-- The chain `(1, 1, …, 1)` with biases, as a graph. -/
abbrev CG (h : ℕ) : Graph (CV h) := layered (cd h) True

/-- The parameter space of the chain. -/
abbrev CP (h : ℕ) : Type := (CG h).Param

/-- The activation `c z^r`, `r = s + 2`. -/
abbrev sig (cc : ℝ) (s : ℕ) : ℝ → ℝ := fun z => cc * z ^ (s + 2)

variable {h : ℕ}

theorem cv_ext {a b : CV h} (h1 : a.1.val = b.1.val) : a = b := by
  obtain ⟨ℓ, k⟩ := a
  obtain ⟨ℓ', k'⟩ := b
  simp only at h1
  have : ℓ = ℓ' := Fin.ext h1
  subst this
  have hk : k.val < 1 := k.isLt
  have hk' : k'.val < 1 := k'.isLt
  have : k = k' := Fin.ext (by omega)
  subst this
  rfl

variable (h) in
/-- The vertex of the layer `ℓ`. -/
def cv (ℓ : ℕ) : CV h :=
  if hℓ : ℓ ≤ h then ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ⟨0, Nat.one_pos⟩⟩ else ⟨0, ⟨0, Nat.one_pos⟩⟩

theorem cv_fst {ℓ : ℕ} (hℓ : ℓ ≤ h) : (cv h ℓ).1.val = ℓ := by
  simp [cv, hℓ]

theorem le_h (v : CV h) : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt

theorem eq_cv (v : CV h) : v = cv h v.1.val := cv_ext (cv_fst (le_h v)).symm

theorem adj_iff {a v : CV h} : (CG h).adj a v ↔ a.1.val + 1 = v.1.val := Iff.rfl

theorem biased_iff (v : CV h) : (CG h).biased v ↔ 0 < v.1.val := by
  constructor
  · rintro ⟨-, a, ha⟩
    omega
  · intro hv
    refine ⟨trivial, cv h (v.1.val - 1), ?_⟩
    rw [cv_fst (by have := le_h v; omega)]
    omega

variable (h) in
/-- The output vertex. -/
def outV : CV h := cv h h

theorem outV_fst : (outV h).1.val = h := cv_fst le_rfl

theorem eq_outV {v : CV h} (hv : v.1.val = h) : v = outV h := cv_ext (hv.trans outV_fst.symm)

/-- The output of the chain. -/
def outO (hh : 0 < h) : (CG h).Output :=
  ⟨outV h, (layered.isOutput_iff (cd_pos h) hh _).mpr outV_fst⟩

@[simp] theorem outO_val (hh : 0 < h) : (outO hh : CV h) = outV h := rfl

variable (h) in
/-- The input `x`. -/
def inp (x : ℝ) : (CG h).Input → ℝ := fun _ => x

/-! ### The forward and the backward pass, in general -/

section passes

variable (σ : ℝ → ℝ) (θ : CP h) (x : (CG h).Input → ℝ)

theorem act_input (t : ℝ) {v : CV h} (hv : v.1.val = 0) : (CG h).act σ θ (inp h t) v = t := by
  rw [layered.act_layer_zero (cd_pos h) _ θ _ v hv]
  rfl

theorem act_pos {v : CV h} (hv : 0 < v.1.val) :
    (CG h).act σ θ x v = σ ((CG h).pre σ θ x v) :=
  layered.act_layer_pos (cd_pos h) _ θ x v hv

/-- The forward recursion of the chain: `u^ℓ = w_ℓ a^{ℓ-1} + β_ℓ`. -/
theorem pre_eq_prev {v : CV h} (hv : 0 < v.1.val) :
    (CG h).pre σ θ x v
      = Graph.weight θ (cv h (v.1.val - 1)) v * (CG h).act σ θ x (cv h (v.1.val - 1))
        + Graph.bias θ v := by
  rw [Graph.pre_eq]
  congr 1
  refine Finset.sum_eq_single _ (fun a _ ha => ?_) (fun hb' => absurd (Finset.mem_univ _) hb')
  rw [Graph.weight_of_not_adj θ, zero_mul]
  intro hadj
  have hadj' : a.1.val + 1 = v.1.val := hadj
  refine ha (cv_ext ?_)
  rw [cv_fst (by have := le_h v; omega)]
  omega

/-- The backward recursion of the chain: `g^ℓ = σ'(u^ℓ) w_{ℓ+1} g^{ℓ+1}`. -/
theorem back_eq_next {v : CV h} (hv : v.1.val < h) :
    (CG h).back σ θ x (outV h) v
      = deriv σ ((CG h).pre σ θ x v)
        * (Graph.weight θ v (cv h (v.1.val + 1))
          * (CG h).back σ θ x (outV h) (cv h (v.1.val + 1))) := by
  have hne : v ≠ outV h := fun e => by
    have := congrArg (fun w : CV h => w.1.val) e
    simp only [outV_fst] at this
    omega
  rw [Graph.back_eq _ θ x hne]
  congr 1
  refine Finset.sum_eq_single _ (fun t _ ht => ?_) (fun hb' => absurd (Finset.mem_univ _) hb')
  rw [Graph.weight_of_not_adj θ, zero_mul]
  intro hadj
  have hadj' : v.1.val + 1 = t.1.val := hadj
  refine ht (cv_ext ?_)
  rw [cv_fst (by omega)]
  omega

end passes

theorem deriv_sig (cc : ℝ) (s : ℕ) (u : ℝ) :
    deriv (sig cc s) u = cc * (((s : ℝ) + 2) * u ^ (s + 1)) := by
  have h := ((hasDerivAt_pow (s + 2) u).const_mul cc).deriv
  have e : s + 2 - 1 = s + 1 := by omega
  rw [e] at h
  rw [show sig cc s = fun z => cc * z ^ (s + 2) from rfl, h]
  push_cast
  ring

theorem differentiable_sig (cc : ℝ) (s : ℕ) : Differentiable ℝ (sig cc s) := by
  unfold sig; fun_prop

theorem analytic_sig (cc : ℝ) (s : ℕ) : AnalyticOnNhd ℝ (sig cc s) Set.univ :=
  fun z _ => (analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ)).pow (s + 2)) :
    AnalyticAt ℝ (fun z : ℝ => cc * z ^ (s + 2)) z)

/-! ### The parameter `θ_*` and the constants `C_ℓ`, `G_ℓ` -/

variable (h) in
/-- **The parameter `θ_*`**: all weights `1`, all biases `0`. -/
noncomputable def θstar : CP h := Graph.paramOf (fun _ _ => 1) (fun _ => 0)

theorem weight_star (a v : CV h) :
    Graph.weight (θstar h) a v = if a.1.val + 1 = v.1.val then 1 else 0 := by
  rw [θstar, Graph.weight_paramOf]
  by_cases hadj : a.1.val + 1 = v.1.val
  · have : (CG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]
  · have : ¬ (CG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]

theorem bias_star (v : CV h) : Graph.bias (θstar h) v = 0 := by
  rw [θstar, Graph.bias_paramOf]
  simp

/-- The constants `C_{n+1}`: `C_1 = 1`, `C_{ℓ+1} = c C_ℓ^r`. -/
noncomputable def Ca (cc : ℝ) (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => cc * Ca cc s n ^ (s + 2)

/-- **The constant `C_ℓ`** of the paper, `ℓ ≥ 1`: `u^ℓ = C_ℓ x^{p_ℓ}` at `θ_*`. -/
noncomputable def Cc (cc : ℝ) (s : ℕ) (ℓ : ℕ) : ℝ := Ca cc s (ℓ - 1)

theorem Cc_one (cc : ℝ) (s : ℕ) : Cc cc s 1 = 1 := rfl

theorem Cc_succ (cc : ℝ) (s : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Cc cc s (ℓ + 1) = cc * Cc cc s ℓ ^ (s + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rfl

theorem Ca_ne_zero {cc : ℝ} (hcc : cc ≠ 0) (s : ℕ) (n : ℕ) : Ca cc s n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero hcc (pow_ne_zero _ ih)

theorem Cc_ne_zero {cc : ℝ} (hcc : cc ≠ 0) (s : ℕ) (ℓ : ℕ) : Cc cc s ℓ ≠ 0 :=
  Ca_ne_zero hcc s _

/-- The constants `G_{h-m}`. -/
noncomputable def Gd (cc : ℝ) (s : ℕ) (h : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ((s : ℝ) + 2) * cc * Cc cc s (h - (m + 1)) ^ (s + 1) * Gd cc s h m

/-- **The constant `G_ℓ`** of the paper: `G_h = 1`, `G_ℓ = r c C_ℓ^{r-1} G_{ℓ+1}`;
`g^ℓ = G_ℓ x^{N - p_ℓ}` at `θ_*`. -/
noncomputable def Gc (cc : ℝ) (s : ℕ) (h : ℕ) (ℓ : ℕ) : ℝ := Gd cc s h (h - ℓ)

theorem Gc_last (cc : ℝ) (s : ℕ) (h : ℕ) : Gc cc s h h = 1 := by
  simp [Gc, Gd]

theorem Gc_step (cc : ℝ) (s : ℕ) {h ℓ : ℕ} (hℓ : ℓ < h) :
    Gc cc s h ℓ = ((s : ℝ) + 2) * cc * Cc cc s ℓ ^ (s + 1) * Gc cc s h (ℓ + 1) := by
  have e : h - ℓ = (h - (ℓ + 1)) + 1 := by omega
  have e' : h - ((h - (ℓ + 1)) + 1) = ℓ := by omega
  rw [Gc, e, Gd, e']
  rfl

theorem Gd_ne_zero {cc : ℝ} (hcc : cc ≠ 0) (s h : ℕ) (m : ℕ) : Gd cc s h m ≠ 0 := by
  induction m with
  | zero => exact one_ne_zero
  | succ m ih =>
    have hs : ((s : ℝ) + 2) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hcc) (pow_ne_zero _ (Cc_ne_zero hcc s _))) ih

theorem Gc_ne_zero {cc : ℝ} (hcc : cc ≠ 0) (s h : ℕ) (ℓ : ℕ) : Gc cc s h ℓ ≠ 0 :=
  Gd_ne_zero hcc s h _

section star

variable (cc : ℝ) (s : ℕ)

/-- **The forward pass at `θ_*`**: `a^ℓ = C_{ℓ+1} x^{p_{ℓ+1}}` with `p_{ℓ+1} = r^ℓ`, for
`0 ≤ ℓ ≤ h` (`a^0 = x`). -/
theorem act_star (x : ℝ) (v : CV h) :
    (CG h).act (sig cc s) (θstar h) (inp h x) v
      = Cc cc s (v.1.val + 1) * x ^ ((s + 2) ^ v.1.val) := by
  suffices H : ∀ n, ∀ v : CV h, v.1.val = n →
      (CG h).act (sig cc s) (θstar h) (inp h x) v = Ca cc s n * x ^ ((s + 2) ^ n) by
    simpa [Cc] using H v.1.val v rfl
  intro n
  induction n with
  | zero =>
    intro v hv0
    rw [act_input _ _ x hv0]
    simp [Ca]
  | succ n ih =>
    intro v hvn
    have hle := le_h v
    rw [act_pos _ _ _ (by omega), pre_eq_prev _ _ _ (by omega), weight_star, bias_star,
      cv_fst (by omega), ih _ (by rw [cv_fst (by omega)]; omega)]
    have : v.1.val - 1 + 1 = v.1.val := by omega
    simp only [this, ↓reduceIte, one_mul, add_zero]
    show cc * (Ca cc s n * x ^ (s + 2) ^ n) ^ (s + 2) = cc * Ca cc s n ^ (s + 2) * _
    rw [mul_pow, ← pow_mul, pow_succ]
    ring

/-- **The forward pass at `θ_*`**: `u^ℓ = C_ℓ x^{p_ℓ}` with `p_ℓ = r^{ℓ-1}`, for
`1 ≤ ℓ ≤ h`. -/
theorem pre_star (x : ℝ) (v : CV h) (hv0 : 0 < v.1.val) :
    (CG h).pre (sig cc s) (θstar h) (inp h x) v
      = Cc cc s v.1.val * x ^ ((s + 2) ^ (v.1.val - 1)) := by
  have hle := le_h v
  rw [pre_eq_prev _ _ _ hv0, weight_star, bias_star, act_star, cv_fst (by omega)]
  have : v.1.val - 1 + 1 = v.1.val := by omega
  simp only [this, ↓reduceIte, one_mul, add_zero]

/-- **The backward pass at `θ_*`**: `g^ℓ = G_ℓ x^{N - p_ℓ}` for `1 ≤ ℓ ≤ h`, where
`N = r^{h-1}`, `p_ℓ = r^{ℓ-1}`. -/
theorem back_star (x : ℝ) (v : CV h) (hv0 : 0 < v.1.val) :
    (CG h).back (sig cc s) (θstar h) (inp h x) (outV h) v
      = Gc cc s h v.1.val * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ (v.1.val - 1)) := by
  suffices H : ∀ m, ∀ v : CV h, v.1.val + m = h → 0 < v.1.val →
      (CG h).back (sig cc s) (θstar h) (inp h x) (outV h) v
        = Gc cc s h v.1.val * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ (v.1.val - 1)) by
    exact H (h - v.1.val) v (by have := le_h v; omega) hv0
  intro m
  induction m with
  | zero =>
    intro v hvm hv0
    have hv : v.1.val = h := by omega
    obtain rfl := eq_outV hv
    rw [Graph.back_self, outV_fst, Gc_last]
    simp
  | succ m ih =>
    intro v hvm hv0
    have hlt : v.1.val < h := by omega
    have hf : (cv h (v.1.val + 1)).1.val = v.1.val + 1 := cv_fst (by omega)
    rw [back_eq_next _ _ _ hlt, deriv_sig, pre_star cc s x v hv0, weight_star, hf,
      ih _ (by rw [hf]; omega) (by rw [hf]; omega), hf, Gc_step cc s hlt]
    simp only [↓reduceIte, one_mul, Nat.add_sub_cancel]
    set p := (s + 2) ^ (v.1.val - 1) with hp
    have hq : (s + 2) ^ v.1.val = p * (s + 2) := by
      rw [hp, ← pow_succ]; congr 1; omega
    have hle : (s + 2) ^ v.1.val ≤ (s + 2) ^ (h - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e : x ^ (p * (s + 1)) * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ v.1.val)
        = x ^ ((s + 2) ^ (h - 1) - p) := by
      rw [← pow_add]
      congr 1
      have : p * (s + 2) = p * (s + 1) + p := by ring
      omega
    rw [← e, mul_pow, ← pow_mul]
    ring

end star

/-! ### The fields `X_x` and the coefficient fields -/

section fields

variable (cc : ℝ) (s : ℕ)

/-- The vector field `X_x(θ) = ∇_θ f_θ(x)` of the chain. -/
noncomputable def X (hh : 0 < h) (x : ℝ) : CP h → CP h :=
  fun θ => ((CG h).family (sig cc s) ∅).field θ (inp h x) (outO hh)

theorem contDiff_X (hh : 0 < h) (x : ℝ) : ContDiff ℝ ∞ (X cc s hh x) :=
  (CG h).contDiff_field (analytic_sig cc s) (inp h x) (outO hh)

/-- The entry of `X_x(θ)` at the weight from `a` to `v` is `g_v a_a`. -/
theorem weight_X (hh : 0 < h) (x : ℝ) (θ : CP h) (a v : CV h) :
    Graph.weight (X cc s hh x θ) a v
      = if a.1.val + 1 = v.1.val then
          (CG h).back (sig cc s) θ (inp h x) (outV h) v * (CG h).act (sig cc s) θ (inp h x) a
        else 0 := by
  rw [X, Graph.weight_field (differentiable_sig cc s)]
  by_cases hadj : a.1.val + 1 = v.1.val
  · have : (CG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte, outO_val]
  · have : ¬ (CG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]

/-- The entry of `X_x(θ)` at the bias of `v` is `g_v`. -/
theorem bias_X (hh : 0 < h) (x : ℝ) (θ : CP h) {v : CV h} (hv : 0 < v.1.val) :
    Graph.bias (X cc s hh x θ) v = (CG h).back (sig cc s) θ (inp h x) (outV h) v := by
  rw [X, Graph.bias_field (differentiable_sig cc s)]
  simp only [(biased_iff v).mpr hv, ↓reduceIte, outO_val]

/-- The entry of `X_x(θ_*)` at `w_ℓ` is `G_ℓ C_ℓ x^N`. -/
theorem weight_X_star (hh : 0 < h) (x : ℝ) {a v : CV h} (hadj : a.1.val + 1 = v.1.val) :
    Graph.weight (X cc s hh x (θstar h)) a v
      = Gc cc s h v.1.val * Cc cc s v.1.val * x ^ ((s + 2) ^ (h - 1)) := by
  have hle := le_h v
  rw [weight_X]
  simp only [hadj, ↓reduceIte]
  rw [back_star cc s x v (by omega), act_star, hadj]
  have ha : a.1.val = v.1.val - 1 := by omega
  have hp : (s + 2) ^ (v.1.val - 1) ≤ (s + 2) ^ (h - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have e : x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ (v.1.val - 1)) * x ^ ((s + 2) ^ (v.1.val - 1))
      = x ^ ((s + 2) ^ (h - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [ha, ← e]
  ring

/-- The entry of `X_x(θ_*)` at `β_ℓ` is `G_ℓ x^{N - p_ℓ}`. -/
theorem bias_X_star (hh : 0 < h) (x : ℝ) {v : CV h} (hv : 0 < v.1.val) :
    Graph.bias (X cc s hh x (θstar h)) v
      = Gc cc s h v.1.val * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ (v.1.val - 1)) := by
  rw [bias_X cc s hh x _ hv, back_star cc s x v hv]

/-- **The coefficient fields** `X^{(0)}, …, X^{(N)}` of the chain, `N = r^{h-1}`: `X^{(k)}` is
the coefficient of `x^k` in `X_x`. -/
noncomputable def Xc (hh : 0 < h) : Fin ((s + 2) ^ (h - 1) + 1) → CP h → CP h :=
  coeffField (X cc s hh) ((s + 2) ^ (h - 1))

theorem contDiff_Xc (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    ContDiff ℝ ∞ (Xc cc s hh k) :=
  contDiff_coeffField (contDiff_X cc s hh) _ k

theorem weight_Xc (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) (θ : CP h) (a v : CV h) :
    Graph.weight (Xc cc s hh k θ) a v
      = interp ((s + 2) ^ (h - 1)) (fun x => Graph.weight (X cc s hh x θ) a v) k := by
  have h1 : Xc cc s hh k θ = interp ((s + 2) ^ (h - 1)) (fun x => X cc s hh x θ) k := by
    rw [Xc, coeffField, interp_apply]
  have h2 := map_interp ((Graph.weightL (G := CG h) a v : CP h →L[ℝ] ℝ) : CP h →ₗ[ℝ] ℝ)
    ((s + 2) ^ (h - 1)) (fun x => X cc s hh x θ) k
  simp only [ContinuousLinearMap.coe_coe, Graph.weightL_apply] at h2
  rw [h1, h2]

theorem bias_Xc (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) (θ : CP h) (v : CV h) :
    Graph.bias (Xc cc s hh k θ) v
      = interp ((s + 2) ^ (h - 1)) (fun x => Graph.bias (X cc s hh x θ) v) k := by
  have h1 : Xc cc s hh k θ = interp ((s + 2) ^ (h - 1)) (fun x => X cc s hh x θ) k := by
    rw [Xc, coeffField, interp_apply]
  have h2 := map_interp ((Graph.biasL (G := CG h) v : CP h →L[ℝ] ℝ) : CP h →ₗ[ℝ] ℝ)
    ((s + 2) ^ (h - 1)) (fun x => X cc s hh x θ) k
  simp only [ContinuousLinearMap.coe_coe, Graph.biasL_apply] at h2
  rw [h1, h2]

/-- The entry of `X^{(k)}(θ_*)` at `w_ℓ` is `G_ℓ C_ℓ` for `k = N` and `0` otherwise. -/
theorem weight_Xc_star (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) {a v : CV h}
    (hadj : a.1.val + 1 = v.1.val) :
    Graph.weight (Xc cc s hh k (θstar h)) a v
      = if (k : ℕ) = (s + 2) ^ (h - 1) then Gc cc s h v.1.val * Cc cc s v.1.val else 0 := by
  rw [weight_Xc]
  simp only [weight_X_star cc s hh _ hadj]
  exact interp_monomial le_rfl _ k

/-- The entry of `X^{(k)}(θ_*)` at `β_ℓ` is `G_ℓ` for `k = N - p_ℓ` and `0` otherwise. -/
theorem bias_Xc_star (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) {v : CV h}
    (hv : 0 < v.1.val) :
    Graph.bias (Xc cc s hh k (θstar h)) v
      = if (k : ℕ) = (s + 2) ^ (h - 1) - (s + 2) ^ (v.1.val - 1) then Gc cc s h v.1.val
        else 0 := by
  rw [bias_Xc]
  simp only [bias_X_star cc s hh _ hv]
  exact interp_monomial (Nat.sub_le _ _) _ k

end fields

/-! ### The numbers `D` and `S` -/

/-- The chain has `D = 2h` parameters. -/
theorem finrank_param : finrank ℝ (CP h) = 2 * h := by
  have he : Fintype.card (CG h).Edge = Fintype.card (Fin h) := by
    refine Fintype.card_congr
      { toFun := fun e => ⟨e.1.1.1.val, by
          have h1 : e.1.1.1.val + 1 = e.1.2.1.val := e.2
          have := le_h e.1.2
          omega⟩
        invFun := fun i => ⟨(cv h i.val, cv h (i.val + 1)), by
          show (cv h i.val).1.val + 1 = (cv h (i.val + 1)).1.val
          have := i.isLt
          rw [cv_fst (by omega), cv_fst (by omega)]⟩
        left_inv := fun e => by
          have h1 : e.1.1.1.val + 1 = e.1.2.1.val := e.2
          have h2 := le_h e.1.2
          refine Subtype.ext (Prod.ext (cv_ext ?_) (cv_ext ?_))
          · exact cv_fst (by omega)
          · show (cv h (e.1.1.1.val + 1)).1.val = e.1.2.1.val
            rw [cv_fst (by omega)]; exact h1
        right_inv := fun i => by
          have := i.isLt
          exact Fin.ext (cv_fst (by omega)) }
  have hb : Fintype.card (CG h).Bias = Fintype.card (Fin h) := by
    refine Fintype.card_congr
      { toFun := fun v => ⟨v.1.1.val - 1, by
          have h1 := (biased_iff v.1).mp v.2
          have := le_h v.1
          omega⟩
        invFun := fun i => ⟨cv h (i.val + 1), by
          have := i.isLt
          rw [biased_iff, cv_fst (by omega)]
          omega⟩
        left_inv := fun v => by
          have h1 := (biased_iff v.1).mp v.2
          have h2 := le_h v.1
          refine Subtype.ext (cv_ext ?_)
          show (cv h (v.1.1.val - 1 + 1)).1.val = v.1.1.val
          rw [cv_fst (by omega)]; omega
        right_inv := fun i => by
          have := i.isLt
          refine Fin.ext ?_
          show (cv h (i.val + 1)).1.val - 1 = i.val
          rw [cv_fst (by omega)]; omega }
  rw [Graph.finrank_param, he, hb, Fintype.card_fin]
  omega

/-- The chain has `S = h - 1` hidden neurons. -/
theorem card_hidden : Fintype.card (CG h).Hidden = h - 1 := by
  rw [layered.card_hidden (cd_pos h)]
  have e := Fin.sum_univ_eq_sum_range (fun i => if 0 < i ∧ i < h then 1 else 0) (h + 1)
  have e' : ∑ ℓ : Fin (h + 1), (if 0 < ℓ.val ∧ ℓ.val < h then cd h ℓ else 0)
      = ∑ i ∈ range (h + 1), if 0 < i ∧ i < h then 1 else 0 := e
  rw [e', Finset.sum_boole]
  have hf : (range (h + 1)).filter (fun i => 0 < i ∧ i < h) = Finset.Ioo 0 h := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    omega
  rw [hf, Nat.card_Ioo]
  simp

/-- **`K(θ) ≤ D - S = h + 1`** for the chain with biases, at every parameter. -/
theorem lieRank_le (cc : ℝ) (s : ℕ) (hh : 1 ≤ h) (θ : CP h) :
    ((CG h).family (sig cc s) ∅).lieRank θ ≤ h + 1 := by
  have hH : PropertyH (sig cc s) 1 0 ((s + 2 : ℕ) : ℝ) := by
    have := propertyH_pow cc 0 (n := s + 2) (by omega)
    simpa [sig] using this
  have h1 := Graph.lieRank_add_card_hidden_le (G := CG h) (analytic_sig cc s) hH (Or.inr rfl) θ
  rw [finrank_param, card_hidden] at h1
  omega

/-! ### The `h + 1` distinguished entries -/

section entries

variable (cc : ℝ) (s : ℕ)

variable (h) in
/-- The `h + 1` distinguished entries of a vector of the parameter space: `w_1` and
`β_1, …, β_h`. -/
noncomputable def L : CP h →ₗ[ℝ] (Fin (h + 1) → ℝ) :=
  LinearMap.pi fun τ =>
    if τ.val = 0 then
      ((Graph.weightL (G := CG h) (cv h 0) (cv h 1) : CP h →L[ℝ] ℝ) : CP h →ₗ[ℝ] ℝ)
    else ((Graph.biasL (G := CG h) (cv h τ.val) : CP h →L[ℝ] ℝ) : CP h →ₗ[ℝ] ℝ)

theorem L_apply (ξ : CP h) (τ : Fin (h + 1)) :
    L h ξ τ = if τ.val = 0 then Graph.weight ξ (cv h 0) (cv h 1)
      else Graph.bias ξ (cv h τ.val) := by
  by_cases h0 : τ.val = 0
  · have : τ = 0 := Fin.ext h0
    simp [L, this]
  · have : τ ≠ 0 := fun e => h0 (by rw [e]; rfl)
    simp [L, this, h0]

variable (h) in
/-- The power of `x` at the distinguished entry `τ`: `N` at `w_1`, `N - p_ℓ` at `β_ℓ`. -/
def mexp (τ : Fin (h + 1)) : ℕ :=
  if τ.val = 0 then (s + 2) ^ (h - 1) else (s + 2) ^ (h - 1) - (s + 2) ^ (τ.val - 1)

variable (h) in
/-- The coefficient at the distinguished entry `τ`. -/
noncomputable def mcoef (τ : Fin (h + 1)) : ℝ :=
  if τ.val = 0 then Gc cc s h 1 * Cc cc s 1 else Gc cc s h τ.val

theorem mcoef_ne_zero {cc : ℝ} (hcc : cc ≠ 0) (τ : Fin (h + 1)) : mcoef h cc s τ ≠ 0 := by
  unfold mcoef
  split_ifs
  · exact mul_ne_zero (Gc_ne_zero hcc s h _) (Cc_ne_zero hcc s _)
  · exact Gc_ne_zero hcc s h _

theorem mexp_le (τ : Fin (h + 1)) : mexp h s τ ≤ (s + 2) ^ (h - 1) := by
  unfold mexp
  split_ifs <;> omega

/-- The powers `N, N - p_1, …, N - p_{h-1}, 0` are pairwise different. -/
theorem mexp_inj (hh : 0 < h) (τ τ' : Fin (h + 1)) (e : mexp h s τ = mexp h s τ') : τ = τ' := by
  have hi := τ.isLt
  have hj := τ'.isLt
  have hpos : ∀ n, 0 < (s + 2) ^ n := fun n => Nat.pow_pos (by omega)
  have hle : ∀ n, n ≤ h → (s + 2) ^ (n - 1) ≤ (s + 2) ^ (h - 1) := fun n hn =>
    Nat.pow_le_pow_right (by omega) (by omega)
  have p1 := hpos (τ.val - 1)
  have p2 := hpos (τ'.val - 1)
  have p3 := hpos (h - 1)
  have l1 := hle τ.val (by omega)
  have l2 := hle τ'.val (by omega)
  have hinj : (s + 2) ^ (τ.val - 1) = (s + 2) ^ (τ'.val - 1) → τ.val - 1 = τ'.val - 1 :=
    fun e => Nat.pow_right_injective (by omega : 2 ≤ s + 2) e
  refine Fin.ext ?_
  unfold mexp at e
  split_ifs at e with h1 h2 h2
  · omega
  · omega
  · omega
  · have := hinj (by omega)
    omega

theorem L_Xc_star (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) (τ : Fin (h + 1)) :
    L h (Xc cc s hh k (θstar h)) τ = if (k : ℕ) = mexp h s τ then mcoef h cc s τ else 0 := by
  rw [L_apply]
  by_cases h0 : τ.val = 0
  · have hadj : (cv h 0).1.val + 1 = (cv h 1).1.val := by
      rw [cv_fst (by omega), cv_fst (by omega)]
    simp only [h0, ↓reduceIte, mexp, mcoef]
    rw [weight_Xc_star cc s hh k hadj, cv_fst (by omega)]
  · have hτ := τ.isLt
    have hf : (cv h τ.val).1.val = τ.val := cv_fst (by omega)
    simp only [h0, ↓reduceIte, mexp, mcoef]
    rw [bias_Xc_star cc s hh k (by rw [hf]; omega), hf]

/-- The span of the values at `θ_*` of the coefficient fields (words of length one). -/
def W1 (hh : 0 < h) : Submodule ℝ (CP h) :=
  Submodule.span ℝ {v | ∃ w : List (Fin ((s + 2) ^ (h - 1) + 1)), w ≠ [] ∧ w.length ≤ 1
    ∧ word (Xc cc s hh) w (θstar h) = v}

theorem Xc_mem_W1 (hh : 0 < h) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    Xc cc s hh k (θstar h) ∈ W1 cc s hh :=
  Submodule.subset_span ⟨[k], by simp, by simp, rfl⟩

/-- The values of the coefficient fields at `θ_*` span a space of dimension at least
`h + 1`. -/
theorem le_finrank_W1 {cc : ℝ} (hcc : cc ≠ 0) (hh : 0 < h) :
    h + 1 ≤ finrank ℝ (W1 cc s hh) := by
  have htop : (W1 cc s hh).map (L h) = ⊤ := by
    refine eq_top_iff.mpr fun f _ => ?_
    have hf : f = ∑ τ, f τ • (fun τ' : Fin (h + 1) => if τ = τ' then (1 : ℝ) else 0) := by
      funext τ'
      simp [Finset.sum_apply]
    rw [hf]
    refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
    have hk : mexp h s τ < (s + 2) ^ (h - 1) + 1 := Nat.lt_succ_of_le (mexp_le s τ)
    have e : L h (Xc cc s hh ⟨mexp h s τ, hk⟩ (θstar h))
        = mcoef h cc s τ • (fun τ' : Fin (h + 1) => if τ = τ' then (1 : ℝ) else 0) := by
      funext τ'
      rw [L_Xc_star cc s hh]
      by_cases hττ : τ = τ'
      · subst hττ
        simp
      · have hne : mexp h s τ ≠ mexp h s τ' := fun e => hττ (mexp_inj s hh τ τ' e)
        simp [hττ, hne]
    have hmem : L h (Xc cc s hh ⟨mexp h s τ, hk⟩ (θstar h)) ∈ (W1 cc s hh).map (L h) :=
      Submodule.mem_map_of_mem (Xc_mem_W1 cc s hh _)
    have : (fun τ' : Fin (h + 1) => if τ = τ' then (1 : ℝ) else 0)
        = (mcoef h cc s τ)⁻¹ • L h (Xc cc s hh ⟨mexp h s τ, hk⟩ (θstar h)) := by
      rw [e, smul_smul, inv_mul_cancel₀ (mcoef_ne_zero s hcc τ), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hmem
  have h1 : finrank ℝ ((W1 cc s hh).map (L h)) ≤ finrank ℝ (W1 cc s hh) :=
    Submodule.finrank_map_le _ _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  exact h1

end entries

/-! ### The analog of Proposition `app-m-prop:narrow` -/

section main

variable (cc : ℝ) (s : ℕ)

theorem W1_le_lieEval (hh : 0 < h) : W1 cc s hh ≤ lieEval (Xc cc s hh) (θstar h) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, -, rfl⟩
  exact (lieSpan_word _ hw).mem_lieEval _

theorem lieEval_Xc_le (hh : 0 < h) :
    lieEval (Xc cc s hh) (θstar h)
      ≤ lieEval ((CG h).family (sig cc s) ∅).gens (θstar h) := by
  refine lieEval_mono (fun k => ?_) _
  refine lieSpan_coeffField (fun x => ?_) _ k
  exact LieSpan.gen (B := ((CG h).family (sig cc s) ∅).gens) (inp h x, outO hh)

theorem finrank_gens_le (hh : 1 ≤ h) :
    finrank ℝ (lieEval ((CG h).family (sig cc s) ∅).gens (θstar h)) ≤ h + 1 := by
  have h2 := lieRank_le cc s hh (θstar h)
  rw [Family.lieRank_eq] at h2
  exact h2

variable {cc}

/-- **The chain with biases, first part** (proof of Theorem `app-m-thm:ext` (ii), "The narrow
network"): the values at `θ_*` of the coefficient fields (words of length one) span the
evaluation at `θ_*` of the Lie algebra generated by the coefficient fields. -/
theorem chain_span (hcc : cc ≠ 0) (hh : 0 < h) :
    Submodule.span ℝ {v | ∃ w : List (Fin ((s + 2) ^ (h - 1) + 1)), w ≠ [] ∧ w.length ≤ 1
        ∧ word (Xc cc s hh) w (θstar h) = v}
      = lieEval (Xc cc s hh) (θstar h) := by
  refine Submodule.eq_of_le_of_finrank_le (W1_le_lieEval cc s hh) ?_
  have h1 := Submodule.finrank_mono (lieEval_Xc_le cc s hh)
  exact (h1.trans (finrank_gens_le cc s hh)).trans (le_finrank_W1 s hcc hh)

/-- The hypothesis `ha` of `rate` with `m = 1`. -/
theorem lieEval_Xc_le_span (hcc : cc ≠ 0) (hh : 0 < h) :
    lieEval (Xc cc s hh) (θstar h)
      ≤ Submodule.span ℝ {v | ∃ w : List (Fin ((s + 2) ^ (h - 1) + 1)), w ≠ [] ∧ w.length ≤ 1
        ∧ word (Xc cc s hh) w (θstar h) = v} :=
  (chain_span s hcc hh).ge

/-- **The chain with biases, second part**: this space has the dimension `h + 1 = D - S`. -/
theorem finrank_lieEval_Xc (hcc : cc ≠ 0) (hh : 0 < h) :
    finrank ℝ (lieEval (Xc cc s hh) (θstar h)) = h + 1 := by
  have h0 := Submodule.finrank_mono (W1_le_lieEval cc s hh)
  have h1 := Submodule.finrank_mono (lieEval_Xc_le cc s hh)
  exact le_antisymm (h1.trans (finrank_gens_le cc s hh)) ((le_finrank_W1 s hcc hh).trans h0)

/-- `K(θ_*) = h + 1` for the chain with biases. -/
theorem lieRank_star (hcc : cc ≠ 0) (hh : 0 < h) :
    ((CG h).family (sig cc s) ∅).lieRank (θstar h) = h + 1 := by
  refine le_antisymm (lieRank_le cc s hh _) ?_
  have h1 := Submodule.finrank_mono (lieEval_Xc_le cc s hh)
  rw [finrank_lieEval_Xc s hcc hh] at h1
  rw [Family.lieRank_eq]
  exact h1

/-- `K(θ_*) = D - S` for the chain with biases: `D = 2h`, `S = h - 1`. -/
theorem lieRank_star_eq (hcc : cc ≠ 0) (hh : 0 < h) :
    ((CG h).family (sig cc s) ∅).lieRank (θstar h)
      = finrank ℝ (CP h) - Fintype.card (CG h).Hidden := by
  rw [lieRank_star s hcc hh, finrank_param, card_hidden]
  omega

end main

end ChainBias

end ConservationLaws
