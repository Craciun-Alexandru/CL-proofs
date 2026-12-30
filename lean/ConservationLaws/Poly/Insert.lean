/-
Lemma `pt-insert`: the leading coefficient of the defect sum, equation `pt-iso`.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, Lemma `pt-insert`
and its proof (equation `pt-iso`).

Let `σ = s` have degree `r ≥ 2`, let `p < r` be the second largest exponent with `σ_p ≠ 0`,
`e = r - p` and `Δ(z) = z σ'(z) - r σ(z)`. Consider the network `(1, d_1, …, d_{h-1}, 1)` without
biases at the real input `x`. Let `σ̂(z) = σ_r z^r` be the leading term of `σ`, and write `û_v`,
`Ŝ_v` for the pre-activation and the derivative `∑_t w_{vt} g_t` of the output with respect to
the activation of `v`, for the activation `σ̂` at the input `x = 1`.

* `Polynomial.tendsto_eval_div_pow`: if `f(x)/x^R → a` and `P` has no coefficient above `n`, then
  `P(f(x))/x^{nR} → P_n a^n`.
* `layered.tendsto_pre_div_pow`: `u_v(x)/x^{r^{ℓ-1}} → û_v` for a neuron of the layer `ℓ ≥ 1`.
* `layered.tendsto_back_div_pow`, `layered.tendsto_backSum_div_pow`: the backward pass,
  `S_v(x)/x^{r^{h-1} - r^ℓ} → Ŝ_v` for a neuron of the layer `ℓ ≤ h - 1`.
* `layered.tendsto_defect_div_pow`: the term `S_v(x) Δ(u_v(x))` of the layer `ℓ` divided by
  `x^{N_ℓ}`, `N_ℓ = r^{h-1} - e r^{ℓ-1}`, tends to `(p - r) σ_p Ŝ_v û_v^p`. In particular the
  terms of the layer `ℓ` have degree at most `N_ℓ`, and `N_ℓ` decreases strictly with `ℓ`.
* `layered.ptIso`: **equation `pt-iso`**: if `∑_v t_v S_v(x) Δ(u_v(x)) = β` for all `x`, the
  `t_v` vanish below the layer `ℓ`, and `β = 0` or `p ≥ 1`, then `∑_k t_{ℓ,k} Ŝ_{ℓ,k} û_{ℓ,k}^p = 0`.
  Here `Ŝ_{ℓ,k} = σ_r^{M-1} c ∂G_τ/∂a_k(u^r)` with `M = r^{h-1-ℓ}`, the paper's form; the constant
  factor of `pt-iso` is `(p - r) σ_p`.
-/
import ConservationLaws.Poly.LawsOfLambda
import ConservationLaws.Poly.Defect

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient

namespace Polynomial

open _root_.Polynomial

/-- **The leading coefficient at infinity**: if `f(x)/x^R → a` with `R ≥ 1` and `P` has no
coefficient above `n`, then `P(f(x))/x^{nR} → P_n a^n`. -/
theorem tendsto_eval_div_pow (P : ℝ[X]) {n R : ℕ} (hR : 1 ≤ R)
    (hP : ∀ j, n < j → P.coeff j = 0) {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto (fun x => f x / x ^ R) atTop (𝓝 a)) :
    Tendsto (fun x => P.eval (f x) / x ^ (n * R)) atTop (𝓝 (P.coeff n * a ^ n)) := by
  have hdeg : P.natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj => hP j (by exact_mod_cast hj))
  have hinv : Tendsto (fun x : ℝ => (x ^ R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
  have hsum : Tendsto (fun x => ∑ i ∈ Finset.range (n + 1),
      P.coeff i * (f x / x ^ R) ^ i * ((x ^ R)⁻¹) ^ (n - i)) atTop
      (𝓝 (∑ i ∈ Finset.range (n + 1), P.coeff i * a ^ i * (0 : ℝ) ^ (n - i))) :=
    tendsto_finsetSum _ fun i _ => ((hf.pow i).const_mul _).mul (hinv.pow _)
  have hlim : ∑ i ∈ Finset.range (n + 1), P.coeff i * a ^ i * (0 : ℝ) ^ (n - i)
      = P.coeff n * a ^ n := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      rw [zero_pow (by omega), mul_zero], zero_add]
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [eval_eq_sum_range' hdeg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hxR : x ^ R ≠ 0 := pow_ne_zero _ hx.ne'
  rw [div_pow, ← pow_mul, inv_pow, ← pow_mul]
  have e : x ^ (n * R) = x ^ (R * i) * x ^ (R * (n - i)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega), mul_comm]
  rw [e]
  field_simp

end Polynomial

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The constant real input `x` of a network without biases. -/
def inp (x : ℝ) : (layered d False).Input → ℝ := fun _ => x

/-- The leading term `σ̂(z) = σ_r z^r` of the activation `σ = s`. -/
noncomputable def leadAct (s : _root_.Polynomial ℝ) : ℝ → ℝ :=
  fun z => s.leadingCoeff * z ^ s.natDegree

theorem act_inp_of_layer_zero (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ)
    (θ : (layered d False).Param) (x : ℝ) {a : LayeredVertex d} (ha : a.1.val = 0) :
    (layered d False).act σ θ (inp x) a = x :=
  act_layer_zero hpos σ θ (inp x) a ha

theorem pre_eq_sum (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : (layered d False).Input → ℝ)
    (v : LayeredVertex d) :
    (layered d False).pre σ θ x v = ∑ a, Graph.weight θ a v * (layered d False).act σ θ x a := by
  rw [Graph.pre_eq, Graph.bias_of_not_biased θ (fun h => h.1), add_zero]

/-- **The forward pass at infinity**: for a neuron `v` of the layer `ℓ + 1`,
`u_v(x)/x^{r^ℓ} → û_v`, the pre-activation for the activation `σ̂ = σ_r z^r` at `x = 1`. -/
theorem tendsto_pre_div_pow (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ)
    (hr : 1 ≤ s.natDegree) (θ : (layered d False).Param) :
    ∀ ℓ : ℕ, ∀ v : LayeredVertex d, v.1.val = ℓ + 1 →
      Tendsto (fun x => (layered d False).pre (fun z => s.eval z) θ (inp x) v
          / x ^ (s.natDegree ^ ℓ)) atTop
        (𝓝 ((layered d False).pre (leadAct s) θ (inp 1) v))
  | 0, v, hv => by
    have e : ∀ x, (layered d False).pre (fun z => s.eval z) θ (inp x) v
        = x * (layered d False).pre (leadAct s) θ (inp 1) v := by
      intro x
      rw [pre_eq_sum, pre_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : (layered d False).adj a v
      · have ha' : a.1.val = 0 := by have : a.1.val + 1 = v.1.val := ha; omega
        rw [act_inp_of_layer_zero hpos _ θ x ha', act_inp_of_layer_zero hpos _ θ 1 ha']
        ring
      · rw [Graph.weight_of_not_adj θ ha]; ring
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [e, pow_zero, pow_one, mul_div_cancel_left₀ _ hx.ne']
  | ℓ + 1, v, hv => by
    have key : ∀ a, Tendsto (fun x => Graph.weight θ a v
        * (layered d False).act (fun z => s.eval z) θ (inp x) a / x ^ (s.natDegree ^ (ℓ + 1)))
        atTop (𝓝 (Graph.weight θ a v * (layered d False).act (leadAct s) θ (inp 1) a)) := by
      intro a
      by_cases ha : (layered d False).adj a v
      · have ha' : a.1.val = ℓ + 1 := by have : a.1.val + 1 = v.1.val := ha; omega
        have hIH := tendsto_pre_div_pow hpos s hr θ ℓ a ha'
        have hL := Polynomial.tendsto_eval_div_pow s (n := s.natDegree) (R := s.natDegree ^ ℓ)
          (Nat.one_le_pow _ _ (by omega))
          (fun j hj => _root_.Polynomial.coeff_eq_zero_of_natDegree_lt hj) hIH
        have hact : ∀ (σ : ℝ → ℝ) x, (layered d False).act σ θ x a
            = σ ((layered d False).pre σ θ x a) :=
          fun σ x => act_layer_pos hpos σ θ x a (by omega)
        simp_rw [hact, mul_div_assoc]
        refine Tendsto.const_mul _ ?_
        rw [pow_succ', leadAct]
        exact hL
      · simp only [Graph.weight_of_not_adj θ ha, zero_mul, zero_div]
        exact tendsto_const_nhds
    rw [pre_eq_sum]
    simp_rw [pre_eq_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun a _ => key a

theorem deriv_eval (s : _root_.Polynomial ℝ) (z : ℝ) :
    deriv (fun z => s.eval z) z = (_root_.Polynomial.derivative s).eval z := by
  simp

theorem deriv_leadAct (s : _root_.Polynomial ℝ) (z : ℝ) :
    deriv (leadAct s) z = s.leadingCoeff * s.natDegree * z ^ (s.natDegree - 1) := by
  unfold leadAct
  rw [deriv_const_mul _ (differentiableAt_pow _)]
  simp only [deriv_pow_field]
  ring

/-- The coefficients of `σ'` above `r - 1` vanish, and the coefficient `r - 1` is `r σ_r`. -/
theorem coeff_derivative_eq_zero (s : _root_.Polynomial ℝ) {j : ℕ} (hj : s.natDegree - 1 < j) :
    (_root_.Polynomial.derivative s).coeff j = 0 := by
  rw [_root_.Polynomial.coeff_derivative,
    _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem coeff_derivative_natDegree_sub_one (s : _root_.Polynomial ℝ) (hr : 1 ≤ s.natDegree) :
    (_root_.Polynomial.derivative s).coeff (s.natDegree - 1)
      = s.leadingCoeff * s.natDegree := by
  rw [_root_.Polynomial.coeff_derivative, Nat.sub_add_cancel hr]
  rw [_root_.Polynomial.leadingCoeff]
  congr 1
  rw [Nat.cast_sub hr]; ring

/-- The sum `∑_t w_{vt} c_t` of a family `c_t(x)` of functions with limits `ĉ_t` along the edges
out of `v`. -/
theorem tendsto_sum_weight_mul {θ : (layered d False).Param} {v : LayeredVertex d}
    {c : LayeredVertex d → ℝ → ℝ} {ĉ : LayeredVertex d → ℝ} {g : ℝ → ℝ}
    (hc : ∀ t, (layered d False).adj v t → Tendsto (fun x => c t x / g x) atTop (𝓝 (ĉ t))) :
    Tendsto (fun x => (∑ t, Graph.weight θ v t * c t x) / g x) atTop
      (𝓝 (∑ t, Graph.weight θ v t * ĉ t)) := by
  simp_rw [Finset.sum_div]
  refine tendsto_finsetSum _ fun t _ => ?_
  by_cases ht : (layered d False).adj v t
  · simp_rw [mul_div_assoc]
    exact (hc t ht).const_mul _
  · simp only [Graph.weight_of_not_adj θ ht, zero_mul, zero_div]
    exact tendsto_const_nhds

theorem natDegree_pow_arith {r A B : ℕ} (hr : 1 ≤ r) (hAB : r * A ≤ B) :
    (r - 1) * A + (B - r * A) = B - A := by
  have e : (r - 1) * A = r * A - A := by rw [Nat.sub_mul, one_mul]
  have : A ≤ r * A := Nat.le_mul_of_pos_left A (by omega)
  omega

/-- **The backward pass at infinity**: for the output vertex `o` of the layer `h` and a neuron `v`
of a layer `ℓ ≥ 1`, `g_v(x)/x^{r^{h-1} - r^{ℓ-1}} → ĝ_v`, the backward pass for the activation
`σ̂ = σ_r z^r` at `x = 1`. -/
theorem tendsto_back_div_pow (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (s : _root_.Polynomial ℝ) (hr : 1 ≤ s.natDegree) (θ : (layered d False).Param)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h) :
    ∀ m : ℕ, ∀ v : LayeredVertex d, v.1.val + m = h → 1 ≤ v.1.val →
      Tendsto (fun x => (layered d False).back (fun z => s.eval z) θ (inp x) o v
          / x ^ (s.natDegree ^ (h - 1) - s.natDegree ^ (v.1.val - 1))) atTop
        (𝓝 ((layered d False).back (leadAct s) θ (inp 1) o v))
  | 0, v, hv, _ => by
    have hvo : v = o := by
      obtain ⟨ℓ, k⟩ := v
      obtain ⟨ℓo, ko⟩ := o
      have hℓ : ℓ = Fin.last h := Fin.ext (by simp at hv; simp [hv])
      subst hℓ; subst ho
      have : k = ko := Fin.ext (by have := k.isLt; have := ko.isLt; simp only [hlast] at *; omega)
      rw [this]
    subst hvo
    have hv1 : v.1.val - 1 = h - 1 := by rw [ho]; simp
    have hb : ∀ (σ : ℝ → ℝ) (x : (layered d False).Input → ℝ),
        (layered d False).back σ θ x v v = 1 := fun σ x => by rw [Graph.back_eq_ite, ite_eq_left rfl]
    simp only [hv1, Nat.sub_self, pow_zero, div_one, hb]
    exact tendsto_const_nhds
  | m + 1, v, hv, hv1 => by
    have hvo : v ≠ o := fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp only [ho, Fin.val_last] at this
      omega
    set r := s.natDegree with hrdef
    set ℓ := v.1.val with hℓ
    -- the sum over the next layer
    have hsum : Tendsto (fun x => (∑ t, Graph.weight θ v t
          * (layered d False).back (fun z => s.eval z) θ (inp x) o t)
          / x ^ (r ^ (h - 1) - r ^ ℓ)) atTop
        (𝓝 (∑ t, Graph.weight θ v t * (layered d False).back (leadAct s) θ (inp 1) o t)) := by
      refine tendsto_sum_weight_mul fun t ht => ?_
      have ht' : t.1.val = ℓ + 1 := by have : v.1.val + 1 = t.1.val := ht; omega
      have := tendsto_back_div_pow hpos hlast s hr θ o ho m t (by omega) (by omega)
      rwa [ht', Nat.add_sub_cancel] at this
    -- the derivative of the activation
    have hpre := tendsto_pre_div_pow hpos s hr θ (ℓ - 1) v (by omega)
    have hder := Polynomial.tendsto_eval_div_pow (_root_.Polynomial.derivative s)
      (n := r - 1) (Nat.one_le_pow _ _ (by omega)) (fun j hj => coeff_derivative_eq_zero s hj)
      hpre
    rw [coeff_derivative_natDegree_sub_one s hr] at hder
    have hprod := hder.mul hsum
    have hAB : r * r ^ (ℓ - 1) ≤ r ^ (h - 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have harith := natDegree_pow_arith (A := r ^ (ℓ - 1)) hr hAB
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at harith
    rw [Graph.back_eq _ _ _ hvo, deriv_leadAct]
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Graph.back_eq _ _ _ hvo, deriv_eval, ← harith, pow_add]
    field_simp
    rw [← hrdef]
    ring

/-- The derivative `S_v = ∑_t w_{vt} g_t` of the output with respect to the activation of `v`,
at the real input `x`. -/
noncomputable def backSum (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : ℝ) (o v : LayeredVertex d) :
    ℝ :=
  ∑ t, Graph.weight θ v t * (layered d False).back σ θ (inp x) o t

/-- **The derivative of the output with respect to an activation, at infinity**: for a neuron `v`
of a layer `1 ≤ ℓ ≤ h - 1`, `S_v(x)/x^{r^{h-1} - r^ℓ} → Ŝ_v`. -/
theorem tendsto_backSum_div_pow (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (s : _root_.Polynomial ℝ) (hr : 1 ≤ s.natDegree) (θ : (layered d False).Param)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h) (v : LayeredVertex d) (hv : v.1.val < h) :
    Tendsto (fun x => backSum (fun z => s.eval z) θ x o v
        / x ^ (s.natDegree ^ (h - 1) - s.natDegree ^ v.1.val)) atTop
      (𝓝 (backSum (leadAct s) θ 1 o v)) := by
  refine tendsto_sum_weight_mul fun t ht => ?_
  have ht' : t.1.val = v.1.val + 1 := by have : v.1.val + 1 = t.1.val := ht; omega
  have := tendsto_back_div_pow hpos hlast s hr θ o ho (h - t.1.val) t (by omega) (by omega)
  rwa [ht', Nat.add_sub_cancel] at this

/-- The exponent `N_ℓ = r^{h-1} - e r^{ℓ-1}` of Lemma `pt-insert`. -/
def ptExp (r p h ℓ : ℕ) : ℕ := r ^ (h - 1) - (r - p) * r ^ (ℓ - 1)

theorem ptExp_eq {r p h ℓ : ℕ} (hp : p < r) (hℓ1 : 1 ≤ ℓ) (hℓh : ℓ < h) :
    r ^ (h - 1) - r ^ ℓ + p * r ^ (ℓ - 1) = ptExp r p h ℓ := by
  unfold ptExp
  have h1 : r ^ ℓ = r * r ^ (ℓ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hℓ1]
  have h2 : r ^ ℓ ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (r - p) * r ^ (ℓ - 1) + p * r ^ (ℓ - 1) = r * r ^ (ℓ - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hp.le]
  omega

/-- **`N_ℓ` decreases strictly with `ℓ`** (proof of Lemma `pt-insert`). -/
theorem ptExp_lt {r p h ℓ ℓ' : ℕ} (hr : 2 ≤ r) (hp : p < r) (hℓ1 : 1 ≤ ℓ) (hℓℓ' : ℓ < ℓ')
    (hℓ'h : ℓ' < h) : ptExp r p h ℓ' < ptExp r p h ℓ := by
  unfold ptExp
  have h1 : r ^ (ℓ - 1) < r ^ (ℓ' - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : (r - p) * r ^ (ℓ - 1) < (r - p) * r ^ (ℓ' - 1) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h3 : (r - p) * r ^ (ℓ' - 1) ≤ r ^ (h - 1) :=
    calc (r - p) * r ^ (ℓ' - 1) ≤ r * r ^ (ℓ' - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = r ^ (ℓ' - 1 + 1) := by rw [pow_succ']
      _ ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **`N_ℓ` is positive if `p ≥ 1`** (proof of Lemma `pt-insert`). -/
theorem ptExp_pos {r p h ℓ : ℕ} (hr : 2 ≤ r) (hp1 : 1 ≤ p) (hp : p < r) (hℓ1 : 1 ≤ ℓ)
    (hℓh : ℓ < h) : 0 < ptExp r p h ℓ := by
  unfold ptExp
  have h3 : (r - p) * r ^ (ℓ - 1) < r ^ (h - 1) :=
    calc (r - p) * r ^ (ℓ - 1) < r * r ^ (ℓ - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
      _ = r ^ (ℓ - 1 + 1) := by rw [pow_succ']
      _ ≤ r ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- The polynomial `Δ = X σ' - r σ`. -/
noncomputable def defectPoly (s : _root_.Polynomial ℝ) : _root_.Polynomial ℝ :=
  _root_.Polynomial.X * _root_.Polynomial.derivative s
    - _root_.Polynomial.C (s.natDegree : ℝ) * s

theorem coeff_defectPoly_eq_zero {s : _root_.Polynomial ℝ} {p : ℕ}
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) {j : ℕ} (hj : p < j) :
    (defectPoly s).coeff j = 0 := by
  rw [defectPoly, _root_.Polynomial.coeff_X_mul_derivative_sub]
  rcases lt_trichotomy j s.natDegree with h | h | h
  · rw [hgap j hj h, mul_zero]
  · rw [h, sub_self, zero_mul]
  · rw [_root_.Polynomial.coeff_eq_zero_of_natDegree_lt h, mul_zero]

/-- **The defect term at infinity**: for a neuron `v` of a layer `1 ≤ ℓ ≤ h - 1`,
`S_v(x) Δ(u_v(x)) / x^{N_ℓ} → (p - r) σ_p Ŝ_v û_v^p`. In particular the terms of the layer `ℓ`
have degree at most `N_ℓ = r^{h-1} - e r^{ℓ-1}` in `x`. -/
theorem tendsto_defect_div_pow (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 1 ≤ s.natDegree) (hp : p < s.natDegree)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (θ : (layered d False).Param)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h) (v : LayeredVertex d) (hv1 : 1 ≤ v.1.val)
    (hv : v.1.val < h) :
    Tendsto (fun x => backSum (fun z => s.eval z) θ x o v
        * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)
        / x ^ ptExp s.natDegree p h v.1.val) atTop
      (𝓝 (((p : ℝ) - s.natDegree) * s.coeff p
        * (backSum (leadAct s) θ 1 o v * (layered d False).pre (leadAct s) θ (inp 1) v ^ p))) := by
  have hS := tendsto_backSum_div_pow hpos hlast s hr θ o ho v hv
  have hpre := tendsto_pre_div_pow hpos s hr θ (v.1.val - 1) v (by omega)
  have hD := Polynomial.tendsto_eval_div_pow (defectPoly s) (n := p)
    (Nat.one_le_pow _ _ (by omega)) (fun j hj => coeff_defectPoly_eq_zero hgap hj) hpre
  rw [defectPoly, _root_.Polynomial.coeff_X_mul_derivative_sub] at hD
  have hprod := hS.mul hD
  rw [← ptExp_eq hp hv1 hv]
  have hlim : ((p : ℝ) - s.natDegree) * s.coeff p
      * (backSum (leadAct s) θ 1 o v * (layered d False).pre (leadAct s) θ (inp 1) v ^ p)
      = backSum (leadAct s) θ 1 o v
        * (((p : ℝ) - s.natDegree) * s.coeff p * (layered d False).pre (leadAct s) θ (inp 1) v ^ p) := by
    ring
  rw [hlim]
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [pow_add, defectPoly]
  field_simp

/-- **Equation `pt-iso`** (proof of Lemma `pt-insert`): let `∑_v t_v S_v(x) Δ(u_v(x)) = β` for all
real `x`, where `t_v = 0` unless `v` lies in a layer `ℓ ≤ ℓ(v) ≤ h - 1` with `ℓ ≥ 1`, and let
`β = 0` or `p ≥ 1`. Then the coefficient of `x^{N_ℓ}` gives `∑_k t_{ℓ,k} Ŝ_{ℓ,k} û_{ℓ,k}^p = 0`,
where `û`, `Ŝ` are the pre-activations and the derivatives of the output with respect to the
activations for the activation `σ̂ = σ_r z^r` at the input `1`. (The coefficient itself is
`(p - r) σ_p ∑_k t_{ℓ,k} Ŝ_{ℓ,k} û_{ℓ,k}^p`.) -/
theorem ptIso (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (θ : (layered d False).Param) (o : LayeredVertex d) (ho : o.1 = Fin.last h)
    (t : LayeredVertex d → ℝ) (β : ℝ) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓh : ℓ < h)
    (hsupp : ∀ v, t v ≠ 0 → ℓ ≤ v.1.val ∧ v.1.val < h)
    (hsum : ∀ x, ∑ v, t v * (backSum (fun z => s.eval z) θ x o v
        * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)) = β)
    (hβ : β = 0 ∨ 1 ≤ p) :
    ∑ v, (if v.1.val = ℓ then t v else 0)
      * (backSum (leadAct s) θ 1 o v * (layered d False).pre (leadAct s) θ (inp 1) v ^ p) = 0 := by
  set N := ptExp s.natDegree p h ℓ with hN
  set κ : ℝ := ((p : ℝ) - s.natDegree) * s.coeff p with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hp.ne)) hsp
  set Q : LayeredVertex d → ℝ := fun v =>
    backSum (leadAct s) θ 1 o v * (layered d False).pre (leadAct s) θ (inp 1) v ^ p with hQ
  set g : LayeredVertex d → ℝ → ℝ := fun v x => backSum (fun z => s.eval z) θ x o v
    * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v) with hg
  have hterm : ∀ v, Tendsto (fun x => t v * g v x / x ^ N) atTop
      (𝓝 ((if v.1.val = ℓ then t v else 0) * (κ * Q v))) := by
    intro v
    simp only [hg]
    by_cases htv : t v = 0
    · simp only [htv, zero_mul, zero_div, ite_self]
      exact tendsto_const_nhds
    obtain ⟨hv1, hv2⟩ := hsupp v htv
    have hdef := tendsto_defect_div_pow hpos hlast (by omega) hp hgap θ o ho v (by omega) hv2
    have hdef' : Tendsto (fun x => backSum (fun z => s.eval z) θ x o v
        * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)
        / x ^ ptExp s.natDegree p h v.1.val) atTop (𝓝 (κ * Q v)) := hdef
    rcases eq_or_lt_of_le hv1 with hvℓ | hvℓ
    · simp only [hvℓ, ↓reduceIte]
      have hN' : N = ptExp s.natDegree p h v.1.val := by rw [hN, hvℓ]
      rw [hN']
      exact (hdef'.const_mul (t v)).congr' (Eventually.of_forall fun x => by ring)
    · simp only [show ¬ (v.1.val = ℓ) by omega, ↓reduceIte, zero_mul]
      have hlt := ptExp_lt (p := p) hr hp hℓ1 hvℓ hv2
      have hinv : Tendsto (fun x : ℝ => (x ^ (N - ptExp s.natDegree p h v.1.val))⁻¹) atTop
          (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
      have := (hdef.mul hinv).const_mul (t v)
      rw [mul_zero, mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have e : x ^ N = x ^ ptExp s.natDegree p h v.1.val
          * x ^ (N - ptExp s.natDegree p h v.1.val) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [e]
      field_simp
  have hleft := tendsto_finsetSum Finset.univ fun v _ => hterm v
  have hright : Tendsto (fun x : ℝ => β / x ^ N) atTop (𝓝 0) := by
    rcases hβ with hβ | hp1
    · simp only [hβ, zero_div]; exact tendsto_const_nhds
    · have hNpos := ptExp_pos (h := h) hr hp1 hp hℓ1 hℓh
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : N ≠ 0))).const_mul β
      rw [mul_zero] at this
      simpa [div_eq_mul_inv] using this
  have heq : (fun x : ℝ => ∑ v, t v * g v x / x ^ N) = fun x => β / x ^ N := by
    funext x
    rw [← Finset.sum_div]
    simp only [hg]
    rw [hsum x]
  rw [heq] at hleft
  have hz := tendsto_nhds_unique hleft hright
  have e : ∑ v, (if v.1.val = ℓ then t v else 0) * (κ * Q v)
      = κ * ∑ v, (if v.1.val = ℓ then t v else 0) * Q v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at hz
  exact (mul_eq_zero.1 hz).resolve_left hκ0

end layered

end ConservationLaws
