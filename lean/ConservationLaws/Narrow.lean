/-
The narrow network `(2, 2, …, 2, 1)` with activation `z^r`, without biases.
Paper: Section `app-m-sec:narrow` (sections/appendix/e-monomial-proof.tex): Lemma
`app-m-lem:diag` and Proposition `app-m-prop:narrow`.

The network is the graph `NG h = layered (nd h) False` of the project, with
`nd h = (2, 2, …, 2, 1)` (`h ≥ 2` layers), and its family `(NG h).family (fun z => z ^ r) ∅`.

* `θstar h`: the parameter `θ_*` (identity matrices, last layer `(1, 1)`).
* `inp h t`: the input `x = (1, t)`; `outO`: the output.
* `act_star`, `pre_star`, `back_star`, `weight_field_star`: **Lemma `app-m-lem:diag`**.
* `Xc`: the coefficient fields `X^{(0)}, …, X^{(N)}`, `N = r^{h-1}` (`app-m-eq:coeff`).
* `narrow_span`, `finrank_lieEval_Xc`, `lieRank_star`: **Proposition `app-m-prop:narrow`**.
-/
import ConservationLaws.Backprop
import ConservationLaws.FieldLemmas
import ConservationLaws.DagRank
import ConservationLaws.LayeredLaw

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module VectorField

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The parameter with prescribed weights and all biases zero. -/
noncomputable def ofWeights (w : V → V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => w e.1.1 e.1.2
    | Sum.inr _ => 0

theorem weight_ofWeights (w : V → V → ℝ) (a v : V) :
    weight (ofWeights (G := G) w) a v = if G.adj a v then w a v else 0 := by
  unfold weight
  split_ifs <;> simp [ofWeights]

end Graph

namespace Narrow

/-! ### The graph -/

/-- The widths `(2, 2, …, 2, 1)`. -/
def nd (h : ℕ) : Fin (h + 1) → ℕ := fun ℓ => if ℓ.val = h then 1 else 2

theorem nd_pos (h : ℕ) (ℓ : Fin (h + 1)) : 0 < nd h ℓ := by
  unfold nd; split_ifs <;> omega

/-- The vertices of the narrow network. -/
abbrev NV (h : ℕ) : Type := LayeredVertex (nd h)

/-- The narrow network `(2, 2, …, 2, 1)` without biases, as a graph. -/
abbrev NG (h : ℕ) : Graph (NV h) := layered (nd h) False

/-- The parameter space of the narrow network. -/
abbrev NP (h : ℕ) : Type := (NG h).Param

variable {h : ℕ}

theorem snd_lt (v : NV h) : v.2.val < 2 := by
  have := v.2.isLt
  simp only [nd] at this
  split_ifs at this <;> omega

theorem snd_eq_zero {v : NV h} (hv : v.1.val = h) : v.2.val = 0 := by
  have := v.2.isLt
  simp only [nd, hv, ↓reduceIte] at this
  omega

theorem nv_ext {a b : NV h} (h1 : a.1.val = b.1.val) (h2 : a.2.val = b.2.val) : a = b := by
  obtain ⟨ℓ, k⟩ := a
  obtain ⟨ℓ', k'⟩ := b
  simp only at h1 h2
  have : ℓ = ℓ' := Fin.ext h1
  subst this
  have : k = k' := Fin.ext h2
  subst this
  rfl

variable (h) in
/-- The vertex `k` (counted from `0`) of the layer `ℓ`. -/
def vtx (ℓ k : ℕ) : NV h :=
  if hℓ : ℓ ≤ h then
    if hk : k < nd h ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ then ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ⟨k, hk⟩⟩
    else ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ⟨0, nd_pos h _⟩⟩
  else ⟨0, ⟨0, nd_pos h 0⟩⟩

theorem vtx_fst {ℓ : ℕ} (hℓ : ℓ ≤ h) (k : ℕ) : (vtx h ℓ k).1.val = ℓ := by
  unfold vtx
  simp only [hℓ, ↓reduceDIte]
  split_ifs <;> rfl

theorem vtx_snd {ℓ k : ℕ} (hℓ : ℓ ≤ h) (hk : k < 2) (hk' : ℓ = h → k = 0) :
    (vtx h ℓ k).2.val = k := by
  have hk'' : k < nd h ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ := by
    simp only [nd]; split_ifs with h1
    · have := hk' h1; omega
    · exact hk
  have e : vtx h ℓ k = ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ⟨k, hk''⟩⟩ := by
    simp [vtx, hℓ, hk'']
  rw [e]

theorem eq_vtx (v : NV h) : v = vtx h v.1.val v.2.val := by
  have hℓ : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt
  refine nv_ext (vtx_fst hℓ _).symm (vtx_snd hℓ (snd_lt v) fun hv => snd_eq_zero hv).symm

theorem adj_iff {a v : NV h} : (NG h).adj a v ↔ a.1.val + 1 = v.1.val := Iff.rfl

theorem bias_eq_zero (θ : NP h) (v : NV h) : Graph.bias θ v = 0 :=
  Graph.bias_of_not_biased θ (layered.withoutBiases (nd h) v)

variable (h) in
/-- The output vertex. -/
def outV : NV h := vtx h h 0

theorem outV_fst : (outV h).1.val = h := vtx_fst le_rfl 0

theorem eq_outV {v : NV h} (hv : v.1.val = h) : v = outV h :=
  nv_ext (hv.trans outV_fst.symm) ((snd_eq_zero hv).trans (snd_eq_zero outV_fst).symm)

/-- The output of the narrow network. -/
def outO (hh : 0 < h) : (NG h).Output :=
  ⟨outV h, (layered.isOutput_iff (nd_pos h) hh _).mpr outV_fst⟩

@[simp] theorem outO_val (hh : 0 < h) : (outO hh : NV h) = outV h := rfl

variable (h) in
/-- The input `x = (1, t)`. -/
def inp (t : ℝ) : (NG h).Input → ℝ := fun v => if v.1.2.val = 0 then 1 else t

/-! ### The forward and the backward pass, in general -/

section passes

variable {r : ℕ} (θ : NP h) (x : (NG h).Input → ℝ)

theorem act_input (t : ℝ) {v : NV h} (hv : v.1.val = 0) :
    (NG h).act (fun z => z ^ r) θ (inp h t) v = if v.2.val = 0 then 1 else t := by
  rw [layered.act_layer_zero (nd_pos h) _ θ _ v hv]
  rfl

theorem act_pos {v : NV h} (hv : 0 < v.1.val) :
    (NG h).act (fun z => z ^ r) θ x v = (NG h).pre (fun z => z ^ r) θ x v ^ r :=
  layered.act_layer_pos (nd_pos h) _ θ x v hv

theorem pre_sum (v : NV h) :
    (NG h).pre (fun z => z ^ r) θ x v
      = ∑ a, Graph.weight θ a v * (NG h).act (fun z => z ^ r) θ x a := by
  rw [Graph.pre_eq, bias_eq_zero, add_zero]

theorem pre_eq_single {v : NV h} (b : NV h) (hb : ∀ a, a ≠ b → Graph.weight θ a v = 0) :
    (NG h).pre (fun z => z ^ r) θ x v
      = Graph.weight θ b v * (NG h).act (fun z => z ^ r) θ x b := by
  rw [pre_sum]
  refine Finset.sum_eq_single b (fun a _ ha => ?_) (fun hb' => absurd (Finset.mem_univ _) hb')
  rw [hb a ha, zero_mul]

theorem pre_eq_two {v : NV h} (b c : NV h) (hbc : b ≠ c)
    (hb : ∀ a, a ≠ b → a ≠ c → Graph.weight θ a v = 0) :
    (NG h).pre (fun z => z ^ r) θ x v
      = Graph.weight θ b v * (NG h).act (fun z => z ^ r) θ x b
        + Graph.weight θ c v * (NG h).act (fun z => z ^ r) θ x c := by
  rw [pre_sum]
  refine Finset.sum_eq_add b c hbc (fun a _ ha => ?_) (fun hb' => absurd (Finset.mem_univ _) hb')
    (fun hb' => absurd (Finset.mem_univ _) hb')
  rw [hb a ha.1 ha.2, zero_mul]

theorem deriv_pow_r (u : ℝ) : deriv (fun z : ℝ => z ^ r) u = r * u ^ (r - 1) :=
  (hasDerivAt_pow r u).deriv

/-- The backward recursion when `v` has only one successor with non-zero weight. -/
theorem back_eq_single {o v : NV h} (hv : v ≠ o) (t : NV h)
    (ht : ∀ t', t' ≠ t → Graph.weight θ v t' = 0) :
    (NG h).back (fun z => z ^ r) θ x o v
      = r * (NG h).pre (fun z => z ^ r) θ x v ^ (r - 1)
        * (Graph.weight θ v t * (NG h).back (fun z => z ^ r) θ x o t) := by
  rw [Graph.back_eq _ θ x hv, deriv_pow_r]
  congr 1
  refine Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun hb' => absurd (Finset.mem_univ _) hb')
  rw [ht t' ht', zero_mul]

/-- **The backward pass at the last hidden layer** (`app-eq:backward`):
`g^{h-1}_k = r (u^{h-1}_k)^{r-1} W_h[k]`. -/
theorem back_last {v : NV h} (hv : v.1.val + 1 = h) :
    (NG h).back (fun z => z ^ r) θ x (outV h) v
      = r * (NG h).pre (fun z => z ^ r) θ x v ^ (r - 1) * Graph.weight θ v (outV h) := by
  have hne : v ≠ outV h := fun e => by
    have := congrArg (fun w : NV h => w.1.val) e
    simp only [outV_fst] at this
    omega
  rw [back_eq_single θ x hne (outV h), Graph.back_self, mul_one]
  intro t' ht'
  refine Graph.weight_of_not_adj θ fun hadj => ht' (eq_outV ?_)
  have := adj_iff.mp hadj
  omega

end passes

/-! ### The parameter `θ_*` and Lemma `app-m-lem:diag` -/

variable (h) in
/-- **The parameter `θ_*`**: `W_1, …, W_{h-1}` are identity matrices and `W_h = (1, 1)`. -/
noncomputable def θstar : NP h :=
  Graph.ofWeights fun a v => if v.1.val = h ∨ a.2.val = v.2.val then 1 else 0

theorem weight_star (a v : NV h) :
    Graph.weight (θstar h) a v
      = if a.1.val + 1 = v.1.val then (if v.1.val = h ∨ a.2.val = v.2.val then 1 else 0)
        else 0 := by
  rw [θstar, Graph.weight_ofWeights]
  by_cases hadj : a.1.val + 1 = v.1.val
  · have : (NG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]
  · have : ¬ (NG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]

section star

variable {r : ℕ}

/-- The vertex below `v` with the same index. -/
theorem pre_star_below (t : ℝ) {v : NV h} (hv0 : 0 < v.1.val) (hvh : v.1.val < h) :
    (NG h).pre (fun z => z ^ r) (θstar h) (inp h t) v
      = (NG h).act (fun z => z ^ r) (θstar h) (inp h t) (vtx h (v.1.val - 1) v.2.val) := by
  have hf : (vtx h (v.1.val - 1) v.2.val).1.val = v.1.val - 1 := vtx_fst (by omega) _
  have hs : (vtx h (v.1.val - 1) v.2.val).2.val = v.2.val :=
    vtx_snd (by omega) (snd_lt v) (fun e => by omega)
  rw [pre_eq_single _ _ (vtx h (v.1.val - 1) v.2.val), weight_star, hf, hs]
  · have : v.1.val - 1 + 1 = v.1.val := by omega
    simp [this]
  · intro a ha
    rw [weight_star]
    split_ifs with h1 h2
    · exfalso
      rcases h2 with h2 | h2
      · omega
      · exact ha (nv_ext (by rw [hf]; omega) (by rw [hs]; exact h2))
    · rfl
    · rfl

/-- **Lemma `app-m-lem:diag`, forward pass**: at `θ_*` and `x = (1, t)`,
`a^ℓ = (1, t^{p_{ℓ+1}})` with `p_{ℓ+1} = r^ℓ`, for `0 ≤ ℓ ≤ h - 1`. -/
theorem act_star (t : ℝ) (v : NV h) (hv : v.1.val < h) :
    (NG h).act (fun z => z ^ r) (θstar h) (inp h t) v
      = if v.2.val = 0 then 1 else t ^ (r ^ v.1.val) := by
  suffices H : ∀ n, ∀ v : NV h, v.1.val = n → n < h →
      (NG h).act (fun z => z ^ r) (θstar h) (inp h t) v
        = if v.2.val = 0 then 1 else t ^ (r ^ n) by
    simpa using H v.1.val v rfl hv
  intro n
  induction n with
  | zero =>
    intro v hv0 _
    rw [act_input _ t hv0]
    simp
  | succ n ih =>
    intro v hvn hn
    rw [act_pos _ _ (by omega), pre_star_below t (by omega) (by omega),
      ih _ (by rw [vtx_fst (by omega)]; omega) (by omega),
      vtx_snd (by omega) (snd_lt v) (fun e => by omega)]
    split_ifs
    · simp
    · rw [← pow_mul, pow_succ]

/-- **Lemma `app-m-lem:diag`, forward pass**: at `θ_*` and `x = (1, t)`,
`u^ℓ = (1, t^{p_ℓ})` with `p_ℓ = r^{ℓ-1}`, for `1 ≤ ℓ ≤ h - 1`. -/
theorem pre_star (t : ℝ) (v : NV h) (hv0 : 0 < v.1.val) (hvh : v.1.val < h) :
    (NG h).pre (fun z => z ^ r) (θstar h) (inp h t) v
      = if v.2.val = 0 then 1 else t ^ (r ^ (v.1.val - 1)) := by
  rw [pre_star_below t hv0 hvh, act_star t _ (by rw [vtx_fst (by omega)]; omega),
    vtx_snd (by omega) (snd_lt v) (fun e => by omega), vtx_fst (by omega)]

/-- **Lemma `app-m-lem:diag`, backward pass**: at `θ_*` and `x = (1, t)`,
`g^ℓ = r^{h-ℓ} (1, t^{N - p_ℓ})` for `1 ≤ ℓ ≤ h - 1`, where `N = r^{h-1}`, `p_ℓ = r^{ℓ-1}`. -/
theorem back_star (hr : 1 ≤ r) (t : ℝ) (v : NV h) (hv0 : 0 < v.1.val) (hvh : v.1.val < h) :
    (NG h).back (fun z => z ^ r) (θstar h) (inp h t) (outV h) v
      = (r : ℝ) ^ (h - v.1.val)
        * (if v.2.val = 0 then 1 else t ^ (r ^ (h - 1) - r ^ (v.1.val - 1))) := by
  suffices H : ∀ m, 0 < m → ∀ v : NV h, v.1.val + m = h → 0 < v.1.val →
      (NG h).back (fun z => z ^ r) (θstar h) (inp h t) (outV h) v
        = (r : ℝ) ^ m * (if v.2.val = 0 then 1 else t ^ (r ^ (h - 1) - r ^ (v.1.val - 1))) by
    have := H (h - v.1.val) (by omega) v (by omega) hv0
    exact this
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ v hvm hv0
    by_cases hm : m = 0
    · subst hm
      have hvh' : v.1.val + 1 = h := hvm
      rw [back_last _ _ hvh', pre_star t v hv0 (by omega), weight_star, outV_fst]
      have e1 : v.1.val - 1 = h - 2 := by omega
      have e2 : r ^ (h - 1) = r ^ (h - 2) * r := by
        rw [← pow_succ]; congr 1; omega
      simp only [hvh', true_or, ↓reduceIte, mul_one, zero_add, pow_one]
      split_ifs
      · simp
      · rw [← pow_mul, e1, e2]
        congr 2
        have : r ^ (h - 2) * r - r ^ (h - 2) = r ^ (h - 2) * (r - 1) := by
          rw [Nat.mul_sub, mul_one]
        rw [this]
    · have hlt : v.1.val + 1 < h := by omega
      set u : NV h := vtx h (v.1.val + 1) v.2.val with hu
      have hf : u.1.val = v.1.val + 1 := vtx_fst (by omega) _
      have hs : u.2.val = v.2.val := vtx_snd (by omega) (snd_lt v) (fun e => by omega)
      have hne : v ≠ outV h := fun e => by
        have := congrArg (fun w : NV h => w.1.val) e
        simp only [outV_fst] at this
        omega
      rw [back_eq_single _ _ hne u, pre_star t v hv0 (by omega), weight_star, hf, hs,
        ih (by omega) u (by rw [hf]; omega) (by rw [hf]; omega), hf, hs]
      · have hq : r ^ v.1.val = r ^ (v.1.val - 1) * r := by
          rw [← pow_succ]; congr 1; omega
        have hle : r ^ v.1.val ≤ r ^ (h - 1) := Nat.pow_le_pow_right hr (by omega)
        simp only [or_true, ↓reduceIte, one_mul, Nat.add_sub_cancel]
        split_ifs
        · simp; ring
        · rw [← pow_mul, pow_succ]
          have e : t ^ (r ^ (v.1.val - 1) * (r - 1)) * t ^ (r ^ (h - 1) - r ^ v.1.val)
              = t ^ (r ^ (h - 1) - r ^ (v.1.val - 1)) := by
            rw [← pow_add]
            congr 1
            have : r ^ (v.1.val - 1) * (r - 1) + r ^ (v.1.val - 1) = r ^ v.1.val := by
              rw [hq, Nat.mul_sub, mul_one]
              have : r ^ (v.1.val - 1) ≤ r ^ (v.1.val - 1) * r :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            omega
          rw [← e]; ring
      · intro t' ht'
        rw [weight_star]
        split_ifs with h1 h2
        · exfalso
          rcases h2 with h2 | h2
          · omega
          · exact ht' (nv_ext (by rw [hf]; omega) (by rw [hs]; exact h2.symm))
        · rfl
        · rfl

end star

/-! ### The fields `X_{(1,t)}` and the coefficient fields -/

section fields

variable {r : ℕ}

variable (r) in
/-- The vector field `X_{(1,t)}(θ) = ∇_θ f_θ(1, t)` of the narrow network. -/
noncomputable def X (hh : 0 < h) (t : ℝ) : NP h → NP h :=
  fun θ => ((NG h).family (fun z => z ^ r) ∅).field θ (inp h t) (outO hh)

theorem analytic_pow : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ :=
  fun z _ => analyticAt_id.pow r

theorem contDiff_X (hh : 0 < h) (t : ℝ) : ContDiff ℝ ∞ (X r hh t) :=
  (NG h).contDiff_field analytic_pow (inp h t) (outO hh)

/-- **The gradient formula** `app-eq:Xx` for the narrow network: the entry of `X_{(1,t)}(θ)` at
the weight from `a` to `v` is `g_v a_a`. -/
theorem weight_X (hh : 0 < h) (t : ℝ) (θ : NP h) (a v : NV h) :
    Graph.weight (X r hh t θ) a v
      = if a.1.val + 1 = v.1.val then
          (NG h).back (fun z => z ^ r) θ (inp h t) (outV h) v
            * (NG h).act (fun z => z ^ r) θ (inp h t) a
        else 0 := by
  rw [X, Graph.weight_field (differentiable_pow r)]
  by_cases hadj : a.1.val + 1 = v.1.val
  · have : (NG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte, outO_val]
  · have : ¬ (NG h).adj a v := hadj
    simp only [this, hadj, ↓reduceIte]

variable (r) in
/-- The power of `t` at the weight from `a` to `v` in `X_{(1,t)}(θ_*)` (`app-m-eq:Xdiag`):
`0`, `p_ℓ`, `N - p_ℓ`, `N` for the entries `11`, `12`, `21`, `22` of `W_ℓ`, `ℓ < h`, and `0`,
`N` for the two entries of `W_h`. -/
def expo (a v : NV h) : ℕ :=
  if v.1.val = h then (if a.2.val = 0 then 0 else r ^ (h - 1))
  else (if v.2.val = 0 then 0 else r ^ (h - 1) - r ^ (v.1.val - 1))
    + (if a.2.val = 0 then 0 else r ^ (v.1.val - 1))

theorem expo_le (hr : 1 ≤ r) {a v : NV h} (hadj : a.1.val + 1 = v.1.val) :
    expo r a v ≤ r ^ (h - 1) := by
  have hvh : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt
  have hle : r ^ (v.1.val - 1) ≤ r ^ (h - 1) := Nat.pow_le_pow_right hr (by omega)
  unfold expo
  split_ifs <;> omega

/-- **Lemma `app-m-lem:diag`, equation `app-m-eq:Xdiag`**, entry by entry: the entry of
`X_{(1,t)}(θ_*)` at the weight from `a` to `v` (`v` in layer `ℓ`) is `r^{h-ℓ} t^e`, where `e` is
`0, p_ℓ, N - p_ℓ, N` for the entries `11, 12, 21, 22` of `W_ℓ` (`ℓ < h`), and `0, N` for
`W_h`. -/
theorem weight_X_star (hr : 1 ≤ r) (hh : 0 < h) (t : ℝ) {a v : NV h}
    (hadj : a.1.val + 1 = v.1.val) :
    Graph.weight (X r hh t (θstar h)) a v = (r : ℝ) ^ (h - v.1.val) * t ^ expo r a v := by
  have hvh : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt
  rw [weight_X]
  simp only [hadj, ↓reduceIte]
  by_cases hv : v.1.val = h
  · obtain rfl := eq_outV hv
    have ha : a.1.val = h - 1 := by omega
    rw [Graph.back_self, act_star t a (by omega), ha]
    simp only [expo, hv, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    split_ifs <;> simp
  · have hle : r ^ (v.1.val - 1) ≤ r ^ (h - 1) := Nat.pow_le_pow_right hr (by omega)
    have ha : a.1.val = v.1.val - 1 := by omega
    rw [back_star hr t v (by omega) (by omega), act_star t a (by omega), ha]
    simp only [expo, hv, ↓reduceIte]
    split_ifs <;> simp [pow_add, mul_assoc]

end fields

end Narrow

/-! ### Interpolation of monomials -/

theorem interp_add {M : Type*} [AddCommGroup M] [Module ℝ M] (N : ℕ) (p q : ℝ → M)
    (k : Fin (N + 1)) : interp N (fun t => p t + q t) k = interp N p k + interp N q k := by
  simp [interp, smul_add, Finset.sum_add_distrib]

theorem interp_monomial {N m : ℕ} (hm : m ≤ N) (c : ℝ) (k : Fin (N + 1)) :
    interp N (fun t : ℝ => c * t ^ m) k = if (k : ℕ) = m then c else 0 := by
  have h := interp_eval (P := Polynomial.C c * Polynomial.X ^ m)
    ((Polynomial.natDegree_C_mul_X_pow_le c m).trans hm) k
  rw [Polynomial.coeff_C_mul_X_pow] at h
  rw [← h]
  congr 1
  funext t
  simp

namespace Narrow

variable {h : ℕ}

section coeff

variable {r : ℕ}

variable (r) in
/-- **The coefficient fields** `X^{(0)}, …, X^{(N)}` of the narrow network, `N = r^{h-1}`
(equation `app-m-eq:coeff`): `X^{(k)}` is the coefficient of `t^k` in `X_{(1,t)}`. -/
noncomputable def Xc (hh : 0 < h) : Fin (r ^ (h - 1) + 1) → NP h → NP h :=
  coeffField (X r hh) (r ^ (h - 1))

theorem contDiff_Xc (hh : 0 < h) (k : Fin (r ^ (h - 1) + 1)) : ContDiff ℝ ∞ (Xc r hh k) :=
  contDiff_coeffField (contDiff_X hh) _ k

/-- An entry of a coefficient field is the coefficient of the entry of `X_{(1,t)}`. -/
theorem weight_Xc (hh : 0 < h) (k : Fin (r ^ (h - 1) + 1)) (θ : NP h) (a v : NV h) :
    Graph.weight (Xc r hh k θ) a v
      = interp (r ^ (h - 1)) (fun t => Graph.weight (X r hh t θ) a v) k := by
  have h1 : Xc r hh k θ = interp (r ^ (h - 1)) (fun t => X r hh t θ) k := by
    rw [Xc, coeffField, interp_apply]
  have h2 := map_interp ((Graph.weightL (G := NG h) a v : NP h →L[ℝ] ℝ) : NP h →ₗ[ℝ] ℝ)
    (r ^ (h - 1)) (fun t => X r hh t θ) k
  simp only [ContinuousLinearMap.coe_coe, Graph.weightL_apply] at h2
  rw [h1, h2]

/-- **The values of the coefficient fields at `θ_*`** (from `app-m-eq:Xdiag`): the entry of
`X^{(k)}(θ_*)` at the weight from `a` to `v` is `r^{h-ℓ}` if `k` is the power of `t` of this
entry, and `0` otherwise. -/
theorem weight_Xc_star (hr : 1 ≤ r) (hh : 0 < h) (k : Fin (r ^ (h - 1) + 1)) {a v : NV h}
    (hadj : a.1.val + 1 = v.1.val) :
    Graph.weight (Xc r hh k (θstar h)) a v
      = if (k : ℕ) = expo r a v then (r : ℝ) ^ (h - v.1.val) else 0 := by
  rw [weight_Xc]
  simp only [weight_X_star hr hh _ hadj]
  exact interp_monomial (expo_le hr hadj) _ k

end coeff

/-! ### The numbers `D` and `S` -/

theorem sum_vertex (f : ℕ → ℕ) :
    ∑ v : NV h, f v.1.val = ∑ i ∈ range (h + 1), (if i = h then 1 else 2) * f i := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => (if i = h then 1 else 2) * f i) (h + 1)

theorem card_layer (m : ℕ) :
    ∑ v : NV h, (if m = v.1.val then 1 else 0)
      = if m ∈ range (h + 1) then (if m = h then 1 else 2) else 0 := by
  rw [sum_vertex fun i => if m = i then 1 else 0]
  simp only [mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq _ _ _

/-- The narrow network has `D = 4(h-1) + 2` parameters. -/
theorem finrank_param (hh : 1 ≤ h) : finrank ℝ (NP h) = 4 * (h - 1) + 2 := by
  have hb : Fintype.card (NG h).Bias = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun v => layered.withoutBiases (nd h) v.1 v.2⟩
  rw [Graph.finrank_param, hb, add_zero, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  have h1 : ∀ a : NV h, ∑ v : NV h, (if (NG h).adj (a, v).1 (a, v).2 then 1 else 0)
      = if a.1.val + 1 ∈ range (h + 1) then (if a.1.val + 1 = h then 1 else 2) else 0 := by
    intro a
    rw [← card_layer (a.1.val + 1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hadj : a.1.val + 1 = v.1.val
    · have : (NG h).adj a v := hadj
      simp only [this, hadj, ↓reduceIte]
    · have : ¬ (NG h).adj a v := hadj
      simp only [this, hadj, ↓reduceIte]
  rw [Finset.sum_congr rfl fun a _ => h1 a,
    sum_vertex fun i => if i + 1 ∈ range (h + 1) then (if i + 1 = h then 1 else 2) else 0]
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h2 : ∀ i ∈ range m, (if i = m + 1 then 1 else 2)
      * (if i + 1 ∈ range (m + 1 + 1) then (if i + 1 = m + 1 then 1 else 2) else 0) = 4 := by
    intro i hi
    have := Finset.mem_range.mp hi
    have h3 : i ≠ m + 1 := by omega
    have h4 : i + 1 ∈ range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
    have h5 : i + 1 ≠ m + 1 := by omega
    simp only [h3, h4, h5, ↓reduceIte]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

/-- The narrow network has `S = 2(h-1)` hidden neurons. -/
theorem card_hidden (hh : 1 ≤ h) : Fintype.card (NG h).Hidden = 2 * (h - 1) := by
  rw [layered.card_hidden (nd_pos h)]
  have e := Fin.sum_univ_eq_sum_range
    (fun i => if 0 < i ∧ i < h then (if i = h then 1 else 2) else 0) (h + 1)
  have e' : ∑ ℓ : Fin (h + 1), (if 0 < ℓ.val ∧ ℓ.val < h then nd h ℓ else 0)
      = ∑ i ∈ range (h + 1), if 0 < i ∧ i < h then (if i = h then 1 else 2) else 0 := e
  rw [e']
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h2 : ∀ i ∈ range m, (if 0 < i + 1 ∧ i + 1 < m + 1 then
      (if i + 1 = m + 1 then 1 else 2) else 0) = 2 := by
    intro i hi
    have := Finset.mem_range.mp hi
    have h3 : 0 < i + 1 ∧ i + 1 < m + 1 := by omega
    have h5 : i + 1 ≠ m + 1 := by omega
    simp only [h3, h5, and_self, ↓reduceIte]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

/-- **`K(θ) ≤ D - S = 2h`** for the narrow network, at every parameter (Lemma
`app-lem:balances`, through `Graph.lieRank_add_card_hidden_le`). -/
theorem lieRank_le {r : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (θ : NP h) :
    ((NG h).family (fun z => z ^ r) ∅).lieRank θ ≤ 2 * h := by
  have h1 := Graph.lieRank_add_card_hidden_le (G := NG h) (analytic_pow (r := r))
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  rw [finrank_param hh, card_hidden hh] at h1
  omega

/-! ### The `2h` distinguished entries -/

section entries

variable {r : ℕ}

variable (h) in
/-- The source of the distinguished entry `τ = (i, c)`: for `i + 1 < h` the entries
`W_{i+1}[1,2]` (`c = 0`) and `W_{i+1}[2,1]` (`c = 1`); for `i + 1 = h` the entries `W_h[1]`,
`W_h[2]`. -/
def src (τ : Fin h × Fin 2) : NV h :=
  if τ.1.val + 1 < h then vtx h τ.1.val (1 - τ.2.val) else vtx h (h - 1) τ.2.val

variable (h) in
/-- The target of the distinguished entry `τ`. -/
def tgt (τ : Fin h × Fin 2) : NV h :=
  if τ.1.val + 1 < h then vtx h (τ.1.val + 1) τ.2.val else vtx h h 0

variable (h r) in
/-- The power of `t` at the distinguished entry `τ`: `p_ℓ`, `N - p_ℓ` (`ℓ = i + 1 < h`), and
`0`, `N`. -/
def mexp (τ : Fin h × Fin 2) : ℕ :=
  if τ.1.val + 1 < h then (if τ.2.val = 0 then r ^ τ.1.val else r ^ (h - 1) - r ^ τ.1.val)
  else (if τ.2.val = 0 then 0 else r ^ (h - 1))

theorem src_of_lt {τ : Fin h × Fin 2} (hlt : τ.1.val + 1 < h) :
    src h τ = vtx h τ.1.val (1 - τ.2.val) := by simp [src, hlt]

theorem src_of_not_lt {τ : Fin h × Fin 2} (hlt : ¬ τ.1.val + 1 < h) :
    src h τ = vtx h (h - 1) τ.2.val := by simp [src, hlt]

theorem tgt_of_lt {τ : Fin h × Fin 2} (hlt : τ.1.val + 1 < h) :
    tgt h τ = vtx h (τ.1.val + 1) τ.2.val := by simp [tgt, hlt]

theorem tgt_of_not_lt {τ : Fin h × Fin 2} (hlt : ¬ τ.1.val + 1 < h) :
    tgt h τ = vtx h h 0 := by simp [tgt, hlt]

theorem src_fst (τ : Fin h × Fin 2) : (src h τ).1.val = τ.1.val := by
  have := τ.1.isLt
  by_cases hlt : τ.1.val + 1 < h
  · rw [src_of_lt hlt]; exact vtx_fst (by omega) _
  · rw [src_of_not_lt hlt, vtx_fst (by omega)]; omega

theorem tgt_fst (τ : Fin h × Fin 2) : (tgt h τ).1.val = τ.1.val + 1 := by
  have := τ.1.isLt
  by_cases hlt : τ.1.val + 1 < h
  · rw [tgt_of_lt hlt]; exact vtx_fst (by omega) _
  · rw [tgt_of_not_lt hlt, vtx_fst le_rfl]; omega

theorem src_snd (τ : Fin h × Fin 2) :
    (src h τ).2.val = if τ.1.val + 1 < h then 1 - τ.2.val else τ.2.val := by
  have := τ.1.isLt
  have := τ.2.isLt
  by_cases hlt : τ.1.val + 1 < h
  · rw [src_of_lt hlt]
    simp only [hlt, ↓reduceIte]
    exact vtx_snd (by omega) (by omega) (fun e => by omega)
  · rw [src_of_not_lt hlt]
    simp only [hlt, ↓reduceIte]
    exact vtx_snd (by omega) (by omega) (fun e => by omega)

theorem tgt_snd (τ : Fin h × Fin 2) :
    (tgt h τ).2.val = if τ.1.val + 1 < h then τ.2.val else 0 := by
  have := τ.1.isLt
  have := τ.2.isLt
  by_cases hlt : τ.1.val + 1 < h
  · rw [tgt_of_lt hlt]
    simp only [hlt, ↓reduceIte]
    exact vtx_snd (by omega) (by omega) (fun e => by omega)
  · rw [tgt_of_not_lt hlt]
    simp only [hlt, ↓reduceIte]
    exact vtx_snd le_rfl (by omega) (fun _ => rfl)

theorem src_tgt_adj (τ : Fin h × Fin 2) : (src h τ).1.val + 1 = (tgt h τ).1.val := by
  rw [src_fst, tgt_fst]

theorem expo_src_tgt (τ : Fin h × Fin 2) : expo r (src h τ) (tgt h τ) = mexp h r τ := by
  have h1 := τ.1.isLt
  have h2 := τ.2.isLt
  unfold expo mexp
  rw [tgt_fst, src_snd, tgt_snd]
  by_cases hlt : τ.1.val + 1 < h
  · have hne : τ.1.val + 1 ≠ h := by omega
    rcases (by omega : τ.2.val = 0 ∨ τ.2.val = 1) with hc | hc <;>
      simp [hlt, hne, hc]
  · have he : τ.1.val + 1 = h := by omega
    simp [he]

theorem mexp_le (hr : 1 ≤ r) (τ : Fin h × Fin 2) : mexp h r τ ≤ r ^ (h - 1) := by
  rw [← expo_src_tgt]
  exact expo_le hr (src_tgt_adj τ)

/-- The powers of `t` at the `2h` distinguished entries are pairwise different, except for
`p_{h-1} = N - p_{h-1}` if `r = 2` (proof of Proposition `app-m-prop:narrow`). -/
theorem mexp_inj (hr : 2 ≤ r) (τ τ' : Fin h × Fin 2) (e : mexp h r τ = mexp h r τ') :
    τ = τ' ∨ (r = 2 ∧ τ.1.val + 2 = h ∧ τ'.1.val + 2 = h) := by
  have hi := τ.1.isLt
  have hj := τ'.1.isLt
  have hc := τ.2.isLt
  have hc' := τ'.2.isLt
  have hpos : ∀ n, 0 < r ^ n := fun n => Nat.pow_pos (by omega)
  have hlt : ∀ n, n + 1 < h → r ^ n < r ^ (h - 1) := fun n hn =>
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hinj : r ^ τ.1.val = r ^ τ'.1.val → τ.1.val = τ'.1.val := fun e =>
    Nat.pow_right_injective hr e
  have hS : ∀ i j, i + 1 < h → j + 1 < h → r ^ i + r ^ j = r ^ (h - 1) →
      r = 2 ∧ i + 2 = h ∧ j + 2 = h := by
    intro i j hi hj e
    have hN : r ^ (h - 1) = r ^ (h - 2) * r := by rw [← pow_succ]; congr 1; omega
    have h1 : r ^ i ≤ r ^ (h - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ j ≤ r ^ (h - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : r ^ (h - 2) * 2 ≤ r ^ (h - 2) * r := Nat.mul_le_mul_left _ hr
    have h4 : r ^ (h - 2) * r = r ^ (h - 2) * 2 := by omega
    have h5 : r = 2 := Nat.eq_of_mul_eq_mul_left (hpos _) h4
    have h6 : r ^ i = r ^ (h - 2) := by omega
    have h7 : r ^ j = r ^ (h - 2) := by omega
    have h8 : i = h - 2 := Nat.pow_right_injective hr h6
    have h9 : j = h - 2 := Nat.pow_right_injective hr h7
    exact ⟨h5, by omega, by omega⟩
  have p1 := hpos τ.1.val
  have p2 := hpos τ'.1.val
  have p3 := hpos (h - 1)
  have l1 := hlt τ.1.val
  have l2 := hlt τ'.1.val
  have s1 := hS τ.1.val τ'.1.val
  have s2 := hS τ'.1.val τ.1.val
  have key : (τ.1.val = τ'.1.val ∧ τ.2.val = τ'.2.val)
      ∨ (r = 2 ∧ τ.1.val + 2 = h ∧ τ'.1.val + 2 = h) := by
    unfold mexp at e
    split_ifs at e <;> omega
  rcases key with ⟨k1, k2⟩ | k
  · exact Or.inl (Prod.ext (Fin.ext k1) (Fin.ext k2))
  · exact Or.inr k

variable (h) in
/-- The `2h` distinguished entries of a vector of the parameter space. -/
noncomputable def L : NP h →ₗ[ℝ] (Fin h × Fin 2 → ℝ) :=
  LinearMap.pi fun τ =>
    ((Graph.weightL (G := NG h) (src h τ) (tgt h τ) : NP h →L[ℝ] ℝ) : NP h →ₗ[ℝ] ℝ)

theorem L_apply (ξ : NP h) (τ : Fin h × Fin 2) :
    L h ξ τ = Graph.weight ξ (src h τ) (tgt h τ) := by
  simp [L]

theorem L_Xc_star (hr : 1 ≤ r) (hh : 0 < h) (k : Fin (r ^ (h - 1) + 1)) (τ : Fin h × Fin 2) :
    L h (Xc r hh k (θstar h)) τ
      = if (k : ℕ) = mexp h r τ then (r : ℝ) ^ (h - (τ.1.val + 1)) else 0 := by
  rw [L_apply, weight_Xc_star hr hh k (src_tgt_adj τ), expo_src_tgt, tgt_fst]

variable (r) in
/-- The span of the values at `θ_*` of the words of length at most two in the coefficient
fields. -/
def W2 (hh : 0 < h) : Submodule ℝ (NP h) :=
  Submodule.span ℝ {v | ∃ w : List (Fin (r ^ (h - 1) + 1)), w ≠ [] ∧ w.length ≤ 2
    ∧ word (Xc r hh) w (θstar h) = v}

/-- The unit vector of the entry `τ`. -/
def ev (τ : Fin h × Fin 2) : Fin h × Fin 2 → ℝ := fun τ' => if τ = τ' then 1 else 0

theorem Xc_mem_W2 (hh : 0 < h) (k : Fin (r ^ (h - 1) + 1)) : Xc r hh k (θstar h) ∈ W2 r hh :=
  Submodule.subset_span ⟨[k], by simp, by simp, rfl⟩

/-- For an entry whose power of `t` occurs only once, the unit vector is, up to a non-zero
factor, the image of the value of a coefficient field. -/
theorem ev_mem (hr : 2 ≤ r) (hh : 0 < h) (τ : Fin h × Fin 2)
    (hτ : ¬ (r = 2 ∧ τ.1.val + 2 = h)) : ev τ ∈ (W2 r hh).map (L h) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hk : mexp h r τ < r ^ (h - 1) + 1 := Nat.lt_succ_of_le (mexp_le (by omega) τ)
  have e : L h (Xc r hh ⟨mexp h r τ, hk⟩ (θstar h)) = (r : ℝ) ^ (h - (τ.1.val + 1)) • ev τ := by
    funext τ'
    rw [L_Xc_star (by omega) hh]
    by_cases hττ : τ = τ'
    · subst hττ
      simp [ev]
    · have hne : mexp h r τ ≠ mexp h r τ' := fun e => by
        rcases mexp_inj hr τ τ' e with h1 | h1
        · exact hττ h1
        · exact hτ ⟨h1.1, h1.2.1⟩
      simp [ev, hττ, hne]
  have hmem : L h (Xc r hh ⟨mexp h r τ, hk⟩ (θstar h)) ∈ (W2 r hh).map (L h) :=
    Submodule.mem_map_of_mem (Xc_mem_W2 hh _)
  have : ev τ = ((r : ℝ) ^ (h - (τ.1.val + 1)))⁻¹ • L h (Xc r hh ⟨mexp h r τ, hk⟩ (θstar h)) := by
    rw [e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hr0), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hmem

/-- If the unit vectors of the exceptional entries (which exist only for `r = 2`) are in the
image, the `2h` distinguished entries of the values of words of length at most two are
arbitrary, and these values span a space of dimension at least `2h`. -/
theorem le_finrank_W2 (hr : 2 ≤ r) (hh : 0 < h)
    (hexc : ∀ τ : Fin h × Fin 2, r = 2 → τ.1.val + 2 = h → ev τ ∈ (W2 r hh).map (L h)) :
    2 * h ≤ finrank ℝ (W2 r hh) := by
  have htop : (W2 r hh).map (L h) = ⊤ := by
    refine eq_top_iff.mpr fun f _ => ?_
    have hf : f = ∑ τ, f τ • ev τ := pi_eq_sum_univ f
    rw [hf]
    refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
    by_cases hτ : r = 2 ∧ τ.1.val + 2 = h
    · exact hexc τ hτ.1 hτ.2
    · exact ev_mem hr hh τ hτ
  have h1 : finrank ℝ ((W2 r hh).map (L h)) ≤ finrank ℝ (W2 r hh) :=
    Submodule.finrank_map_le _ _
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h1
  omega

end entries

/-! ### Parameters whose first `h - 2` matrices are diagonal -/

section nice

variable {r : ℕ}

/-- The matrices `W_1, …, W_{h-2}` of `θ` are diagonal with second diagonal entry `1`. -/
def Nice (θ : NP h) : Prop :=
  ∀ a v : NV h, a.1.val + 1 = v.1.val → v.1.val + 1 < h →
    (a.2.val ≠ v.2.val → Graph.weight θ a v = 0)
      ∧ (a.2.val = 1 → v.2.val = 1 → Graph.weight θ a v = 1)

/-- The first diagonal entries of `W_1, …, W_{h-2}` are `1`. -/
def Nice1 (θ : NP h) : Prop :=
  ∀ a v : NV h, a.1.val + 1 = v.1.val → v.1.val + 1 < h → a.2.val = 0 → v.2.val = 0 →
    Graph.weight θ a v = 1

theorem pre_nice_below {θ : NP h} (hN : Nice θ) (t : ℝ) {v : NV h} {n : ℕ}
    (hv : v.1.val = n + 1) (hvh : v.1.val + 1 < h) :
    (NG h).pre (fun z => z ^ r) θ (inp h t) v
      = Graph.weight θ (vtx h n v.2.val) v
        * (NG h).act (fun z => z ^ r) θ (inp h t) (vtx h n v.2.val) := by
  have hf : (vtx h n v.2.val).1.val = n := vtx_fst (by omega) _
  have hs : (vtx h n v.2.val).2.val = v.2.val :=
    vtx_snd (by omega) (snd_lt v) (fun e => by omega)
  refine pre_eq_single _ _ _ fun a ha => ?_
  by_cases hadj : a.1.val + 1 = v.1.val
  · exact (hN a v hadj hvh).1 fun e => ha (nv_ext (by rw [hf]; omega) (by rw [hs]; exact e))
  · exact Graph.weight_of_not_adj θ hadj

/-- For such a parameter and `x = (1, t)`: the second neuron of the layer `ℓ ≤ h - 2` has the
activation `t^{p_{ℓ+1}}`, and the activation of the first neuron does not depend on `t`. -/
theorem nice_act {θ : NP h} (hN : Nice θ) (t : ℝ) (v : NV h) (hv : v.1.val + 1 < h) :
    (v.2.val = 1 → (NG h).act (fun z => z ^ r) θ (inp h t) v = t ^ (r ^ v.1.val))
      ∧ (v.2.val = 0 → (NG h).act (fun z => z ^ r) θ (inp h t) v
          = (NG h).act (fun z => z ^ r) θ (inp h 0) v) := by
  suffices H : ∀ n, ∀ v : NV h, v.1.val = n → n + 1 < h →
      (v.2.val = 1 → (NG h).act (fun z => z ^ r) θ (inp h t) v = t ^ (r ^ n))
        ∧ (v.2.val = 0 → (NG h).act (fun z => z ^ r) θ (inp h t) v
            = (NG h).act (fun z => z ^ r) θ (inp h 0) v) by
    simpa using H v.1.val v rfl hv
  intro n
  induction n with
  | zero =>
    intro v hv0 _
    constructor
    · intro h1
      rw [act_input _ t hv0]
      simp [h1]
    · intro h0
      rw [act_input _ t hv0, act_input _ 0 hv0]
      simp [h0]
  | succ n ih =>
    intro v hvn hn
    have hf : (vtx h n v.2.val).1.val = n := vtx_fst (by omega) _
    have hs : (vtx h n v.2.val).2.val = v.2.val :=
      vtx_snd (by omega) (snd_lt v) (fun e => by omega)
    have ihb := ih (vtx h n v.2.val) hf (by omega)
    rw [hs] at ihb
    constructor
    · intro h1
      rw [act_pos _ _ (by omega), pre_nice_below hN t hvn (by omega), ihb.1 h1,
        (hN _ v (by rw [hf]; omega) (by omega)).2 (by rw [hs]; exact h1) h1, one_mul, ← pow_mul,
        pow_succ]
    · intro h0
      rw [act_pos _ _ (by omega), act_pos _ _ (by omega), pre_nice_below hN t hvn (by omega),
        pre_nice_below hN 0 hvn (by omega), ihb.2 h0]

/-- If moreover the first diagonal entries are `1`, the first neuron of every layer
`ℓ ≤ h - 2` has the activation `1`. -/
theorem nice1_act {θ : NP h} (hN : Nice θ) (hN1 : Nice1 θ) (t : ℝ) (v : NV h)
    (hv : v.1.val + 1 < h) (h0 : v.2.val = 0) :
    (NG h).act (fun z => z ^ r) θ (inp h t) v = 1 := by
  suffices H : ∀ n, ∀ v : NV h, v.1.val = n → n + 1 < h → v.2.val = 0 →
      (NG h).act (fun z => z ^ r) θ (inp h t) v = 1 from H v.1.val v rfl hv h0
  intro n
  induction n with
  | zero =>
    intro v hv0 _ h0
    rw [act_input _ t hv0]
    simp [h0]
  | succ n ih =>
    intro v hvn hn h0
    have hf : (vtx h n v.2.val).1.val = n := vtx_fst (by omega) _
    have hs : (vtx h n v.2.val).2.val = v.2.val :=
      vtx_snd (by omega) (snd_lt v) (fun e => by omega)
    rw [act_pos _ _ (by omega), pre_nice_below hN t hvn (by omega),
      ih (vtx h n v.2.val) hf (by omega) (by rw [hs]; exact h0),
      hN1 _ v (by rw [hf]; omega) (by omega) (by rw [hs]; exact h0) h0]
    simp

/-- **The entries of `X_{(1,t)}(θ)` at the matrix `U = W_{h-1}`** (equation
`app-m-eq:Uentries`, for every `r`), for a parameter whose first `h - 2` matrices are diagonal
with second diagonal entry `1`:
`∂f/∂U_{kj} = r o_k (U_{k1} P + U_{k2} Q)^{r-1} · (P or Q)`, with `(P, Q) = a^{h-2}`,
`Q = t^{p_{h-1}}`, and `P` independent of `t`. Indices are counted from `0` here. -/
theorem weight_X_last {θ : NP h} (hN : Nice θ) (hh : 2 ≤ h) (hh0 : 0 < h) (t : ℝ) {j k : ℕ}
    (hj : j < 2) (hk : k < 2) :
    Graph.weight (X r hh0 t θ) (vtx h (h - 2) j) (vtx h (h - 1) k)
      = r * (Graph.weight θ (vtx h (h - 2) 0) (vtx h (h - 1) k)
              * (NG h).act (fun z => z ^ r) θ (inp h 0) (vtx h (h - 2) 0)
            + Graph.weight θ (vtx h (h - 2) 1) (vtx h (h - 1) k) * t ^ (r ^ (h - 2))) ^ (r - 1)
          * Graph.weight θ (vtx h (h - 1) k) (outV h)
          * (if j = 0 then (NG h).act (fun z => z ^ r) θ (inp h 0) (vtx h (h - 2) 0)
              else t ^ (r ^ (h - 2))) := by
  have hf0 : ∀ j, (vtx h (h - 2) j).1.val = h - 2 := fun j => vtx_fst (by omega) _
  have hs0 : ∀ j, j < 2 → (vtx h (h - 2) j).2.val = j := fun j hj =>
    vtx_snd (by omega) hj (fun e => by omega)
  have hfu : (vtx h (h - 1) k).1.val = h - 1 := vtx_fst (by omega) _
  have hact0 := (nice_act (r := r) hN t (vtx h (h - 2) 0) (by rw [hf0]; omega)).2
    (hs0 0 (by omega))
  have hact1 := (nice_act (r := r) hN t (vtx h (h - 2) 1) (by rw [hf0]; omega)).1
    (hs0 1 (by omega))
  rw [hf0] at hact1
  have hpre : (NG h).pre (fun z => z ^ r) θ (inp h t) (vtx h (h - 1) k)
      = Graph.weight θ (vtx h (h - 2) 0) (vtx h (h - 1) k)
          * (NG h).act (fun z => z ^ r) θ (inp h 0) (vtx h (h - 2) 0)
        + Graph.weight θ (vtx h (h - 2) 1) (vtx h (h - 1) k) * t ^ (r ^ (h - 2)) := by
    rw [pre_eq_two _ _ (vtx h (h - 2) 0) (vtx h (h - 2) 1), hact0, hact1]
    · intro e
      have := congrArg (fun w : NV h => w.2.val) e
      simp only [hs0 0 (by omega), hs0 1 (by omega)] at this
      omega
    · intro a ha0 ha1
      refine Graph.weight_of_not_adj θ fun hadj => ?_
      have hadj' : a.1.val + 1 = (vtx h (h - 1) k).1.val := hadj
      rw [hfu] at hadj'
      rcases (by have := snd_lt a; omega : a.2.val = 0 ∨ a.2.val = 1) with hc | hc
      · exact ha0 (nv_ext (by rw [hf0]; omega) (by rw [hs0 0 (by omega)]; exact hc))
      · exact ha1 (nv_ext (by rw [hf0]; omega) (by rw [hs0 1 (by omega)]; exact hc))
  rw [weight_X, hf0, hfu, back_last _ _ (by rw [hfu]; omega), hpre]
  have e : h - 2 + 1 = h - 1 := by omega
  simp only [e, ↓reduceIte]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [hact0]; simp
  · rw [hact1]; simp

end nice

/-! ### The bracket for `r = 2` -/

section quadratic

theorem hasDerivAt_weight_line {Y : NP h → NP h} (hY : Differentiable ℝ Y) (θ ξ : NP h)
    (a v : NV h) :
    HasDerivAt (fun s : ℝ => Graph.weight (Y (θ + s • ξ)) a v)
      (Graph.weight (fderiv ℝ Y θ ξ) a v) 0 := by
  have h1 : HasFDerivAt Y (fderiv ℝ Y θ) (θ + (0 : ℝ) • ξ) := by simpa using (hY θ).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ ξ 0)
  have h3 := (Graph.weightL (G := NG h) a v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  simpa [Function.comp_def] using h3

theorem weight_sub' (ξ ζ : NP h) (a v : NV h) :
    Graph.weight (ξ - ζ) a v = Graph.weight ξ a v - Graph.weight ζ a v := by
  rw [← Graph.weightL_apply, map_sub, Graph.weightL_apply, Graph.weightL_apply]

theorem expo_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) {a v : NV h} (hadj : a.1.val + 1 = v.1.val) :
    expo r a v = 0 ↔ a.2.val = 0 ∧ (v.1.val = h ∨ v.2.val = 0) := by
  have hvh : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt
  have p1 : 0 < r ^ (v.1.val - 1) := Nat.pow_pos (by omega)
  have p2 : 0 < r ^ (h - 1) := Nat.pow_pos (by omega)
  have p3 : v.1.val < h → r ^ (v.1.val - 1) < r ^ (h - 1) := fun hlt =>
    Nat.pow_lt_pow_right (by omega) (by omega)
  unfold expo
  split_ifs <;> omega

/-- For `r = 2` the power `N/2 = 2^{h-2}` occurs exactly at the two off-diagonal entries of
`W_{h-1}`. -/
theorem expo_eq_half_iff (hh : 2 ≤ h) {a v : NV h} (hadj : a.1.val + 1 = v.1.val) :
    expo 2 a v = 2 ^ (h - 2) ↔ v.1.val + 1 = h ∧ a.2.val ≠ v.2.val := by
  have hvh : v.1.val ≤ h := Nat.lt_succ_iff.mp v.1.isLt
  have ha := snd_lt a
  have hv := snd_lt v
  have hN : 2 ^ (h - 1) = 2 ^ (h - 2) * 2 := by rw [← pow_succ]; congr 1; omega
  have p1 : 0 < 2 ^ (v.1.val - 1) := Nat.pow_pos (by omega)
  have p2 : 0 < 2 ^ (h - 2) := Nat.pow_pos (by omega)
  have p3 : v.1.val + 1 < h → 2 ^ (v.1.val - 1) < 2 ^ (h - 2) := fun hlt =>
    Nat.pow_lt_pow_right (by omega) (by omega)
  have p4 : v.1.val + 1 = h → 2 ^ (v.1.val - 1) = 2 ^ (h - 2) := fun e => by
    congr 1; omega
  unfold expo
  split_ifs <;> omega

/-- The index `0`. -/
def k0 (h : ℕ) : Fin (2 ^ (h - 1) + 1) := ⟨0, Nat.succ_pos _⟩

/-- The index `N/2 = 2^{h-2}`. -/
def kA (hh : 2 ≤ h) : Fin (2 ^ (h - 1) + 1) :=
  ⟨2 ^ (h - 2), Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem pos_of_two_le (hh : 2 ≤ h) : 0 < h := by omega

variable (hh : 2 ≤ h)

include hh in
/-- The parameters on the line `θ_* + s X^{(0)}(θ_*)` have diagonal matrices
`W_1, …, W_{h-2}` with second diagonal entry `1`. -/
theorem nice_line0 (s : ℝ) :
    Nice (θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h)) := by
  intro a v hadj hlt
  have hne : v.1.val ≠ h := by omega
  have hE := weight_Xc_star (r := 2) (by omega) (pos_of_two_le hh) (k0 h) hadj
  have hz := expo_eq_zero_iff (r := 2) (by omega) hadj
  have hk : ((k0 h : Fin (2 ^ (h - 1) + 1)) : ℕ) = 0 := rfl
  simp only [Graph.weight_add, Graph.weight_smul, weight_star, hadj, ↓reduceIte, hne, false_or, hE,
    hk]
  constructor
  · intro hav
    have : ¬ (0 = expo 2 a v) := fun e => by have := hz.mp e.symm; omega
    simp [hav, this]
  · intro ha1 hv1
    have : ¬ (0 = expo 2 a v) := fun e => by have := hz.mp e.symm; omega
    simp [ha1, hv1, this]

include hh in
/-- The parameters on the line `θ_* + s X^{(N/2)}(θ_*)`, `r = 2`, have identity matrices
`W_1, …, W_{h-2}`. -/
theorem nice_lineA (s : ℝ) :
    Nice (θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))
      ∧ Nice1 (θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) := by
  have key : ∀ a v : NV h, a.1.val + 1 = v.1.val → v.1.val + 1 < h →
      Graph.weight (θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) a v
        = if a.2.val = v.2.val then 1 else 0 := by
    intro a v hadj hlt
    have hne : v.1.val ≠ h := by omega
    have hE := weight_Xc_star (r := 2) (by omega) (pos_of_two_le hh) (kA hh) hadj
    have hz := expo_eq_half_iff hh hadj
    have : ¬ (2 ^ (h - 2) = expo 2 a v) := fun e => by have := hz.mp e.symm; omega
    have hk : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
    simp only [Graph.weight_add, Graph.weight_smul, weight_star, hadj, ↓reduceIte, hne, false_or,
      hE, hk, this, mul_zero, add_zero]
  constructor
  · intro a v hadj hlt
    rw [key a v hadj hlt]
    constructor
    · intro hav; simp [hav]
    · intro ha1 hv1; simp [ha1, hv1]
  · intro a v hadj hlt ha0 hv0
    rw [key a v hadj hlt]
    simp [ha0, hv0]

/-- The weights of `θ_* + s ξ` between the last two hidden layers and to the output, when `ξ`
is the value at `θ_*` of a coefficient field. -/
theorem weight_line_last (k : Fin (2 ^ (h - 1) + 1)) (s : ℝ) {ℓ j c : ℕ}
    (hℓ : ℓ + 1 < h) (hj : j < 2) (hc : c < 2) :
    Graph.weight (θstar h + s • Xc 2 (pos_of_two_le hh) k (θstar h))
        (vtx h ℓ j) (vtx h (ℓ + 1) c)
      = (if j = c then 1 else 0)
        + s * (if (k : ℕ) = (if c = 0 then 0 else 2 ^ (h - 1) - 2 ^ ℓ)
              + (if j = 0 then 0 else 2 ^ ℓ) then (2 : ℝ) ^ (h - (ℓ + 1)) else 0) := by
  have hf : (vtx h ℓ j).1.val = ℓ := vtx_fst (by omega) _
  have hs : (vtx h ℓ j).2.val = j := vtx_snd (by omega) hj (fun e => by omega)
  have hf' : (vtx h (ℓ + 1) c).1.val = ℓ + 1 := vtx_fst (by omega) _
  have hs' : (vtx h (ℓ + 1) c).2.val = c := vtx_snd (by omega) hc (fun e => by omega)
  have hadj : (vtx h ℓ j).1.val + 1 = (vtx h (ℓ + 1) c).1.val := by rw [hf, hf']
  have hne : ℓ + 1 ≠ h := by omega
  rw [Graph.weight_add, Graph.weight_smul, weight_star,
    weight_Xc_star (r := 2) (by omega) (pos_of_two_le hh) k hadj]
  simp only [expo, hf, hs, hf', hs', hne, ↓reduceIte, false_or, Nat.add_sub_cancel,
    Nat.cast_ofNat]

theorem weight_line_out (k : Fin (2 ^ (h - 1) + 1)) (s : ℝ) {j : ℕ} (hj : j < 2) :
    Graph.weight (θstar h + s • Xc 2 (pos_of_two_le hh) k (θstar h)) (vtx h (h - 1) j) (outV h)
      = 1 + s * (if (k : ℕ) = (if j = 0 then 0 else 2 ^ (h - 1)) then 1 else 0) := by
  have hf : (vtx h (h - 1) j).1.val = h - 1 := vtx_fst (by omega) _
  have hs : (vtx h (h - 1) j).2.val = j := vtx_snd (by omega) hj (fun e => by omega)
  have hadj : (vtx h (h - 1) j).1.val + 1 = (outV h).1.val := by rw [hf, outV_fst]; omega
  have e : h - 1 + 1 = h := by omega
  rw [Graph.weight_add, Graph.weight_smul, weight_star,
    weight_Xc_star (r := 2) (by omega) (pos_of_two_le hh) k hadj]
  simp only [expo, hf, hs, outV_fst, e, ↓reduceIte, true_or, Nat.sub_self, pow_zero]

include hh in
theorem pow_facts : 0 < 2 ^ (h - 2) ∧ 2 ^ (h - 1) = 2 ^ (h - 2) + 2 ^ (h - 2) := by
  refine ⟨Nat.pow_pos (by omega), ?_⟩
  have : 2 ^ (h - 1) = 2 ^ (h - 2) * 2 := by rw [← pow_succ]; congr 1; omega
  omega

/-- The entry `U_{cj}` of `U = W_{h-1}` (indices from `0`). -/
noncomputable def Uw (θ : NP h) (j c : ℕ) : ℝ :=
  Graph.weight θ (vtx h (h - 2) j) (vtx h (h - 1) c)

/-- The entry `o_c` of `W_h`. -/
noncomputable def Ow (θ : NP h) (c : ℕ) : ℝ := Graph.weight θ (vtx h (h - 1) c) (outV h)

/-- The first activation `P` of the layer `h - 2`; it does not depend on `t`. -/
noncomputable def Pv (θ : NP h) : ℝ :=
  (NG h).act (fun z => z ^ 2) θ (inp h 0) (vtx h (h - 2) 0)

/-- The first column of `U` in the coefficient fields, `r = 2` (from `app-m-eq:Uentries`):
`∂f/∂U_{c1} = 2 o_c (U_{c1} P² + U_{c2} P t^{N/2})`. -/
theorem weight_Xc_last0 {θ : NP h} (hN : Nice θ) (k : Fin (2 ^ (h - 1) + 1)) {c : ℕ}
    (hc : c < 2) :
    Graph.weight (Xc 2 (pos_of_two_le hh) k θ) (vtx h (h - 2) 0) (vtx h (h - 1) c)
      = (if (k : ℕ) = 0 then 2 * Uw θ 0 c * Pv θ * Ow θ c * Pv θ else 0)
        + (if (k : ℕ) = 2 ^ (h - 2) then 2 * Uw θ 1 c * Ow θ c * Pv θ else 0) := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  rw [weight_Xc]
  have e : (fun t => Graph.weight (X 2 (pos_of_two_le hh) t θ) (vtx h (h - 2) 0)
        (vtx h (h - 1) c))
      = fun t => (2 * Uw θ 0 c * Pv θ * Ow θ c * Pv θ) * t ^ 0
          + (2 * Uw θ 1 c * Ow θ c * Pv θ) * t ^ (2 ^ (h - 2)) := by
    funext t
    rw [weight_X_last hN hh _ t (by omega) hc]
    simp only [Uw, Ow, Pv, Nat.cast_ofNat, Nat.reduceSub, pow_one, ↓reduceIte, pow_zero, mul_one]
    ring
  rw [e, interp_add, interp_monomial (Nat.zero_le _), interp_monomial (by omega)]

/-- The second column of `U` in the coefficient fields, `r = 2`:
`∂f/∂U_{c2} = 2 o_c (U_{c1} P t^{N/2} + U_{c2} t^N)`. -/
theorem weight_Xc_last1 {θ : NP h} (hN : Nice θ) (k : Fin (2 ^ (h - 1) + 1)) {c : ℕ}
    (hc : c < 2) :
    Graph.weight (Xc 2 (pos_of_two_le hh) k θ) (vtx h (h - 2) 1) (vtx h (h - 1) c)
      = (if (k : ℕ) = 2 ^ (h - 2) then 2 * Uw θ 0 c * Pv θ * Ow θ c else 0)
        + (if (k : ℕ) = 2 ^ (h - 2) + 2 ^ (h - 2) then 2 * Uw θ 1 c * Ow θ c else 0) := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  rw [weight_Xc]
  have e : (fun t => Graph.weight (X 2 (pos_of_two_le hh) t θ) (vtx h (h - 2) 1)
        (vtx h (h - 1) c))
      = fun t => (2 * Uw θ 0 c * Pv θ * Ow θ c) * t ^ (2 ^ (h - 2))
          + (2 * Uw θ 1 c * Ow θ c) * t ^ (2 ^ (h - 2) + 2 ^ (h - 2)) := by
    funext t
    rw [weight_X_last hN hh _ t (by omega) hc]
    simp only [Uw, Ow, Pv, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_ne_zero, ↓reduceIte, pow_add]
    ring
  rw [e, interp_add, interp_monomial (by omega), interp_monomial (by omega)]

/-- The point `θ_* + s X^{(0)}(θ_*)`. -/
noncomputable def θ0 (s : ℝ) : NP h := θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h)

/-- The point `θ_* + s X^{(N/2)}(θ_*)`. -/
noncomputable def θA (s : ℝ) : NP h := θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)

theorem Uw_θ0 (s : ℝ) {j c : ℕ} (hj : j < 2) (hc : c < 2) :
    Uw (θ0 hh s) j c = if j = 0 ∧ c = 0 then 1 + 2 * s else if j = c then 1 else 0 := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have e : h - 2 + 1 = h - 1 := by omega
  have e2 : h - (h - 1) = 1 := by omega
  have hk : ((k0 h : Fin (2 ^ (h - 1) + 1)) : ℕ) = 0 := rfl
  have := weight_line_last hh (k0 h) s (ℓ := h - 2) (by omega) hj hc
  rw [e, e2, hk] at this
  unfold Uw θ0
  rw [this]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    simp [hN2, hm.ne, hm.ne', hmm, mul_comm]

theorem Ow_θ0 (s : ℝ) {c : ℕ} (hc : c < 2) :
    Ow (θ0 hh s) c = if c = 0 then 1 + s else 1 := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have hk : ((k0 h : Fin (2 ^ (h - 1) + 1)) : ℕ) = 0 := rfl
  unfold Ow θ0
  rw [weight_line_out hh (k0 h) s hc, hk]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp [hN2, hm.ne, hm.ne', hmm]

theorem Uw_θA (s : ℝ) {j c : ℕ} (hj : j < 2) (hc : c < 2) :
    Uw (θA hh s) j c = if j = c then 1 else 2 * s := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have e : h - 2 + 1 = h - 1 := by omega
  have e2 : h - (h - 1) = 1 := by omega
  have hk : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
  have := weight_line_last hh (kA hh) s (ℓ := h - 2) (by omega) hj hc
  rw [e, e2, hk] at this
  unfold Uw θA
  rw [this]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    simp [hN2, hm.ne, hm.ne', hmm, mul_comm]

theorem Ow_θA (s : ℝ) {c : ℕ} (hc : c < 2) : Ow (θA hh s) c = 1 := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have hk : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
  unfold Ow θA
  rw [weight_line_out hh (kA hh) s hc, hk]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp [hN2, hm.ne, hm.ne', hmm]

theorem Pv_θA (s : ℝ) : Pv (θA hh s) = 1 := by
  have hf : (vtx h (h - 2) 0).1.val = h - 2 := vtx_fst (by omega) _
  have hs : (vtx h (h - 2) 0).2.val = 0 :=
    vtx_snd (ℓ := h - 2) (k := 0) (by omega) (by omega) (fun _ => rfl)
  exact nice1_act (nice_lineA hh s).1 (nice_lineA hh s).2 0 _ (by rw [hf]; omega) hs

include hh in
theorem Pv_star : Pv (θstar h) = 1 := by
  have hf : (vtx h (h - 2) 0).1.val = h - 2 := vtx_fst (by omega) _
  have hs : (vtx h (h - 2) 0).2.val = 0 :=
    vtx_snd (ℓ := h - 2) (k := 0) (by omega) (by omega) (fun _ => rfl)
  unfold Pv
  rw [act_star 0 _ (by rw [hf]; omega)]
  simp [hs]

/-- The number `π'(0)` of the paper: the derivative at `s = 0` of
`π(s) = P(θ_* + s X^{(0)}(θ_*))`. -/
noncomputable def piDeriv : ℝ :=
  fderiv ℝ (fun θ : NP h => Pv θ) (θstar h) (Xc 2 (pos_of_two_le hh) (k0 h) (θstar h))

theorem hasDerivAt_Pv : HasDerivAt (fun s : ℝ => Pv (θ0 hh s)) (piDeriv hh) 0 := by
  have hd : DifferentiableAt ℝ (fun θ : NP h => Pv θ) (θstar h) :=
    ((NG h).hasFDerivAt_act (differentiable_pow 2) (θstar h) (inp h 0) _).differentiableAt
  have h1 : HasFDerivAt (fun θ : NP h => Pv θ) (fderiv ℝ (fun θ : NP h => Pv θ) (θstar h))
      (θstar h + (0 : ℝ) • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h)) := by
    simpa using hd.hasFDerivAt
  exact h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line (θstar h) _ 0)

/-- The bracket `[X^{(0)}, X^{(N/2)}](θ_*)`, `r = 2`. -/
noncomputable def Bv : NP h :=
  word (Xc 2 (pos_of_two_le hh)) [k0 h, kA hh] (θstar h)

theorem weight_Bv (a v : NV h) :
    Graph.weight (Bv hh) a v
      = Graph.weight (fderiv ℝ (Xc 2 (pos_of_two_le hh) (kA hh)) (θstar h)
          (Xc 2 (pos_of_two_le hh) (k0 h) (θstar h))) a v
        - Graph.weight (fderiv ℝ (Xc 2 (pos_of_two_le hh) (k0 h)) (θstar h)
          (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))) a v := by
  rw [← weight_sub']
  rfl

/-- **The entry `U_{12}` of `[X^{(0)}, X^{(N/2)}](θ_*)` is `6 + 2π'(0)`** (proof of Proposition
`app-m-prop:narrow`, case `r = 2`). -/
theorem weight_Bv_12 :
    Graph.weight (Bv hh) (vtx h (h - 2) 1) (vtx h (h - 1) 0) = 6 + 2 * piDeriv hh := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have hkA : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
  have hk0 : ((k0 h : Fin (2 ^ (h - 1) + 1)) : ℕ) = 0 := rfl
  have d1 := hasDerivAt_weight_line (contDiff_Xc (r := 2) (pos_of_two_le hh) (kA hh)).differentiable_top
    (θstar h) (Xc 2 (pos_of_two_le hh) (k0 h) (θstar h)) (vtx h (h - 2) 1) (vtx h (h - 1) 0)
  have d2 := hasDerivAt_weight_line (contDiff_Xc (r := 2) (pos_of_two_le hh) (k0 h)).differentiable_top
    (θstar h) (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) (vtx h (h - 2) 1) (vtx h (h - 1) 0)
  have f1 : (fun s : ℝ => Graph.weight (Xc 2 (pos_of_two_le hh) (kA hh)
        (θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h))) (vtx h (h - 2) 1)
        (vtx h (h - 1) 0))
      = fun s => (2 * (1 + 2 * s) * (1 + s)) * Pv (θ0 hh s) := by
    funext s
    have := weight_Xc_last1 hh (nice_line0 hh s) (kA hh) (c := 0) (by omega)
    rw [show θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h) = θ0 hh s from rfl] at this ⊢
    rw [this, Uw_θ0 hh s (by omega) (by omega), Uw_θ0 hh s (j := 1) (by omega) (by omega),
      Ow_θ0 hh s (by omega), hkA]
    simp [hm.ne', hm.ne, hmm]
    ring
  have f2 : (fun s : ℝ => Graph.weight (Xc 2 (pos_of_two_le hh) (k0 h)
        (θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))) (vtx h (h - 2) 1)
        (vtx h (h - 1) 0))
      = fun _ => 0 := by
    funext s
    have := weight_Xc_last1 hh (nice_lineA hh s).1 (k0 h) (c := 0) (by omega)
    rw [this, hk0]
    simp [hm.ne', hm.ne, hmm]
  rw [f1] at d1
  rw [f2] at d2
  have hg : HasDerivAt (fun s : ℝ => 2 * (1 + 2 * s) * (1 + s)) 6 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add 1).const_mul (2 : ℝ)).mul
      ((hasDerivAt_id (0 : ℝ)).const_add 1)
    convert h using 1 <;> first | rfl | norm_num
  have h3 := hg.mul (hasDerivAt_Pv hh)
  have e1 := d1.unique h3
  have e2 := d2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hP0 : Pv (θ0 hh 0) = 1 := by
    rw [show θ0 hh 0 = θstar h by simp [θ0]]
    exact Pv_star hh
  rw [weight_Bv, e1, e2, hP0]
  ring

/-- **The entry `U_{21}` of `[X^{(0)}, X^{(N/2)}](θ_*)` is `2π'(0) - 4`** (proof of Proposition
`app-m-prop:narrow`, case `r = 2`). -/
theorem weight_Bv_21 :
    Graph.weight (Bv hh) (vtx h (h - 2) 0) (vtx h (h - 1) 1) = 2 * piDeriv hh - 4 := by
  obtain ⟨hm, hN2⟩ := pow_facts hh
  have hmm : ¬ (0 = 2 ^ (h - 2) + 2 ^ (h - 2)) := by omega
  have hkA : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
  have hk0 : ((k0 h : Fin (2 ^ (h - 1) + 1)) : ℕ) = 0 := rfl
  have d1 := hasDerivAt_weight_line (contDiff_Xc (r := 2) (pos_of_two_le hh) (kA hh)).differentiable_top
    (θstar h) (Xc 2 (pos_of_two_le hh) (k0 h) (θstar h)) (vtx h (h - 2) 0) (vtx h (h - 1) 1)
  have d2 := hasDerivAt_weight_line (contDiff_Xc (r := 2) (pos_of_two_le hh) (k0 h)).differentiable_top
    (θstar h) (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) (vtx h (h - 2) 0) (vtx h (h - 1) 1)
  have f1 : (fun s : ℝ => Graph.weight (Xc 2 (pos_of_two_le hh) (kA hh)
        (θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h))) (vtx h (h - 2) 0)
        (vtx h (h - 1) 1))
      = fun s => 2 * Pv (θ0 hh s) := by
    funext s
    have := weight_Xc_last0 hh (nice_line0 hh s) (kA hh) (c := 1) (by omega)
    rw [show θstar h + s • Xc 2 (pos_of_two_le hh) (k0 h) (θstar h) = θ0 hh s from rfl] at this ⊢
    rw [this, Uw_θ0 hh s (by omega) (by omega), Uw_θ0 hh s (j := 1) (by omega) (by omega),
      Ow_θ0 hh s (by omega), hkA]
    simp [hm.ne', hm.ne, hmm]
  have f2 : (fun s : ℝ => Graph.weight (Xc 2 (pos_of_two_le hh) (k0 h)
        (θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))) (vtx h (h - 2) 0)
        (vtx h (h - 1) 1))
      = fun s => 4 * s := by
    funext s
    have := weight_Xc_last0 hh (nice_lineA hh s).1 (k0 h) (c := 1) (by omega)
    rw [show θstar h + s • Xc 2 (pos_of_two_le hh) (kA hh) (θstar h) = θA hh s from rfl] at this ⊢
    rw [this, Uw_θA hh s (by omega) (by omega), Uw_θA hh s (j := 1) (by omega) (by omega),
      Ow_θA hh s (by omega), Pv_θA, hk0]
    simp [hm.ne', hm.ne, hmm]
    ring
  rw [f1] at d1
  rw [f2] at d2
  have h3 := (hasDerivAt_Pv hh).const_mul (2 : ℝ)
  have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ)
  have e1 := d1.unique h3
  have e2 := d2.unique h4
  rw [weight_Bv, e1, e2]

/-- The two exceptional entries `U_{12}` (`c = 0`) and `U_{21}` (`c = 1`). -/
def τa (c : Fin 2) : Fin h × Fin 2 := (⟨h - 2, by omega⟩, c)

theorem src_τa (c : Fin 2) : src h (τa hh c) = vtx h (h - 2) (1 - c.val) :=
  src_of_lt (τ := τa hh c) (by simp only [τa]; omega)

theorem tgt_τa (c : Fin 2) : tgt h (τa hh c) = vtx h (h - 1) c.val := by
  have e : h - 2 + 1 = h - 1 := by omega
  rw [tgt_of_lt (τ := τa hh c) (by simp only [τa]; omega)]
  simp only [τa, e]

theorem exc_cases (τ : Fin h × Fin 2) (hτ : τ.1.val + 2 = h) : τ = τa hh 0 ∨ τ = τa hh 1 := by
  have h2 := τ.2.isLt
  rcases (by omega : τ.2.val = 0 ∨ τ.2.val = 1) with hc | hc
  · exact Or.inl (Prod.ext (Fin.ext (by simp only [τa]; omega)) (Fin.ext (by simp [τa, hc])))
  · exact Or.inr (Prod.ext (Fin.ext (by simp only [τa]; omega)) (Fin.ext (by simp [τa, hc])))

theorem τa_ne : τa hh 0 ≠ τa hh 1 := fun e => by
  have := congrArg (fun τ : Fin h × Fin 2 => τ.2.val) e
  simp [τa] at this

include hh in
theorem mexp_eq_half_iff (τ : Fin h × Fin 2) : mexp h 2 τ = 2 ^ (h - 2) ↔ τ.1.val + 2 = h := by
  have h1 := τ.1.isLt
  have h2 := τ.2.isLt
  rw [← expo_src_tgt, expo_eq_half_iff hh (src_tgt_adj τ), tgt_fst, src_snd, tgt_snd]
  constructor
  · intro h'; omega
  · intro h'
    refine ⟨by omega, ?_⟩
    have hlt : τ.1.val + 1 < h := by omega
    simp only [hlt, ↓reduceIte]
    omega

/-- **For `r = 2` the unit vectors of the two exceptional entries are in the image**: they are
combinations of `X^{(N/2)}(θ_*)`, of `[X^{(0)}, X^{(N/2)}](θ_*)` and of the values of the
coefficient fields with only one non-zero distinguished entry. The determinant is
`2 (6 + 2π'(0)) - 2 (2π'(0) - 4) = 20`. -/
theorem ev_exc (τ : Fin h × Fin 2) (hτ : τ.1.val + 2 = h) :
    ev τ ∈ (W2 2 (pos_of_two_le hh)).map (L h) := by
  set M := (W2 2 (pos_of_two_le hh)).map (L h) with hM
  have hBmem : L h (Bv hh) ∈ M :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨[k0 h, kA hh], by simp, by simp, rfl⟩)
  have hCmem : L h (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) ∈ M :=
    Submodule.mem_map_of_mem (Xc_mem_W2 _ _)
  have hkA : ((kA hh : Fin (2 ^ (h - 1) + 1)) : ℕ) = 2 ^ (h - 2) := rfl
  -- the values of `L C`
  have hC : ∀ τ', L h (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h)) τ'
      = if τ'.1.val + 2 = h then 2 else 0 := by
    intro τ'
    rw [L_Xc_star (by omega), hkA]
    by_cases h1 : τ'.1.val + 2 = h
    · have e : h - (τ'.1.val + 1) = 1 := by omega
      simp [h1, (mexp_eq_half_iff hh τ').mpr h1, e]
    · have : ¬ (2 ^ (h - 2) = mexp h 2 τ') := fun e => h1 ((mexp_eq_half_iff hh τ').mp e.symm)
      simp [h1, this]
  -- remove the other entries of `L B`
  set g : Fin h × Fin 2 → ℝ := fun τ' => if τ'.1.val + 2 = h then 0 else L h (Bv hh) τ' with hg
  have hgmem : g ∈ M := by
    have : g = ∑ τ', g τ' • ev τ' := pi_eq_sum_univ g
    rw [this]
    refine Submodule.sum_mem _ fun τ' _ => ?_
    by_cases h1 : τ'.1.val + 2 = h
    · have : g τ' = 0 := by simp [hg, h1]
      rw [this, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (ev_mem (by omega) _ τ' fun h2 => h1 h2.2)
  have hamem : L h (Bv hh) - g ∈ M := Submodule.sub_mem _ hBmem hgmem
  have hB0 : L h (Bv hh) (τa hh 0) = 6 + 2 * piDeriv hh := by
    rw [L_apply, src_τa, tgt_τa]
    exact weight_Bv_12 hh
  have hB1 : L h (Bv hh) (τa hh 1) = 2 * piDeriv hh - 4 := by
    rw [L_apply, src_τa, tgt_τa]
    exact weight_Bv_21 hh
  have h0 : (τa hh 0).1.val + 2 = h := by simp only [τa]; omega
  have h1 : (τa hh 1).1.val + 2 = h := by simp only [τa]; omega
  have key0 : ev (τa hh 0) = (1 / 10 : ℝ) • ((L h (Bv hh) - g)
      + (2 - piDeriv hh) • L h (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))) := by
    funext τ'
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hC, hg, ev]
    by_cases e0 : τ' = τa hh 0
    · rw [e0]
      simp only [h0, ↓reduceIte, hB0]
      ring
    · by_cases e1 : τ' = τa hh 1
      · rw [e1]
        simp only [h1, ↓reduceIte, hB1, τa_ne hh]
        ring
      · have hne : ¬ τ'.1.val + 2 = h := fun e => by
          rcases exc_cases hh τ' e with h | h
          · exact e0 h
          · exact e1 h
        simp only [hne, ↓reduceIte, Ne.symm e0]
        ring
  have key1 : ev (τa hh 1) = (1 / 2 : ℝ) • L h (Xc 2 (pos_of_two_le hh) (kA hh) (θstar h))
      - ev (τa hh 0) := by
    funext τ'
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hC, ev]
    by_cases e0 : τ' = τa hh 0
    · rw [e0]
      simp only [h0, ↓reduceIte, (τa_ne hh).symm]
      ring
    · by_cases e1 : τ' = τa hh 1
      · rw [e1]
        simp only [h1, ↓reduceIte, τa_ne hh]
        ring
      · have hne : ¬ τ'.1.val + 2 = h := fun e => by
          rcases exc_cases hh τ' e with h | h
          · exact e0 h
          · exact e1 h
        simp only [hne, ↓reduceIte, Ne.symm e0, Ne.symm e1]
        ring
  have m0 : ev (τa hh 0) ∈ M := by
    rw [key0]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hamem (Submodule.smul_mem _ _ hCmem))
  have m1 : ev (τa hh 1) ∈ M := by
    rw [key1]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hCmem) m0
  rcases exc_cases hh τ hτ with rfl | rfl
  · exact m0
  · exact m1

end quadratic

/-! ### Proposition `app-m-prop:narrow` -/

section main

variable {r : ℕ}

theorem two_mul_le_finrank_W2 (hr : 2 ≤ r) (hh : 2 ≤ h) :
    2 * h ≤ finrank ℝ (W2 r (pos_of_two_le hh)) :=
  le_finrank_W2 hr _ fun τ hr2 hτ => by
    subst hr2
    exact ev_exc hh τ hτ

theorem W2_le_lieEval (hh : 0 < h) : W2 r hh ≤ lieEval (Xc r hh) (θstar h) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, -, rfl⟩
  exact (lieSpan_word _ hw).mem_lieEval _

theorem lieEval_Xc_le (hh : 0 < h) :
    lieEval (Xc r hh) (θstar h)
      ≤ lieEval ((NG h).family (fun z => z ^ r) ∅).gens (θstar h) := by
  refine lieEval_mono (fun k => ?_) _
  refine lieSpan_coeffField (fun t => ?_) _ k
  exact LieSpan.gen (B := ((NG h).family (fun z => z ^ r) ∅).gens) (inp h t, outO hh)

theorem finrank_gens_le (hr : 1 ≤ r) (hh : 1 ≤ h) :
    finrank ℝ (lieEval ((NG h).family (fun z => z ^ r) ∅).gens (θstar h)) ≤ 2 * h := by
  have h2 := lieRank_le (r := r) hr hh (θstar h)
  rw [Family.lieRank_eq] at h2
  exact h2

/-- **Proposition `app-m-prop:narrow`**, first part: for the network `(2, …, 2, 1)` with the
activation `z^r`, every `r ≥ 2` and `h ≥ 2`, the values at `θ_*` of the coefficient fields
`X^{(0)}, …, X^{(N)}` and of their brackets (words of length at most two) span the evaluation
at `θ_*` of the Lie algebra generated by the coefficient fields. -/
theorem narrow_span (hr : 2 ≤ r) (hh : 2 ≤ h) :
    Submodule.span ℝ {v | ∃ w : List (Fin (r ^ (h - 1) + 1)), w ≠ [] ∧ w.length ≤ 2
        ∧ word (Xc r (pos_of_two_le hh)) w (θstar h) = v}
      = lieEval (Xc r (pos_of_two_le hh)) (θstar h) := by
  refine Submodule.eq_of_le_of_finrank_le (W2_le_lieEval _) ?_
  have h1 := Submodule.finrank_mono (lieEval_Xc_le (r := r) (pos_of_two_le hh))
  exact (h1.trans (finrank_gens_le (by omega) (by omega))).trans (two_mul_le_finrank_W2 hr hh)

/-- **Proposition `app-m-prop:narrow`**, second part: this space has the dimension
`2h = D - S`. -/
theorem finrank_lieEval_Xc (hr : 2 ≤ r) (hh : 2 ≤ h) :
    finrank ℝ (lieEval (Xc r (pos_of_two_le hh)) (θstar h)) = 2 * h := by
  have h0 := Submodule.finrank_mono (W2_le_lieEval (r := r) (pos_of_two_le hh))
  have h1 := Submodule.finrank_mono (lieEval_Xc_le (r := r) (pos_of_two_le hh))
  exact le_antisymm (h1.trans (finrank_gens_le (by omega) (by omega)))
    ((two_mul_le_finrank_W2 hr hh).trans h0)

/-- **Proposition `app-m-prop:narrow`**, for the network itself: `K(θ_*) = 2h`. -/
theorem lieRank_star (hr : 2 ≤ r) (hh : 2 ≤ h) :
    ((NG h).family (fun z => z ^ r) ∅).lieRank (θstar h) = 2 * h := by
  refine le_antisymm (lieRank_le (by omega) (by omega) _) ?_
  have h1 := Submodule.finrank_mono (lieEval_Xc_le (r := r) (pos_of_two_le hh))
  rw [finrank_lieEval_Xc hr hh] at h1
  rw [Family.lieRank_eq]
  exact h1

/-- `K(θ_*) = D - S` for the narrow network: `D = 4(h-1) + 2` parameters and `S = 2(h-1)`
hidden neurons. -/
theorem lieRank_star_eq (hr : 2 ≤ r) (hh : 2 ≤ h) :
    ((NG h).family (fun z => z ^ r) ∅).lieRank (θstar h)
      = finrank ℝ (NP h) - Fintype.card (NG h).Hidden := by
  rw [lieRank_star hr hh, finrank_param (by omega), card_hidden (by omega)]
  omega

end main

end Narrow

end ConservationLaws
