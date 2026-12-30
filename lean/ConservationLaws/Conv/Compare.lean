/-
The comparison with the fully connected network in the proof of Theorem `thm:conv` (b), (c).

For a reading architecture with channels `C_0, …, C_{L+1}` the comparison network `f̂` is the
fully connected network `(C_0, …, C_{L+1})` with biases (`ReadArch.net`). A parameter `θ` of the
convolutional network is *special* for a parameter `ϑ` of `f̂` (`ReadArch.Special`) if the
kernels at the base offset are the weight matrices of `ϑ`, the kernels of the hidden weight
layers vanish at the other offsets, and the biases agree; the kernel of the last weight layer is
arbitrary at the other offsets (so that a last layer with weights shared by all positions is
covered as well).

* `act_special`: at a special `θ` the activation at the position `s` of the level `n` is the
  activation of `f̂` at the input `x(ψ_n(s))`.
* `dpre_special`: the derivative along `θ'` at the base position is the derivative of `f̂` at the
  input `x(0)` along the variation `ξ(θ', x)` with the weights `K'_n[0]` and the biases `β_n`
  (the bias variation collects the terms of the offsets other than `0`).
* `xi_mem_kernel`: if `θ' ∈ N(θ)`, then `ξ(θ', x) ∈ N̂(ϑ)` for every input `x` (the inputs at the
  positions other than the base position are fixed, and only `x(0)` varies).
* `indep_of_kernel_eq_bot`, `indep_of_kernel_le_span`: the constants and the activations of a
  layer of `f̂` are linearly independent, if `N̂(ϑ) = 0` or if `N̂(ϑ)` is spanned by the vectors
  `ζ_v` of `σ = c e^{γ z}`.
* `sep_special`: separation of the offsets other than `0`.
-/
import ConservationLaws.Conv.ReadArch
import ConservationLaws.Peel
import ConservationLaws.SubNetwork

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

/-! ### A move along a row which does not change the network -/

section graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- If at every vertex `v` the change `η` of the row of `v` does not change the pre-activation,
`∑_a η_{av} a_a + η_{b_v} = 0` at every input, then the forward pass along `θ + t η` is the
forward pass at `θ`. -/
theorem graph_pre_add_smul (σ : ℝ → ℝ) (θ η : G.Param) (y : G.Input → ℝ)
    (hη : ∀ v, ∑ a, Graph.weight η a v * G.act σ θ y a + Graph.bias η v = 0) (t : ℝ) :
    ∀ v, G.pre σ (θ + t • η) y v = G.pre σ θ y v := by
  intro v
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq_sum_ite, Graph.pre_eq_sum_ite]
    have hsum : ∀ a, (if G.adj a v then Graph.weight (θ + t • η) a v * G.act σ (θ + t • η) y a
        else 0) = (if G.adj a v then Graph.weight θ a v * G.act σ θ y a else 0)
          + t * (Graph.weight η a v * G.act σ θ y a) := by
      intro a
      by_cases h : G.adj a v
      · have hact : G.act σ (θ + t • η) y a = G.act σ θ y a := by
          by_cases ha : G.IsInput a
          · rw [Graph.act_of_isInput σ _ y ha, Graph.act_of_isInput σ _ y ha]
          · rw [Graph.act_of_not_isInput σ _ y ha, Graph.act_of_not_isInput σ _ y ha, ih a h]
        simp only [h, ↓reduceIte, hact, Graph.weight_add, Graph.weight_smul]
        ring
      · simp [h, Graph.weight_of_not_adj η h]
    simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, Graph.bias_add, Graph.bias_smul]
    have := hη v
    linear_combination t * this

/-- Such a move lies in the kernel. -/
theorem graph_mem_kernel_of_rows {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ η : G.Param)
    (hη : ∀ y v, ∑ a, Graph.weight η a v * G.act σ θ y a + Graph.bias η v = 0) :
    η ∈ (G.family σ ∅).kernel θ := by
  intro y _ o
  have hc : (fun t : ℝ => G.pre σ (θ + t • η) y o) = fun _ => G.pre σ θ y o :=
    funext fun t => graph_pre_add_smul σ θ η y (hη y) t o
  have hd : HasDerivAt (fun t : ℝ => G.pre σ (θ + t • η) y o) 0 0 := by
    rw [hc]; exact hasDerivAt_const _ _
  exact inner_gradient_eq_of_hasDerivAt_line (Graph.differentiableAt_pre' hσ θ y o) hd

/-- A combination of the vectors `ζ_u`, `u` hidden, as a combination over all vertices. -/
theorem sum_hidden_smul_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (c : G.Hidden → ℝ)
    (f : V → M) :
    ∑ u : G.Hidden, c u • f u.1
      = ∑ v, (if h : G.IsHidden v then c ⟨v, h⟩ else 0) • f v := by
  symm
  rw [← Finset.sum_filter_of_ne (p := G.IsHidden) (fun v _ hv => by
      by_contra h; simp [h] at hv),
    Finset.sum_subtype (p := G.IsHidden) (univ.filter G.IsHidden) (fun v => by simp)]
  exact Finset.sum_congr rfl fun u _ => by simp [u.2]

/-- **The coefficients of an element of the span of the `ζ_u`** (`(p, q, r) = (0, 1, γ)`). -/
theorem exists_coeff_of_mem_span {γ : ℝ} {θ η : G.Param}
    (hη : η ∈ Submodule.span ℝ (Set.range fun v : G.Hidden => Graph.zeta 0 1 γ v.1 θ)) :
    ∃ s : V → ℝ, (∀ v, ¬ G.IsHidden v → s v = 0) ∧
      (∀ a t, Graph.weight η a t = -(s a * (γ * Graph.weight θ a t))) ∧
      ∀ t, Graph.bias η t = s t * (if G.biased t then 1 else 0) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hη
  set s : V → ℝ := fun v => if h : G.IsHidden v then c ⟨v, h⟩ else 0 with hs
  have he : η = ∑ v, s v • Graph.zeta 0 1 γ v θ := by
    rw [← hc, sum_hidden_smul_eq c (fun v => Graph.zeta 0 1 γ v θ)]
  refine ⟨s, fun v hv => by simp [hs, hv], fun a t => ?_, fun t => ?_⟩
  · rw [he, Graph.weight_sum_smul_zeta]; ring
  · rw [he, Graph.bias_sum_smul_zeta]; simp

end graph

namespace ReadArch

variable (R : ReadArch)

/-! ### The comparison network -/

/-- The widths `(C_0, …, C_{L+1})` of the comparison network. -/
def dd : Fin (R.L + 1 + 1) → ℕ := fun ℓ => R.C ℓ.val

/-- **The comparison network** `f̂`: fully connected with the widths `(C_0, …, C_{L+1})`, with
biases. -/
abbrev net : Graph (LayeredVertex R.dd) := layered R.dd True

/-- The neuron `j` of the layer `n` of `f̂`. -/
abbrev vx (n : ℕ) (hn : n < R.L + 1 + 1) (j : Fin (R.C n)) : LayeredVertex R.dd := ⟨⟨n, hn⟩, j⟩

/-- The input neuron `c` of `f̂`. -/
def inp (c : Fin (R.C 0)) : R.net.Input :=
  ⟨R.vx 0 (by omega) c, fun a h => by
    have h' : a.1.val + 1 = 0 := h
    omega⟩

/-- The input of `f̂` read from the position `p` of a convolutional input. -/
noncomputable def col (x : R.toArch.Input) (p : R.S 0) : R.net.Input → ℝ :=
  fun v => if h : v.1.2.val < R.C 0 then x ⟨v.1.2.val, h⟩ p else 0

/-- The weight `Ŵ_{n+1}[k, j]` of `ϑ`. -/
noncomputable def wt (ϑ : R.net.Param) {n : ℕ} (hn : n ≤ R.L) (j : Fin (R.C n))
    (k : Fin (R.C (n + 1))) : ℝ :=
  Graph.weight ϑ (R.vx n (by omega) j) (R.vx (n + 1) (by omega) k)

variable {R}

theorem hd_of (hC : ∀ n ≤ R.L + 1, 0 < R.C n) : ∀ ℓ, 0 < R.dd ℓ := fun ℓ =>
  hC ℓ.val (by have := ℓ.isLt; omega)

theorem col_inp (x : R.toArch.Input) (p : R.S 0) (c : Fin (R.C 0)) :
    R.col x p (R.inp c) = x c p := by
  simp [col, inp, vx, c.isLt]

theorem inp_chan (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (v : R.net.Input) :
    ∃ c : Fin (R.C 0), v = R.inp c := by
  obtain ⟨⟨⟨ℓ, hℓ⟩, j⟩, hv⟩ := v
  have h0 : ℓ = 0 := (layered.isInput_iff (hd_of hC) _).mp hv
  subst h0
  exact ⟨j, rfl⟩

theorem out_chan (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (v : R.net.Output) :
    ∃ k : Fin (R.C (R.L + 1)), v.1 = R.vx (R.L + 1) (by omega) k := by
  obtain ⟨⟨⟨ℓ, hℓ⟩, j⟩, hv⟩ := v
  have h0 : ℓ = R.L + 1 := (layered.isOutput_iff (hd_of hC) (by omega) _).mp hv
  subst h0
  exact ⟨j, rfl⟩

theorem isInput_vx (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {n : ℕ} (hn : n < R.L + 1 + 1)
    (j : Fin (R.C n)) : R.net.IsInput (R.vx n hn j) ↔ n = 0 :=
  layered.isInput_iff (hd_of hC) _

theorem isHidden_vx (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {n : ℕ} (hn : n < R.L + 1 + 1)
    (j : Fin (R.C n)) : R.net.IsHidden (R.vx n hn j) ↔ 0 < n ∧ n < R.L + 1 :=
  layered.isHidden_iff (hd_of hC) _

theorem biased_vx (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {n : ℕ} (hn : n + 1 < R.L + 1 + 1)
    (j : Fin (R.C (n + 1))) : R.net.biased (R.vx (n + 1) hn j) :=
  ⟨trivial, R.vx n (by omega) ⟨0, hC n (by omega)⟩, rfl⟩

theorem act_inp (σ : ℝ → ℝ) (ϑ : R.net.Param) (y : R.net.Input → ℝ) (c : Fin (R.C 0)) :
    R.net.act σ ϑ y (R.vx 0 (by omega) c) = y (R.inp c) :=
  Graph.act_of_isInput σ ϑ y (R.inp c).2

/-- The sums over the antecedents of a neuron of the layer `n + 1` of `f̂`. -/
theorem sum_weight_into (η : R.net.Param) {n : ℕ} (hn : n + 1 < R.L + 1 + 1)
    (k : Fin (R.C (n + 1))) (g : LayeredVertex R.dd → ℝ) :
    ∑ a, Graph.weight η a (R.vx (n + 1) hn k) * g a
      = ∑ j : Fin (R.C n), Graph.weight η (R.vx n (by omega) j) (R.vx (n + 1) hn k)
          * g (R.vx n (by omega) j) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨n, by omega⟩ : Fin (R.L + 1 + 1))]
  · rfl
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnadj : ¬ R.net.adj ⟨m, j⟩ (R.vx (n + 1) hn k) := by
      intro h
      have h' : m.val + 1 = n + 1 := h
      exact hm (Fin.ext (by simp; omega))
    rw [Graph.weight_of_not_adj η hnadj, zero_mul]
  · simp

/-! ### Special parameters -/

variable {wb : Prop}

/-- `θ` is **special** for `ϑ`: the kernels at the base offset are the weight matrices of `ϑ`,
the kernels of the hidden weight layers vanish at the other offsets, and the biases agree. -/
structure Special (θ : R.toArch.Param wb) (ϑ : R.net.Param) : Prop where
  hid : ∀ n (hn : n < R.L) d d' τ,
    Arch.kern θ n d d' τ = if τ = R.t0 n then R.wt ϑ (n := n) (by omega) d' d else 0
  last : ∀ d d', Arch.kern θ R.L d d' (R.t0 R.L) = R.wt ϑ le_rfl d' d
  bias : ∀ n (hn : n ≤ R.L) d, Graph.bias ϑ (R.vx (n + 1) (by omega) d) = Arch.bias θ n d

theorem Special.base {θ : R.toArch.Param wb} {ϑ : R.net.Param} (hsp : Special θ ϑ) {n : ℕ}
    (hn : n ≤ R.L) (d : Fin (R.C (n + 1))) (d' : Fin (R.C n)) :
    Arch.kern θ n d d' (R.t0 n) = R.wt ϑ hn d' d := by
  rcases Nat.lt_or_ge n R.L with h | h
  · rw [hsp.hid n h]; simp
  · obtain rfl : n = R.L := le_antisymm hn h
    exact hsp.last d d'

variable {σ : ℝ → ℝ} {θ : R.toArch.Param wb} {ϑ : R.net.Param}

theorem pre_special_of (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hsp : Special θ ϑ)
    (x : R.toArch.Input) {n : ℕ} (hn : n < R.L)
    (hact : ∀ d' (s' : R.S n), Arch.act σ θ x n d' s'
      = R.net.act σ ϑ (R.col x (R.ψ n s')) (R.vx n (by omega) d'))
    (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    Arch.pre σ θ x n d s
      = R.net.pre σ ϑ (R.col x (R.ψ (n + 1) s)) (R.vx (n + 1) (by omega) d) := by
  have e := layered.pre_eq_layer (d := R.dd) (withBias := True) σ ϑ (R.col x (R.ψ (n + 1) s))
    (ℓ' := ⟨n, by omega⟩) (ℓ := ⟨n + 1, by omega⟩) rfl d
  refine Eq.trans ?_ e.symm
  rw [pre_eq]
  have hb := hsp.bias n hn.le d
  simp only [vx] at hb
  rw [hb]
  congr 1
  refine Finset.sum_congr rfl fun d' _ => ?_
  simp only [hsp.hid n hn, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hact]
  rfl

/-- **The activations at a special parameter**: the position `s` of the level `n` carries the
activations of `f̂` at the input `x(ψ_n(s))`. -/
theorem act_special (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hsp : Special θ ϑ)
    (x : R.toArch.Input) : ∀ n (hn : n ≤ R.L) d (s : R.S n),
      Arch.act σ θ x n d s = R.net.act σ ϑ (R.col x (R.ψ n s)) (R.vx n (by omega) d)
  | 0, _, d, s => by
    rw [act_inp, col_inp]; rfl
  | n + 1, hn, d, s => by
    rw [act_succ', pre_special_of hC hsp x (by omega) (act_special hC hsp x n (by omega)),
      layered.act_layer_pos (hd_of hC) σ ϑ _ _ (by simp [vx])]

theorem pre_special (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hsp : Special θ ϑ)
    (x : R.toArch.Input) {n : ℕ} (hn : n < R.L) (d : Fin (R.C (n + 1))) (s : R.S (n + 1)) :
    Arch.pre σ θ x n d s
      = R.net.pre σ ϑ (R.col x (R.ψ (n + 1) s)) (R.vx (n + 1) (by omega) d) :=
  pre_special_of hC hsp x hn (act_special hC hsp x n hn.le) d s

/-! ### The variation `ξ` of the comparison network -/

variable (σ θ) in
/-- **The bias variation** `β_n` of the neuron `d` of the layer `n + 1` of `f̂`: the bias change
together with the terms of the offsets other than the base offset,
`β = ḃ + ∑_{d'} ∑_{τ ≠ 0} (K̇[τ] a(φ(0, τ)) + K[τ] ȧ(φ(0, τ)))`. -/
noncomputable def β (θ' : R.toArch.Param wb) (x : R.toArch.Input) (n : ℕ)
    (d : Fin (R.C (n + 1))) : ℝ :=
  Arch.bias θ' n d + ∑ d' : Fin (R.C n), ∑ τ ∈ univ.erase (R.t0 n),
    (Arch.kern θ' n d d' τ * Arch.act σ θ x n d' (R.φ n (R.o (n + 1), τ))
      + Arch.kern θ n d d' τ * dact σ θ θ' x n d' (R.φ n (R.o (n + 1), τ)))

variable (σ θ) in
/-- **The variation `ξ(θ', x)` of `f̂`**: the weights `K'_n[d, d', 0]` and the biases `β_n`. -/
noncomputable def ξ (θ' : R.toArch.Param wb) (x : R.toArch.Input) : R.net.Param :=
  Graph.paramOf
    (fun a v => if h : v.2.val < R.C (a.1.val + 1) ∧ a.2.val < R.C a.1.val then
      Arch.kern θ' a.1.val ⟨v.2.val, h.1⟩ ⟨a.2.val, h.2⟩ (R.t0 a.1.val) else 0)
    (fun v => if h : v.2.val < R.C (v.1.val - 1 + 1) then
      β σ θ θ' x (v.1.val - 1) ⟨v.2.val, h⟩ else 0)

theorem weight_ξ (θ' : R.toArch.Param wb) (x : R.toArch.Input) {n : ℕ} (hn : n ≤ R.L)
    (j : Fin (R.C n)) (k : Fin (R.C (n + 1))) :
    Graph.weight (ξ σ θ θ' x) (R.vx n (by omega) j) (R.vx (n + 1) (by omega) k)
      = Arch.kern θ' n k j (R.t0 n) := by
  have hadj : R.net.adj (R.vx n (by omega) j) (R.vx (n + 1) (by omega) k) := rfl
  rw [ξ, Graph.weight_paramOf, if_pos hadj]
  simp [vx, k.isLt, j.isLt]

theorem bias_ξ (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (θ' : R.toArch.Param wb) (x : R.toArch.Input)
    {n : ℕ} (hn : n ≤ R.L) (d : Fin (R.C (n + 1))) :
    Graph.bias (ξ σ θ θ' x) (R.vx (n + 1) (by omega) d) = β σ θ θ' x n d := by
  rw [ξ, Graph.bias_paramOf, if_pos (biased_vx hC (by omega) d)]
  simp [vx, d.isLt]

theorem β_congr (hR : R.Good) (θ' : R.toArch.Param wb) {x x' : R.toArch.Input}
    (hx : ∀ c (q : R.S 0), q ≠ R.o 0 → x c q = x' c q) (n : ℕ) (d : Fin (R.C (n + 1))) :
    β σ θ θ' x n d = β σ θ θ' x' n d := by
  unfold β
  congr 1
  refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ hτ => ?_
  have hne := hR.φ_base_ne (Finset.ne_of_mem_erase hτ)
  rw [act_congr_off hR σ θ hx n d' _ hne, dact_congr_off hR θ θ' hx n d' _ hne]

theorem ξ_congr (hR : R.Good) (θ' : R.toArch.Param wb) {x x' : R.toArch.Input}
    (hx : ∀ c (q : R.S 0), q ≠ R.o 0 → x c q = x' c q) :
    ξ σ θ θ' x = ξ σ θ θ' x' := by
  unfold ξ
  congr 1
  funext v
  split_ifs
  · exact β_congr hR θ' hx _ _
  · rfl

theorem dpre_special_of (hσ : Differentiable ℝ σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) (hsp : Special θ ϑ) (θ' : R.toArch.Param wb) (x : R.toArch.Input) {n : ℕ}
    (hn : n ≤ R.L)
    (hdact : ∀ j : Fin (R.C n), dact σ θ θ' x n j (R.o n)
      = if R.net.IsInput (R.vx n (by omega) j) then 0
        else deriv σ (R.net.pre σ ϑ (R.col x (R.o 0)) (R.vx n (by omega) j))
          * R.net.dpre σ ϑ (R.col x (R.o 0)) (ξ σ θ θ' x) (R.vx n (by omega) j))
    (d : Fin (R.C (n + 1))) :
    dpre σ θ θ' x n d (R.o (n + 1))
      = R.net.dpre σ ϑ (R.col x (R.o 0)) (ξ σ θ θ' x) (R.vx (n + 1) (by omega) d) := by
  set y := R.col x (R.o 0) with hy
  have hF : R.net.dpre σ ϑ y (ξ σ θ θ' x) (R.vx (n + 1) (by omega) d)
      = ∑ j : Fin (R.C n), (Arch.kern θ' n d j (R.t0 n) * Arch.act σ θ x n j (R.o n)
          + Arch.kern θ n d j (R.t0 n) * dact σ θ θ' x n j (R.o n)) + β σ θ θ' x n d := by
    unfold Graph.dpre
    rw [Graph.fderiv_pre_eq hσ, Finset.sum_add_distrib]
    have h1 : ∑ a, Graph.weight (ξ σ θ θ' x) a (R.vx (n + 1) (by omega) d)
          * R.net.act σ ϑ y a
        = ∑ j : Fin (R.C n), Graph.weight (ξ σ θ θ' x) (R.vx n (by omega) j)
          (R.vx (n + 1) (by omega) d) * R.net.act σ ϑ y (R.vx n (by omega) j) :=
      sum_weight_into _ _ d _
    have h2 : ∑ a, Graph.weight ϑ a (R.vx (n + 1) (by omega) d)
          * (if R.net.IsInput a then 0 else deriv σ (R.net.pre σ ϑ y a)
            * fderiv ℝ (fun θ'' : R.net.Param => R.net.pre σ θ'' y a) ϑ (ξ σ θ θ' x))
        = ∑ j : Fin (R.C n), Graph.weight ϑ (R.vx n (by omega) j) (R.vx (n + 1) (by omega) d)
          * (if R.net.IsInput (R.vx n (by omega) j) then 0
            else deriv σ (R.net.pre σ ϑ y (R.vx n (by omega) j))
              * fderiv ℝ (fun θ'' : R.net.Param => R.net.pre σ θ'' y (R.vx n (by omega) j)) ϑ
                (ξ σ θ θ' x)) :=
      sum_weight_into _ _ d _
    rw [h1, h2, ← Finset.sum_add_distrib, bias_ξ hC θ' x hn d]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weight_ξ θ' x hn j d, act_special hC hsp x n hn j (R.o n), hR.ψ_base, hdact j,
      hsp.base hn d j]
    rfl
  rw [hF, dpre, β]
  simp only [← Finset.add_sum_erase univ _ (mem_univ (R.t0 n))]
  rw [hR.φ_base, Finset.sum_add_distrib]
  ring

/-- **The comparison at the base position** (the paragraph "The position 0" of the proof): at a
special parameter, the derivative of the pre-activations along `θ'` at the base position is the
derivative of `f̂` at the input `x(0)` along `ξ(θ', x)`. -/
theorem dpre_special (hσ : Differentiable ℝ σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    (hsp : Special θ ϑ) (θ' : R.toArch.Param wb) (x : R.toArch.Input) :
    ∀ n (hn : n ≤ R.L) (d : Fin (R.C (n + 1))),
      dpre σ θ θ' x n d (R.o (n + 1))
        = R.net.dpre σ ϑ (R.col x (R.o 0)) (ξ σ θ θ' x) (R.vx (n + 1) (by omega) d) := by
  intro n
  induction n with
  | zero =>
    intro hn d
    refine dpre_special_of hσ hC hR hsp θ' x hn (fun j => ?_) d
    rw [if_pos ((isInput_vx hC _ j).mpr rfl)]
    rfl
  | succ k ih =>
    intro hn d
    refine dpre_special_of hσ hC hR hsp θ' x hn (fun j => ?_) d
    rw [if_neg (fun h => absurd ((isInput_vx hC _ j).mp h) (by omega)), dact_succ,
      ih (by omega) j, pre_special hC hsp x (by omega) j (R.o (k + 1)), hR.ψ_base]

/-- **The variation `ξ(θ', x)` lies in the kernel of `f̂`** if `θ' ∈ N(θ)`, at a special `θ`:
fix the inputs at the positions other than the base position and vary `x(0)`. -/
theorem ξ_mem_kernel (hσ : Differentiable ℝ σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    (hsp : Special θ ϑ) {θ' : R.toArch.Param wb}
    (hθ' : θ' ∈ (R.toArch.family wb σ ∅).kernel θ) (x : R.toArch.Input) :
    ξ σ θ θ' x ∈ (R.net.family σ ∅).kernel ϑ := by
  intro y _ ov
  set x' : R.toArch.Input := fun c q => if q = R.o 0 then y (R.inp c) else x c q with hx'
  have hagree : ∀ c (q : R.S 0), q ≠ R.o 0 → x' c q = x c q := by
    intro c q hq; simp [hx', hq]
  have hcol : R.col x' (R.o 0) = y := by
    funext v
    obtain ⟨c, rfl⟩ := inp_chan hC v
    rw [col_inp]; simp [hx']
  obtain ⟨k, hk⟩ := out_chan hC ov
  rw [← ξ_congr hR θ' hagree]
  show ⟪ξ σ θ θ' x', ∇ (fun θ'' : R.net.Param => R.net.pre σ θ'' y ov.1) ϑ⟫ = 0
  rw [inner_gradient_eq_fderiv]
  show R.net.dpre σ ϑ y (ξ σ θ θ' x') ov.1 = 0
  rw [hk, ← hcol, ← dpre_special hσ hC hR hsp θ' x' R.L le_rfl k]
  exact (mem_kernel_iff_dpre hσ).mp hθ' x' k _

end ReadArch

end Conv

end ConservationLaws
