/-
Lemma `pt-insert`, with the motion step of its proof as an explicit hypothesis.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, Lemma `pt-insert`
and its proof.

Notation as in `ConservationLaws.Poly.Insert`: the activation is `σ = s` of degree `r ≥ 2`, `p` is
the second largest exponent with `σ_p ≠ 0`, `Δ(z) = z σ'(z) - r σ(z)`, the network is
`(1, d_1, …, d_{h-1}, 1)` without biases, `o` is its output vertex, and for the activation
`σ̂ = σ_r z^r` at the input `1` the numbers `Ŝ_v û_v^p` are the terms of equation `pt-iso`.

* `layered.isoSum s p o ℓ c θ = ∑_{v in layer ℓ} c_v Ŝ_v(θ) û_v(θ)^p`, the left side of `pt-iso`
  with the coefficients `c`.
* `layered.chainParam v₀`: the parameter with the weights `1` on a chain of neurons through `v₀`,
  one neuron in each layer, and `0` elsewhere ("keeping one neuron in each higher layer").
  `layered.coeff_eq_zero_of_isoSum_chain`: if `isoSum` vanishes at this parameter, then
  `c_{v₀} = 0` (the last sentence of the proof of `pt-insert`).
* `layered.IsoMotion s p o`: the two middle paragraphs of the proof of `pt-insert`, as a
  statement. For a generic parameter `θ₀`: if `∑_k c_k Ŝ_k û_k^p` vanishes near `θ₀` on the set
  where all `Λ_{i,j}`, `2 ≤ i ≤ h - 1`, and `‖W_h‖²` keep their values, then it vanishes for every
  parameter. The paper proves this from Lemma `app-m-lem:free`, the restricted independence used
  in the proof of Theorem `app-thm:H`(iii), and the rescalings of the layers above `ℓ`; this file
  does not prove it.
* `layered.ptInsert`: **Lemma `pt-insert`**, assuming `IsoMotion`.
-/
import ConservationLaws.Poly.Insert
import ConservationLaws.SubNetwork

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The left side of `pt-iso` -/

/-- `∑_{v in layer ℓ} c_v Ŝ_v û_v^p`, the left side of equation `pt-iso`, where `û_v` and
`Ŝ_v = ∑_t w_{vt} ĝ_t` are computed for the activation `σ̂ = σ_r z^r` at the input `1`. -/
noncomputable def isoSum (s : _root_.Polynomial ℝ) (p : ℕ) (o : LayeredVertex d) (ℓ : ℕ)
    (c : LayeredVertex d → ℝ) (θ : (layered d False).Param) : ℝ :=
  ∑ v, (if v.1.val = ℓ then c v else 0)
    * (backSum (leadAct s) θ 1 o v * (layered d False).pre (leadAct s) θ (inp 1) v ^ p)

/-- `‖W_h‖²`, the squared norm of the weights into the output vertex `o`. -/
noncomputable def outSq (θ : (layered d False).Param) (o : LayeredVertex d) : ℝ :=
  ∑ a, Graph.weight θ a o ^ 2

/-! ### The chain parameter -/

/-- The neurons of the chain through `v₀`: `v₀` in its layer and the neuron `0` in every other
layer. -/
def OnChain (v₀ a : LayeredVertex d) : Prop := if a.1 = v₀.1 then a = v₀ else a.2.val = 0

/-- The parameter with the weights `1` between consecutive neurons of the chain through `v₀`
and `0` elsewhere. -/
noncomputable def chainParam (v₀ : LayeredVertex d) : (layered d False).Param :=
  Graph.paramOf (fun a b => if OnChain v₀ a ∧ OnChain v₀ b then 1 else 0) fun _ => 0

theorem weight_chainParam (v₀ a b : LayeredVertex d) :
    Graph.weight (chainParam v₀) a b
      = if (layered d False).adj a b ∧ OnChain v₀ a ∧ OnChain v₀ b then 1 else 0 := by
  rw [chainParam, Graph.weight_paramOf]
  by_cases h1 : (layered d False).adj a b <;> by_cases h2 : OnChain v₀ a ∧ OnChain v₀ b <;>
    simp_all

theorem onChain_self (v₀ : LayeredVertex d) : OnChain v₀ v₀ := by
  simp [OnChain]

theorem onChain_unique {v₀ a b : LayeredVertex d} (ha : OnChain v₀ a) (hb : OnChain v₀ b)
    (hab : a.1 = b.1) : a = b := by
  unfold OnChain at ha hb
  by_cases h1 : a.1 = v₀.1
  · rw [ite_eq_left h1] at ha
    rw [ite_eq_left (by rwa [← hab])] at hb
    rw [ha, hb]
  · rw [ite_eq_right h1] at ha
    rw [ite_eq_right (by rwa [← hab])] at hb
    obtain ⟨ℓa, ka⟩ := a
    obtain ⟨ℓb, kb⟩ := b
    simp only at hab
    subst hab
    rw [show ka = kb from Fin.ext (ha.trans hb.symm)]

theorem exists_onChain (hpos : ∀ ℓ, 0 < d ℓ) (v₀ : LayeredVertex d) (n : Fin (h + 1)) :
    ∃ c : LayeredVertex d, c.1 = n ∧ OnChain v₀ c := by
  by_cases hn : n = v₀.1
  · exact ⟨v₀, hn.symm, onChain_self v₀⟩
  · exact ⟨⟨n, ⟨0, hpos n⟩⟩, rfl, by simp [OnChain, hn]⟩

/-- At the chain parameter, `∑_t w_{at} f_t = f_{c}` for the next neuron `c` of the chain. -/
theorem sum_weight_chainParam (hpos : ∀ ℓ, 0 < d ℓ) (v₀ a : LayeredVertex d) (ha : a.1.val < h)
    (hca : OnChain v₀ a) (f : LayeredVertex d → ℝ) :
    ∃ c : LayeredVertex d, c.1.val = a.1.val + 1 ∧ OnChain v₀ c ∧
      ∑ t, Graph.weight (chainParam v₀) a t * f t = f c := by
  obtain ⟨c, hc1, hcc⟩ := exists_onChain hpos v₀ ⟨a.1.val + 1, by omega⟩
  have hc1' : c.1.val = a.1.val + 1 := by rw [hc1]
  refine ⟨c, hc1', hcc, ?_⟩
  rw [Finset.sum_eq_single c]
  · rw [weight_chainParam, ite_eq_left ⟨(by show a.1.val + 1 = c.1.val; omega), hca, hcc⟩, one_mul]
  · intro b _ hbc
    rw [weight_chainParam, ite_eq_right, zero_mul]
    rintro ⟨hadj, -, hbch⟩
    have hadj' : a.1.val + 1 = b.1.val := hadj
    exact hbc (onChain_unique hbch hcc (Fin.ext (by omega)))
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- At the chain parameter, the pre-activation of a neuron `a` of the chain in a layer `≥ 1` is
the activation of the previous neuron of the chain. -/
theorem pre_chainParam (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (x : (layered d False).Input → ℝ)
    (v₀ a : LayeredVertex d) (ha : 1 ≤ a.1.val) (hca : OnChain v₀ a) :
    ∃ c : LayeredVertex d, c.1.val + 1 = a.1.val ∧ OnChain v₀ c ∧
      (layered d False).pre σ (chainParam v₀) x a = (layered d False).act σ (chainParam v₀) x c := by
  obtain ⟨c, hc1, hcc⟩ := exists_onChain hpos v₀ ⟨a.1.val - 1, by omega⟩
  have hc1' : c.1.val + 1 = a.1.val := by rw [hc1]; simp only; omega
  refine ⟨c, hc1', hcc, ?_⟩
  rw [pre_eq_sum, Finset.sum_eq_single c]
  · rw [weight_chainParam, ite_eq_left ⟨hc1', hcc, hca⟩, one_mul]
  · intro b _ hbc
    rw [weight_chainParam, ite_eq_right, zero_mul]
    rintro ⟨hadj, hbch, -⟩
    have hadj' : b.1.val + 1 = a.1.val := hadj
    exact hbc (onChain_unique hbch hcc (Fin.ext (by omega)))
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- At the chain parameter the activations `σ̂(û)` of the chain at the input `1` are not zero. -/
theorem act_chainParam_ne_zero (hpos : ∀ ℓ, 0 < d ℓ) {s : _root_.Polynomial ℝ}
    (hs : s.leadingCoeff ≠ 0) (v₀ : LayeredVertex d) :
    ∀ n : ℕ, ∀ a : LayeredVertex d, a.1.val = n → OnChain v₀ a →
      (layered d False).act (leadAct s) (chainParam v₀) (inp 1) a ≠ 0
  | 0, a, ha, _ => by
    rw [act_inp_of_layer_zero hpos _ _ 1 ha]
    exact one_ne_zero
  | n + 1, a, ha, hca => by
    obtain ⟨c, hc, hcc, hpre⟩ := pre_chainParam hpos (leadAct s) (inp 1) v₀ a (by omega) hca
    rw [act_layer_pos hpos _ _ _ a (by omega), hpre, leadAct]
    exact mul_ne_zero hs (pow_ne_zero _ (act_chainParam_ne_zero hpos hs v₀ n c (by omega) hcc))

theorem pre_chainParam_ne_zero (hpos : ∀ ℓ, 0 < d ℓ) {s : _root_.Polynomial ℝ}
    (hs : s.leadingCoeff ≠ 0) (v₀ a : LayeredVertex d) (ha : 1 ≤ a.1.val) (hca : OnChain v₀ a) :
    (layered d False).pre (leadAct s) (chainParam v₀) (inp 1) a ≠ 0 := by
  obtain ⟨c, hc, hcc, hpre⟩ := pre_chainParam hpos (leadAct s) (inp 1) v₀ a ha hca
  rw [hpre]
  exact act_chainParam_ne_zero hpos hs v₀ _ c rfl hcc

/-- At the chain parameter the backward values `ĝ` of the chain in the layers `≥ 1` are not
zero. -/
theorem back_chainParam_ne_zero (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : _root_.Polynomial ℝ} (hs : s.leadingCoeff ≠ 0) (hr : 1 ≤ s.natDegree)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h) (v₀ : LayeredVertex d) :
    ∀ m : ℕ, ∀ a : LayeredVertex d, a.1.val + m = h → 1 ≤ a.1.val → OnChain v₀ a →
      (layered d False).back (leadAct s) (chainParam v₀) (inp 1) o a ≠ 0
  | 0, a, ha, _, _ => by
    have hao : a = o := by
      obtain ⟨ℓ, k⟩ := a
      obtain ⟨ℓo, ko⟩ := o
      have hℓ : ℓ = Fin.last h := Fin.ext (by simp at ha; simp [ha])
      subst hℓ; subst ho
      have : k = ko := Fin.ext (by
        have := k.isLt; have := ko.isLt; simp only [hlast] at *; omega)
      rw [this]
    subst hao
    rw [Graph.back_self]
    exact one_ne_zero
  | m + 1, a, ha, ha1, hca => by
    have hao : a ≠ o := fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp only [ho, Fin.val_last] at this
      omega
    obtain ⟨c, hc1, hcc, hsum⟩ := sum_weight_chainParam hpos v₀ a (by omega) hca
      fun t => (layered d False).back (leadAct s) (chainParam v₀) (inp 1) o t
    rw [Graph.back_eq _ _ _ hao, hsum, deriv_leadAct]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hs ?_) (pow_ne_zero _
      (pre_chainParam_ne_zero hpos hs v₀ a ha1 hca)))
      (back_chainParam_ne_zero hpos hlast hs hr o ho v₀ m c (by omega) (by omega) hcc)
    exact_mod_cast (by omega : s.natDegree ≠ 0)

/-- **The last step of the proof of Lemma `pt-insert`**: at the chain parameter through a neuron
`v₀` of a layer `1 ≤ ℓ ≤ h - 1`, the sum `∑_k c_k Ŝ_k û_k^p` of `pt-iso` reduces to
`c_{v₀} Ŝ_{v₀} û_{v₀}^p` with `Ŝ_{v₀} û_{v₀}^p ≠ 0`. So it vanishes only if `c_{v₀} = 0`. -/
theorem coeff_eq_zero_of_isoSum_chain (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : _root_.Polynomial ℝ} (hr : 1 ≤ s.natDegree) (p : ℕ) (o : LayeredVertex d)
    (ho : o.1 = Fin.last h) (v₀ : LayeredVertex d) {ℓ : ℕ} (hv₀ : v₀.1.val = ℓ) (hℓ1 : 1 ≤ ℓ)
    (hℓh : ℓ < h) (c : LayeredVertex d → ℝ) (hc : isoSum s p o ℓ c (chainParam v₀) = 0) :
    c v₀ = 0 := by
  have hs : s.leadingCoeff ≠ 0 :=
    _root_.Polynomial.leadingCoeff_ne_zero.2
      (_root_.Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < s.natDegree))
  unfold isoSum at hc
  rw [Finset.sum_eq_single v₀] at hc
  · rw [ite_eq_left hv₀] at hc
    refine (mul_eq_zero.1 hc).resolve_right (mul_ne_zero ?_ (pow_ne_zero _ ?_))
    · obtain ⟨c', hc'1, hc'c, he⟩ := sum_weight_chainParam hpos v₀ v₀ (by omega) (onChain_self v₀)
        fun t => (layered d False).back (leadAct s) (chainParam v₀) (inp 1) o t
      rw [backSum, he]
      exact back_chainParam_ne_zero hpos hlast hs hr o ho v₀ (h - c'.1.val) c'
        (by have := c'.1.isLt; omega) (by omega) hc'c
    · exact pre_chainParam_ne_zero hpos hs v₀ v₀ (by omega) (onChain_self v₀)
  · intro b _ hb
    by_cases hbl : b.1.val = ℓ
    · rw [ite_eq_left hbl]
      have hnot : ¬ OnChain v₀ b := fun hbc =>
        hb (onChain_unique hbc (onChain_self v₀) (Fin.ext (by omega)))
      have hzero : backSum (leadAct s) (chainParam v₀) 1 o b = 0 := by
        unfold backSum
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [weight_chainParam, ite_eq_right (fun h => hnot h.2.1), zero_mul]
      rw [hzero, zero_mul, mul_zero]
    · rw [ite_eq_right hbl, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ v₀) h

/-! ### The motion step and Lemma `pt-insert` -/

/-- **The motion step of the proof of Lemma `pt-insert`** (the paragraphs "We move `θ` …" and
"Next we change `τ` …"), as a statement: there is an analytic function `g ≢ 0` such that, for
every `θ₀` with `g θ₀ ≠ 0`, every layer `2 ≤ ℓ ≤ h - 1` and all coefficients `c`, if
`∑_k c_k Ŝ_k û_k^p` vanishes at the parameters near `θ₀` at which all `Λ_{i,j}`,
`2 ≤ i ≤ h - 1`, and `‖W_h‖²` have the same values as at `θ₀`, then it vanishes at every
parameter. The paper derives this for `d_1, …, d_{h-2} ≥ 2` from Lemma `app-m-lem:free`, the
restricted independence of the proof of Theorem `app-thm:H`(iii), and the rescalings of the
layers above `ℓ`. -/
def IsoMotion (s : _root_.Polynomial ℝ) (p : ℕ) (o : LayeredVertex d) : Prop :=
  ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ₀, g θ₀ ≠ 0 → ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ < h → ∀ c : LayeredVertex d → ℝ,
      ∀ O ∈ 𝓝 θ₀,
        (∀ θ ∈ O, (∀ u : UpperHidden d, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ
            = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ₀) → outSq θ o = outSq θ₀ o →
          isoSum s p o ℓ c θ = 0) →
        ∀ θ, isoSum s p o ℓ c θ = 0

/-- **Lemma `pt-insert`**, assuming the motion step `IsoMotion`. Let `d_0 = d_h = 1`. On an open
set `O` let `t_v`, `v` in the layers `2, …, h - 1`, be continuous functions which depend only on
the numbers `Λ_{i,j}`, `2 ≤ i ≤ h - 1`, and on `‖W_h‖²`, and let `β` be a function with
`∑_v t_v S_v(x) Δ(u_v(x)) = β` for all `x`. If `β = 0` or `p ≥ 1`, then all `t_v` vanish on
`O`. -/
theorem ptInsert (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h) (hmot : IsoMotion s p o)
    {O : Set (layered d False).Param} (hO : IsOpen O)
    (t : LayeredVertex d → (layered d False).Param → ℝ) (β : (layered d False).Param → ℝ)
    (hsupp : ∀ v θ, t v θ ≠ 0 → 2 ≤ v.1.val ∧ v.1.val < h)
    (hcont : ∀ v, ContinuousOn (t v) O)
    (hdep : ∀ v, ∀ θ ∈ O, ∀ θ' ∈ O,
      (∀ u : UpperHidden d, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ
        = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ') → outSq θ o = outSq θ' o →
      t v θ = t v θ')
    (hsum : ∀ θ ∈ O, ∀ x, ∑ v, t v θ * (backSum (fun z => s.eval z) θ x o v
        * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)) = β θ)
    (hβ : (∀ θ ∈ O, β θ = 0) ∨ 1 ≤ p) :
    ∀ v, ∀ θ ∈ O, t v θ = 0 := by
  obtain ⟨g, hg, ⟨θg, hθg⟩, hgm⟩ := hmot
  have hdense : Dense {θ | g θ ≠ 0} := Family.dense_ne_zero_of_analytic hg hθg
  suffices key : ∀ n : ℕ, ∀ v : LayeredVertex d, v.1.val < n → ∀ θ ∈ O, t v θ = 0 from
    fun v => key (v.1.val + 1) v (by omega)
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv θ hθ
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | hv
    · exact ih v hv θ hθ
    by_contra hne0
    obtain ⟨h2, hh⟩ := hsupp v θ hne0
    -- at the generic parameters of `O`
    have hgen : ∀ θ₀ ∈ O, g θ₀ ≠ 0 → t v θ₀ = 0 := by
      intro θ₀ hθ₀ hg0
      have hzero : ∀ θ', isoSum s p o n (fun w => t w θ₀) θ' = 0 := by
        refine hgm θ₀ hg0 n (by omega) (by omega) _ O (hO.mem_nhds hθ₀) fun θ' hθ' hΛ hN => ?_
        have hiso := ptIso hpos hlast hr hp hsp hgap θ' o ho (fun w => t w θ') (β θ') (ℓ := n)
          (by omega) (by omega)
          (fun w hw => ⟨by
            by_contra hlt
            exact hw (ih w (by omega) θ' hθ'), (hsupp w θ' hw).2⟩)
          (hsum θ' hθ') (hβ.imp (fun hb => hb θ' hθ') id)
        have e : (fun w => t w θ₀) = fun w => t w θ' :=
          funext fun w => hdep w θ₀ hθ₀ θ' hθ' (fun u => (hΛ u).symm) hN.symm
        rw [e]
        exact hiso
      exact coeff_eq_zero_of_isoSum_chain hpos hlast (by omega) p o ho v hv (by omega) (by omega) _
        (hzero _)
    -- by continuity on all of `O`
    have hcl : θ ∈ closure (O ∩ {θ | g θ ≠ 0}) := hdense.open_subset_closure_inter hO hθ
    have hmem := ((hcont v θ hθ).mono inter_subset_left).mem_closure_image hcl
    have himg : t v '' (O ∩ {θ | g θ ≠ 0}) ⊆ {0} := by
      rintro _ ⟨θ', ⟨h1, h2⟩, rfl⟩
      exact hgen θ' h1 h2
    have := closure_mono himg hmem
    rw [closure_singleton] at this
    exact hne0 this

end layered

end ConservationLaws
