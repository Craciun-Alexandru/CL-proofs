/-
The limit system of the network `(1, d_1, …, d_{h-1}, 1)` with biases and the activation
`c z^r`, and the lower bound `K(θ) ≥ D - S`.

Paper: proof of Theorem `app-m-thm:ext` (ii), paragraphs "One input and one output", "The
narrow network", "New neurons", "The frozen system" of sections/appendix/e-monomial-proof.tex.

The network `(1, 1 + m_1, …, 1 + m_{h-1}, 1)` with biases contains the chain `(1, 1, …, 1)`
(the *old* neurons, the first of each layer); the other hidden neurons are *new*. A new neuron
`i` of layer `ℓ` has the pair `v_i = (y_i, z_i)` of the weight from the old neuron of layer
`ℓ - 1` and of its bias, the weight `γ_i` to the old neuron of layer `ℓ + 1`, and corner
weights. The substitution of `ScalingBias.lean` gives the limit fields `limW 0`. Here we

* compute them (`piL_limW`): after the projection `piL` which forgets the weights `γ_i`, the
  limit field of the input `x` is `(X_x(θ), T · Y_x(θ, b))`, where `X` is the field of the
  chain and `b = (v, ω)` are the coordinates of the fiber;
* identify the coefficient fields of `x ↦ Y_x(θ_*, ·)` with the frozen coefficient fields of
  `app-m-eq:frozen` *in the reverse order* (`frozen_Yc`); this is the substitution `x = 1/t`
  and the multiplication by `t^N` of the paper;
* count dimensions (`finrank_le`);
* and combine the chain (`ChainBias.lean`), Proposition `app-m-prop:frozen`, Proposition
  `app-m-prop:rate` with `m = 1` and Lemma `app-m-lem:lift` to the lower bound `K(θ) ≥ D - S`
  at some parameter `θ` (`exists_le_lieRank`, `exists_le_lieRank_of_widths`).

The degree is `r = s + 2`, the activation is `c z^r` with `c = cc ≠ 0`.
-/
import ConservationLaws.ScalingBias
import ConservationLaws.ChainBias
import ConservationLaws.Frozen
import ConservationLaws.Rates

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ConservationLaws

open scoped Classical ContDiff Topology
open Finset Module Filter

namespace LimitBias

open ChainBias

/-! ### The graph -/

/-- The widths `(1, 1 + m_1, …, 1 + m_{h-1}, 1)`. -/
def bdB (h : ℕ) (m : ℕ → ℕ) : Fin (h + 1) → ℕ :=
  fun ℓ => if ℓ.val = 0 ∨ ℓ.val = h then 1 else 1 + m ℓ.val

theorem bdB_pos (h : ℕ) (m : ℕ → ℕ) (ℓ : Fin (h + 1)) : 0 < bdB h m ℓ := by
  unfold bdB; split_ifs <;> omega

/-- The vertices of the network. -/
abbrev BV (h : ℕ) (m : ℕ → ℕ) : Type := LayeredVertex (bdB h m)

/-- The network `(1, 1 + m_1, …, 1 + m_{h-1}, 1)` with biases. -/
abbrev BG (h : ℕ) (m : ℕ → ℕ) : Graph (BV h m) := layered (bdB h m) True

/-- Its parameter space. -/
abbrev BP (h : ℕ) (m : ℕ → ℕ) : Type := (BG h m).Param

variable {h : ℕ} {m : ℕ → ℕ}

theorem bv_ext {a b : BV h m} (h1 : a.1.val = b.1.val) (h2 : a.2.val = b.2.val) : a = b := by
  obtain ⟨ℓ, k⟩ := a
  obtain ⟨ℓ', k'⟩ := b
  simp only at h1 h2
  have : ℓ = ℓ' := Fin.ext h1
  subst this
  have : k = k' := Fin.ext h2
  subst this
  rfl

theorem csnd (v : CV h) : v.2.val = 0 := by
  have : v.2.val < 1 := v.2.isLt
  omega

/-- The chain inside the network: the first neuron of each layer. -/
def emb (v : CV h) : BV h m := ⟨v.1, ⟨0, bdB_pos h m v.1⟩⟩

@[simp] theorem emb_fst (v : CV h) : (emb v : BV h m).1.val = v.1.val := rfl

@[simp] theorem emb_snd (v : CV h) : (emb v : BV h m).2.val = 0 := rfl

theorem emb_inj : Function.Injective (emb : CV h → BV h m) := fun a b e =>
  cv_ext (congrArg (fun v : BV h m => v.1.val) e)

/-- The new neurons: all neurons except the first of each layer. -/
def New (v : BV h m) : Prop := 1 ≤ v.2.val

theorem new_lay {v : BV h m} (hv : New v) : 0 < v.1.val ∧ v.1.val < h := by
  have h1 := v.2.isLt
  have h2 : 1 ≤ v.2.val := hv
  have h3 := v.1.isLt
  simp only [bdB] at h1
  split_ifs at h1 <;> omega

/-- The old neuron with the layer of `v`. -/
def unemb (v : BV h m) : CV h := ⟨v.1, ⟨0, cd_pos h v.1⟩⟩

theorem unemb_emb (v : CV h) : unemb (emb v : BV h m) = v := cv_ext rfl

theorem hadj (a v : CV h) : (CG h).adj a v ↔ (BG h m).adj (emb a) (emb v) := Iff.rfl

theorem hinp (v : CV h) : (CG h).IsInput v ↔ (BG h m).IsInput (emb v) :=
  (layered.isInput_iff (cd_pos h) v).trans (layered.isInput_iff (bdB_pos h m) (emb v)).symm

theorem hold (v : BV h m) : ¬ New v ↔ v ∈ Set.range (emb : CV h → BV h m) := by
  constructor
  · intro hv
    have h0 : v.2.val = 0 := by
      by_contra h3
      exact hv (by show 1 ≤ v.2.val; omega)
    exact ⟨unemb v, bv_ext rfl h0.symm⟩
  · rintro ⟨a, rfl⟩ h1
    have h2 : 1 ≤ (emb a : BV h m).2.val := h1
    simp at h2

theorem biasedB_iff (v : BV h m) : (BG h m).biased v ↔ 0 < v.1.val := by
  constructor
  · rintro ⟨-, a, ha⟩
    omega
  · intro hv
    have hlt := v.1.isLt
    exact ⟨trivial, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, bdB_pos h m _⟩⟩, by show v.1.val - 1 + 1 = _; omega⟩

theorem hbi (v : CV h) : (CG h).biased v ↔ (BG h m).biased (emb v) :=
  (biased_iff v).trans (biasedB_iff (emb v)).symm

theorem hin_old (v : BV h m) (hv : (BG h m).IsInput v) : ¬ New v := by
  have h0 := (layered.isInput_iff (bdB_pos h m) v).mp hv
  intro hN
  have := (new_lay hN).1
  omega

theorem hout_old (hh : 0 < h) (o : (BG h m).Output) : ¬ New o.1 := by
  have h0 := (layered.isOutput_iff (bdB_pos h m) hh o.1).mp o.2
  intro hN
  have := (new_lay hN).2
  omega

/-- The output of the network. -/
def outB (hh : 0 < h) : (BG h m).Output :=
  ⟨emb (outV h), (layered.isOutput_iff (bdB_pos h m) hh _).mpr outV_fst⟩

/-- The input `x`. -/
def inpB (x : ℝ) : (BG h m).Input → ℝ := fun _ => x

theorem hx (x : ℝ) (v : CV h) (hv : (CG h).IsInput v) :
    inp h x ⟨v, hv⟩ = inpB (m := m) x ⟨emb v, (hinp v).mp hv⟩ := rfl

/-- The new neurons, as a type. -/
abbrev JJ (h : ℕ) (m : ℕ → ℕ) : Type := {v : BV h m // New v}

theorem lay_pos (i : JJ h m) : 1 ≤ i.1.1.val := (new_lay i.2).1

theorem lay_lt (i : JJ h m) : i.1.1.val < h := (new_lay i.2).2

/-- The number `s_i`: positive, and different for different neurons of a layer. -/
def sI (v : BV h m) : ℝ := (v.2.val : ℝ) + 1

theorem sI_pos (v : BV h m) : 0 < sI v := by unfold sI; positivity

/-- The number `κ_i = s_i / (r c G_{ℓ+1} C_ℓ^r)` for a neuron of layer `ℓ`. -/
noncomputable def kap1 (cc : ℝ) (s : ℕ) (v : BV h m) : ℝ :=
  sI v / (((s : ℝ) + 2) * cc * Gc cc s h (v.1.val + 1) * Cc cc s v.1.val ^ (s + 2))

/-- `κ_{it} = κ_i`. -/
noncomputable def kap (cc : ℝ) (s : ℕ) (a _t : BV h m) : ℝ := kap1 cc s a

/-- The frozen system of the network (`app-m-eq:frozen` without the coordinates `η`, with
`λ_ℓ = 1 / C_ℓ`). -/
@[reducible] noncomputable def fz (cc : ℝ) (hcc : cc ≠ 0) (s h : ℕ) (m : ℕ → ℕ) : FrozenData where
  δ := s
  h := h
  J := JJ h m
  lay := fun i => i.1.1.val
  lay_pos := lay_pos
  lay_lt := lay_lt
  s := fun i => sI i.1
  s_pos := fun i => sI_pos i.1
  s_inj := fun i j h1 h2 => Subtype.ext (bv_ext h1 (by
    have : ((i.1.2.val : ℝ)) = (j.1.2.val : ℝ) := by unfold sI at h2; linarith
    exact_mod_cast this))
  lam := fun ℓ => 1 / Cc cc s ℓ
  lam_ne := fun ℓ => one_div_ne_zero (Cc_ne_zero hcc s ℓ)
  eta := fun _ => False
  eta_lt := fun _ hi => hi.elim
  cη := fun _ => 1
  cη_ne := fun _ => one_ne_zero
  s' := fun i => sI i.1
  s'_ne := fun i => (sI_pos i.1).ne'

/-! ### The projection -/

/-- The restriction to the chain, as a continuous linear map. -/
noncomputable def restrL : BP h m →L[ℝ] CP h :=
  LinearMap.toContinuousLinearMap
    { toFun := Graph.Bi.restrB emb
      map_add' := fun p q => Graph.ext_weight_bias
        (fun a v => by simp [Graph.Bi.weight_restrB hadj])
        (fun v => by simp [Graph.Bi.bias_restrB hbi])
      map_smul' := fun c p => Graph.ext_weight_bias
        (fun a v => by simp [Graph.Bi.weight_restrB hadj])
        (fun v => by simp [Graph.Bi.bias_restrB hbi]) }

@[simp] theorem restrL_apply (p : BP h m) : restrL p = Graph.Bi.restrB emb p := rfl

variable (cc : ℝ) (hcc : cc ≠ 0) (s : ℕ)

/-- The projection `π` to the pairs `(θ, b)`: the parameter of the chain and the point
`b = (v, ω)` of the fiber. It forgets the weights `γ_i`. -/
noncomputable def piL : BP h m →L[ℝ] CP h × (fz cc hcc s h m).Fiber :=
  restrL.prod
    ((ContinuousLinearMap.pi fun i : JJ h m =>
        (Graph.weightL (G := BG h m) (emb (cv h (i.1.1.val - 1))) i.1).prod
          (Graph.biasL (G := BG h m) i.1)).prod
      ((0 : BP h m →L[ℝ] ((fz cc hcc s h m).EtaIdx → ℝ)).prod
        (ContinuousLinearMap.pi fun c : (fz cc hcc s h m).Corner =>
          Graph.weightL (G := BG h m) c.1.2.1 c.1.1.1)))

theorem piL_fst (p : BP h m) : (piL cc hcc s p).1 = Graph.Bi.restrB emb p := rfl

theorem piL_v (p : BP h m) (i : JJ h m) :
    (piL cc hcc s p).2.1 i
      = (Graph.weight p (emb (cv h (i.1.1.val - 1))) i.1, Graph.bias p i.1) := by
  simp [piL, Graph.weightL_apply, Graph.biasL_apply]

theorem piL_om (p : BP h m) (c : (fz cc hcc s h m).Corner) :
    (piL cc hcc s p).2.2.2 c = Graph.weight p c.1.2.1 c.1.1.1 := by
  simp [piL, Graph.weightL_apply]

/-! ### The fields `Y_x` -/

/-- The activation of the old neuron of layer `ℓ` at the input `x`. -/
noncomputable def Aa (θ : CP h) (x : ℝ) (ℓ : ℕ) : ℝ :=
  (CG h).act (sig cc s) θ (inp h x) (cv h ℓ)

/-- The backward pass of the chain at the neuron of layer `ℓ`. -/
noncomputable def Gg (θ : CP h) (x : ℝ) (ℓ : ℕ) : ℝ :=
  (CG h).back (sig cc s) θ (inp h x) (outV h) (cv h ℓ)

/-- `σ'(u) = c r u^{r-1}`. -/
def dσ (u : ℝ) : ℝ := cc * (((s : ℝ) + 2) * u ^ (s + 1))

/-- The pre-activation `u_i = y_i a^{ℓ-1} + z_i` of a new neuron `i` of layer `ℓ`. -/
noncomputable def uu (x : ℝ) (q : CP h × (fz cc hcc s h m).Fiber) (i : JJ h m) : ℝ :=
  (q.2.1 i).1 * Aa cc s q.1 x (i.1.1.val - 1) + (q.2.1 i).2

/-- **The field `Y_x`** on the pairs `(θ, b)`:
`v̇_i = κ_i σ'(u_i) g^{ℓ+1} (a^{ℓ-1}, 1)`, `ω̇_{ji} = κ_j σ'(u_j) g^{ℓ+2} σ(u_i)`. -/
noncomputable def Y (x : ℝ) :
    CP h × (fz cc hcc s h m).Fiber → (fz cc hcc s h m).Fiber := fun q =>
  (fun i : JJ h m =>
      (kap1 cc s i.1 * dσ cc s (uu cc hcc s x q i) * Gg cc s q.1 x (i.1.1.val + 1)
          * Aa cc s q.1 x (i.1.1.val - 1),
        kap1 cc s i.1 * dσ cc s (uu cc hcc s x q i) * Gg cc s q.1 x (i.1.1.val + 1)),
    fun _ => 0,
    fun c : (fz cc hcc s h m).Corner =>
      kap1 cc s c.1.1.1 * dσ cc s (uu cc hcc s x q c.1.1) * Gg cc s q.1 x (c.1.1.1.1.val + 1)
        * (cc * uu cc hcc s x q c.1.2 ^ (s + 2)))

section limit

variable (hh0 : 0 < h) (T x : ℝ) (p : BP h m)

theorem pre_new (i : JJ h m) :
    (BG h m).pre (sig cc s) (Graph.Bi.psi New (kap cc s) T s 0 p) (inpB x) i.1
      = uu cc hcc s x (piL cc hcc s p) i := by
  rw [Graph.Bi.pre_psi_zero' emb_inj hadj hinp hold hbi _ p (hx x) i.1]
  have hl := lay_pos i
  have hlt := lay_lt i
  have hf : (cv h (i.1.1.val - 1)).1.val = i.1.1.val - 1 := cv_fst (by omega)
  rw [Finset.sum_eq_single (cv h (i.1.1.val - 1))]
  · simp only [uu, piL_v, piL_fst, Aa]
  · intro a _ ha
    rw [Graph.weight_of_not_adj p (fun hadj' => ha (cv_ext (by
      have : a.1.val + 1 = i.1.1.val := hadj'
      rw [hf]; omega))), zero_mul]
  · simp

theorem act_new (i : JJ h m) :
    (BG h m).act (sig cc s) (Graph.Bi.psi New (kap cc s) T s 0 p) (inpB x) i.1
      = cc * uu cc hcc s x (piL cc hcc s p) i ^ (s + 2) := by
  rw [Graph.act_of_not_isInput _ _ _ (fun hI => hin_old _ hI i.2), pre_new]

theorem act_old (v : CV h) :
    (BG h m).act (sig cc s) (Graph.Bi.psi New (kap cc s) T s 0 p) (inpB x) (emb v)
      = (CG h).act (sig cc s) (Graph.Bi.restrB emb p) (inp h x) v :=
  Graph.Bi.act_psi_zero emb_inj hadj hinp hold hbi _ p (hx x) v

theorem bhat_old (v : CV h) :
    Graph.Bi.bhat New (kap cc s) T cc s 0 p (inpB x) (emb (outV h)) (emb v)
      = (CG h).back (sig cc s) (Graph.Bi.restrB emb p) (inp h x) (outV h) v :=
  Graph.Bi.bhat_zero_old emb_inj hadj hinp hold hbi p (hx x) (outV h) v

theorem bhat_new (i : JJ h m) :
    Graph.Bi.bhat New (kap cc s) T cc s 0 p (inpB x) (emb (outV h)) i.1
      = dσ cc s (uu cc hcc s x (piL cc hcc s p) i)
        * (T * kap1 cc s i.1 * Gg cc s (Graph.Bi.restrB emb p) x (i.1.1.val + 1)) := by
  rw [Graph.Bi.bhat_zero_new emb_inj hadj hinp hold hbi p (hx x) (outV h) i.2]
  have hpre : (BG h m).pre (fun z => cc * z ^ (s + 2))
      (Graph.Bi.psi New (kap cc s) T s 0 p) (inpB x) i.1
      = uu cc hcc s x (piL cc hcc s p) i := pre_new cc hcc s T x p i
  have hd : deriv (fun z : ℝ => cc * z ^ (s + 2)) (uu cc hcc s x (piL cc hcc s p) i)
      = dσ cc s (uu cc hcc s x (piL cc hcc s p) i) := deriv_sig cc s _
  rw [hpre, hd]
  congr 1
  have hlt := lay_lt i
  have hf : (cv h (i.1.1.val + 1)).1.val = i.1.1.val + 1 := cv_fst (by omega)
  rw [Finset.sum_eq_single (cv h (i.1.1.val + 1))]
  · have hadj' : (BG h m).adj i.1 (emb (cv h (i.1.1.val + 1))) := by
      show i.1.1.val + 1 = _
      rw [emb_fst, hf]
    simp only [hadj', ↓reduceIte, kap, Gg]
  · intro t' _ ht'
    have ha : ¬ (BG h m).adj i.1 (emb t') := fun ha => ht' (cv_ext (by
      have h1 : i.1.1.val + 1 = t'.1.val := ha
      rw [hf]; omega))
    simp [ha]
  · simp

theorem weight_limW (a v : BV h m) :
    Graph.weight (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) a v
      = if (BG h m).adj a v then (if New a ∧ ¬ New v then T else 1)
          * (Graph.Bi.bhat New (kap cc s) T cc s 0 p (inpB x) (emb (outV h)) v
            * (BG h m).act (sig cc s) (Graph.Bi.psi New (kap cc s) T s 0 p) (inpB x) a)
        else 0 := by
  rw [Graph.Bi.limW, Graph.weight_paramOf]
  rfl

theorem bias_limW (v : BV h m) :
    Graph.bias (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) v
      = if (BG h m).biased v then
          Graph.Bi.bhat New (kap cc s) T cc s 0 p (inpB x) (emb (outV h)) v
        else 0 := by
  rw [Graph.Bi.limW, Graph.bias_paramOf]
  rfl

theorem weight_limW_v (i : JJ h m) :
    Graph.weight (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p)
        (emb (cv h (i.1.1.val - 1))) i.1
      = T * (kap1 cc s i.1 * dσ cc s (uu cc hcc s x (piL cc hcc s p) i)
          * Gg cc s (piL cc hcc s p).1 x (i.1.1.val + 1)
          * Aa cc s (piL cc hcc s p).1 x (i.1.1.val - 1)) := by
  have hl := lay_pos i
  have hlt := lay_lt i
  have hf : (cv h (i.1.1.val - 1)).1.val = i.1.1.val - 1 := cv_fst (by omega)
  have hadj' : (BG h m).adj (emb (cv h (i.1.1.val - 1))) i.1 := by
    show _ + 1 = _
    rw [emb_fst, hf]
    omega
  have hN : ¬ New (emb (cv h (i.1.1.val - 1)) : BV h m) := (hold _).mpr ⟨_, rfl⟩
  rw [weight_limW]
  simp only [hadj', ↓reduceIte, hN, false_and, one_mul]
  rw [bhat_new cc hcc, act_old]
  simp only [Aa, piL_fst]
  ring

theorem bias_limW_v (i : JJ h m) :
    Graph.bias (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) i.1
      = T * (kap1 cc s i.1 * dσ cc s (uu cc hcc s x (piL cc hcc s p) i)
          * Gg cc s (piL cc hcc s p).1 x (i.1.1.val + 1)) := by
  have hb : (BG h m).biased i.1 := (biasedB_iff _).mpr (lay_pos i)
  rw [bias_limW]
  simp only [hb, ↓reduceIte]
  rw [bhat_new cc hcc]
  simp only [piL_fst]
  ring

theorem weight_limW_om (c : (fz cc hcc s h m).Corner) :
    Graph.weight (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) c.1.2.1 c.1.1.1
      = T * (kap1 cc s c.1.1.1 * dσ cc s (uu cc hcc s x (piL cc hcc s p) c.1.1)
          * Gg cc s (piL cc hcc s p).1 x (c.1.1.1.1.val + 1)
          * (cc * uu cc hcc s x (piL cc hcc s p) c.1.2 ^ (s + 2))) := by
  have hc : c.1.1.1.1.val = c.1.2.1.1.val + 1 := c.2
  have hadj' : (BG h m).adj c.1.2.1 c.1.1.1 := hc.symm
  have hN1 : New c.1.1.1 := c.1.1.2
  have hN2 : New c.1.2.1 := c.1.2.2
  rw [weight_limW]
  simp only [hadj', ↓reduceIte, hN1, hN2, not_true_eq_false, and_false]
  rw [bhat_new cc hcc, act_new cc hcc]
  simp only [piL_fst]
  ring

/-- **The limit system** (Lemma `app-m-lem:limit` with biases). After the projection `π` the
limit field of the input `x` is `(X_x(θ), T · Y_x(θ, b))`. -/
theorem piL_limW :
    piL cc hcc s (Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p)
      = (X cc s hh0 x (piL cc hcc s p).1, T • Y cc hcc s x (piL cc hcc s p)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [piL_fst]
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [Graph.Bi.weight_restrB hadj, weight_limW, weight_X]
      by_cases hav : a.1.val + 1 = v.1.val
      · have hav' : (BG h m).adj (emb a) (emb v) := hav
        have hNa : ¬ New (emb a : BV h m) := (hold _).mpr ⟨a, rfl⟩
        simp only [hav, hav', ↓reduceIte, hNa, false_and, one_mul]
        rw [bhat_old, act_old]
      · have hav' : ¬ (BG h m).adj (emb a) (emb v) := hav
        simp only [hav, hav', ↓reduceIte]
    · rw [Graph.Bi.bias_restrB hbi, bias_limW]
      by_cases hv : 0 < v.1.val
      · have hb : (BG h m).biased (emb v) := (biasedB_iff _).mpr hv
        simp only [hb, ↓reduceIte]
        rw [bias_X cc s hh0 x _ hv, bhat_old]
      · have hb : ¬ (BG h m).biased (emb v) := fun hb => hv ((biasedB_iff _).mp hb)
        simp only [hb, ↓reduceIte]
        exact (Graph.bias_of_not_biased _ (fun hb' => hv ((biased_iff v).mp hb'))).symm
  · funext i
    rw [piL_v]
    simp only [Y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
    rw [weight_limW_v, bias_limW_v]
  · funext i
    exact i.2.elim
  · funext c
    rw [piL_om]
    simp only [Y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
    rw [weight_limW_om]

end limit

/-! ### Reversal of the order of the coefficients -/

/-- If `q x = x^N P(1/x)` for `x ≠ 0`, with a polynomial `P` of degree at most `N` and a
continuous function `q`, then the coefficient of `x^k` in `q` is the coefficient of `t^{N-k}`
in `P`. -/
theorem interp_rev {N : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ N) {q : ℝ → ℝ}
    (hq : Continuous q) (hqP : ∀ x, x ≠ 0 → q x = x ^ N * P.eval (1 / x)) (k : Fin (N + 1)) :
    interp N q k = P.coeff (N - k) := by
  refine interp_eq (c := fun k : Fin (N + 1) => P.coeff (N - k)) (fun x => ?_) k
  have hc : Continuous fun x : ℝ => ∑ k : Fin (N + 1), x ^ (k : ℕ) • P.coeff (N - k) := by
    fun_prop
  have hEq : q = fun x : ℝ => ∑ k : Fin (N + 1), x ^ (k : ℕ) • P.coeff (N - k) := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hq hc (fun x hx => ?_)
    have hx0 : x ≠ 0 := hx
    rw [hqP x hx0, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range,
      Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
    have hj : ((Fin.rev j : Fin (N + 1)) : ℕ) = N - j := by rw [Fin.val_rev]; omega
    have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
    have e : N - (N - (j : ℕ)) = j := by omega
    have hxN : x ^ N = x ^ (N - (j : ℕ)) * x ^ (j : ℕ) := by
      rw [← pow_add]; congr 1; omega
    simp only [Fin.revPerm_apply, hj, e, smul_eq_mul]
    rw [hxN, one_div, inv_pow]
    field_simp
  exact congrFun hEq x

theorem word_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I I' : Type*}
    (B : I → E → E) (e : I' → I) (w : List I') :
    word (fun k => B (e k)) w = word B (w.map e) := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    cases w with
    | nil => rfl
    | cons k' w =>
      simp only [List.map_cons] at ih
      rw [word_cons_cons, List.map_cons, List.map_cons, word_cons_cons, ih]

/-- The words of length at least three in the frozen coefficient fields, taken in the reverse
order, span the fiber. -/
theorem span_word_rev (D : FrozenData) {b : D.Fiber} (hb : ∀ i, b.1 i = (1, 0)) :
    Submodule.span ℝ {v | ∃ w : List (Fin (D.N + 1)),
      1 < w.length ∧ word (fun k => D.frozenCoeff (Fin.rev k)) w b = v} = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← D.span_word_frozenCoeff_eq_top (b := b) hb]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.map Fin.rev, by rw [List.length_map]; omega, ?_⟩
  rw [word_reindex D.frozenCoeff Fin.rev, List.map_map]
  have e : (Fin.rev ∘ Fin.rev : Fin (D.N + 1) → _) = id := by
    funext k; simp
  rw [e, List.map_id]

/-! ### Three identities of real numbers -/

theorem u_factor {C X1 : ℝ} (hC : C ≠ 0) (hX : X1 ≠ 0) (y z : ℝ) :
    y * (C * X1) + z = C * X1 * (y + 1 / C * (1 / X1) * z) := by
  field_simp

theorem alg1 (n : ℕ) {R cc G C X1 xr sI u U : ℝ} (hR : R ≠ 0) (hcc : cc ≠ 0) (hG : G ≠ 0)
    (hC : C ≠ 0) (hX : X1 ≠ 0) (hu : u = C * X1 * U) :
    sI / (R * cc * G * C ^ (n + 2)) * (cc * (R * u ^ (n + 1))) * (G * xr) * (C * X1)
      = xr * X1 ^ (n + 2) * (sI * U ^ (n + 1)) := by
  subst hu
  field_simp
  ring

theorem alg2 (n : ℕ) {R cc G C X1 xr sI u U : ℝ} (hR : R ≠ 0) (hcc : cc ≠ 0) (hG : G ≠ 0)
    (hC : C ≠ 0) (hX : X1 ≠ 0) (hu : u = C * X1 * U) :
    sI / (R * cc * G * C ^ (n + 2)) * (cc * (R * u ^ (n + 1))) * (G * xr)
      = xr * X1 ^ (n + 2) * (sI * U ^ (n + 1) * (1 / C * (1 / X1))) := by
  subst hu
  field_simp
  ring

theorem alg3 (n : ℕ) {R cc G2 C C' X1 X2 xr2 sIj uj Uj ui Ui : ℝ} (hR : R ≠ 0) (hcc : cc ≠ 0)
    (hG : G2 ≠ 0) (hC' : C' ≠ 0) (hX2 : X2 ≠ 0) (eC : C' = cc * C ^ (n + 2))
    (eX : X2 = X1 ^ (n + 2)) (huj : uj = C' * X2 * Uj) (hui : ui = C * X1 * Ui) :
    sIj / (R * cc * G2 * C' ^ (n + 2)) * (cc * (R * uj ^ (n + 1))) * (G2 * xr2)
        * (cc * ui ^ (n + 2))
      = xr2 * X2 ^ (n + 2) * (sIj * Uj ^ (n + 1) * Ui ^ (n + 2)) := by
  have e : cc * ui ^ (n + 2) = C' * X2 * Ui ^ (n + 2) := by
    rw [hui, eC, eX]; ring
  rw [e]
  subst huj
  field_simp
  ring

/-! ### The frozen system at `θ_*` -/

section star

variable (x : ℝ)

theorem Aa_star (i : JJ h m) :
    Aa cc s (θstar h) x (i.1.1.val - 1)
      = Cc cc s i.1.1.val * x ^ ((s + 2) ^ (i.1.1.val - 1)) := by
  have hl := lay_pos i
  have hlt := lay_lt i
  unfold Aa
  rw [act_star, cv_fst (by omega)]
  have : i.1.1.val - 1 + 1 = i.1.1.val := by omega
  rw [this]

theorem Gg_star (i : JJ h m) :
    Gg cc s (θstar h) x (i.1.1.val + 1)
      = Gc cc s h (i.1.1.val + 1) * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ i.1.1.val) := by
  have hlt := lay_lt i
  have hf : (cv h (i.1.1.val + 1)).1.val = i.1.1.val + 1 := cv_fst (by omega)
  unfold Gg
  rw [back_star cc s x _ (by omega), hf, Nat.add_sub_cancel]

theorem xpow (i : JJ h m) :
    x ^ ((s + 2) ^ (h - 1))
      = x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ i.1.1.val)
        * (x ^ ((s + 2) ^ (i.1.1.val - 1))) ^ (s + 2) := by
  have hl := lay_pos i
  have hlt := lay_lt i
  have h1 : (s + 2) ^ (i.1.1.val - 1) * (s + 2) = (s + 2) ^ i.1.1.val := by
    rw [← pow_succ]; congr 1; omega
  have h2 : (s + 2) ^ i.1.1.val ≤ (s + 2) ^ (h - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [← pow_mul, h1, ← pow_add]
  congr 1
  omega

theorem uu_star (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    uu cc hcc s x (θstar h, b) i
      = (b.1 i).1 * (Cc cc s i.1.1.val * x ^ ((s + 2) ^ (i.1.1.val - 1))) + (b.1 i).2 := by
  unfold uu
  simp only
  rw [Aa_star]

theorem u_frozen (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    (fz cc hcc s h m).u (1 / x) i b.1
      = (b.1 i).1 + 1 / Cc cc s i.1.1.val * (1 / x ^ ((s + 2) ^ (i.1.1.val - 1))) * (b.1 i).2 := by
  show (b.1 i).1 + 1 / Cc cc s i.1.1.val * (1 / x) ^ ((s + 2) ^ (i.1.1.val - 1)) * (b.1 i).2 = _
  rw [one_div_pow]

theorem Y_v1 (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    ((Y cc hcc s x (θstar h, b)).1 i).1
      = kap1 cc s i.1
        * dσ cc s ((b.1 i).1 * (Cc cc s i.1.1.val * x ^ ((s + 2) ^ (i.1.1.val - 1)))
          + (b.1 i).2)
        * (Gc cc s h (i.1.1.val + 1) * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ i.1.1.val))
        * (Cc cc s i.1.1.val * x ^ ((s + 2) ^ (i.1.1.val - 1))) := by
  show kap1 cc s i.1 * dσ cc s (uu cc hcc s x (θstar h, b) i)
    * Gg cc s (θstar h) x (i.1.1.val + 1) * Aa cc s (θstar h) x (i.1.1.val - 1) = _
  rw [uu_star, Gg_star, Aa_star]

theorem Y_v2 (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    ((Y cc hcc s x (θstar h, b)).1 i).2
      = kap1 cc s i.1
        * dσ cc s ((b.1 i).1 * (Cc cc s i.1.1.val * x ^ ((s + 2) ^ (i.1.1.val - 1)))
          + (b.1 i).2)
        * (Gc cc s h (i.1.1.val + 1) * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ i.1.1.val)) := by
  show kap1 cc s i.1 * dσ cc s (uu cc hcc s x (θstar h, b) i)
    * Gg cc s (θstar h) x (i.1.1.val + 1) = _
  rw [uu_star, Gg_star]

theorem Y_om (b : (fz cc hcc s h m).Fiber) (c : (fz cc hcc s h m).Corner) :
    (Y cc hcc s x (θstar h, b)).2.2 c
      = kap1 cc s c.1.1.1
        * dσ cc s ((b.1 c.1.1).1
            * (Cc cc s c.1.1.1.1.val * x ^ ((s + 2) ^ (c.1.1.1.1.val - 1))) + (b.1 c.1.1).2)
        * (Gc cc s h (c.1.1.1.1.val + 1)
          * x ^ ((s + 2) ^ (h - 1) - (s + 2) ^ c.1.1.1.1.val))
        * (cc * ((b.1 c.1.2).1
            * (Cc cc s c.1.2.1.1.val * x ^ ((s + 2) ^ (c.1.2.1.1.val - 1))) + (b.1 c.1.2).2)
          ^ (s + 2)) := by
  show kap1 cc s c.1.1.1 * dσ cc s (uu cc hcc s x (θstar h, b) c.1.1)
    * Gg cc s (θstar h) x (c.1.1.1.1.val + 1)
    * (cc * uu cc hcc s x (θstar h, b) c.1.2 ^ (s + 2)) = _
  rw [uu_star, uu_star, Gg_star]

variable {x}

theorem rev_v1 (hx : x ≠ 0) (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    ((Y cc hcc s x (θstar h, b)).1 i).1
      = x ^ ((s + 2) ^ (h - 1)) * (sI i.1 * (fz cc hcc s h m).u (1 / x) i b.1 ^ (s + 1)) := by
  have hR : ((s : ℝ) + 2) ≠ 0 := by positivity
  rw [Y_v1, u_frozen, xpow s x i]
  unfold kap1 dσ
  exact alg1 s hR hcc (Gc_ne_zero hcc s h _) (Cc_ne_zero hcc s _) (pow_ne_zero _ hx)
    (u_factor (Cc_ne_zero hcc s _) (pow_ne_zero _ hx) _ _)

theorem rev_v2 (hx : x ≠ 0) (b : (fz cc hcc s h m).Fiber) (i : JJ h m) :
    ((Y cc hcc s x (θstar h, b)).1 i).2
      = x ^ ((s + 2) ^ (h - 1)) * (sI i.1 * (fz cc hcc s h m).u (1 / x) i b.1 ^ (s + 1)
        * (1 / Cc cc s i.1.1.val * (1 / x ^ ((s + 2) ^ (i.1.1.val - 1))))) := by
  have hR : ((s : ℝ) + 2) ≠ 0 := by positivity
  rw [Y_v2, u_frozen, xpow s x i]
  unfold kap1 dσ
  exact alg2 s hR hcc (Gc_ne_zero hcc s h _) (Cc_ne_zero hcc s _) (pow_ne_zero _ hx)
    (u_factor (Cc_ne_zero hcc s _) (pow_ne_zero _ hx) _ _)

theorem rev_om (hx : x ≠ 0) (b : (fz cc hcc s h m).Fiber) (c : (fz cc hcc s h m).Corner) :
    (Y cc hcc s x (θstar h, b)).2.2 c
      = x ^ ((s + 2) ^ (h - 1)) * (sI c.1.1.1 * (fz cc hcc s h m).u (1 / x) c.1.1 b.1 ^ (s + 1)
        * (fz cc hcc s h m).u (1 / x) c.1.2 b.1 ^ (s + 2)) := by
  have hR : ((s : ℝ) + 2) ≠ 0 := by positivity
  have hc : c.1.1.1.1.val = c.1.2.1.1.val + 1 := c.2
  have hl := lay_pos c.1.2
  have eC : Cc cc s c.1.1.1.1.val = cc * Cc cc s c.1.2.1.1.val ^ (s + 2) := by
    rw [hc]; exact Cc_succ cc s hl
  have eX : x ^ ((s + 2) ^ (c.1.1.1.1.val - 1))
      = (x ^ ((s + 2) ^ (c.1.2.1.1.val - 1))) ^ (s + 2) := by
    rw [← pow_mul, hc, Nat.add_sub_cancel, ← pow_succ]
    congr 2
    omega
  rw [Y_om, u_frozen, u_frozen, xpow s x c.1.1]
  unfold kap1 dσ
  exact alg3 s hR hcc (Gc_ne_zero hcc s h _) (Cc_ne_zero hcc s _) (pow_ne_zero _ hx) eC eX
    (u_factor (Cc_ne_zero hcc s _) (pow_ne_zero _ hx) _ _)
    (u_factor (Cc_ne_zero hcc s _) (pow_ne_zero _ hx) _ _)

end star

/-! ### The coefficient fields -/

theorem contDiff_Y (x : ℝ) : ContDiff ℝ ∞ (Y (h := h) (m := m) cc hcc s x) := by
  have hσ : ContDiff ℝ ∞ (sig cc s) := contDiff_const.mul (contDiff_id.pow _)
  have hA : ∀ ℓ, ContDiff ℝ ∞ fun q : CP h × (fz cc hcc s h m).Fiber => Aa cc s q.1 x ℓ :=
    fun ℓ => (Graph.contDiff_act hσ (inp h x) (cv h ℓ)).comp contDiff_fst
  have hG : ∀ ℓ, ContDiff ℝ ∞ fun q : CP h × (fz cc hcc s h m).Fiber => Gg cc s q.1 x ℓ :=
    fun ℓ => (Graph.contDiff_back hσ (inp h x) (outV h) (cv h ℓ)).comp contDiff_fst
  have hv : ∀ i : JJ h m, ContDiff ℝ ∞ fun q : CP h × (fz cc hcc s h m).Fiber => q.2.1 i :=
    fun i => by fun_prop
  have hu : ∀ i : JJ h m,
      ContDiff ℝ ∞ fun q : CP h × (fz cc hcc s h m).Fiber => uu cc hcc s x q i :=
    fun i => ((contDiff_fst.comp (hv i)).mul (hA _)).add (contDiff_snd.comp (hv i))
  have hd : ∀ i : JJ h m, ContDiff ℝ ∞
      fun q : CP h × (fz cc hcc s h m).Fiber => dσ cc s (uu cc hcc s x q i) :=
    fun i => contDiff_const.mul (contDiff_const.mul ((hu i).pow _))
  unfold Y
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ContDiff.prodMk ?_ ?_)
    (ContDiff.prodMk contDiff_const (contDiff_pi.mpr fun c => ?_))
  · exact ((contDiff_const.mul (hd i)).mul (hG _)).mul (hA _)
  · exact (contDiff_const.mul (hd i)).mul (hG _)
  · exact ((contDiff_const.mul (hd _)).mul (hG _)).mul (contDiff_const.mul ((hu _).pow _))

/-- The coefficient fields of `x ↦ Y_x`. -/
noncomputable def Yc (h : ℕ) (m : ℕ → ℕ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    CP h × (fz cc hcc s h m).Fiber → (fz cc hcc s h m).Fiber :=
  interp ((s + 2) ^ (h - 1)) (fun x => Y cc hcc s x) k

theorem contDiff_Yc (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    ContDiff ℝ ∞ (Yc cc hcc s h m k) := by
  unfold Yc interp
  have e : (∑ j : Fin ((s + 2) ^ (h - 1) + 1),
        (nodeMatrix ((s + 2) ^ (h - 1)))⁻¹ k j • Y (h := h) (m := m) cc hcc s ((j : ℕ) : ℝ))
      = fun q => ∑ j : Fin ((s + 2) ^ (h - 1) + 1),
        (nodeMatrix ((s + 2) ^ (h - 1)))⁻¹ k j
          • Y (h := h) (m := m) cc hcc s ((j : ℕ) : ℝ) q := by
    funext q; simp [Finset.sum_apply]
  rw [e]
  exact ContDiff.sum fun j _ => (contDiff_Y cc hcc s ((j : ℕ) : ℝ)).const_smul _

/-- The coefficient fields of the limit fields `x ↦ limW 0` of the inputs `x`. -/
noncomputable def ZC (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    BP h m → BP h m :=
  coeffField (fun x => Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0))
    ((s + 2) ^ (h - 1)) k

theorem contDiff_limW0 (hh0 : 0 < h) (T x : ℝ) :
    ContDiff ℝ ∞ (Graph.Bi.limW (G := BG h m) New (kap cc s) T cc s 0 (inpB x, outB hh0)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × BP h m =>
      Graph.Bi.limW New (kap cc s) T cc s q.1 (inpB x, outB hh0) q.2 :=
    Graph.Bi.contDiff_limW _
  have h2 : ContDiff ℝ ∞ fun p : BP h m => ((0 : ℝ), p) := contDiff_prodMk_right (0 : ℝ)
  have h3 := h1.comp h2
  exact h3

theorem contDiff_ZC (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    ContDiff ℝ ∞ (ZC (m := m) cc s hh0 T k) :=
  contDiff_coeffField (fun x => contDiff_limW0 cc s hh0 T x) _ k

/-- The projection `π` relates the coefficient fields of the limit system to the fields
`(X_k, T Y_k)` of Proposition `app-m-prop:rate`. -/
theorem piL_ZC (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) (p : BP h m) :
    piL cc hcc s (ZC cc s hh0 T k p)
      = rateField (Xc cc s hh0) (Yc cc hcc s h m) T k (piL cc hcc s p) := by
  have h1 : ZC cc s hh0 T k p = interp ((s + 2) ^ (h - 1))
      (fun x => Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) k := by
    rw [ZC, coeffField, interp_apply]
  have h2 := map_interp (piL (h := h) (m := m) cc hcc s).toLinearMap
    ((s + 2) ^ (h - 1))
    (fun x => Graph.Bi.limW New (kap cc s) T cc s 0 (inpB x, outB hh0) p) k
  simp only [ContinuousLinearMap.coe_coe] at h2
  rw [h1, h2]
  simp only [piL_limW]
  have hX : Xc cc s hh0 k (piL cc hcc s p).1
      = interp ((s + 2) ^ (h - 1)) (fun x => X cc s hh0 x (piL cc hcc s p).1) k := by
    rw [Xc, coeffField, interp_apply]
  have hYc : Yc cc hcc s h m k (piL cc hcc s p)
      = interp ((s + 2) ^ (h - 1)) (fun x => Y cc hcc s x (piL cc hcc s p)) k := by
    rw [Yc, interp_apply]
  show _ = (Xc cc s hh0 k (piL cc hcc s p).1, T • Yc cc hcc s h m k (piL cc hcc s p))
  rw [hX, hYc]
  simp only [interp, Prod.smul_mk, Finset.smul_sum]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- A coordinate of a coefficient field `Y_k(θ_*, ·)` is a coefficient, in the reverse order,
of a polynomial `P`, if the coordinate of `Y_x(θ_*, b)` is `x^N P(1/x)`. -/
theorem comp_rev (f : (fz cc hcc s h m).Fiber →ₗ[ℝ] ℝ) (b : (fz cc hcc s h m).Fiber)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ (s + 2) ^ (h - 1))
    (hq : Continuous fun x => f (Y cc hcc s x (θstar h, b)))
    (hrev : ∀ x, x ≠ 0 →
      f (Y cc hcc s x (θstar h, b)) = x ^ ((s + 2) ^ (h - 1)) * P.eval (1 / x))
    (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    f (Yc cc hcc s h m k (θstar h, b)) = P.coeff ((s + 2) ^ (h - 1) - k) := by
  have h1 : Yc cc hcc s h m k (θstar h, b)
      = interp ((s + 2) ^ (h - 1)) (fun x => Y cc hcc s x (θstar h, b)) k := by
    rw [Yc, interp_apply]
  rw [h1, map_interp]
  exact interp_rev hP hq hrev k

/-- **The frozen system** (proof of Theorem `app-m-thm:ext` (ii)): the frozen fields of the
fields `Y_k` at `θ_*` are the frozen coefficient fields of `app-m-eq:frozen` in the reverse
order, `Y_k(θ_*, ·) = F_{N-k}`. -/
theorem frozen_Yc (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    frozen (Yc cc hcc s h m) (θstar h) k = (fz cc hcc s h m).frozenCoeff (Fin.rev k) := by
  funext b
  have hrev : ((Fin.rev k : Fin ((s + 2) ^ (h - 1) + 1)) : ℕ) = (s + 2) ^ (h - 1) - k := by
    rw [Fin.val_rev]; omega
  refine Prod.ext (funext fun i => Prod.ext ?_ ?_)
    (Prod.ext (funext fun i => i.2.elim) (funext fun c => ?_))
  · -- the first coordinate of `v_i`
    let f : (fz cc hcc s h m).Fiber →ₗ[ℝ] ℝ :=
      { toFun := fun y => (y.1 i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let P : Polynomial ℝ :=
      Polynomial.C (sI i.1) * (fz cc hcc s h m).upoly i b.1 ^ (s + 1)
    have hP : P.natDegree ≤ (s + 2) ^ (h - 1) :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        (((fz cc hcc s h m).natDegree_upoly_pow_le i b.1 _).trans
          ((fz cc hcc s h m).mul_p_le_N (Nat.le_succ (s + 1)) (lay_pos i) (lay_lt i)))
    have hq : Continuous fun x => f (Y cc hcc s x (θstar h, b)) := by
      have e : (fun x => f (Y cc hcc s x (θstar h, b)))
          = fun x => _ := funext fun x => Y_v1 cc hcc s x b i
      rw [e]
      simp only [dσ]
      fun_prop
    have hr : ∀ x, x ≠ 0 →
        f (Y cc hcc s x (θstar h, b)) = x ^ ((s + 2) ^ (h - 1)) * P.eval (1 / x) := by
      intro x hx
      have e : P.eval (1 / x) = sI i.1 * (fz cc hcc s h m).u (1 / x) i b.1 ^ (s + 1) := by
        simp [P, FrozenData.eval_upoly]
      rw [e]
      exact rev_v1 cc hcc s hx b i
    have e1 := ((fz cc hcc s h m).frozenCoeff_v1 (Fin.rev k) b i).trans
      (congrArg (fun n => P.coeff n) hrev)
    exact (comp_rev cc hcc s f b hP hq hr k).trans e1.symm
  · -- the second coordinate of `v_i`
    let f : (fz cc hcc s h m).Fiber →ₗ[ℝ] ℝ :=
      { toFun := fun y => (y.1 i).2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let P : Polynomial ℝ :=
      Polynomial.C (sI i.1 * (1 / Cc cc s i.1.1.val))
        * (Polynomial.X ^ ((s + 2) ^ (i.1.1.val - 1))
          * (fz cc hcc s h m).upoly i b.1 ^ (s + 1))
    have hP : P.natDegree ≤ (s + 2) ^ (h - 1) := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      have h1 : ((fz cc hcc s h m).upoly i b.1 ^ (s + 1)).natDegree
          ≤ (s + 1) * (s + 2) ^ (i.1.1.val - 1) :=
        (fz cc hcc s h m).natDegree_upoly_pow_le i b.1 (s + 1)
      have h2 : (Polynomial.X ^ ((s + 2) ^ (i.1.1.val - 1)) : Polynomial ℝ).natDegree
          ≤ (s + 2) ^ (i.1.1.val - 1) := Polynomial.natDegree_X_pow_le _
      have h3 : (s + 2) * (s + 2) ^ (i.1.1.val - 1) ≤ (s + 2) ^ (h - 1) :=
        (fz cc hcc s h m).mul_p_le_N (m := s + 2) le_rfl (lay_pos i) (lay_lt i)
      have e : (s + 2) * (s + 2) ^ (i.1.1.val - 1)
          = (s + 2) ^ (i.1.1.val - 1) + (s + 1) * (s + 2) ^ (i.1.1.val - 1) := by ring
      omega
    have hq : Continuous fun x => f (Y cc hcc s x (θstar h, b)) := by
      have e : (fun x => f (Y cc hcc s x (θstar h, b)))
          = fun x => _ := funext fun x => Y_v2 cc hcc s x b i
      rw [e]
      simp only [dσ]
      fun_prop
    have hr : ∀ x, x ≠ 0 →
        f (Y cc hcc s x (θstar h, b)) = x ^ ((s + 2) ^ (h - 1)) * P.eval (1 / x) := by
      intro x hx
      have e : P.eval (1 / x) = sI i.1 * (fz cc hcc s h m).u (1 / x) i b.1 ^ (s + 1)
          * (1 / Cc cc s i.1.1.val * (1 / x ^ ((s + 2) ^ (i.1.1.val - 1)))) := by
        simp [P, FrozenData.eval_upoly]
        ring
      rw [e]
      exact rev_v2 cc hcc s hx b i
    have e1 := ((fz cc hcc s h m).frozenCoeff_v2 (Fin.rev k) b i).trans
      (congrArg (fun n => P.coeff n) hrev)
    exact (comp_rev cc hcc s f b hP hq hr k).trans e1.symm
  · -- the corner coordinates
    let f : (fz cc hcc s h m).Fiber →ₗ[ℝ] ℝ :=
      { toFun := fun y => y.2.2 c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let P : Polynomial ℝ :=
      Polynomial.C (sI c.1.1.1) * ((fz cc hcc s h m).upoly c.1.1 b.1 ^ (s + 1)
        * (fz cc hcc s h m).upoly c.1.2 b.1 ^ (s + 2))
    have hc : c.1.1.1.1.val = c.1.2.1.1.val + 1 := c.2
    have hP : P.natDegree ≤ (s + 2) ^ (h - 1) := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      have h1 : ((fz cc hcc s h m).upoly c.1.1 b.1 ^ (s + 1)).natDegree
          ≤ (s + 1) * (s + 2) ^ (c.1.1.1.1.val - 1) :=
        (fz cc hcc s h m).natDegree_upoly_pow_le c.1.1 b.1 (s + 1)
      have h2 : ((fz cc hcc s h m).upoly c.1.2 b.1 ^ (s + 2)).natDegree
          ≤ (s + 2) * (s + 2) ^ (c.1.2.1.1.val - 1) :=
        (fz cc hcc s h m).natDegree_upoly_pow_le c.1.2 b.1 (s + 2)
      have h3 : (s + 2) ^ (c.1.2.1.1.val + 1 - 1)
          = (s + 2) * (s + 2) ^ (c.1.2.1.1.val - 1) :=
        (fz cc hcc s h m).p_succ (lay_pos c.1.2)
      have h4 : (s + 2) * (s + 2) ^ (c.1.1.1.1.val - 1) ≤ (s + 2) ^ (h - 1) :=
        (fz cc hcc s h m).mul_p_le_N (m := s + 2) le_rfl (lay_pos c.1.1) (lay_lt c.1.1)
      rw [hc] at h1 h4
      have e : (s + 2) * (s + 2) ^ (c.1.2.1.1.val + 1 - 1)
          = (s + 1) * (s + 2) ^ (c.1.2.1.1.val + 1 - 1) + (s + 2) ^ (c.1.2.1.1.val + 1 - 1) := by
        ring
      omega
    have hq : Continuous fun x => f (Y cc hcc s x (θstar h, b)) := by
      have e : (fun x => f (Y cc hcc s x (θstar h, b)))
          = fun x => _ := funext fun x => Y_om cc hcc s x b c
      rw [e]
      simp only [dσ]
      fun_prop
    have hr : ∀ x, x ≠ 0 →
        f (Y cc hcc s x (θstar h, b)) = x ^ ((s + 2) ^ (h - 1)) * P.eval (1 / x) := by
      intro x hx
      have e : P.eval (1 / x) = sI c.1.1.1 * (fz cc hcc s h m).u (1 / x) c.1.1 b.1 ^ (s + 1)
          * (fz cc hcc s h m).u (1 / x) c.1.2 b.1 ^ (s + 2) := by
        simp [P, FrozenData.eval_upoly]
        ring
      rw [e]
      exact rev_om cc hcc s hx b c
    have e1 := ((fz cc hcc s h m).frozenCoeff_omega (Fin.rev k) b c).trans
      (congrArg (fun n => P.coeff n) hrev)
    exact (comp_rev cc hcc s f b hP hq hr k).trans e1.symm

/-- The words of length at least three in the frozen fields `Y_k(θ_*, ·)` span the fiber. -/
theorem span_word_frozen_Yc {b : (fz cc hcc s h m).Fiber} (hb : ∀ i, b.1 i = (1, 0)) :
    Submodule.span ℝ {v | ∃ w : List (Fin ((s + 2) ^ (h - 1) + 1)),
      1 < w.length ∧ word (frozen (Yc cc hcc s h m) (θstar h)) w b = v} = ⊤ := by
  have hfr : frozen (Yc cc hcc s h m) (θstar h)
      = fun k => (fz cc hcc s h m).frozenCoeff (Fin.rev k) :=
    funext fun k => frozen_Yc cc hcc s k
  rw [hfr]
  exact span_word_rev (fz cc hcc s h m) hb

/-! ### The point `p_*` -/

/-- A parameter above `θ_*` with `v_i = (1, 0)` for all new neurons. -/
noncomputable def pstar (h : ℕ) (m : ℕ → ℕ) : BP h m :=
  Graph.paramOf (fun a v => if New v then 1
    else if New a then 0 else Graph.weight (θstar h) (unemb a) (unemb v)) (fun _ => 0)

theorem restr_pstar : Graph.Bi.restrB emb (pstar h m) = θstar h := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.Bi.weight_restrB hadj, pstar, Graph.weight_paramOf]
    have hNa : ¬ New (emb a : BV h m) := (hold _).mpr ⟨a, rfl⟩
    have hNv : ¬ New (emb v : BV h m) := (hold _).mpr ⟨v, rfl⟩
    by_cases hav : (CG h).adj a v
    · have hav' : (BG h m).adj (emb a) (emb v) := hav
      simp only [hav', ↓reduceIte, hNa, hNv, unemb_emb]
    · have hav' : ¬ (BG h m).adj (emb a) (emb v) := hav
      simp only [hav', ↓reduceIte]
      exact (Graph.weight_of_not_adj _ hav).symm
  · rw [Graph.Bi.bias_restrB hbi, pstar, Graph.bias_paramOf, bias_star]
    simp

theorem piL_pstar_v (i : JJ h m) : (piL cc hcc s (pstar h m)).2.1 i = (1, 0) := by
  have hl := lay_pos i
  have hlt := lay_lt i
  have hNi : New i.1 := i.2
  have hadj' : (BG h m).adj (emb (cv h (i.1.1.val - 1))) i.1 := by
    show _ + 1 = _
    rw [emb_fst, cv_fst (by omega)]
    omega
  rw [piL_v, pstar, Graph.weight_paramOf, Graph.bias_paramOf]
  simp only [hadj', ↓reduceIte, hNi]
  simp

/-! ### The dimension count -/

/-- The coordinates of a parameter: the projection `π` and the forgotten weights `γ_i`. -/
noncomputable def coordL :
    BP h m →ₗ[ℝ] (CP h × (fz cc hcc s h m).Fiber) × (JJ h m → ℝ) :=
  (piL (h := h) (m := m) cc hcc s).toLinearMap.prod
    (LinearMap.pi fun i : JJ h m =>
      (Graph.weightL (G := BG h m) i.1 (emb (cv h (i.1.1.val + 1)))).toLinearMap)

theorem coordL_injective : Function.Injective (coordL (h := h) (m := m) cc hcc s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h1 : piL cc hcc s p = 0 := congrArg Prod.fst hp
  have h2 : ∀ i : JJ h m, Graph.weight p i.1 (emb (cv h (i.1.1.val + 1))) = 0 := fun i => by
    have := congrFun (congrArg Prod.snd hp) i
    simpa [coordL, Graph.weightL_apply] using this
  have h3 : Graph.Bi.restrB emb p = (0 : CP h) := congrArg Prod.fst h1
  have h4 : ∀ i : JJ h m,
      (Graph.weight p (emb (cv h (i.1.1.val - 1))) i.1, Graph.bias p i.1) = 0 := fun i => by
    rw [← piL_v cc hcc s p i, h1]; rfl
  have h6 : ∀ c : (fz cc hcc s h m).Corner, Graph.weight p c.1.2.1 c.1.1.1 = 0 := fun c => by
    rw [← piL_om cc hcc s p c, h1]; rfl
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hav : (BG h m).adj a v
    swap
    · exact Graph.weight_of_not_adj _ hav
    have hav' : a.1.val + 1 = v.1.val := hav
    by_cases hNa : New a <;> by_cases hNv : New v
    · exact h6 ⟨(⟨v, hNv⟩, ⟨a, hNa⟩), hav'.symm⟩
    · obtain ⟨v', rfl⟩ := (hold v).mp hNv
      simp only [emb_fst] at hav'
      rw [eq_cv v', ← hav']
      exact h2 ⟨a, hNa⟩
    · obtain ⟨a', rfl⟩ := (hold a).mp hNa
      simp only [emb_fst] at hav'
      have e : a'.1.val = v.1.val - 1 := by omega
      have h4' := h4 ⟨v, hNv⟩
      rw [Prod.mk_eq_zero] at h4'
      rw [eq_cv a', e]
      exact h4'.1
    · obtain ⟨a', rfl⟩ := (hold a).mp hNa
      obtain ⟨v', rfl⟩ := (hold v).mp hNv
      rw [← Graph.Bi.weight_restrB (G' := CG h) hadj, h3, Graph.weight_zero]
  · rw [Graph.bias_zero]
    by_cases hNv : New v
    · have h4' := h4 ⟨v, hNv⟩
      rw [Prod.mk_eq_zero] at h4'
      exact h4'.2
    · obtain ⟨v', rfl⟩ := (hold v).mp hNv
      rw [← Graph.Bi.bias_restrB (G' := CG h) hbi, h3, Graph.bias_zero]

theorem card_hidden_ge :
    Fintype.card (CG h).Hidden + Fintype.card (JJ h m) ≤ Fintype.card (BG h m).Hidden := by
  rw [← Fintype.card_sum]
  let f : (CG h).Hidden ⊕ JJ h m → (BG h m).Hidden := fun x =>
    match x with
    | Sum.inl v => ⟨emb v.1, (layered.isHidden_iff (bdB_pos h m) _).mpr
        ((layered.isHidden_iff (cd_pos h) v.1).mp v.2)⟩
    | Sum.inr i => ⟨i.1, (layered.isHidden_iff (bdB_pos h m) _).mpr ⟨lay_pos i, lay_lt i⟩⟩
  refine Fintype.card_le_of_injective f ?_
  rintro (a | a) (b | b) hab
  · have : emb a.1 = (emb b.1 : BV h m) :=
      congrArg (fun x : (BG h m).Hidden => x.1) hab
    exact congrArg Sum.inl (Subtype.ext (emb_inj this))
  · have : emb a.1 = b.1 := congrArg (fun x : (BG h m).Hidden => x.1) hab
    exact absurd b.2 ((hold _).mpr ⟨a.1, this⟩)
  · have : a.1 = emb b.1 := congrArg (fun x : (BG h m).Hidden => x.1) hab
    exact absurd a.2 ((hold _).mpr ⟨b.1, this.symm⟩)
  · have : a.1 = b.1 := congrArg (fun x : (BG h m).Hidden => x.1) hab
    exact congrArg Sum.inr (Subtype.ext this)

/-- **The dimension count**, as the inequality which is used:
`D - S ≤ (h + 1) + dim(fiber)`. -/
theorem finrank_le (hh : 1 ≤ h) :
    finrank ℝ (BP h m)
      ≤ (h + 1) + finrank ℝ (fz cc hcc s h m).Fiber + Fintype.card (BG h m).Hidden := by
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (coordL_injective (h := h) (m := m) cc hcc s)
  rw [Module.finrank_prod, Module.finrank_prod, ChainBias.finrank_param,
    Module.finrank_fintype_fun_eq_card] at h1
  have h2 := card_hidden_ge (h := h) (m := m)
  rw [ChainBias.card_hidden] at h2
  omega

/-! ### The lower bound -/

variable {cc}

/-- **The lower bound in Theorem `app-m-thm:ext` (ii), one input and one output**, for the
network `(1, 1 + m_1, …, 1 + m_{h-1}, 1)` with biases, `h ≥ 1`, and the activation `c z^r`,
`c ≠ 0`, `r = s + 2 ≥ 2`: at some parameter `θ`, `D - S ≤ K(θ)`. -/
theorem exists_le_lieRank (hcc : cc ≠ 0) (s : ℕ) {h : ℕ} (hh : 1 ≤ h) (m : ℕ → ℕ) :
    ∃ θ : (BG h m).Param,
      finrank ℝ (BG h m).Param
        ≤ ((BG h m).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (BG h m).Hidden := by
  have hh0 : 0 < h := hh
  -- the rates: Proposition `app-m-prop:rate` with `m = 1`
  have hb := span_word_frozen_Yc cc hcc s (h := h) (m := m)
    (b := (piL cc hcc s (pstar h m)).2) (fun i => piL_pstar_v cc hcc s i)
  have hrate := rate (X := Xc cc s hh0) (Y := Yc cc hcc s h m)
    (fun k => contDiff_Xc cc s hh0 k) (fun k => contDiff_Yc cc hcc s k) (m := 1)
    (θs := θstar h) (bs := (piL cc hcc s (pstar h m)).2)
    (lieEval_Xc_le_span s hcc hh0) (finrank_lieEval_Xc s hcc hh0) hb
  obtain ⟨T, hT, hT0⟩ := (hrate.and (eventually_ne_atTop (0 : ℝ))).exists
  -- the lift: Lemma `app-m-lem:lift`
  obtain ⟨θ, hθ⟩ := Graph.Bi.exists_le_lieRank (G := BG h m) (New := New) (κ := kap cc s)
    (cc := cc) (s := s) hin_old (hout_old hh0) hT0 (pstar h m)
  refine ⟨θ, ?_⟩
  have hpt : (θstar h, (piL cc hcc s (pstar h m)).2) = piL cc hcc s (pstar h m) + 0 := by
    rw [add_zero]
    exact Prod.ext (restr_pstar (h := h) (m := m)).symm rfl
  rw [hpt] at hT
  have h1 : lieDim (rateField (Xc cc s hh0) (Yc cc hcc s h m) T)
        (piL cc hcc s (pstar h m) + 0)
      ≤ lieDim (ZC (m := m) cc s hh0 T) (pstar h m) :=
    lieDim_le_of_related (piL (h := h) (m := m) cc hcc s) 0
      (fun k => contDiff_ZC cc s hh0 T k)
      (fun k => contDiff_rateField (fun k => contDiff_Xc cc s hh0 k)
        (fun k => contDiff_Yc cc hcc s k) T k)
      (fun k p => by rw [add_zero]; exact piL_ZC cc hcc s hh0 T k p) (pstar h m)
  have h2 : lieDim (ZC (m := m) cc s hh0 T) (pstar h m)
      ≤ lieDim (Graph.Bi.limW (G := BG h m) New (kap cc s) T cc s 0) (pstar h m) :=
    Submodule.finrank_mono (lieEval_mono (fun k => lieSpan_coeffField
      (B := Graph.Bi.limW (G := BG h m) New (kap cc s) T cc s 0)
      (fun x => LieSpan.gen (inpB x, outB hh0)) _ k) _)
  have h3 : finrank ℝ (BG h m).Param
      ≤ (h + 1) + finrank ℝ (fz cc hcc s h m).Fiber + Fintype.card (BG h m).Hidden :=
    finrank_le (m := m) cc hcc s hh
  omega

/-- **The lower bound in Theorem `app-m-thm:ext` (ii), one input and one output**: for the
architecture `d = (1, d_1, …, d_{h-1}, 1)` with biases, `h ≥ 1`, and the activation `c z^r`,
`c ≠ 0`, `r = s + 2 ≥ 2`, there is a parameter with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_of_widths (hcc : cc ≠ 0) (s : ℕ) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  have key : ∀ d' : Fin (h + 1) → ℕ,
      d' = bdB h (fun k => if hk : k < h + 1 then d ⟨k, hk⟩ - 1 else 0) →
      ∃ θ : (layered d' True).Param,
        finrank ℝ (layered d' True).Param
          ≤ ((layered d' True).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
            + Fintype.card (layered d' True).Hidden := by
    rintro _ rfl
    exact exists_le_lieRank hcc s hh _
  refine key d (funext fun ℓ => ?_)
  unfold bdB
  by_cases h1 : ℓ.val = h
  · have : ℓ = Fin.last h := Fin.ext h1
    simp [this, hlast]
  · by_cases h2 : ℓ.val = 0
    · have : ℓ = 0 := Fin.ext h2
      simp [this, h0]
    · have := hd ℓ
      simp only [h1, h2, or_self, ↓reduceIte, ℓ.isLt, ↓reduceDIte, Fin.eta]
      omega

end LimitBias

end ConservationLaws
