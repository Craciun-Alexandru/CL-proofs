/-
The limit system of the network `(2, d_1, …, d_{h-1}, 1)` and the lower bound of part (A).

Paper: Section `app-m-sec:limit` (Lemma `app-m-lem:limit`, equations `app-m-eq:limit`,
`app-m-eq:count`) and Section `app-m-sec:proof` of sections/appendix/e-monomial-proof.tex.

The network `(2, 2 + m_1, …, 2 + m_{h-1}, 1)` contains the narrow network `(2, 2, …, 2, 1)`
(the *old* neurons, the first two of each layer); the other hidden neurons are *new*. The
substitution of `Scaling.lean` gives the limit fields `limW 0`. Here we

* compute them (`piL_limW`): after the projection `piL` which forgets, for every new neuron,
  its outgoing weight to the first old neuron of the next layer, the limit field of the input
  `(1, t)` is `(X_{(1,t)}(θ), T · Y_t(θ, b))` (`app-m-eq:limit`), where `X` is the field of the
  narrow network and `b = (v, η, ω)` are the coordinates of the fiber;
* identify the frozen field `Y_t(θ_*, ·)` with the frozen system `app-m-eq:frozen`
  (`Y_star`);
* count dimensions (`finrank_le`, which is `app-m-eq:count` as an inequality);
* and combine Proposition `app-m-prop:narrow`, Proposition `app-m-prop:frozen`, Proposition
  `app-m-prop:rate` and Lemma `app-m-lem:lift` to the lower bound `K(θ) ≥ D - S` at some
  parameter `θ` (`exists_le_lieRank`).

The degree is `r = s + 2`.
-/
import ConservationLaws.Scaling
import ConservationLaws.Narrow
import ConservationLaws.Frozen
import ConservationLaws.Rates

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ConservationLaws

open scoped Classical ContDiff Topology
open Finset Module Filter

namespace Limit

open Narrow

/-! ### The graph -/

/-- The widths `(2, 2 + m_1, …, 2 + m_{h-1}, 1)`. -/
def bd (h : ℕ) (m : ℕ → ℕ) : Fin (h + 1) → ℕ :=
  fun ℓ => if ℓ.val = h then 1 else if ℓ.val = 0 then 2 else 2 + m ℓ.val

theorem bd_pos (h : ℕ) (m : ℕ → ℕ) (ℓ : Fin (h + 1)) : 0 < bd h m ℓ := by
  unfold bd; split_ifs <;> omega

/-- The vertices of the network. -/
abbrev BV (h : ℕ) (m : ℕ → ℕ) : Type := LayeredVertex (bd h m)

/-- The network `(2, 2 + m_1, …, 2 + m_{h-1}, 1)` without biases. -/
abbrev BG (h : ℕ) (m : ℕ → ℕ) : Graph (BV h m) := layered (bd h m) False

/-- Its parameter space. -/
abbrev BP (h : ℕ) (m : ℕ → ℕ) : Type := (BG h m).Param

variable {h : ℕ} {m : ℕ → ℕ}

theorem nd_le_bd (ℓ : Fin (h + 1)) : nd h ℓ ≤ bd h m ℓ := by
  unfold nd bd; split_ifs <;> omega

theorem bv_ext {a b : BV h m} (h1 : a.1.val = b.1.val) (h2 : a.2.val = b.2.val) : a = b := by
  obtain ⟨ℓ, k⟩ := a
  obtain ⟨ℓ', k'⟩ := b
  simp only at h1 h2
  have : ℓ = ℓ' := Fin.ext h1
  subst this
  have : k = k' := Fin.ext h2
  subst this
  rfl

/-- The narrow network inside the network: the first two neurons of each layer. -/
def emb (v : NV h) : BV h m := ⟨v.1, ⟨v.2.val, lt_of_lt_of_le v.2.isLt (nd_le_bd _)⟩⟩

@[simp] theorem emb_fst (v : NV h) : (emb v : BV h m).1.val = v.1.val := rfl

@[simp] theorem emb_snd (v : NV h) : (emb v : BV h m).2.val = v.2.val := rfl

theorem emb_inj : Function.Injective (emb : NV h → BV h m) := fun a b e =>
  nv_ext (congrArg (fun v : BV h m => v.1.val) e) (congrArg (fun v : BV h m => v.2.val) e)

/-- The new neurons: all neurons except the first two of each layer and the output. -/
def New (v : BV h m) : Prop := v.1.val < h ∧ 2 ≤ v.2.val

theorem snd_lt_of_zero {v : BV h m} (hv : v.1.val = 0) : v.2.val < 2 := by
  have := v.2.isLt
  simp only [bd] at this
  split_ifs at this <;> omega

theorem snd_eq_zero_of_last {v : BV h m} (hv : v.1.val = h) : v.2.val = 0 := by
  have := v.2.isLt
  simp only [bd, hv, ↓reduceIte] at this
  omega

theorem hadj (a v : NV h) : (NG h).adj a v ↔ (BG h m).adj (emb a) (emb v) := Iff.rfl

theorem hinp (v : NV h) : (NG h).IsInput v ↔ (BG h m).IsInput (emb v) :=
  (layered.isInput_iff (nd_pos h) v).trans (layered.isInput_iff (bd_pos h m) (emb v)).symm

theorem hold (v : BV h m) : ¬ New v ↔ v ∈ Set.range (emb : NV h → BV h m) := by
  constructor
  · intro hv
    have hlt : v.2.val < nd h v.1 := by
      unfold nd
      split_ifs with h1
      · have := snd_eq_zero_of_last h1; omega
      · have h2 : v.1.val < h := by have := v.1.isLt; omega
        by_contra h3
        exact hv ⟨h2, by omega⟩
    exact ⟨⟨v.1, ⟨v.2.val, hlt⟩⟩, bv_ext rfl rfl⟩
  · rintro ⟨a, rfl⟩ ⟨h1, h2⟩
    have := snd_lt a
    simp only [emb_snd] at h2
    omega

theorem hnb (v : BV h m) : ¬ (BG h m).biased v := layered.withoutBiases (bd h m) v

theorem hnb' (v : NV h) : ¬ (NG h).biased v := layered.withoutBiases (nd h) v

theorem hin_old (v : BV h m) (hv : (BG h m).IsInput v) : ¬ New v := by
  have h0 := (layered.isInput_iff (bd_pos h m) v).mp hv
  rintro ⟨-, h2⟩
  have := snd_lt_of_zero h0
  omega

theorem hout_old (hh : 0 < h) (o : (BG h m).Output) : ¬ New o.1 := by
  have h0 := (layered.isOutput_iff (bd_pos h m) hh o.1).mp o.2
  rintro ⟨h1, -⟩
  omega

/-- The output of the network. -/
def outB (hh : 0 < h) : (BG h m).Output :=
  ⟨emb (outV h), (layered.isOutput_iff (bd_pos h m) hh _).mpr outV_fst⟩

/-- The input `(1, t)`. -/
def inpB (t : ℝ) : (BG h m).Input → ℝ := fun v => if v.1.2.val = 0 then 1 else t

theorem hx (t : ℝ) (v : NV h) (hv : (NG h).IsInput v) :
    inp h t ⟨v, hv⟩ = inpB (m := m) t ⟨emb v, (hinp v).mp hv⟩ := rfl

/-- The new neurons, as a type. -/
abbrev JJ (h : ℕ) (m : ℕ → ℕ) : Type := {v : BV h m // New v}

theorem lay_pos (i : JJ h m) : 1 ≤ i.1.1.val := by
  by_contra h0
  have := snd_lt_of_zero (v := i.1) (by omega)
  have := i.2.2
  omega

/-- The number `s_i`: positive, and different for different neurons of a layer. -/
def sI (v : BV h m) : ℝ := (v.2.val : ℝ) + 1

theorem sI_pos (v : BV h m) : 0 < sI v := by unfold sI; positivity

/-- The number `κ_i = s_i / r^{h-ℓ}` for a neuron of layer `ℓ`. -/
noncomputable def kap1 (s : ℕ) (v : BV h m) : ℝ :=
  sI v / (((s + 2 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) ^ (h - v.1.val - 1))

/-- `κ_{it} = κ_i` if `t` is the first neuron of its layer, and `0` otherwise. -/
noncomputable def kap (s : ℕ) (a t : BV h m) : ℝ := kap1 s a * (if t.2.val = 0 then 1 else 0)

/-- The frozen system of the network (`app-m-eq:frozen`). -/
@[reducible] noncomputable def fz (s h : ℕ) (m : ℕ → ℕ) : FrozenData where
  δ := s
  h := h
  J := JJ h m
  lay := fun i => i.1.1.val
  lay_pos := lay_pos
  lay_lt := fun i => i.2.1
  s := fun i => sI i.1
  s_pos := fun i => sI_pos i.1
  s_inj := fun i j h1 h2 => Subtype.ext (bv_ext h1 (by
    have : ((i.1.2.val : ℝ)) = (j.1.2.val : ℝ) := by unfold sI at h2; linarith
    exact_mod_cast this))
  lam := fun _ => 1
  lam_ne := fun _ => one_ne_zero
  eta := fun i => i.1.1.val + 1 < h
  eta_lt := fun _ hi => hi
  cη := fun i => ((s + 2 : ℕ) : ℝ) ^ (h - i.1.1.val - 1)
  cη_ne := fun i => pow_ne_zero _ (by positivity)
  s' := fun i => sI i.1
  s'_ne := fun i => (sI_pos i.1).ne'

/-! ### The projection -/

/-- The restriction to the narrow network, as a continuous linear map. -/
noncomputable def restrL : BP h m →L[ℝ] NP h :=
  LinearMap.toContinuousLinearMap
    { toFun := Graph.restr emb
      map_add' := fun p q => Graph.ext_weight_bias
        (fun a v => by simp [Graph.weight_restr hadj]) (fun v => by simp [bias_eq_zero])
      map_smul' := fun c p => Graph.ext_weight_bias
        (fun a v => by simp [Graph.weight_restr hadj]) (fun v => by simp [bias_eq_zero]) }

@[simp] theorem restrL_apply (p : BP h m) : restrL p = Graph.restr emb p := rfl

/-- The projection `π` to the pairs `(θ, b)`: the parameter of the narrow network and the
point `b = (v, η, ω)` of the fiber. It forgets the weights `(γ_i)_1`. -/
noncomputable def piL (s : ℕ) : BP h m →L[ℝ] NP h × (fz s h m).Fiber :=
  restrL.prod
    ((ContinuousLinearMap.pi fun i : JJ h m =>
        (Graph.weightL (G := BG h m) (emb (vtx h (i.1.1.val - 1) 0)) i.1).prod
          (Graph.weightL (G := BG h m) (emb (vtx h (i.1.1.val - 1) 1)) i.1)).prod
      ((ContinuousLinearMap.pi fun i : (fz s h m).EtaIdx =>
          Graph.weightL (G := BG h m) i.1.1 (emb (vtx h (i.1.1.1.val + 1) 1))).prod
        (ContinuousLinearMap.pi fun c : (fz s h m).Corner =>
          Graph.weightL (G := BG h m) c.1.2.1 c.1.1.1)))

theorem piL_fst (s : ℕ) (p : BP h m) : (piL s p).1 = Graph.restr emb p := rfl

theorem piL_v (s : ℕ) (p : BP h m) (i : JJ h m) :
    (piL s p).2.1 i = (Graph.weight p (emb (vtx h (i.1.1.val - 1) 0)) i.1,
      Graph.weight p (emb (vtx h (i.1.1.val - 1) 1)) i.1) := by
  simp [piL, Graph.weightL_apply]

theorem piL_eta (s : ℕ) (p : BP h m) (i : (fz s h m).EtaIdx) :
    (piL s p).2.2.1 i = Graph.weight p i.1.1 (emb (vtx h (i.1.1.1.val + 1) 1)) := by
  simp [piL, Graph.weightL_apply]

theorem piL_om (s : ℕ) (p : BP h m) (c : (fz s h m).Corner) :
    (piL s p).2.2.2 c = Graph.weight p c.1.2.1 c.1.1.1 := by
  simp [piL, Graph.weightL_apply]

/-! ### The fields `Y_t` (equation `app-m-eq:limit`) -/

/-- The activation of the `k`-th old neuron of layer `ℓ` at the input `(1, t)`. -/
noncomputable def Aa (s : ℕ) (θ : NP h) (t : ℝ) (ℓ k : ℕ) : ℝ :=
  (NG h).act (fun z => z ^ (s + 2)) θ (inp h t) (vtx h ℓ k)

/-- The backward pass of the narrow network at the `k`-th neuron of layer `ℓ`. -/
noncomputable def Gg (s : ℕ) (θ : NP h) (t : ℝ) (ℓ k : ℕ) : ℝ :=
  (NG h).back (fun z => z ^ (s + 2)) θ (inp h t) (outV h) (vtx h ℓ k)

/-- `σ'(u) = r u^{r-1}`. -/
def dσ (s : ℕ) (u : ℝ) : ℝ := ((s + 2 : ℕ) : ℝ) * u ^ (s + 1)

theorem deriv_pow' (s : ℕ) (u : ℝ) : deriv (fun z : ℝ => z ^ (s + 2)) u = dσ s u :=
  (hasDerivAt_pow (s + 2) u).deriv

/-- The pre-activation `u_i = ⟨v_i, a^{ℓ-1}⟩` of a new neuron `i` of layer `ℓ`. -/
noncomputable def uu (s : ℕ) (t : ℝ) (q : NP h × (fz s h m).Fiber) (i : JJ h m) : ℝ :=
  (q.2.1 i).1 * Aa s q.1 t (i.1.1.val - 1) 0 + (q.2.1 i).2 * Aa s q.1 t (i.1.1.val - 1) 1

/-- **The field `Y_{(1,t)}`** of `app-m-eq:limit` on the pairs `(θ, b)`:
`v̇_i = κ_i σ'(u_i) g^{ℓ+1}_1 a^{ℓ-1}`, `η̇_i = g^{ℓ+1}_2 σ(u_i)`,
`ω̇_{ji} = κ_j σ'(u_j) g^{ℓ+2}_1 σ(u_i)`. -/
noncomputable def Y (s : ℕ) (t : ℝ) : NP h × (fz s h m).Fiber → (fz s h m).Fiber := fun q =>
  (fun i : JJ h m =>
      (kap1 s i.1 * dσ s (uu s t q i) * Gg s q.1 t (i.1.1.val + 1) 0
          * Aa s q.1 t (i.1.1.val - 1) 0,
        kap1 s i.1 * dσ s (uu s t q i) * Gg s q.1 t (i.1.1.val + 1) 0
          * Aa s q.1 t (i.1.1.val - 1) 1),
    fun i : (fz s h m).EtaIdx => Gg s q.1 t (i.1.1.1.val + 1) 1 * uu s t q i.1 ^ (s + 2),
    fun c : (fz s h m).Corner =>
      kap1 s c.1.1.1 * dσ s (uu s t q c.1.1) * Gg s q.1 t (c.1.1.1.1.val + 1) 0
        * uu s t q c.1.2 ^ (s + 2))

theorem sum_layer {n : ℕ} (hn : n < h) (f : NV h → ℝ) (hf : ∀ a, a.1.val ≠ n → f a = 0) :
    ∑ a, f a = f (vtx h n 0) + f (vtx h n 1) := by
  have h0 : (vtx h n 0).2.val = 0 := vtx_snd hn.le (by omega) (by omega)
  have h1 : (vtx h n 1).2.val = 1 := vtx_snd hn.le (by omega) (by omega)
  have hne : vtx h n 0 ≠ vtx h n 1 := fun e => by rw [e] at h0; omega
  refine Finset.sum_eq_add (vtx h n 0) (vtx h n 1) hne (fun c _ hc => ?_) (by simp) (by simp)
  by_contra hfc
  have hcn : c.1.val = n := by by_contra h'; exact hfc (hf c h')
  have := snd_lt c
  have hc' := eq_vtx c
  rw [hcn] at hc'
  rcases (by omega : c.2.val = 0 ∨ c.2.val = 1) with h2 | h2 <;> rw [h2] at hc'
  · exact hc.1 hc'
  · exact hc.2 hc'

section limit

variable (s : ℕ) (hh0 : 0 < h) (T t : ℝ) (p : BP h m)

theorem pre_new (i : JJ h m) :
    (BG h m).pre (fun z => z ^ (s + 2)) (Graph.psi New (kap s) T s 0 p) (inpB t) i.1
      = uu s t (piL s p) i := by
  rw [Graph.pre_psi_zero' emb_inj hadj hinp hold hnb hnb' _ p (hx t) i.1]
  have hl := lay_pos i
  have hlt := i.2.1
  rw [sum_layer (n := i.1.1.val - 1) (by omega) _ (fun a ha => by
    rw [Graph.weight_of_not_adj p (fun hadj' => ha (by
      have : a.1.val + 1 = i.1.1.val := hadj'
      omega)), zero_mul])]
  simp only [uu, piL_v, piL_fst, Aa]

theorem act_new (i : JJ h m) :
    (BG h m).act (fun z => z ^ (s + 2)) (Graph.psi New (kap s) T s 0 p) (inpB t) i.1
      = uu s t (piL s p) i ^ (s + 2) := by
  rw [Graph.act_of_not_isInput _ _ _ (fun hI => hin_old _ hI i.2), pre_new]

theorem act_old (v : NV h) :
    (BG h m).act (fun z => z ^ (s + 2)) (Graph.psi New (kap s) T s 0 p) (inpB t) (emb v)
      = (NG h).act (fun z => z ^ (s + 2)) (Graph.restr emb p) (inp h t) v :=
  Graph.act_psi_zero emb_inj hadj hinp hold hnb hnb' _ p (hx t) v

theorem bhat_old (v : NV h) :
    Graph.bhat New (kap s) T s 0 p (inpB t) (emb (outV h)) (emb v)
      = (NG h).back (fun z => z ^ (s + 2)) (Graph.restr emb p) (inp h t) (outV h) v :=
  Graph.bhat_zero_old emb_inj hadj hinp hold hnb hnb' p (hx t) (outV h) v

theorem bhat_new (i : JJ h m) :
    Graph.bhat New (kap s) T s 0 p (inpB t) (emb (outV h)) i.1
      = dσ s (uu s t (piL s p) i)
        * (T * kap1 s i.1 * Gg s (Graph.restr emb p) t (i.1.1.val + 1) 0) := by
  rw [Graph.bhat_zero_new emb_inj hadj hinp hold hnb hnb' p (hx t) (outV h) i.2, pre_new,
    deriv_pow']
  congr 1
  have hlt := i.2.1
  have hf : (vtx h (i.1.1.val + 1) 0).1.val = i.1.1.val + 1 := vtx_fst (by omega) 0
  have hs : (vtx h (i.1.1.val + 1) 0).2.val = 0 := vtx_snd (by omega) (by omega) (fun _ => rfl)
  rw [Finset.sum_eq_single (vtx h (i.1.1.val + 1) 0)]
  · have hadj' : (BG h m).adj i.1 (emb (vtx h (i.1.1.val + 1) 0)) := by
      show i.1.1.val + 1 = _
      rw [emb_fst, hf]
    simp only [hadj', ↓reduceIte, kap, emb_snd, hs, mul_one, Gg]
  · intro t' _ ht'
    by_cases ha : (BG h m).adj i.1 (emb t')
    · have h1 : i.1.1.val + 1 = t'.1.val := ha
      have h2 : t'.2.val ≠ 0 := fun h0 => ht' (by rw [eq_vtx t', ← h1, h0])
      simp [ha, kap, h2]
    · simp [ha]
  · simp

theorem weight_limW (a v : BV h m) :
    Graph.weight (Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p) a v
      = if (BG h m).adj a v then (if New a ∧ ¬ New v then T else 1)
          * (Graph.bhat New (kap s) T s 0 p (inpB t) (emb (outV h)) v
            * (BG h m).act (fun z => z ^ (s + 2)) (Graph.psi New (kap s) T s 0 p) (inpB t) a)
        else 0 := by
  rw [Graph.limW, Graph.weight_paramOf]
  rfl

theorem weight_limW_v (i : JJ h m) (k : ℕ) :
    Graph.weight (Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p)
        (emb (vtx h (i.1.1.val - 1) k)) i.1
      = T * (kap1 s i.1 * dσ s (uu s t (piL s p) i) * Gg s (piL s p).1 t (i.1.1.val + 1) 0
          * Aa s (piL s p).1 t (i.1.1.val - 1) k) := by
  have hl := lay_pos i
  have hlt := i.2.1
  have hf : (vtx h (i.1.1.val - 1) k).1.val = i.1.1.val - 1 := vtx_fst (by omega) k
  have hadj' : (BG h m).adj (emb (vtx h (i.1.1.val - 1) k)) i.1 := by
    show _ + 1 = _
    rw [emb_fst, hf]
    omega
  have hN : ¬ New (emb (vtx h (i.1.1.val - 1) k) : BV h m) := (hold _).mpr ⟨_, rfl⟩
  rw [weight_limW]
  simp only [hadj', ↓reduceIte, hN, false_and, one_mul]
  rw [bhat_new, act_old]
  simp only [Aa, piL_fst]
  ring

theorem weight_limW_eta (i : (fz s h m).EtaIdx) :
    Graph.weight (Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p)
        i.1.1 (emb (vtx h (i.1.1.1.val + 1) 1))
      = T * (Gg s (piL s p).1 t (i.1.1.1.val + 1) 1 * uu s t (piL s p) i.1 ^ (s + 2)) := by
  have hlt : i.1.1.1.val + 1 < h := i.2
  have hf : (vtx h (i.1.1.1.val + 1) 1).1.val = i.1.1.1.val + 1 := vtx_fst (by omega) 1
  have hadj' : (BG h m).adj i.1.1 (emb (vtx h (i.1.1.1.val + 1) 1)) := by
    show _ + 1 = _
    rw [emb_fst, hf]
  have hN : ¬ New (emb (vtx h (i.1.1.1.val + 1) 1) : BV h m) := (hold _).mpr ⟨_, rfl⟩
  have hNi : New i.1.1 := i.1.2
  rw [weight_limW]
  simp only [hadj', ↓reduceIte, hNi, hN, not_false_eq_true, and_self]
  rw [bhat_old, act_new]
  simp only [Gg, piL_fst]

theorem weight_limW_om (c : (fz s h m).Corner) :
    Graph.weight (Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p) c.1.2.1 c.1.1.1
      = T * (kap1 s c.1.1.1 * dσ s (uu s t (piL s p) c.1.1)
          * Gg s (piL s p).1 t (c.1.1.1.1.val + 1) 0 * uu s t (piL s p) c.1.2 ^ (s + 2)) := by
  have hc : c.1.1.1.1.val = c.1.2.1.1.val + 1 := c.2
  have hadj' : (BG h m).adj c.1.2.1 c.1.1.1 := hc.symm
  have hN1 : New c.1.1.1 := c.1.1.2
  have hN2 : New c.1.2.1 := c.1.2.2
  rw [weight_limW]
  simp only [hadj', ↓reduceIte, hN1, hN2, not_true_eq_false, and_false]
  rw [bhat_new, act_new]
  simp only [piL_fst]
  ring

/-- **Lemma `app-m-lem:limit`, the limit system** (`app-m-eq:limit`). After the projection `π`
the limit field of the input `(1, t)` is `(X_{(1,t)}(θ), T · Y_{(1,t)}(θ, b))`. -/
theorem piL_limW :
    piL s (Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p)
      = (X (s + 2) hh0 t (piL s p).1, T • Y s t (piL s p)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [piL_fst]
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => by rw [bias_eq_zero, bias_eq_zero])
    rw [Graph.weight_restr hadj, weight_limW, weight_X]
    by_cases hav : a.1.val + 1 = v.1.val
    · have hav' : (BG h m).adj (emb a) (emb v) := hav
      have hNa : ¬ New (emb a : BV h m) := (hold _).mpr ⟨a, rfl⟩
      simp only [hav, hav', ↓reduceIte, hNa, false_and, one_mul]
      rw [bhat_old, act_old]
    · have hav' : ¬ (BG h m).adj (emb a) (emb v) := hav
      simp only [hav, hav', ↓reduceIte]
  · funext i
    rw [piL_v]
    simp only [Y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
    rw [weight_limW_v, weight_limW_v]
  · funext i
    rw [piL_eta]
    simp only [Y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
    rw [weight_limW_eta]
  · funext c
    rw [piL_om]
    simp only [Y, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_mk, smul_eq_mul]
    rw [weight_limW_om]

end limit

/-! ### The frozen system at `θ_*` -/

section star

variable (s : ℕ) (t : ℝ)

theorem Aa_star0 {n : ℕ} (hn : n < h) : Aa s (θstar h) t n 0 = 1 := by
  unfold Aa
  rw [act_star t _ (by rw [vtx_fst hn.le]; exact hn)]
  simp [vtx_snd hn.le (by omega : 0 < 2) (by omega)]

theorem Aa_star1 {n : ℕ} (hn : n < h) : Aa s (θstar h) t n 1 = t ^ ((s + 2) ^ n) := by
  unfold Aa
  rw [act_star t _ (by rw [vtx_fst hn.le]; exact hn)]
  simp [vtx_snd hn.le (by omega : 1 < 2) (by omega), vtx_fst hn.le]

theorem Gg_star0 {n : ℕ} (hn : n < h) :
    Gg s (θstar h) t (n + 1) 0 = ((s + 2 : ℕ) : ℝ) ^ (h - n - 1) := by
  unfold Gg
  have hf : (vtx h (n + 1) 0).1.val = n + 1 := vtx_fst (by omega) 0
  by_cases hn' : n + 1 = h
  · rw [eq_outV (hf.trans hn'), Graph.back_self]
    have : h - n - 1 = 0 := by omega
    rw [this, pow_zero]
  · rw [back_star (by omega) t _ (by omega) (by omega), hf]
    have e : h - (n + 1) = h - n - 1 := by omega
    simp [vtx_snd (by omega : n + 1 ≤ h) (by omega : 0 < 2) (fun _ => rfl), e]

theorem Gg_star1 {n : ℕ} (hn : n + 1 < h) :
    Gg s (θstar h) t (n + 1) 1
      = ((s + 2 : ℕ) : ℝ) ^ (h - n - 1) * t ^ ((s + 2) ^ (h - 1) - (s + 2) ^ n) := by
  unfold Gg
  have hf : (vtx h (n + 1) 1).1.val = n + 1 := vtx_fst (by omega) 1
  rw [back_star (by omega) t _ (by omega) (by omega), hf]
  have e : h - (n + 1) = h - n - 1 := by omega
  simp [vtx_snd (by omega : n + 1 ≤ h) (by omega : 1 < 2) (by omega), e]

theorem uu_star (b : (fz s h m).Fiber) (i : JJ h m) :
    uu s t (θstar h, b) i = (fz s h m).u t i b.1 := by
  have hl := lay_pos i
  have hlt := i.2.1
  unfold uu
  simp only
  rw [Aa_star0 s t (by omega), Aa_star1 s t (by omega)]
  show _ = (b.1 i).1 + 1 * t ^ ((s + 2) ^ (i.1.1.val - 1)) * (b.1 i).2
  ring

theorem kap1_mul (v : BV h m) (u : ℝ) :
    kap1 s v * dσ s u * ((s + 2 : ℕ) : ℝ) ^ (h - v.1.val - 1) = sI v * u ^ (s + 1) := by
  have h1 : ((s + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((s + 2 : ℕ) : ℝ) ^ (h - v.1.val - 1) ≠ 0 := pow_ne_zero _ h1
  unfold kap1 dσ
  field_simp

/-- At `θ_*` the field `Y_{(1,t)}` is the frozen field `F_t` of `app-m-eq:frozen`, with
`s_i = r^{h-ℓ} κ_i`, `λ_ℓ = 1`, the constants `r^{h-ℓ-1}` in the equations of `η`, and
`s'_j = s_j`. -/
theorem Y_star (b : (fz s h m).Fiber) :
    Y s t (θstar h, b) = (fz s h m).frozenField t b := by
  refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (Prod.ext (funext fun i => ?_)
    (funext fun c => ?_))
  · show kap1 s i.1 * dσ s (uu s t (θstar h, b) i) * Gg s (θstar h) t (i.1.1.val + 1) 0
        * Aa s (θstar h) t (i.1.1.val - 1) 0 = sI i.1 * (fz s h m).u t i b.1 ^ (s + 1)
    have hl := lay_pos i
    have hlt := i.2.1
    rw [uu_star, Gg_star0 s t hlt, Aa_star0 s t (by omega), mul_one, kap1_mul]
  · show kap1 s i.1 * dσ s (uu s t (θstar h, b) i) * Gg s (θstar h) t (i.1.1.val + 1) 0
        * Aa s (θstar h) t (i.1.1.val - 1) 1
      = sI i.1 * (fz s h m).u t i b.1 ^ (s + 1) * (1 * t ^ ((s + 2) ^ (i.1.1.val - 1)))
    have hl := lay_pos i
    have hlt := i.2.1
    rw [uu_star, Gg_star0 s t hlt, Aa_star1 s t (by omega), kap1_mul, one_mul]
  · show Gg s (θstar h) t (i.1.1.1.val + 1) 1 * uu s t (θstar h, b) i.1 ^ (s + 2)
      = ((s + 2 : ℕ) : ℝ) ^ (h - i.1.1.1.val - 1)
        * t ^ ((s + 2) ^ (h - 1) - (s + 2) ^ (i.1.1.1.val + 1 - 1))
        * (fz s h m).u t i.1 b.1 ^ (s + 2)
    rw [uu_star, Gg_star1 s t i.2, Nat.add_sub_cancel]
  · show kap1 s c.1.1.1 * dσ s (uu s t (θstar h, b) c.1.1)
        * Gg s (θstar h) t (c.1.1.1.1.val + 1) 0 * uu s t (θstar h, b) c.1.2 ^ (s + 2)
      = sI c.1.1.1 * (fz s h m).u t c.1.1 b.1 ^ (s + 1) * (fz s h m).u t c.1.2 b.1 ^ (s + 2)
    rw [uu_star, uu_star, Gg_star0 s t c.1.1.2.1, kap1_mul]

end star

/-! ### The coefficient fields -/

theorem contDiff_Y (s : ℕ) (t : ℝ) : ContDiff ℝ ∞ (Y (h := h) (m := m) s t) := by
  have hσ : ContDiff ℝ ∞ fun z : ℝ => z ^ (s + 2) := contDiff_id.pow _
  have hA : ∀ ℓ k, ContDiff ℝ ∞ fun q : NP h × (fz s h m).Fiber => Aa s q.1 t ℓ k :=
    fun ℓ k => (Graph.contDiff_act hσ (inp h t) (vtx h ℓ k)).comp contDiff_fst
  have hG : ∀ ℓ k, ContDiff ℝ ∞ fun q : NP h × (fz s h m).Fiber => Gg s q.1 t ℓ k :=
    fun ℓ k => (Graph.contDiff_back hσ (inp h t) (outV h) (vtx h ℓ k)).comp contDiff_fst
  have hv : ∀ i : JJ h m, ContDiff ℝ ∞ fun q : NP h × (fz s h m).Fiber => q.2.1 i :=
    fun i => by fun_prop
  have hu : ∀ i : JJ h m, ContDiff ℝ ∞ fun q : NP h × (fz s h m).Fiber => uu s t q i :=
    fun i => ((contDiff_fst.comp (hv i)).mul (hA _ _)).add
      ((contDiff_snd.comp (hv i)).mul (hA _ _))
  have hd : ∀ i : JJ h m, ContDiff ℝ ∞ fun q : NP h × (fz s h m).Fiber => dσ s (uu s t q i) :=
    fun i => contDiff_const.mul ((hu i).pow _)
  unfold Y
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ContDiff.prodMk ?_ ?_)
    (ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun c => ?_))
  · exact ((contDiff_const.mul (hd i)).mul (hG _ _)).mul (hA _ _)
  · exact ((contDiff_const.mul (hd i)).mul (hG _ _)).mul (hA _ _)
  · exact (hG _ _).mul ((hu _).pow _)
  · exact ((contDiff_const.mul (hd _)).mul (hG _ _)).mul ((hu _).pow _)

/-- The coefficient fields of `t ↦ Y_{(1,t)}`. -/
noncomputable def Yc (s : ℕ) (h : ℕ) (m : ℕ → ℕ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    NP h × (fz s h m).Fiber → (fz s h m).Fiber :=
  interp ((s + 2) ^ (h - 1)) (fun t => Y s t) k

theorem contDiff_Yc (s : ℕ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    ContDiff ℝ ∞ (Yc s h m k) := by
  unfold Yc interp
  have e : (∑ j : Fin ((s + 2) ^ (h - 1) + 1),
        (nodeMatrix ((s + 2) ^ (h - 1)))⁻¹ k j • Y (h := h) (m := m) s ((j : ℕ) : ℝ))
      = fun x => ∑ j : Fin ((s + 2) ^ (h - 1) + 1),
        (nodeMatrix ((s + 2) ^ (h - 1)))⁻¹ k j • Y (h := h) (m := m) s ((j : ℕ) : ℝ) x := by
    funext x; simp [Finset.sum_apply]
  rw [e]
  exact ContDiff.sum fun j _ => (contDiff_Y s ((j : ℕ) : ℝ)).const_smul _

/-- The coefficient fields of the limit fields `t ↦ limW 0` of the inputs `(1, t)`. -/
noncomputable def ZC (s : ℕ) (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    BP h m → BP h m :=
  coeffField (fun t => Graph.limW New (kap s) T s 0 (inpB t, outB hh0)) ((s + 2) ^ (h - 1)) k

theorem contDiff_limW0 (s : ℕ) (hh0 : 0 < h) (T t : ℝ) :
    ContDiff ℝ ∞ (Graph.limW (G := BG h m) New (kap s) T s 0 (inpB t, outB hh0)) :=
  by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × BP h m =>
      Graph.limW New (kap s) T s q.1 (inpB t, outB hh0) q.2 := Graph.contDiff_limW _
  have h2 : ContDiff ℝ ∞ fun p : BP h m => ((0 : ℝ), p) := contDiff_prodMk_right (0 : ℝ)
  have h3 := h1.comp h2
  exact h3

theorem contDiff_ZC (s : ℕ) (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) :
    ContDiff ℝ ∞ (ZC (m := m) s hh0 T k) :=
  contDiff_coeffField (fun t => contDiff_limW0 s hh0 T t) _ k

/-- The projection `π` relates the coefficient fields of the limit system to the fields
`(X_k, T Y_k)` of Proposition `app-m-prop:rate`. -/
theorem piL_ZC (s : ℕ) (hh0 : 0 < h) (T : ℝ) (k : Fin ((s + 2) ^ (h - 1) + 1)) (p : BP h m) :
    piL s (ZC s hh0 T k p) = rateField (Xc (s + 2) hh0) (Yc s h m) T k (piL s p) := by
  have h1 : ZC s hh0 T k p = interp ((s + 2) ^ (h - 1))
      (fun t => Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p) k := by
    rw [ZC, coeffField, interp_apply]
  have h2 := map_interp (piL (h := h) (m := m) s).toLinearMap
    ((s + 2) ^ (h - 1)) (fun t => Graph.limW New (kap s) T s 0 (inpB t, outB hh0) p) k
  simp only [ContinuousLinearMap.coe_coe] at h2
  rw [h1, h2]
  simp only [piL_limW]
  have hX : Xc (s + 2) hh0 k (piL s p).1
      = interp ((s + 2) ^ (h - 1)) (fun t => X (s + 2) hh0 t (piL s p).1) k := by
    rw [Xc, coeffField, interp_apply]
  have hYc : Yc s h m k (piL s p)
      = interp ((s + 2) ^ (h - 1)) (fun t => Y s t (piL s p)) k := by
    rw [Yc, interp_apply]
  show _ = (Xc (s + 2) hh0 k (piL s p).1, T • Yc s h m k (piL s p))
  rw [hX, hYc]
  simp only [interp, Prod.smul_mk, Finset.smul_sum]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- The frozen fields of the fields `Y_k` at `θ_*` are the frozen coefficient fields. -/
theorem frozen_Yc (s : ℕ) :
    frozen (Yc s h m) (θstar h) = (fz s h m).frozenCoeff := by
  funext k b
  show interp ((s + 2) ^ (h - 1)) (fun t => Y s t) k (θstar h, b)
    = interp ((s + 2) ^ (h - 1)) (fz s h m).frozenField k b
  rw [interp_apply, interp_apply]
  simp only [Y_star]

/-! ### The point `p_*` -/

/-- The old neuron with the layer and the index of `v`. -/
noncomputable def unemb (v : BV h m) : NV h :=
  if hv : v.2.val < nd h v.1 then ⟨v.1, ⟨v.2.val, hv⟩⟩ else outV h

theorem unemb_emb (v : NV h) : unemb (emb v : BV h m) = v := by
  unfold unemb
  have hv : (emb v : BV h m).2.val < nd h (emb v : BV h m).1 := v.2.isLt
  rw [dif_pos hv]
  exact nv_ext rfl rfl

/-- A parameter above `θ_*` with `v_i = (1, 0)` for all new neurons. -/
noncomputable def pstar (h : ℕ) (m : ℕ → ℕ) : BP h m :=
  Graph.paramOf (fun a v => if New v then (if a.2.val = 0 then 1 else 0)
    else if New a then 0 else Graph.weight (θstar h) (unemb a) (unemb v)) (fun _ => 0)

theorem restr_pstar : Graph.restr emb (pstar h m) = θstar h := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => by rw [bias_eq_zero, bias_eq_zero])
  rw [Graph.weight_restr hadj, pstar, Graph.weight_paramOf]
  have hNa : ¬ New (emb a : BV h m) := (hold _).mpr ⟨a, rfl⟩
  have hNv : ¬ New (emb v : BV h m) := (hold _).mpr ⟨v, rfl⟩
  by_cases hav : (NG h).adj a v
  · have hav' : (BG h m).adj (emb a) (emb v) := hav
    simp only [hav', ↓reduceIte, hNa, hNv, unemb_emb]
  · have hav' : ¬ (BG h m).adj (emb a) (emb v) := hav
    simp only [hav', ↓reduceIte]
    exact (Graph.weight_of_not_adj _ hav).symm

theorem piL_pstar_v (s : ℕ) (i : JJ h m) : (piL s (pstar h m)).2.1 i = (1, 0) := by
  have hl := lay_pos i
  have hlt := i.2.1
  have hNi : New i.1 := i.2
  have hadj' : ∀ k, (BG h m).adj (emb (vtx h (i.1.1.val - 1) k)) i.1 := fun k => by
    show _ + 1 = _
    rw [emb_fst, vtx_fst (by omega) k]
    omega
  rw [piL_v, pstar, Graph.weight_paramOf, Graph.weight_paramOf]
  simp only [hadj', ↓reduceIte, hNi, emb_snd]
  have e0 : (vtx h (i.1.1.val - 1) 0).2.val = 0 :=
    vtx_snd (by omega) (by omega : 0 < 2) (by omega)
  have e1 : (vtx h (i.1.1.val - 1) 1).2.val = 1 :=
    vtx_snd (by omega) (by omega : 1 < 2) (by omega)
  simp [e0, e1]

/-! ### The dimension count (equation `app-m-eq:count`) -/

/-- The coordinates of a parameter: the projection `π` and the forgotten weights `(γ_i)_1`. -/
noncomputable def coordL (s : ℕ) : BP h m →ₗ[ℝ] (NP h × (fz s h m).Fiber) × (JJ h m → ℝ) :=
  (piL (h := h) (m := m) s).toLinearMap.prod
    (LinearMap.pi fun i : JJ h m =>
      (Graph.weightL (G := BG h m) i.1 (emb (vtx h (i.1.1.val + 1) 0))).toLinearMap)

theorem coordL_injective (s : ℕ) : Function.Injective (coordL (h := h) (m := m) s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h1 : piL s p = 0 := congrArg Prod.fst hp
  have h2 : ∀ i : JJ h m, Graph.weight p i.1 (emb (vtx h (i.1.1.val + 1) 0)) = 0 := fun i => by
    have := congrFun (congrArg Prod.snd hp) i
    simpa [coordL, Graph.weightL_apply] using this
  have h3 : Graph.restr emb p = (0 : NP h) := congrArg Prod.fst h1
  have h4 : ∀ i : JJ h m, (Graph.weight p (emb (vtx h (i.1.1.val - 1) 0)) i.1,
      Graph.weight p (emb (vtx h (i.1.1.val - 1) 1)) i.1) = 0 := fun i => by
    rw [← piL_v s p i, h1]; rfl
  have h5 : ∀ i : (fz s h m).EtaIdx,
      Graph.weight p i.1.1 (emb (vtx h (i.1.1.1.val + 1) 1)) = 0 := fun i => by
    rw [← piL_eta s p i, h1]; rfl
  have h6 : ∀ c : (fz s h m).Corner, Graph.weight p c.1.2.1 c.1.1.1 = 0 := fun c => by
    rw [← piL_om s p c, h1]; rfl
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => by
    rw [Graph.bias_of_not_biased _ (hnb v), Graph.bias_of_not_biased _ (hnb v)])
  rw [Graph.weight_zero]
  by_cases hav : (BG h m).adj a v
  swap
  · exact Graph.weight_of_not_adj _ hav
  have hav' : a.1.val + 1 = v.1.val := hav
  by_cases hNa : New a <;> by_cases hNv : New v
  · exact h6 ⟨(⟨v, hNv⟩, ⟨a, hNa⟩), hav'.symm⟩
  · obtain ⟨v', rfl⟩ := (hold v).mp hNv
    have hv' := eq_vtx v'
    have hlt := snd_lt v'
    simp only [emb_fst] at hav'
    rcases (by omega : v'.2.val = 0 ∨ v'.2.val = 1) with h0 | h0
    · rw [hv', ← hav', h0]
      exact h2 ⟨a, hNa⟩
    · have hvh : v'.1.val < h := by
        by_contra hc
        have := snd_eq_zero (v := v') (by have := v'.1.isLt; omega)
        omega
      rw [hv', ← hav', h0]
      exact h5 ⟨⟨a, hNa⟩, by show a.1.val + 1 < h; omega⟩
  · obtain ⟨a', rfl⟩ := (hold a).mp hNa
    have ha' := eq_vtx a'
    have hlt := snd_lt a'
    simp only [emb_fst] at hav'
    have e : a'.1.val = v.1.val - 1 := by omega
    have h4' := h4 ⟨v, hNv⟩
    rw [Prod.mk_eq_zero] at h4'
    rcases (by omega : a'.2.val = 0 ∨ a'.2.val = 1) with h0 | h0
    · rw [ha', e, h0]; exact h4'.1
    · rw [ha', e, h0]; exact h4'.2
  · obtain ⟨a', rfl⟩ := (hold a).mp hNa
    obtain ⟨v', rfl⟩ := (hold v).mp hNv
    rw [← Graph.weight_restr (G' := NG h) hadj, h3, Graph.weight_zero]

theorem card_hidden_ge (hh : 1 ≤ h) :
    Fintype.card (NG h).Hidden + Fintype.card (JJ h m) ≤ Fintype.card (BG h m).Hidden := by
  rw [← Fintype.card_sum]
  let f : (NG h).Hidden ⊕ JJ h m → (BG h m).Hidden := fun x =>
    match x with
    | Sum.inl v => ⟨emb v.1, (layered.isHidden_iff (bd_pos h m) _).mpr
        ((layered.isHidden_iff (nd_pos h) v.1).mp v.2)⟩
    | Sum.inr i => ⟨i.1, (layered.isHidden_iff (bd_pos h m) _).mpr ⟨lay_pos i, i.2.1⟩⟩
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

/-- **Equation `app-m-eq:count`**, as the inequality which is used:
`D - S ≤ 2h + dim(fiber)`. -/
theorem finrank_le (s : ℕ) (hh : 1 ≤ h) :
    finrank ℝ (BP h m)
      ≤ 2 * h + finrank ℝ (fz s h m).Fiber + Fintype.card (BG h m).Hidden := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (coordL_injective (h := h) (m := m) s)
  rw [Module.finrank_prod, Module.finrank_prod, Narrow.finrank_param hh,
    Module.finrank_fintype_fun_eq_card] at h1
  have h2 := card_hidden_ge (m := m) hh
  rw [Narrow.card_hidden hh] at h2
  omega

/-! ### The lower bound -/

/-- **The lower bound of part (A) of Theorem `app-thm:monomial`** for the network
`(2, 2 + m_1, …, 2 + m_{h-1}, 1)` with `h ≥ 2` and the activation `z^r`, `r = s + 2 ≥ 2`:
at some parameter `θ`, `D - S ≤ K(θ)`. -/
theorem exists_le_lieRank (s : ℕ) {h : ℕ} (hh : 2 ≤ h) (m : ℕ → ℕ) :
    ∃ θ : (BG h m).Param,
      finrank ℝ (BG h m).Param
        ≤ ((BG h m).family (fun z => z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (BG h m).Hidden := by
  have hh0 : 0 < h := pos_of_two_le hh
  -- the rates: Proposition `app-m-prop:rate`
  have hb : Submodule.span ℝ {v | ∃ w : List (Fin ((s + 2) ^ (h - 1) + 1)),
      2 < w.length ∧ word (frozen (Yc s h m) (θstar h)) w (piL s (pstar h m)).2 = v} = ⊤ := by
    rw [frozen_Yc]
    exact (fz s h m).span_word_frozenCoeff_eq_top (b := (piL s (pstar h m)).2)
      (fun i => piL_pstar_v s i)
  have hrate := rate (X := Xc (s + 2) hh0) (Y := Yc s h m) (fun k => contDiff_Xc hh0 k)
    (fun k => contDiff_Yc s k) (m := 2) (θs := θstar h) (bs := (piL s (pstar h m)).2)
    (narrow_span (r := s + 2) (by omega) hh).ge (finrank_lieEval_Xc (r := s + 2) (by omega) hh)
    hb
  obtain ⟨T, hT, hT0⟩ := (hrate.and (eventually_ne_atTop (0 : ℝ))).exists
  -- the lift: Lemma `app-m-lem:lift`
  obtain ⟨θ, hθ⟩ := Graph.exists_le_lieRank (G := BG h m) (New := New) (κ := kap s) (s := s)
    hnb hin_old (hout_old hh0) hT0 (pstar h m)
  refine ⟨θ, ?_⟩
  have hpt : (θstar h, (piL s (pstar h m)).2) = piL s (pstar h m) + 0 := by
    rw [add_zero]
    exact Prod.ext (restr_pstar (h := h) (m := m)).symm rfl
  rw [hpt] at hT
  have h1 : lieDim (rateField (Xc (s + 2) hh0) (Yc s h m) T) (piL s (pstar h m) + 0)
      ≤ lieDim (ZC (m := m) s hh0 T) (pstar h m) :=
    lieDim_le_of_related (piL (h := h) (m := m) s) 0
    (fun k => contDiff_ZC s hh0 T k)
    (fun k => contDiff_rateField (fun k => contDiff_Xc hh0 k) (fun k => contDiff_Yc s k) T k)
    (fun k p => by rw [add_zero]; exact piL_ZC s hh0 T k p) (pstar h m)
  have h2 : lieDim (ZC (m := m) s hh0 T) (pstar h m)
      ≤ lieDim (Graph.limW (G := BG h m) New (kap s) T s 0) (pstar h m) :=
    Submodule.finrank_mono (lieEval_mono (fun k => lieSpan_coeffField
      (B := Graph.limW (G := BG h m) New (kap s) T s 0)
      (fun t => LieSpan.gen (inpB t, outB hh0)) _ k) _)
  have h3 : finrank ℝ (BG h m).Param
      ≤ 2 * h + finrank ℝ (fz s h m).Fiber + Fintype.card (BG h m).Hidden :=
    finrank_le (m := m) s (by omega : 1 ≤ h)
  omega

end Limit

end ConservationLaws
