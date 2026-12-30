/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Step

/-!
# FAST and NZ for the tails of the heavy route

Blueprint `polynomial-heavy`, §3.4. A tail is `F(Z; ϑ) = H(σ(Z); ϑ)`, with `H` the tail
network `layered (dt d) wb` (with or without biases) and `σ = P` a polynomial of degree `≥ 2`.
Its gradient in `Z` is `J_i(Z) = σ'(Z_i) G_i(σ(Z))` (`Jt`).

* **FAST(F)** (`fast_chain`): for the chain tail `ϑ* = ϑch 1` (bias-free, so allowed for every
  `wb`) there is a first bias vector `D` such that the fields `P_t(v) = t J(D + t v)` have full
  Lie rank at `v = 0`. The proof transports the P1 Krylov witness (`kry_ystar`, network with
  biases, all first biases `β`) to the fast part of the frozen system by the projection
  `(v, η) ↦ v` (`map_lieEval_of_related`).
* **NZ(F)** (`nz_chain`): `J_1, …, J_{d_1}` are linearly independent functions of `Z` at the same
  chain parameter: `l · J(Z) ≢ 0` for every `l ≠ 0`.
* The identity tail `F(Z) = Z` (`fast_id`, `nz_id`).
-/

namespace ConservationLaws

namespace Heavy

open PolySplit PolyFrame PolyNet PolyRead PolyChain PolyWitness Finset Module Polynomial
open scoped Classical Topology ContDiff

/-- The fast fields `P_t(v) = t J(D + t v)` of a tail with gradient `J`, at first biases `D`. -/
def fastField {m : ℕ} (J : (Fin m → ℝ) → (Fin m → ℝ)) (D : Fin m → ℝ) (t : ℝ)
    (v : Fin m → ℝ) : Fin m → ℝ :=
  t • J (D + t • v)

/-! ### The identity tail -/

/-- **Identity tail** (blueprint §3.3, last item): for `F(Z) = Z` (`d_2 = 1`, `J = 1`) the fast
fields `P_t = t ∂_v` have full rank. -/
theorem fast_id (D : Fin 1 → ℝ) : lieEval (fastField (fun _ => (1 : Fin 1 → ℝ)) D) 0 = ⊤ := by
  have h1 : (1 : Fin 1 → ℝ) ∈ lieEval (fastField (fun _ => (1 : Fin 1 → ℝ)) D) 0 := by
    have := (LieSpan.gen (B := fastField (fun _ => (1 : Fin 1 → ℝ)) D) (1 : ℝ)).mem_lieEval 0
    simpa [fastField] using this
  rw [eq_top_iff]
  intro a _
  have : a = a 0 • (1 : Fin 1 → ℝ) := by
    funext i; rw [Subsingleton.elim i 0]; simp
  rw [this]
  exact Submodule.smul_mem _ _ h1

/-- **NZ for the identity tail**: `J = 1`, so `l J ≠ 0` for `l ≠ 0`. -/
theorem nz_id (l : Fin 1 → ℝ) (hl : l ≠ 0) : ∑ i, l i * (1 : Fin 1 → ℝ) i ≠ 0 := by
  have : l 0 ≠ 0 := fun h0 => hl (funext fun i => by rw [Subsingleton.elim i 0]; simpa using h0)
  simpa using this

/-! ### Tails `H ∘ σ` -/

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The gradient of the tail `F(Z) = H(σ(Z); ϑ)` in `Z`: `J_i(Z) = σ'(Z_i) G_i(σ(Z))`. -/
noncomputable def Jt (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered (dt d) wb).Param) (Z : Vt d) :
    Vt d :=
  fun i => deriv σ (Z i) * Gi hd σ ϑ (tin fun j => σ (Z j)) i

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

include hh in
/-- `J` at the chain tail, in closed form (independent of `wb`). -/
theorem Jt_chain (c : ℝ) (Z : Vt d) :
    Jt hd (σP P) (ϑch (wb := wb) c) Z = fun i =>
      (derivative P).eval (Z i) * (av c i * (Kc P h 0).eval (∑ j, av c j * P.eval (Z j))) := by
  funext i
  simp only [Jt, Polynomial.deriv]
  rw [Gi_chain hd c P _ hh i]
  rfl

/-- The fast part of the network field of the P1 network with biases at the witness point
`ystar c β` is the gradient of the chain tail at first biases `β`. -/
theorem gN_ystar_eq_Jt {wb' : Prop} (c β : ℝ) (hw : wb' ∨ β = 0) (w : Vt d) :
    gN (wb := wb') hd hd0 hh (σP P) (w, ystar c β)
      = Jt (wb := wb) hd (σP P) (ϑch c) ((fun _ => β) + w) := by
  rw [gstar_eq hd hd0 hh P c β hw, Jt_chain hd hh P c]
  funext i
  simp only [Pi.add_apply, add_comm β]

include hd0 hh in
/-- FAST at a given first bias `β`, transported from the Krylov witness of the network with
biases (`wb' = True` in `fast_chain`; kept generic here to avoid instance mismatches). -/
theorem fast_chain_aux {wb' : Prop} (hwb' : wb') (β : ℝ) (h1 : (derivative P).eval β ≠ 0)
    (h2 : (derivative (derivative P)).eval β ≠ 0)
    (h3 : (Kc P h 0).eval (S0 (d := d) P 1 β) ≠ 0) :
    lieEval (fastField (Jt (wb := wb) hd (σP P) (ϑch 1)) (fun _ => β)) 0 = ⊤ := by
  have hK := kry_ystar (wb := wb') hd hd0 hh P 1 β (Or.inl hwb') one_ne_zero h1 h2 h3
  have hF := frm_of_kry hd hd0 hh P _ hK
  set g := gN (wb := wb') hd hd0 hh (σP P) with hgdef
  set q := qN (wb := wb') hd hd0 hh (σP P) with hqdef
  set y : Yt d wb' := ystar 1 β with hydef
  have hg : ContDiff ℝ ∞ g := (analyticOnNhd_gN (wb := wb') hd hd0 hh P).contDiff
  have hq : ContDiff ℝ ∞ q := (analyticOnNhd_qN (wb := wb') hd hd0 hh P).contDiff
  have e : fastField (Jt (wb := wb) hd (σP P) (ϑch 1)) (fun _ => β)
      = fun (k : ℝ) (v : Vt d) => k • g (k • v, y) := by
    funext k v
    simp only [fastField, hgdef, hydef]
    rw [gN_ystar_eq_Jt (wb := wb) hd hd0 hh P 1 β (Or.inl hwb')]
  rw [e]
  have hB : ∀ k : ℝ, ContDiff ℝ ∞ (TwoScale.auxField (Pf g) (Qf q) y k) := by
    intro k
    show ContDiff ℝ ∞ fun p : Vt d × Yt d wb' => (k • g (k • p.1, y), q (k • p.1, y))
    have hl : ContDiff ℝ ∞ fun p : Vt d × Yt d wb' => (k • p.1, y) :=
      (contDiff_fst.const_smul k).prodMk contDiff_const
    exact ((hg.comp hl).const_smul k).prodMk (hq.comp hl)
  have hB' : ∀ k : ℝ, ContDiff ℝ ∞ fun v : Vt d => k • g (k • v, y) := by
    intro k
    have hl : ContDiff ℝ ∞ fun v : Vt d => (k • v, y) :=
      (contDiff_id.const_smul k).prodMk contDiff_const
    exact (hg.comp hl).const_smul k
  have hmap := map_lieEval_of_related (ContinuousLinearMap.fst ℝ (Vt d) (Yt d wb')) 0 hB hB'
    (fun k p => by simp [TwoScale.auxField, Pf]) (0, 0)
  have h0 : (ContinuousLinearMap.fst ℝ (Vt d) (Yt d wb')) (0, 0) + 0 = 0 := by simp
  rw [h0] at hmap
  rw [eq_top_iff]
  intro a _
  obtain ⟨η, hη⟩ := PolyStep.fast_of_Frm hd hd0 hh P y hF a
  rw [← hmap]
  exact ⟨(a, η), hη, rfl⟩

include hd0 hh in
/-- **FAST(F)** for `F = H ∘ σ` (blueprint `polynomial-heavy` §3.4): for the chain tail
`ϑ* = ϑch 1`, bias-free and hence admissible with or without biases, there are first biases
`D = (β, …, β)` at which the fast fields `P_t(v) = t J(D + t v)` have full Lie rank at `v = 0`. -/
theorem fast_chain (hn2 : 2 ≤ P.natDegree) :
    ∃ D : Vt d, lieEval (fastField (Jt (wb := wb) hd (σP P) (ϑch 1)) D) 0 = ⊤ := by
  obtain ⟨β, h1, h2, h3⟩ := exists_beta (h := h) (d := d) hd P hn2
  exact ⟨fun _ => β, fast_chain_aux (wb' := True) hd hd0 hh P trivial β h1 h2 h3⟩

include hh in
/-- **NZ(F)** for `F = H ∘ σ` (blueprint `polynomial-heavy` §3.4): at the chain tail, the
components `J_1, …, J_{d_1}` of the gradient are linearly independent functions of `Z`. -/
theorem nz_chain (hn2 : 2 ≤ P.natDegree) (l : Vt d) (hl : l ≠ 0) :
    ∃ Z : Vt d, ∑ i, l i * Jt (wb := wb) hd (σP P) (ϑch 1) Z i ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, l m ≠ 0 := by
    by_contra hc
    exact hl (funext fun m => by_contra fun h' => hc ⟨m, h'⟩)
  set Z : ℝ → Vt d := fun x => Function.update (fun _ => (0 : ℝ)) m x with hZ
  have hZm : ∀ x, Z x m = x := fun x => by simp [hZ]
  have hZo : ∀ x, ∀ i ∈ univ.erase m, Z x i = 0 := fun x i hi => by
    simp [hZ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  set s0 : ℝ := ∑ j ∈ univ.erase m, av (d := d) 1 j * P.eval 0
  set c0 : ℝ := ∑ i ∈ univ.erase m, l i * av (d := d) 1 i * (derivative P).eval 0
  have e1 : ∀ x, ∑ j, av (d := d) 1 j * P.eval (Z x j) = s0 + av 1 m * P.eval x := fun x => by
    rw [← Finset.add_sum_erase _ _ (mem_univ m), hZm, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hZo x j hj]
  have e2 : ∀ x, ∑ i, l i * av (d := d) 1 i * (derivative P).eval (Z x i)
      = c0 + l m * av 1 m * (derivative P).eval x := fun x => by
    rw [← Finset.add_sum_erase _ _ (mem_univ m), hZm, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hZo x j hj]
  have e3 : ∀ x, ∑ i, l i * Jt (wb := wb) hd (σP P) (ϑch 1) (Z x) i
      = ((Kc P h 0).comp (C s0 + C (av 1 m) * P) * (C c0 + C (l m * av 1 m) * derivative P)).eval x :=
    fun x => by
    rw [Jt_chain hd hh P 1]
    simp only [eval_mul, eval_comp, eval_add, eval_C]
    rw [← e1, ← e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ham : av (d := d) 1 m ≠ 0 := av_ne_zero 1 one_ne_zero m
  have hR : (Kc P h 0).comp (C s0 + C (av 1 m) * P) * (C c0 + C (l m * av 1 m) * derivative P)
      ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro hc
      rcases comp_eq_zero_iff.mp hc with h4 | ⟨-, h4⟩
      · exact Kc_ne_zero P hn2 h 0 h4
      · have := congrArg natDegree h4
        rw [natDegree_C, natDegree_C_add, natDegree_C_mul ham] at this
        omega
    · intro hc
      have := congrArg natDegree hc
      rw [natDegree_zero, natDegree_C_add, natDegree_C_mul (mul_ne_zero hm ham),
        natDegree_derivative] at this
      omega
  obtain ⟨x, hx⟩ : ∃ x, ((Kc P h 0).comp (C s0 + C (av 1 m) * P)
      * (C c0 + C (l m * av 1 m) * derivative P)).eval x ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hR (Polynomial.funext fun t => by simp only [hc t, eval_zero])
  exact ⟨Z x, by rw [e3]; exact hx⟩

end Heavy

end ConservationLaws
