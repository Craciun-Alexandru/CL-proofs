/-
**The tail at the inputs `A = s e_i`** (blueprint `polynomial-heavy` §4.5, second part of L(G)).

For the tail `T = layered (dt d) True` (widths `(d_1, …, d_{h+1})`, `h = N + 1 ≥ 2`) and an
input index `i`, the first layer of `T` at the input `A = s e_i` computes `Z = D + sB` with the
slopes `B_m = W_{m,i}` (the weights from the input `i`) and the biases `D_m` of the first hidden
layer; the rest of `T` is the tail `(d_2, …, d_{h+1})`, the network of `tailPoly` for the widths
`dd d = (1, d_2, …, d_{h+1})`. Hence, with `F = tailPoly (dd d) P`:

* `jv`: the embedding of the AN-variables `(B, D, y)` into the tail parameters (`jv_injective`);
* `Gpoly_single`: `G(s e_i; ϑ) = F(D + sB; y)` as polynomials (`rename jv (shiftAt s F)`);
* `Xp_single_jv`, `Xp_single_of_not_mem`: the gradient fields at `A = s e_i` are the AN-fields of
  `F` (multipliers `1, 1`) in the variables `(B, D, y)`, and vanish in the other variables
  (the weights `W_{m,j}`, `j ≠ i`, and nothing else);
* `Gp_single`: `G_{i'}(s e_i) = ∑_m W_{m,i'} J_m(D + sB; y)`.
-/
import ConservationLaws.Heavy.LiftTailPoly
import ConservationLaws.Heavy.NoClosedLiftAN
import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace HeavyLG

open MvPolynomial PolySplit PolyRead Graph Finset Heavy AnVar
open scoped Classical

variable {N : ℕ} {d : Fin (N + 1 + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (i : Fin (dt d 0))

/-- The widths `(1, d_2, …, d_{h+1})`: their tail is the part of `T` after its first layer. -/
def dd (d : Fin (N + 1 + 2) → ℕ) : Fin (N + 2) → ℕ := Fin.cons 1 (dt (dt d))

include hd in
theorem dd_pos : ∀ ℓ, 0 < dd d ℓ := by
  intro ℓ
  refine Fin.cases ?_ (fun ℓ => ?_) ℓ
  · simp [dd]
  · simp only [dd, Fin.cons_succ]; exact hd _

theorem dd_zero : dd d 0 = 1 := rfl

/-- The vertex `m` of the first hidden layer of `T`. -/
abbrev v1 (m : Fin (dt (dd d) 0)) : LayeredVertex (dt d) := ι (dt d) ⟨0, m⟩

/-- The slope `B_m = W_{m,i}`: the weight of the edge from the input `i` to `v1 m`. -/
def eW (i' : Fin (dt d 0)) (m : Fin (dt (dd d) 0)) : TY d True :=
  Sum.inl ⟨(⟨0, i'⟩, v1 m), by simp [layered.adj_iff, ι]⟩

/-- The first bias `D_m`. -/
def jD (m : Fin (dt (dd d) 0)) : TY d True :=
  Sum.inr ⟨v1 m, ⟨trivial, ⟨0, i⟩, by simp [ι]⟩⟩

theorem ne_zero_of_biased {v : LayeredVertex (dt (dd d))} (hv : (layered (dt (dd d)) True).biased v) :
    v.1 ≠ 0 := by
  obtain ⟨-, a, ha⟩ := hv
  intro h
  rw [h] at ha
  simp at ha

/-- The parameters of the rest of `T` (layers `≥ 1`) as parameters of `T`. -/
def jy : TY (dd d) True → TY d True :=
  Sum.elim (fun e => Sum.inl ⟨(ι (dt d) e.1.1, ι (dt d) e.1.2), (hadj (d := dt d) _ _).1 e.2⟩)
    (fun v => Sum.inr ⟨ι (dt d) v.1,
      (biased_ι_iff (d := dt d) (dt_pos hd) (ne_zero_of_biased v.2)).1 v.2⟩)

/-- **The AN-variables as tail parameters**: `B_m = W_{m,i}`, `D_m`, `y`. -/
def jv : AnVar (Fin (dt (dd d) 0)) (TY (dd d) True) → TY d True :=
  Sum.elim (eW i) (Sum.elim (jD i) (jy hd))

theorem jv_B (m) : jv hd i (B m) = eW i m := rfl
theorem jv_D (m) : jv hd i (D m) = jD i m := rfl
theorem jv_y (l) : jv hd i (y l) = jy hd l := rfl

theorem eW_ne_jy (i' : Fin (dt d 0)) (m) (e) : eW i' m ≠ jy hd (Sum.inl e) := by
  intro h
  have h1 := congrArg (fun x : TY d True => Sum.elim (fun e => e.1.1.1.val) (fun _ => 0) x) h
  simp [eW, jy, ι] at h1

theorem jD_ne_jy (m) (v) : jD i m ≠ jy hd (Sum.inr v) := by
  intro h
  have h1 := congrArg (fun x : TY d True => Sum.elim (fun _ => (0 : ℕ)) (fun v => v.1.2.val) x) h
  have h2 := congrArg (fun x : TY d True => Sum.elim (fun _ => (0 : ℕ)) (fun v => v.1.1.val) x) h
  simp only [jD, jy, ι, Sum.elim_inr, v1] at h1 h2
  exact ne_zero_of_biased v.2 (Fin.ext (by simpa using h2))

theorem eW_injective (i' : Fin (dt d 0)) : Function.Injective (eW (d := d) i') := by
  intro m m' h
  have h1 := congrArg (fun x : TY d True => Sum.elim (fun e => e.1.2.2.val) (fun _ => 0) x) h
  exact Fin.ext (by simpa [eW, ι] using h1)

theorem eW_eq_iff {i' i'' : Fin (dt d 0)} {m m'} : eW i' m = eW i'' m' ↔ i' = i'' ∧ m = m' := by
  constructor
  · intro h
    have h1 := congrArg (fun x : TY d True => Sum.elim (fun e => e.1.1.2.val) (fun _ => 0) x) h
    have h2 := congrArg (fun x : TY d True => Sum.elim (fun e => e.1.2.2.val) (fun _ => 0) x) h
    exact ⟨Fin.ext (by simpa [eW] using h1), Fin.ext (by simpa [eW, ι] using h2)⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem jD_injective : Function.Injective (jD (d := d) i) := by
  intro m m' h
  have h1 := congrArg (fun x : TY d True => Sum.elim (fun _ => (0 : ℕ)) (fun v => v.1.2.val) x) h
  exact Fin.ext (by simpa [jD, ι] using h1)

theorem jy_injective : Function.Injective (jy hd) := by
  rintro (e | v) (e' | v') h
  · have h' := Subtype.ext_iff.1 (Sum.inl.inj h)
    simp only [Prod.mk.injEq] at h'
    exact congrArg Sum.inl (Subtype.ext (Prod.ext (ι_injective (d := dt d) h'.1)
      (ι_injective (d := dt d) h'.2)))
  · cases h
  · cases h
  · have h' := Subtype.ext_iff.1 (Sum.inr.inj h)
    exact congrArg Sum.inr (Subtype.ext (ι_injective (d := dt d) h'))

theorem jv_injective : Function.Injective (jv hd i) := by
  rintro (m | m | l) (m' | m' | l') h <;> simp only [jv, Sum.elim_inl, Sum.elim_inr] at h
  · rw [eW_injective i h]
  · cases h
  · rcases l' with e | v
    · exact absurd h (eW_ne_jy hd i m e)
    · cases h
  · cases h
  · rw [jD_injective i h]
  · rcases l' with e | v
    · cases h
    · exact absurd h (jD_ne_jy hd i m v)
  · rcases l with e | v
    · exact absurd h.symm (eW_ne_jy hd i m' e)
    · cases h
  · rcases l with e | v
    · cases h
    · exact absurd h.symm (jD_ne_jy hd i m' v)
  · rw [jy_injective hd h]

theorem eW_not_mem {i' : Fin (dt d 0)} (hi : i' ≠ i) (m) : eW i' m ∉ Set.range (jv hd i) := by
  rintro ⟨a, ha⟩
  rcases a with m' | m' | (e | v)
  · exact hi (eW_eq_iff.1 ha.symm).1
  · cases ha
  · exact eW_ne_jy hd i' m e ha.symm
  · cases ha

/-! ### Coordinates -/

theorem crd_eW (ϑ : (layered (dt d) True).Param) (i' : Fin (dt d 0)) (m) :
    crd ϑ (eW i' m) = weight ϑ ⟨0, i'⟩ (v1 m) := by
  simp [crd, eW, weight, layered.adj_iff, ι]

theorem crd_jD (ϑ : (layered (dt d) True).Param) (m) : crd ϑ (jD i m) = bias ϑ (v1 m) := by
  rw [bias, dif_pos (show (layered (dt d) True).biased (v1 m) from ⟨trivial, ⟨0, i⟩, by simp [ι]⟩)]
  rfl

theorem crd_jy (ϑ : (layered (dt d) True).Param) (l : TY (dd d) True) :
    crd ϑ (jy hd l) = (tP ϑ : (layered (dt (dt d)) True).Param) l := by
  rcases l with e | v
  · have he := (hadj (d := dt d) (wb := True) _ _).1 e.2
    simp [crd, jy, tP, Bi.restrB, paramOf, weight, he]
  · have hv := (biased_ι_iff (d := dt d) (wb := True) (dt_pos hd) (ne_zero_of_biased v.2)).1 v.2
    simp [crd, jy, tP, Bi.restrB, paramOf, bias, hv]

/-! ### The polynomial identity at `A = s e_i` -/

variable (P : Polynomial ℝ)

/-- The tail `F(Z; y) = H(σ(Z); y)` of `T` after its first layer (`tailPoly` for `dd d`). -/
noncomputable abbrev Ft : MvPolynomial (Fin (dt (dd d) 0) ⊕ TY (dd d) True) ℝ :=
  tailPoly (wb := True) (dd_pos hd) P

theorem eval_shiftAt_real {ιZ ιY : Type*} (s : ℝ) (x : AnVar ιZ ιY → ℝ)
    (G : MvPolynomial (ιZ ⊕ ιY) ℝ) :
    eval x (shiftAt ℝ s G) = eval (Sum.elim (fun m => x (D m) + s * x (B m)) fun l => x (y l)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftAt]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    rcases v with m | l <;> simp [shiftAt]

include hd in
/-- The first hidden layer of `T` at the input `A = s e_i`: `σ(W_{m,i} s + D_m)`. -/
theorem Aof_single (σ : ℝ → ℝ) (ϑ : (layered (dt d) True).Param) (s : ℝ)
    (m : Fin (dt (dd d) 0)) :
    Aof σ ϑ (tin (wb := True) (Pi.single i s)) m =
      σ (weight ϑ ⟨0, i⟩ (v1 m) * s + bias ϑ (v1 m)) := by
  show (layered (dt d) True).act σ ϑ _ (v1 m) = _
  rw [layered.act_layer_pos (dt_pos hd) _ _ _ _ (by simp [ι])]
  congr 1
  have h1 : (0 : Fin (N + 2)).val + 1 = (v1 m).1.val := by simp [ι]
  show (layered (dt d) True).pre σ ϑ _ ⟨(v1 m).1, m⟩ = _
  rw [layered.pre_eq_layer σ ϑ _ h1 m]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl), tin_apply,
      Pi.single_eq_same]
    rfl
  · intro j _ hj
    rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl), tin_apply,
      Pi.single_eq_of_ne hj, mul_zero]
  · simp

/-- `tailPoly_eval` for `F`, with the parameters of the rest of `T`. -/
theorem Ft_eval (Z : Fin (dt (dd d) 0) → ℝ) (ϑ' : (layered (dt (dt d)) True).Param) :
    eval (zy (d := dd d) Z ϑ') (Ft hd P) =
      (layered (dt (dt d)) True).pre (σP P) ϑ' (tin fun j => P.eval (Z j)) (oT (dt_pos hd)) :=
  tailPoly_eval (dd_pos hd) P Z ϑ'

theorem oT_eq : oT hd = ι (dt d) (oT (dt_pos hd)) := vx_ext (by simp [oT, ι]) rfl

/-- **`G(s e_i; ϑ) = F(D + sB; y)`** as polynomials in the tail parameters. -/
theorem Gpoly_single (hN : 0 < N) (s : ℝ) :
    Gpoly hd P (Pi.single i s) = rename (jv hd i) (shiftAt ℝ s (Ft hd P)) := by
  refine MvPolynomial.funext fun x => ?_
  set ϑ : (layered (dt d) True).Param := WithLp.toLp 2 x with hϑ
  have hx : x = crd ϑ := rfl
  rw [hx, eval_Gpoly, eval_rename, eval_shiftAt_real]
  have hz : (Sum.elim (fun m => (crd ϑ ∘ jv hd i) (D m) + s * (crd ϑ ∘ jv hd i) (B m))
      fun l => (crd ϑ ∘ jv hd i) (y l)) =
      zy (d := dd d) (fun m => weight ϑ ⟨0, i⟩ (v1 m) * s + bias ϑ (v1 m)) (tP (d := dt d) ϑ) := by
    funext v
    rcases v with m | l
    · simp only [Sum.elim_inl, Function.comp_apply, jv_B, jv_D, crd_eW, crd_jD, zy]
      ring
    · simp only [Sum.elim_inr, Function.comp_apply, jv_y, crd_jy, zy]
  have hv : (oT (dt_pos hd)).1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [oT] at this
    omega
  rw [hz, Ft_eval, oT_eq hd, pre_ι (dt_pos hd) _ _ _ hv]
  congr 2
  funext m
  exact Aof_single hd i _ ϑ s m

theorem Xp_single_jv (hN : 0 < N) (s : ℝ) (a : AnVar (Fin (dt (dd d) 0)) (TY (dd d) True)) :
    Xp hd P (Pi.single i s) (jv hd i a) = rename (jv hd i) (pderiv a (shiftAt ℝ s (Ft hd P))) := by
  rw [Xp, Gpoly_single hd i P hN, pderiv_rename (jv_injective hd i)]

theorem Xp_single_of_not_mem (hN : 0 < N) (s : ℝ) {l : TY d True}
    (hl : l ∉ Set.range (jv hd i)) : Xp hd P (Pi.single i s) l = 0 := by
  rw [Xp, Gpoly_single hd i P hN]
  refine pderiv_eq_zero_of_notMem_vars fun hv => hl ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
  exact ⟨a, rfl⟩

theorem wP_v1 (i' : Fin (dt d 0)) (m : Fin (dt (dd d) 0)) :
    wP (G := layered (dt d) True) ⟨0, i'⟩ (v1 m) = X (eW i' m) := by
  rw [wP, dif_pos (show (layered (dt d) True).adj ⟨0, i'⟩ (v1 m) by simp [layered.adj_iff, ι])]
  rfl

/-- **`G_{i'}(s e_i) = ∑_m W_{m,i'} J_m(D + sB; y)`** as polynomials. -/
theorem Gp_single (hN : 0 < N) (s : ℝ) (i' : Fin (dt d 0)) :
    Gp hd P i' (Pi.single i s) =
      ∑ m, X (eW i' m) * rename (jv hd i) (pderiv (D m) (shiftAt ℝ s (Ft hd P))) := by
  rw [Gp, Fintype.sum_sigma, Finset.sum_eq_single (Fin.succ 0)]
  · refine Finset.sum_congr rfl fun (m : Fin (dt (dd d) 0)) _ => ?_
    have hb : (layered (dt d) True).biased (v1 m) := ⟨trivial, ⟨0, i⟩, by simp [ι]⟩
    show wP (G := layered (dt d) True) ⟨0, i'⟩ (v1 m) * bP (Xp hd P (Pi.single i s)) (v1 m) = _
    rw [wP_v1, bP, dif_pos hb, ← Xp_single_jv hd i P hN s (D m)]
    rfl
  · intro ℓ _ hℓ
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [wP, dif_neg, zero_mul]
    intro h
    rw [layered.adj_iff] at h
    exact hℓ (Fin.ext (by simp at h ⊢; omega))
  · simp

end HeavyLG

end ConservationLaws
