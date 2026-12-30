/-
The two last layers of Theorem `thm:conv` (sections/results.tex) for a convolutional network
without padding (`Conv.ConvBox`) whose last window `J_L` is the box of the level `L`.

* `P_succ_L`: the level `L + 1` has the single position `0`.
* `output_allPositions`: the network is the linear layer on all positions of the level `L`,
  `f_i = ∑_c ∑_π K_L[i, c, π] a^L_c(π) + b_i`, each position with its own weights.
* `output_pool`: the network of `poolFamily` with the factor `κ` is the linear layer after
  pooling, `f_i = ∑_c (κ V_{ic}) ∑_π a^L_c(π) + b_i`; for `κ = 1/N`, `N` the number of positions
  of the level `L`, this is global average pooling.
-/
import ConservationLaws.MainText.ConvPool

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped Classical
open Set Finset ConservationLaws.Conv ConservationLaws.Conv.ReadArch

variable {wb : Prop}

/-- The activations of the level `n` depend only on the kernels and biases of the weight
layers below `n`. -/
theorem act_congr {N : Arch} {σ : ℝ → ℝ} {θ θ' : N.Param wb} (x : N.Input) :
    ∀ n, (∀ m < n, ∀ d d' τ, Arch.kern θ m d d' τ = Arch.kern θ' m d d' τ) →
      (∀ m < n, ∀ d, Arch.bias θ m d = Arch.bias θ' m d) →
      Arch.act σ θ x n = Arch.act σ θ' x n
  | 0, _, _ => rfl
  | n + 1, hk, hb => by
    funext d s
    simp only [Arch.act_succ, Arch.pre, Arch.layer]
    rw [act_congr x n (fun m hm => hk m (by omega)) (fun m hm => hb m (by omega))]
    simp only [hk n (by omega), hb n (by omega)]

variable (B : ConvBox)

/-- If the last window is the box of the level `L`, the level `L + 1` has only the position
`0`. -/
theorem P_succ_L (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) :
    ∀ π ∈ B.P (B.L + 1), π = 0 := by
  intro π hπ
  have hJ' : B.J' B.L = B.J B.L := by simp [ConvBox.J']
  have hρ : B.ρ' B.L = B.ρ B.L := by simp [ConvBox.ρ']
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (B.finite_P B.L).toFinset
    (fun j => ∑ i, j i) ⟨0, (B.finite_P B.L).mem_toFinset.mpr (B.zero_mem_P hfit B.L)⟩
  rw [Set.Finite.mem_toFinset] at hj
  have h1 : B.ρ B.L • π + j ∈ B.P B.L := by
    have := hπ j (by rw [hJ']; exact (hlast j).mpr hj)
    rwa [hρ] at this
  have h2 := hmax _ ((B.finite_P B.L).mem_toFinset.mpr h1)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib] at h2
  have h3 : ∑ i, B.ρ B.L * π i = 0 := by omega
  have hρpos := B.ρ_pos B.L le_rfl
  funext i
  have := (Finset.sum_eq_zero_iff.mp h3) i (Finset.mem_univ i)
  rcases Nat.mul_eq_zero.mp this with h | h
  · omega
  · exact h

/-- The offsets of the last weight layer are the positions of the level `L`. -/
def lastEquiv (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) :
    (B.toReadArch hfit).T B.L ≃ B.P B.L where
  toFun τ := ⟨τ.1, (hlast τ.1).mp (by simpa [ConvBox.J'] using τ.2)⟩
  invFun π := ⟨π.1, by simpa [ConvBox.J'] using (hlast π.1).mpr π.2⟩
  left_inv τ := rfl
  right_inv π := rfl

theorem φ_last (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n) (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L)
    (s : (B.toReadArch hfit).S (B.L + 1)) (τ : (B.toReadArch hfit).T B.L) :
    (B.toReadArch hfit).φ B.L (s, τ) = lastEquiv B hfit hlast τ := by
  have hs : s.1 = 0 := P_succ_L B hfit hlast s.1 s.2
  apply Subtype.ext
  simp only [ConvBox.toReadArch, hs, smul_zero, zero_add]
  rfl

/-- **The last layer on all positions**: if the last window is the box of the level `L`, the
output `i` is `∑_c ∑_π K_L[i, c, π] a^L_c(π) + b_i`, with separate weights for every position
`π` of the level `L`. -/
theorem output_allPositions (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) (σ : ℝ → ℝ)
    (θ : (B.toReadArch hfit).toArch.Param wb) (x : (B.toReadArch hfit).toArch.Input)
    (o : (B.toReadArch hfit).toArch.Output) :
    ((B.toReadArch hfit).toArch.family wb σ ∅).f θ x o
      = ∑ c : Fin (B.C B.L), ∑ π : B.P B.L,
          Arch.kern θ B.L o.1 c ((lastEquiv B hfit hlast).symm π) * Arch.act σ θ x B.L c π
        + Arch.bias θ B.L o.1 := by
  show Arch.pre σ θ x (B.toReadArch hfit).L o.1 o.2 = _
  rw [pre_eq]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Fintype.sum_equiv (lastEquiv B hfit hlast) _ _ fun τ => ?_
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun π => Arch.kern θ B.L o.1 c τ * Arch.act σ θ x B.L c π)
    (φ_last B hfit hlast o.2 τ)

/-- **The last layer after pooling**: if the last window is the box of the level `L`, the
output `i` of `poolFamily` with the factor `κ` is `∑_c (κ V_{ic}) ∑_π a^L_c(π) + b_i`, where
`a^L` are the activations of the level `L` (they do not involve `V`). -/
theorem output_pool (hfit : ∀ n ≤ B.L, ∀ j ∈ B.J n, j ∈ B.P n)
    (hlast : ∀ j, j ∈ B.J B.L ↔ j ∈ B.P B.L) (σ : ℝ → ℝ) (κ : ℝ)
    (θs : (B.toReadArch hfit).SParam wb) (x : (B.toReadArch hfit).toArch.Input)
    (o : (B.toReadArch hfit).toArch.Output) :
    (poolFamily (B.toReadArch hfit) wb σ κ).f θs x o
      = ∑ c : Fin (B.C B.L), κ * θs (Sum.inl (Sum.inr (o.1, c)))
          * ∑ π : B.P B.L, Arch.act σ (embF θs) x B.L c π
        + Arch.bias (embF θs) B.L o.1 := by
  have hact : Arch.act σ (embF (scale (B.toReadArch hfit) wb κ θs)) x (B.toReadArch hfit).L
      = Arch.act σ (embF θs) x (B.toReadArch hfit).L := by
    refine act_congr x (B.toReadArch hfit).L (fun m hm d d' τ => ?_) (fun m _ d => ?_)
    · rw [kern_embF_lt _ hm, kern_embF_lt _ hm, scale_apply]
      simp [sc]
    · rw [bias_embF, bias_embF]
      split_ifs <;> simp [scale_apply, sc]
  have hbias : Arch.bias (embF (scale (B.toReadArch hfit) wb κ θs)) (B.toReadArch hfit).L o.1
      = Arch.bias (embF θs) (B.toReadArch hfit).L o.1 := by
    rw [bias_embF, bias_embF]
    split_ifs <;> simp [scale_apply, sc]
  show Arch.pre σ (embF (scale (B.toReadArch hfit) wb κ θs)) x (B.toReadArch hfit).L o.1 o.2
    = _
  rw [pre_eq, hact, hbias]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (Fintype.sum_equiv (lastEquiv B hfit hlast) _
    (fun π => κ * θs (Sum.inl (Sum.inr (o.1, c))) * Arch.act σ (embF θs) x B.L c π)
    fun τ => ?_).trans (Finset.mul_sum _ _ _).symm
  have hk : Arch.kern (embF (scale (B.toReadArch hfit) wb κ θs)) (B.toReadArch hfit).L o.1 c τ
      = κ * θs (Sum.inl (Sum.inr (o.1, c))) := by
    exact kern_embF_last _ o.1 c τ
  exact congrArg₂ (fun a π => a * Arch.act σ (embF θs) x B.L c π) hk (φ_last B hfit hlast o.2 τ)

end Cnn

end MainText

end ConservationLaws
