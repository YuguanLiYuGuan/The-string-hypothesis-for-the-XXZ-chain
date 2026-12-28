import XXZ.PhaseFourFusionCompare

/-! Both orientations in Step 70 (8). -/
noncomputable section
open Real
namespace XXZ.Step70.Fusion
namespace Rotation
variable {i k e j : ℤ} {z : ℤ → ℝ} {x : ℝ}

theorem compare_left (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k) (hx : 1 < cosh x) :
    bias k j ≤ bias i e ∧
    (bias k j - bias i j)*(height x z j-height x z i) <
      (bias i e+bias e k)*(height x z k-height x z e) := by
  by_cases hc : 0 < z k
  · exact h.compare ha hk he hc hx
  have h' : Rotation (-z) := by
    refine ⟨fun a => by simpa using h.small a,?_⟩
    intro a b c d hab
    obtain ⟨m,hm⟩ := h.shift _ _ _ _ hab
    exact ⟨-m,by simp only [Pi.neg_apply,Int.cast_neg];linarith⟩
  have hs : size (-z) = size z := by ext; simp [size]
  have hn : 0 < (-z) k := by
    have hw := (ha.2 k hk.1 hk.2.1).1
    unfold size at hw
    rw [Pi.neg_apply,neg_pos]
    rw [abs_of_nonpos (not_lt.mp hc)] at hw
    linarith [abs_nonneg (z i)]
  rw [←hs] at ha hk he
  simpa only [height,Pi.neg_apply,mul_neg,cos_neg] using h'.compare ha hk he hn hx

lemma reversal (h : Rotation z) : Rotation (fun a => z (-a)) := by
  refine ⟨fun a => h.small _,fun i j k l he => h.shift (-i) (-j) (-k) (-l) (by omega)⟩

lemma reverse_allowed (ha : Allowed (size z) i j) :
    Allowed (size (fun a => z (-a))) (-j) (-i) := by
  refine ⟨neg_lt_neg ha.1,fun b h₁ h₂ => ?_⟩
  simpa only [size,neg_neg] using (ha.2 (-b) (by omega) (by omega)).symm

lemma reverse_pivot (ha : Pivot (size z) i k j) :
    Pivot (size (fun a => z (-a))) (-j) (-k) (-i) := by
  refine ⟨neg_lt_neg ha.2.1,neg_lt_neg ha.1,?_⟩
  intro b h₁ h₂ h₃
  simpa only [size,neg_neg] using ha.2.2 (-b) (by omega) (by omega) (by omega)

lemma reverse_bias (i j : ℤ) : bias (-i) (-j) = bias j i := by
  unfold bias;push_cast;ring

theorem four (h : Rotation z) (hx : 1 < cosh x) : FourPoints (size z) (height x z) := by
  intro i k j ha hk
  refine ⟨fun _ he => h.compare_left ha hk he hx,?_⟩
  intro e he
  have h' := h.reversal.compare_left (reverse_allowed ha) (reverse_pivot hk)
    (reverse_pivot he) hx
  simpa only [height,neg_neg,reverse_bias,add_comm (bias e j)] using h'

end Rotation
end XXZ.Step70.Fusion
end
