import XXZ.PhaseFourFusionEstimates

/-! Step 70, fusion (8). An elementary comparison of four angles of a
rotation. The Euclidean algorithm is not needed for this inequality.
Use the reflection of an index in the midpoint of a segment. -/

noncomputable section
open Real
namespace XXZ.Step70.Fusion

structure Rotation (z : ℤ → ℝ) : Prop where
  small : ∀ i, |z i| ≤ 1
  shift : ∀ i j k l : ℤ, i+j=k+l → ∃ m : ℤ, z i+z j = z k+z l +2*m

def size (z : ℤ → ℝ) (i : ℤ) := |z i|

namespace Rotation
variable {i j k l e : ℤ} {z : ℤ → ℝ}

lemma reflect (h : Rotation z) (i j k : ℤ) : |z (i+j-k)| ≤ |z i+z j-z k| := by
  obtain ⟨m,hm⟩ := h.shift i j k (i+j-k) (by omega)
  rcases lt_trichotomy m 0 with hl|hl|hl
  · have hc : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [h.small (i+j-k),le_abs_self (z (i+j-k)),neg_le_abs (z i+z j-z k)]
  · subst m;push_cast at hm;rw [show z i+z j-z k=z (i+j-k) by linarith]
  · have hc : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [h.small (i+j-k),neg_le_abs (z (i+j-k)),le_abs_self (z i+z j-z k)]

lemma pivot_opposite (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) :
    |z k| ≤ |z i+z j-z k| := by
  apply le_trans _ (h.reflect i j k)
  change size z k ≤ size z (i+j-k)
  by_cases hh : i+j-k = k
  · rw [hh]
  have := ha.1
  exact (hk.2.2 _ (by have := hk.2.1;omega) (by have := hk.1;omega) hh).le

lemma split (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k)
    (hc : 0 < z k) :
    |z i| < z k ∧ |z j| < z k ∧ z i+z j ≤ 0 ∧ -z e > z k ∧
      z k - (z i+z j) ≤ -z e ∧ e-i ≤ j-k := by
  obtain ⟨hi,hj⟩ := ha.2 k hk.1 hk.2.1
  have h₁ := hk.2.2 _ he.1 (he.2.1.trans hk.2.1) he.2.1.ne
  have h₂ := h.pivot_opposite ha hk
  have h₃ := h.pivot_opposite (hk.children ha).1 he
  unfold size at hi hj h₁
  rw [abs_of_pos hc] at hi hj h₁ h₂
  have h₄ := abs_lt.mp hi
  have h₅ := abs_lt.mp hj
  have ht : z i+z j ≤ 0 := by
    by_contra! hn
    exact h₂.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hn : z e < -z k := by
    rcases lt_abs.mp h₁ with hv|hv
    · exact False.elim (h₃.not_gt (abs_lt.mpr ⟨by linarith [le_abs_self (z e)],
        by linarith [le_abs_self (z e)]⟩))
    · linarith
  refine ⟨hi,hj,ht,by linarith,?_,?_⟩
  · have hu : z k ≤ |z (i+j-e)| := by
      rw [←abs_of_pos hc]
      change size z k ≤ size z _
      by_cases hs : i+j-e = k
      · rw [hs]
      have := he.1
      have := he.2.1
      have := hk.2.1
      exact (hk.2.2 _ (by omega) (by omega) hs).le
    by_contra! hb
    exact (hu.trans (h.reflect i j e)).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · by_contra! hb
    have hv := hk.2.1
    have hw := he.2.1
    have hu := he.2.2 (e+k-j) (by omega) (by omega) (by omega)
    unfold size at hu
    rw [abs_of_neg (show z e < 0 by linarith)] at hu
    exact (hu.le.trans (h.reflect e k j)).not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

end Rotation
end XXZ.Step70.Fusion
end
