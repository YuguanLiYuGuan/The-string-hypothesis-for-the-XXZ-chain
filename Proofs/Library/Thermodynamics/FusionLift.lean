import XXZ.PhaseFourFusionOrder

/-! The one-step case and the central half of the circle. -/
noncomputable section
open Real
namespace XXZ.Step70.Fusion.Rotation
variable {i j k e : ℤ} {z : ℤ → ℝ}

theorem middle (h : Rotation z) (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k)
    (hc : 0 < z k) (hv : k+1 < j) : z k < 1/2 := by
  have he₁ := he.1
  have he₂ := he.2.1
  have hl := hk.2.2 (k-1) (by omega) (by omega) (by omega)
  have hr := hk.2.2 (k+1) (by omega) hv (by omega)
  unfold size at hl hr
  rw [abs_of_pos hc] at hl hr
  obtain ⟨q,hq⟩ := h.shift (k-1) (k+1) k k (by omega)
  have hl' := abs_le.mp (h.small (k-1))
  have hr' := abs_le.mp (h.small (k+1))
  by_contra! hh
  rcases le_or_gt 0 q with hn|hn
  · have h₀ : 0 ≤ (q:ℝ) := by exact_mod_cast hn
    by_cases hp : q = 0
    · subst q; push_cast at hq
      rcases lt_abs.mp hl with l|l <;> rcases lt_abs.mp hr with r|r <;> linarith
    · have h₁ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      linarith
  · have h₀ : (q:ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    by_cases hp : q = -1
    · subst q;push_cast at hq
      rcases lt_abs.mp hl with l|l <;> rcases lt_abs.mp hr with r|r <;>
        linarith [(abs_le.mp (h.small k)).2]
    · have h₁ : (q:ℝ) ≤ -2 := by exact_mod_cast (show q ≤ -2 by omega)
      linarith [lt_of_lt_of_le hl (h.small (k-1))]

theorem lift (h : Rotation z) (k j : ℤ) (hv : j=k+1) (r : ℕ) :
    ∃ p : ℤ, z (k-r) = z k+r*(z k-z j)+2*p := by
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ r ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := h.shift (k-(r+1:ℕ)) j (k-r) k (by omega)
    exact ⟨p+q,by push_cast at hq ⊢; linarith⟩

lemma distance (h : Rotation z) {w : ℝ} (i : ℤ)
    (hw : ∃ p : ℤ, z i = w+2*p) : |z i| ≤ |w-2| := by
  obtain ⟨p,hp⟩ := hw
  rcases lt_trichotomy p (-1) with hl|hl|hl
  · have hc : (p:ℝ) ≤ -2 := by exact_mod_cast (show p ≤ -2 by omega)
    linarith [h.small i,neg_le_abs (z i),le_abs_self (w-2)]
  · subst p;push_cast at hp;rw [show z i=w-2 by linarith]
  · have hc : 0 ≤ (p:ℝ) := by exact_mod_cast (show 0 ≤ p by omega)
    linarith [h.small i,le_abs_self (z i),neg_le_abs (w-2)]

lemma last_edge (h : Rotation z) (ha : Allowed (size z) i j)
    (hk : Pivot (size z) i k j) (he : Pivot (size z) i e k) (hc : 0 < z k) (hv : j=k+1) :
    z k+((k:ℝ)-i)*(z k-z j) = z i+2 := by
  obtain ⟨hi,hj⟩ := ha.2 k hk.1 hk.2.1
  unfold size at hi hj
  rw [abs_of_pos hc] at hi hj
  have hb := abs_lt.mp hj
  have hw := abs_lt.mp hi
  have ht : ∀ r : ℕ, i < k-r → z k+r*(z k-z j) < 2-z k := by
    intro r
    induction r with
    | zero =>
      intro
      have hl := (hk.2.2 _ he.1 (he.2.1.trans hk.2.1) he.2.1.ne).trans_le (h.small _)
      unfold size at hl
      rw [abs_of_pos hc] at hl
      push_cast; linarith
    | succ r ih =>
      intro hr
      have hu := hk.2.2 (k-(r+1:ℕ)) hr (by omega) (by omega)
      unfold size at hu
      rw [abs_of_pos hc] at hu
      have he := hu.trans_le (h.distance _ (h.lift k j hv (r+1)))
      replace ih := ih (by omega)
      rcases lt_abs.mp he with he|he <;> push_cast at he ⊢ <;> linarith
  have hx := hk.1
  have h₁ := ht (k-i-1).toNat (by omega)
  obtain ⟨p,hp⟩ := h.lift k j hv (k-i).toNat
  rw [Int.toNat_of_nonneg (by omega),show k-(k-i)=i by omega,
    ←Int.cast_natCast,Int.toNat_of_nonneg (by omega)] at hp
  rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega)] at h₁
  push_cast at hp h₁
  rcases lt_trichotomy p (-1) with hl|hl|hl
  · have hc : (p:ℝ) ≤ -2 := by exact_mod_cast (show p ≤ -2 by omega)
    linarith [(abs_le.mp (h.small k)).2]
  · subst p;push_cast at hp;linarith
  · have hc : 0 ≤ (p:ℝ) := by exact_mod_cast (show 0 ≤ p by omega)
    linarith [mul_nonneg (show 0 ≤ (k:ℝ)-i by exact_mod_cast sub_nonneg.mpr hx.le)
      (sub_nonneg.mpr hb.2.le)]

end XXZ.Step70.Fusion.Rotation
end
