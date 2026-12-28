import FnSpinFlip

/-! The log ratio for a flip is unchanged by flipping another nonadjacent spin.
On admissible paths the log ratio is bounded independently of the chain length. -/
noncomputable section
open Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord.SpinVariance
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ} {B : Fin L → UnrestrictedRecord} {i j : Fin L} {x : Bits L}

def wallDiff (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) : ℝ :=
  (∑ k, wallCost x (records B) k) - ∑ k, wallCost (flip i x) (records B) k

theorem wallDiff_flip (B : Fin L → UnrestrictedRecord) (x : Bits L)
    (hne : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    wallDiff B i (flip j x) = wallDiff B i x := by
  simp only [wallDiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ≠ i ∧ k.val + 1 ≠ i.val
  · rw [wall_flip B _ h.1 h.2,wall_flip B _ h.1 h.2,sub_self,sub_self]
  · have hk : k ≠ j := by omega
    have hk' : k.val + 1 ≠ j.val := by omega
    rw [flip_comm,wall_flip B _ hk hk',wall_flip B _ hk hk']

theorem wallDiff_bound (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (hx : Accept x x B) : |wallDiff B i x| ≤ 2 := by
  let p : Fin L := ⟨i.val - 1,by omega⟩
  rw [wallDiff, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin L, ((if k = i then (1:ℝ) else 0) + (if k = p then 1 else 0)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : k ≠ i ∧ k.val + 1 ≠ i.val
      · rw [wall_flip B _ h.1 h.2,sub_self,abs_zero]
        split_ifs <;> norm_num
      · have h₀ := wall_range hx k
        have h₁ := wall_range (accept_flip hi hx) k
        simp only [mem_Icc] at h₀ h₁
        have hl : k = i ∨ k = p := by
          by_cases hk : k = i
          · exact .inl hk
          · right
            apply Fin.ext
            dsimp only [p]
            omega
        apply le_trans (b := (1:ℝ))
        · rw [abs_le]
          constructor <;> linarith
        · rcases hl with hk|hk <;> rw [ite_eq_left hk] <;> split <;> norm_num
    _ = 2 := by rw [Finset.sum_add_distrib]; norm_num

def energyDiff (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) : ℝ :=
  exponentOn b z Δ x B - exponentOn b z Δ (flip i x) B

theorem energyDiff_eq (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (i : Fin L) (x : Bits L) :
    energyDiff b z Δ B i x = z * direction i x - b * Δ * wallDiff B i x := by
  rw [energyDiff,exponentOn,exponentOn,← occupation_diff,wallDiff]
  ring

theorem energyDiff_flip (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (x : Bits L)
    (hne : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    energyDiff b z Δ B i (flip j x) = energyDiff b z Δ B i x := by
  rw [energyDiff_eq,energyDiff_eq,wallDiff_flip B x hne h1 h2]
  simp only [direction,flip_other hne]

theorem energyDiff_bound (b z Δ : ℝ)
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (hx : Accept x x B) : energyDiff b z Δ B i x ≤ |z| + |b * Δ| * 2 := by
  rw [energyDiff_eq]
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  have hd : |direction i x| = 1 := by unfold direction; split <;> simp
  rw [abs_mul,abs_mul,hd,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (wallDiff_bound hi hx) (abs_nonneg _))

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord.SpinVariance
end
