import XXZ.PhaseThreeTangentTransfer
import XXZ.PhaseThreeTangentEliminate
import XXZ.PhaseThreeTangentSource

/-! At fixed n the occupation data and occupied endpoint signs separate
the actual joint eigenlines. No simplicity at a limiting value of q is assumed. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open XXZ.Step37 hiding order
open Comparison FusionPhysicalFrozenGrid FusionPhysicalFrozenRows
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenHoleCounts (level)

variable {n : ℕ} {p t : ℕ → Line n}

namespace RowDiff
variable {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

variable {s : Sheet p}

theorem Secant.all_zero (h : Secant s t δ D) (r : ℕ) : D r = 0 := by
  by_cases h0 : 0 < height s.f r
  · have hr : r < 2*n := by
      by_contra! hr
      rw [ShapeData.done s.data (s.total.trans_le hr)] at h0
      omega
    have high : ∀ e : ℕ, r < e → D e = 0 := fun e _ => all_zero h e
    obtain ⟨Y,hY,ht⟩ := transfer_diff s h.toMarked r h0 high
    exact h.drop r h0 high hY fun hm =>
      tendsto_nhds_unique ht (h.toMarked.occupied_transfer (s:=s) r hm high)
  exact h.empty r (Nat.eq_zero_of_not_pos h0)
termination_by 2*n-r
decreasing_by omega

theorem Secant.impossible (h : Secant s t δ D) : False := by
  apply h.nonzero h.all_zero
  apply h.toMarked.all_tips (s:=s) h.all_zero
  · intro r hr _
    obtain ⟨Y,hY,ht⟩ := transfer_diff s h.toMarked r hr (fun e _ => h.all_zero e)
    have non : level s.f s.b ((r:ℤ)+2) ≠ 0 := by
      intro hz
      have hh := level_const s r
      simp [hz] at hh
    rw [h.all_zero] at hY
    have hy := (mul_eq_zero.mp hY.symm).resolve_right
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) non)
    simpa only [hy,eval_zero] using ht
  · exact fun r hr _ => transfer_ne s h.toMarked r hr
  · exact fun r hr _ _ => tangent_W_zero h.toPair s.nz r
      ((FusionPhysicalFrozenShift.height_iff r).mp hr) (h.all_zero r) (h.all_zero (r+2))

end RowDiff

theorem separates_all (n : ℕ) : Sheet.separates n := by
  intro p t s s' ho hq he hd
  obtain ⟨_,_,_,_,h⟩ := RowDiff.select s s' ho hq he hd
  exact h.impossible

theorem actual_source (n : ℕ) : Nonempty (Source n) :=
  source_of_separates n (separates_all n)

theorem leading_bound : OrderLeadingBound :=
  leading_of_source (Eventually.of_forall actual_source)

end XXZ.Step61.Fixed.Anchor

