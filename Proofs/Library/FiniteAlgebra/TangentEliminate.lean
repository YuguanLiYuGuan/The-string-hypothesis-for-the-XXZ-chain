import XXZ.PhaseThreeTangentQuotient

/-! The two equations at a row kill the whole normalized difference,
including repeated negative endpoints. -/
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

theorem Secant.drop (h : Secant s t δ D) (r : ℕ) (hr : 0 < height s.f r)
    (high : ∀ e, r < e → D e = 0) {Y : ℂ[X]}
    (hy : D r = Y * (X^(above s.f ((r:ℤ)+2)) * level s.f s.b ((r:ℤ)+2)))
    (hy' : -1 ∈ ShapeData.O s.f s.b r → Y.eval (-1) = 0) : D r = 0 := by
  obtain ⟨R,h0,hrd,hn,hR⟩ := h.quotient r (high _ (by omega)) hy
  have hl : r < 2*n := by
    by_contra! hle
    rw [ShapeData.done s.data (s.total.trans_le hle)] at hr
    omega
  let i : Fin (2*n) := ⟨r,hl⟩
  obtain ⟨B,hB⟩ := ShapeData.row_exists s.data s.total i hr
  rw [ShapeData.grid s.data s.total] at hB
  let m := (ShapeData.O s.f s.b r).card
  let S := reflect m R
  have hs : S.natDegree ≤ m := natDegree_reflect_le.trans (max_le le_rfl hrd)
  have hS := reverse_eval R hrd
  have div := tangent_W s.data h.toPair r ((FusionPhysicalFrozenShift.height_iff r).mp hr)
    high hR hS
  have he : (if evenRow i then (1:ℂ[X])+X else 1) = (if Even (r+1) then 1+X else 1) := by
    simp [i,evenRow,Nat.even_iff]
  rw [←he] at div
  obtain ⟨c,hc⟩ := tangent_or_empty (fun _ => hB) hrd hs hS (fun _ z => hn (hy' z)) div
  rw [hc,eval_mul,eval_C,ShapeData.constant s.data,mul_one] at h0
  rw [hR,hc,h0,map_zero,zero_mul,mul_zero,zero_mul]

end RowDiff
end XXZ.Step61.Fixed.Anchor

