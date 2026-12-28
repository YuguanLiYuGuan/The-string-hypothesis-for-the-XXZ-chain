import AnnalsGibbs.ClaudeTBASrcD

noncomputable section
namespace XXZ.AnnalsGibbs.TBA
open Column
open scoped Real
/-- 05_column:311. The factor at w+(l-m)η occurs once on either side.
As in Column, use ϕ(u) = φ(u/2) to include the half argument. -/
theorem Column.cancel_adjacent {ϕ : ℂ → ℂ} (η w : ℂ) {m l : ℕ} (hl : l < m) :
    Qs ϕ η (m-1) (w+l*η) * Qs ϕ η (m-l) (w-η) =
    Qs ϕ η m (w+(l-1:ℂ)*η) * Qs ϕ η (m-l-1) w := by
  have hm : Qs ϕ η m (w+(l-1:ℂ)*η) =
      Qs ϕ η (m-1) (w+l*η) * ϕ (w + (l-(m:ℂ))*η) := by
    conv_lhs => arg 3; rw [show m = (m-1)+1 by omega]
    rw [Qs_add, Qs_one, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    congr 2 <;> ring
  have hd : Qs ϕ η (m-l) (w-η) =
      Qs ϕ η (m-l-1) w * ϕ (w+(l-(m:ℂ))*η) := by
    conv_lhs => arg 3; rw [show m-l = (m-l-1)+1 by omega]
    rw [Qs_add, Qs_one, Nat.cast_sub (show 1 ≤ m-l by omega), Nat.cast_sub hl.le, Nat.cast_one]
    congr 2 <;> ring
  rw [hm, hd]
  ring

#print axioms Column.cancel_adjacent
end XXZ.AnnalsGibbs.TBA
end
