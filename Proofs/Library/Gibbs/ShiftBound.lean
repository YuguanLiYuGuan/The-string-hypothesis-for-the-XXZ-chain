import AnnalsGibbs.ShiftSite
import AnnalsGibbs.SpinMatrix

/-! Exponential decay without a transfer operator assumption.
The two spatial intervals may have different lengths and orientations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

theorem shifted_zero (hh : IsSelfAdjoint (H n)) (hd : d ≤ n) (i : Site d n)
    {Y : Physical n} (ha : ∀ p, start r i ≤ p → p < start r i + d → Away Y p) :
    (state (H n) * shifted H r d n i * Y).trace = 0 := by
  apply shifted_orthogonal r hd i Y _ hh
  intro l k h he
  subst n
  apply commute_unitBlock
  have hx : start r i = offset r l k := by
    unfold start
    rw [← he, Nat.add_sub_cancel_left]
  rw [hx] at ha
  exact ha

variable {e : ℕ} {s : Bool} (b z Δ : ℝ)

theorem shifted_bound (r : Bool) (hd : d ≤ n) (i : Site d n) :
    ‖shifted (freeExponent b z Δ) r d n i‖ ≤ shiftCost (controlSize b z Δ d) d :=
  (shifted_approx b z Δ r hd i 0).1

theorem shiftCost_pos (C : ℝ) (d : ℕ) : 0 < shiftCost C d := by
  unfold shiftCost localSize majorant
  positivity

theorem separated_shift (hd : d ≤ n) (he : e ≤ n) (i : Site d n) (j : Site e n)
    (R : ℕ) (hgap : start r i + d + R < start s j ∨ start s j + e + R < start r i) :
    let G := freeExponent b z Δ
    ‖(state (G n) * shifted G r d n i * shifted G s e n j).trace‖ ≤
      shiftCost (controlSize b z Δ d) d * shiftError (controlSize b z Δ e) e R := by
  obtain ⟨_,Y,hy,hY⟩ := shifted_approx b z Δ s he j R
  have hz := shifted_zero (free_self b z Δ n) hd i (Y:=Y) (r:=r)
    (fun p h₁ h₂ => hY p (by omega))
  let G := freeExponent b z Δ
  let X := shifted G r d n i
  let W := shifted G s e n j
  calc
    _ = ‖(state (G n) * (X * (W - Y))).trace‖ := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub,trace_sub,hz,sub_zero]
    _ ≤ ‖X‖ * ‖W-Y‖ := (norm_state_trace (free_self b z Δ n) _).trans (norm_mul_le _ _)
    _ ≤ _ := mul_le_mul (shifted_bound b z Δ r hd i) hy (norm_nonneg _) (shiftCost_pos _ _).le

theorem correlation_identity (hh : IsSelfAdjoint (H n)) (r s : Bool) (i : Site d n) (j : Site e n) :
    (state (H n) * ((centred H r d n i)ᴴ * centred H s e n j)).trace =
    (state (H n) * shifted H r d n i * shifted H s e n j).trace := by
  have hs : (root H n)ᴴ = root H n := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp (root_unit hh)
  rw [centred_star,← root_eq _ hh,hs,shifted,shifted]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (root H n) (root H n) (root H n)⁻¹,
    Matrix.mul_nonsing_inv _ hi,mul_one,Matrix.mul_assoc _ (root H n) (root H n)⁻¹,
    Matrix.mul_nonsing_inv _ hi,mul_one,trace_mul_comm _ (root H n)]
  simp only [Matrix.mul_assoc]

theorem separated_centred (hd : d ≤ n) (he : e ≤ n) (i : Site d n) (j : Site e n)
    (R : ℕ) (hgap : start r i + d + R < start s j ∨ start s j + e + R < start r i) :
    let G := freeExponent b z Δ
    ‖(state (G n) * ((centred G r d n i)ᴴ * centred G s e n j)).trace‖ ≤
      shiftCost (controlSize b z Δ d) d * shiftError (controlSize b z Δ e) e R := by
  dsimp only
  rw [correlation_identity (free_self _ _ _ _)]
  exact separated_shift b z Δ hd he i j R hgap

#print axioms shifted_zero
#print axioms shifted_bound
#print axioms separated_shift
#print axioms correlation_identity
#print axioms separated_centred

end XXZ.AnnalsGibbs.Gibbs.Bond
end
