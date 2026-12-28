import AnnalsGibbs.NormRaiseLine

/-! Commutation is only tested along the mirror pair of lines.
The two real coordinates used by RaisesBA.line_zero are 2 and 4.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Complex Matrix Finset
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 900000
variable {M i j : ℕ} {η v w d : ℂ}

open Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.MetricForm.Line
variable {D : PairMatrix M M} {b : Bool} {a t : ℝ}

theorem raisesBA_of_commuting
    (hc : liftR D * (liftB M (L M η w) * liftA M (L M η v)) =
      (liftB M (L M η w) * liftA M (L M η v)) * liftR D) :
    RaisesBA η w v D.toLin' := by
  let V := liftB M (L M η w) * liftA M (L M η v)
  have ht : D * part V false true = part V false true * D := by
    have e := congrArg (fun X => part X false true) hc
    change part (liftR D * V) false true = part (V * liftR D) false true at e
    have hf (c : Bool) : part (liftR D) false c = if false=c then D else 0 := by
      ext i j
      by_cases h : false=c <;> simp [part,liftR,h]
    rw [part_mul_right,part_mul] at e
    simpa [hf] using e
  intro G hg
  rw [Matrix.toLin'_apply] at hg
  rw [Matrix.toLin'_apply,←raisingBA_part,mulVec_mulVec,ht,←mulVec_mulVec,hg,mulVec_zero]

theorem commuting_line_zero (h : Valid M b a t)
    (h0 : D *ᵥ Exchange.basis M 0 0 = 0)
    (hc : ∀ x : ℝ, x ≠ 0 →
      let η := anisotropy a
      let w := point M b a x (-t)
      let v := point M b a x t
      liftR D * (liftB M (L M η (w+η)) * liftA M (L M η (v+η))) =
      (liftB M (L M η (w+η)) * liftA M (L M η (v+η))) * liftR D) :
    D = 0 := by
  have hz : D.toLin' = 0 := RaisesBA.line_zero h h0
    (fun x hx => raisesBA_of_commuting (hc x hx))
  exact Matrix.toLin'.injective (hz.trans (map_zero _).symm)

theorem commuting_vacuum_zero (h : Valid M b a t)
    (h0 : D *ᵥ Exchange.basis M 0 0 = 0)
    (hc : ∀ v : ℂ, v.re ≠ 0 →
      let η := anisotropy a
      let δ := anisotropy t
      liftR D * (liftB M (L M η (v-δ)) * liftA M (L M η v)) =
      (liftB M (L M η (v-δ)) * liftA M (L M η v)) * liftR D) :
    D = 0 := by
  refine commuting_line_zero h h0 ?_
  intro x hx
  have hv : (point M b a x t + anisotropy a).re ≠ 0 := by
    rw [Complex.add_re,point_re]
    simpa [anisotropy] using div_ne_zero hx (two_ne_zero : (2:ℝ) ≠ 0)
  have e := hc _ hv
  dsimp only at e
  rw [show point M b a x t + anisotropy a - anisotropy t =
      point M b a x (-t) + anisotropy a by rw [←delta M b a x t]; ring] at e
  exact e

#print axioms raisesBA_of_commuting
#print axioms commuting_line_zero
#print axioms commuting_vacuum_zero
end XXZ.AnnalsGibbs.Product
end
