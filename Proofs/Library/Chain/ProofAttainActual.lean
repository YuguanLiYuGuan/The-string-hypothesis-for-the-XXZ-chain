import ProofAttainOne
import ProofPaperOrder
import ProofAttainCompact
import ProofBetheRealSolution

/-! Substantive existence at homogeneous parameters. The hypotheses
are on the scale, the physical parameters and the sector only. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion
theorem attainable (per : Bool) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Hom per l z t b d V w q ∧ Attain per hl hall z t b d V q := by
  obtain ⟨S,hZ,hθ,ht,hb,hd,hs⟩ := samples per hM hl hall hz he b d
  exact pass_samples (S:=S) hz he hs hZ hθ ht hb hd fun n i => (S n).reg.projective_real hM i

theorem paper (per : Bool) (hM : M ≤ L)
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Hom per (order per L) z t b d V w q ∧ PaperAttain per z t b d V q := by
  cases per
  · obtain ⟨V,w,q,h,g⟩ := attainable false hM (noDup true L) (memOrder true L) hz he d b
    exact ⟨V,_,q,reverse_hom h,g⟩
  exact attainable true hM (noDup true L) (memOrder true L) hz he b d

#print axioms paper

theorem at_one (per : Bool) (hM : M ≤ L) (he : sinh (I*t) ≠ 0) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Selection.Fixed per L M t b d V w q ∧ Achieved per t b d V q := by
  obtain ⟨V,w,q,h,g⟩ := paper per hM
    (z:=1) (t:=t) (Or.inl (map_one _)) (by rwa [s_one]) b d
  exact ⟨V,w,q,hom_one.mp h,g⟩

theorem transfer_one (per : Bool) (L M : ℕ) (t b d : ℝ) (u : ℂ) :
    transfer per M (order per L) 1 0 t b d u = Selection.transfer per L M t b d u := by
  cases per
  · simp only [transfer,Selection.transfer,Bool.false_eq_true,ite_false,order,
      SiteAdjoint.Scale.op_scale one_ne_zero,inv_one,one_mul,one_smul,one_pow,mul_one,
      Limit.ratio,Open.ratio,s_one]
  · simp only [transfer,Selection.transfer,ite_true,order,SiteAdjoint.Scale.per_scale one_ne_zero,
      inv_one,one_mul,one_smul,one_pow]

theorem equation_one (per : Bool) (L M : ℕ) (t b d : ℝ) (f : ℂ → ℂ) :
    equation per M 1 (0 : Fin L → ℂ) t b d f = Selection.equation per L M t b d f := by
  have hc : Limit.c 1 = cosh := by funext u; simp [Limit.c]
  rw [equation_zero,s_one,hc,Selection.equation]

#print axioms attainable
#print axioms at_one
#print axioms transfer_one
#print axioms equation_one
end XXZ.Annals55.BetheFrame
end
