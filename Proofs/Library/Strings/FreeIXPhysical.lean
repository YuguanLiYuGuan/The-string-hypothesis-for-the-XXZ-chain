import StringsIX.FreeIXRow
import StringsIX.ProjIXRecorded

/-! The scalar shift in a free row is L-1/2 instead of L.
It does not affect the normalized Gibbs insertion. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Charge Charge.Grid
namespace OpenEnd
variable {c} {z : ℝ} {L : ℕ}

open AnnalsGibbs.Gibbs
open scoped Matrix.Norms.L2Operator

def answer (c : Resonance.Model) (z : ℝ) (L : ℕ) (b : ℂ) :=
  Extra.bulk (tilt L z * c.returnOp false 1) (Cut.gen (Real.cos c.t) L) b /
    Extra.bulk (tilt L z) (Cut.gen (Real.cos c.t) L) b

theorem tilted (z Δ b : ℝ) (L : ℕ) :
    evolution (Cut.gen Δ L) (b:ℂ) * tilt L z =
      (Real.exp (b*L*Δ-b*Δ/2) : ℂ) • NormedSpace.exp (Bond.freeExponent b z Δ L) := by
  have hm := Impurity.commute_free z Δ L
  have hc : Commute (Cut.gen Δ L) (Grid.diag (field L z)) :=
    ((Commute.one_left _).smul_left _).add_left hm
  rw [tilt,basic_weights,← gibbs_diag]
  change NormedSpace.exp ((b:ℂ) • Cut.gen Δ L) * _ = _
  rw [← Matrix.exp_add_of_commute _ _ (hc.smul_left _),
    Cut.gen,smul_add,smul_smul,add_assoc,Impurity.scale_free,←add_assoc,←add_smul]
  have he : (b:ℂ) * (-(Δ:ℂ)/2) + ↑(b * (L:ℝ) * Δ) =
      ((b*L*Δ-b*Δ/2:ℝ):ℂ) := by push_cast;ring
  rw [he,Cumulant.exp_scalar]

theorem answer_eq (c : Resonance.Model) (z : ℝ) (L : ℕ) :
    (fun b : ℝ => answer c z L b) =
    (fun b => Centered.mean (Bond.freeExponent b z (Real.cos c.t) L) (c.returnOp false 1)) := by
  funext b
  have hk := Bond.free_self b z (Real.cos c.t) L
  unfold answer Extra.bulk
  conv_lhs =>
    lhs
    rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,tilted]
  conv_lhs => rhs;rw [Matrix.trace_mul_comm,tilted]
  rw [smul_mul_assoc,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    mul_div_mul_left _ _ (by exact ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Cumulant.trace_real hk,div_eq_inv_mul,Centered.mean,state,Gibbs.normalized,
    smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  rfl

#print axioms tilted
#print axioms answer_eq
end OpenEnd
end XXZ.StringsIX.Highest
end
