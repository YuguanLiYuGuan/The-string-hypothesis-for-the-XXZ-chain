import StringsIX.CoreAngle
import StringsIX.CoreRow

/-! Match the paper's w = x+i(π+y) to the last pass with the
parity dictated by the reduced numerator. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Product.PassNorm
namespace Gauge
theorem phase_expr (p : ℕ) : ∃ q : ℕ,
    MetricForm.Line.phase (pick p) + (2:ℝ)*q*Real.pi = Real.pi + (p:ℝ)*Real.pi := by
  rcases Nat.even_or_odd p with he|ho
  · have ha : MetricForm.Line.phase (pick p) = Real.pi := by simp [MetricForm.Line.phase,pick,he]
    obtain ⟨q,hq⟩ := he
    refine ⟨q,?_⟩
    rw [ha,hq]
    push_cast
    ring
  · have he : ¬Even p := Nat.not_even_iff_odd.mpr ho
    have ha : MetricForm.Line.phase (pick p) = 0 := by simp [MetricForm.Line.phase,pick,he]
    obtain ⟨q,hq⟩ := ho
    refine ⟨q+1,?_⟩
    rw [ha,hq]
    push_cast
    ring
end Gauge

def stripArg (c : Model) :=
  point (c.s-2+1) (Gauge.pick c.p) c.t c.w.re (c.w.im-Real.pi)

theorem fixed_length (c : Model) : ((c.s-2:ℕ):ℝ)*c.t + 2*c.t = c.p*Real.pi := by
  rw [← add_mul,← c.hp,Nat.cast_sub c.two_le,Nat.cast_ofNat,sub_add_cancel]

theorem shift_arg (c : Model) : ∃ q : ℕ,
    c.w / 2 = c.stripArg + (q:ℂ)*(Real.pi:ℂ)*I := by
  obtain ⟨q,hq⟩ := Gauge.phase_expr c.p
  refine ⟨q,?_⟩
  unfold stripArg MetricForm.Line.point anisotropy
  apply Complex.ext
  · simp
  · simp
    linarith only [hq,c.fixed_length]

def unitRow (c : Model) (π : Equiv.Perm (Fin n)) (i j : c.Core) :=
  Reorder.lastPass (c.s-2) (anisotropy c.t) c.stripArg π i j

theorem normalized_interior (hp : c.p.Coprime c.s) (i j : c.Core) :
    ∃ v : ℂ, ‖v‖ = ‖c.midWeight i / c.midWeight j‖ ∧
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), c.coreRow π i j = v • c.unitRow π i j := by
  obtain ⟨q,hq⟩ := c.shift_arg
  refine ⟨(c.midWeight i / c.midWeight j) *
    (Gauge.sign q^i.val / Gauge.sign q^j.val),?_,?_⟩
  · rw [norm_mul,norm_div (Gauge.sign q^i.val),Gauge.unit,Gauge.unit,div_one,mul_one]
  intro n π
  have he : c.eta 0 = anisotropy c.t := by simp [eta,anisotropy,mul_comm]
  rw [core_to_row hp,he,hq,Gauge.last_plus,smul_smul]
  rfl

#print axioms fixed_length
#print axioms shift_arg
#print axioms normalized_interior
end XXZ.StringsIX.Resonance.Model
end
