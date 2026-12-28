import StringsIX.HighestIXReverseTrace

/-! Normalization after reversing all spins. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Reversal
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {n : ℕ}


abbrev States (n : ℕ) := Singlet.State n → ℂ

def norm (w : States n) := w (rev (Singlet.canonical n))
def turned (w : States n) : States n := (norm w)⁻¹ • (fun x => w (rev x))

theorem norm_amp : norm (n:=n) Singlet.amplitude ≠ 0 := by
  rw [norm,flip_amplitude]
  simp [Singlet.amplitude,Singlet.entry,Singlet.canonical,Singlet.sign]

theorem normalized {w : States n} (h : norm w ≠ 0) :
    turned w (Singlet.canonical n) = 1 := by
  exact inv_mul_cancel₀ h

theorem amp : turned (n:=n) Singlet.amplitude = Singlet.amplitude := by
  have h : Singlet.amplitude (Singlet.canonical n) = 1 := by
    simp [Singlet.amplitude,Singlet.entry,Singlet.canonical,Singlet.sign]
  funext x
  rw [turned,Pi.smul_apply,smul_eq_mul,norm,flip_amplitude,flip_amplitude,h,mul_one,
    inv_mul_cancel_left₀ (by simp)]

theorem cont : ContinuousAt (turned (n:=n)) Singlet.amplitude := by
  have h : Continuous (fun w : States n => fun x => w (rev x)) :=
    continuous_pi fun _ => continuous_apply _
  exact (ContinuousAt.inv₀ (f:=norm) (continuous_apply _).continuousAt norm_amp).smul h.continuousAt

theorem turned_eigen (W : Q.Weights) (z : ℝ) (b : Variables n) (m : ℕ) (y a : ℂ)
    (w : States n)
    (h : ColumnTrace.column W (-z) (shift W b) (pairs n) m y w = a • w) :
    ColumnTrace.column W z (shift W b) (pairs n) m y (turned w) = a • turned w := by
  funext x
  unfold turned
  rw [column_smul,column_rev,h,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

#print axioms norm_amp
#print axioms normalized
#print axioms amp
#print axioms cont
#print axioms turned_eigen
end XXZ.StringsIX.Highest.Reversal
end
