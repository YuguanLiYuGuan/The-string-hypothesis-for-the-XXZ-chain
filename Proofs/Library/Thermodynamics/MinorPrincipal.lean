import XXZ.PhaseFourMinorEnergy
/-! Finite sum of the two versions of the actual transfer equation.
The spacing occurs twice. Its total log cancels the pair factor exactly. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ}
namespace Window
variable (w : Window n q b p a)


def localSum (d : Fin q → Bool → ℝ) (i : Fin q) :=
  w.transferLog i + (w.shiftLog d i true+w.shiftLog d i false)/2 +
    (w.tailLog i true+w.tailLog i false)

theorem tails (he : w.Equations) (hc : center w.η w.v ≠ 0) :
    ∑ i, (w.tailLog i true+w.tailLog i false) = normalized w.plus w.minus w.r := by
  have h : tailPair w.plus w.minus w.Q₀ ≠ 0 := (necessary w.v w.Q₀ hc he).2.2.1.ne'
  have h' := tail_log w.plus w.minus w.r h
  have hx := prod_ne_zero_iff.mp h
  have he' (i) (hi : i ∈ (univ : Finset (Fin q))) :=
    norm_ne_zero_iff.mp (hx i hi)
  have hsum : log (tailPair w.plus w.minus w.Q₀) =
      ∑ i, (log ‖w.Q₀.eval (w.plus i)‖ + log ‖w.Q₀.eval (w.minus i)‖) := by
    rw [tailPair,log_prod hx]
    refine sum_congr rfl fun i hi => ?_
    rw [norm_mul,log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul (he' i hi)))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul (he' i hi)))]
  unfold Q₀ at hsum
  rw [hsum] at h'
  simp only [sum_add_distrib,sum_sub_distrib,tailLog,Q₀,plus,minus,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h' ⊢
  linarith

theorem localSum_eq (he : w.Equations) (hc : center w.η w.v ≠ 0)
    (d : Fin q → Bool → ℝ) (i : Fin q) :
    w.localSum d i =
      2*n*log ‖base (w.v i)-base (w.η/2)‖ - w.originLog i
      + (d i true+d i false)/2 + (w.tailLog i true+w.tailLog i false)/2 := by
  have hp := w.pointwise_log he hc d i true
  have hm := w.pointwise_log he hc d i false
  unfold phaseLog at hp hm
  unfold localSum
  linear_combination hp/2 + hm/2 + n * w.paired_log hc i

theorem exact_principal (he : w.Equations) (hc : center w.η w.v ≠ 0)
    (hr : Function.Injective w.root) (d : Fin q → Bool → ℝ)
    (hg : ∑ i, (d i true+d i false) = -2*log w.pairFactor) :
    w.mainTerm = ∑ i, w.localSum d i := by
  simp_rw [w.localSum_eq he hc d]
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_div,←sum_div,hg,
    w.tails he hc,w.vandermonde_log hr,mainTerm,principal,center,log_prod (prod_ne_zero_iff.mp hc)]
  ring

end Window
end XXZ.Step70.Volume
end
