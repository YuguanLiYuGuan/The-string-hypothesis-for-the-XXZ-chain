import XXZ.PhaseFourIntQ
import XXZ.PhaseFourIntReduce
import XXZ.PhaseFourIntPivot
/-! The same integral normalization works for the companion polynomial.
Only pivots with unit trailing coefficient are inverted. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}


theorem t_integral (j : Fin n) :
    represented (n:=n) (fun p => 4^(n-j.val)*p.w (.inr j)) := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hu : ∀ k, represented (fun p : Line n => 4^(degIn k)*above j p.w k) := by
      rintro (k|k)
      · exact q_integral k
      by_cases hk : j < k
      · simpa only [above,Sum.elim_inr,ite_eq_left hk,degIn] using ih k hk
      simp only [above,Sum.elim_inr,ite_eq_right hk,mul_zero]
      exact represented.zero
    have he := output (w:=fun p => above j p.w) hu (n+j.val) (by omega)
    have hb := (represented.scalar (pivot_inv j) (inv_pivot j)).mul (he.neg)
    convert hb using 1
    funext p
    rw [←t_coeff_real j p,coeff_X_pow,if_neg (by omega),zero_sub,
      show 2*n-(n+j.val) = n-j.val by omega]
    ring

theorem input_integral (j : Index n) :
    represented (n:=n) (fun p => 4^(degIn j)*p.w j) := by
  rcases j with j | j
  · exact q_integral j
  exact t_integral j

end XXZ.Step65.Integral
end
