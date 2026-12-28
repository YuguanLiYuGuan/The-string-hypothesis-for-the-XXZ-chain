import StringsIX.QtmCloseTaylor
import StringsIX.QtmCloseSupport

/-! State the thermal closure in terms of the coprime integers
p,s alone. No assumption on a spectral point, the twist, the
thermal branch or the sign of the magnetization is required. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000

structure Angle where
  p : ℕ
  s : ℕ
  denom : 1 < s
  coprime : p.Coprime s

namespace Angle
variable (a : Angle)

def t := (a.p:ℝ)*Real.pi/a.s
def η := I*(a.t:ℂ)

theorem st : (a.s:ℝ)*a.t = a.p*Real.pi := by
  have hs := a.denom
  have hn : (a.s:ℝ) ≠ 0 := by positivity
  rw [t,mul_div_cancel₀ _ hn]

theorem exp_primitive : IsPrimitiveRoot (exp (2*a.η)) a.s := by
  have hs := a.denom
  have he : 2*a.η = 2*(Real.pi:ℂ)*I*(a.p/a.s) := by
    simp only [η,t,ofReal_div,ofReal_mul,ofReal_natCast]
    ring
  rw [he]
  exact isPrimitiveRoot_exp_of_coprime a.p a.s (by omega) a.coprime

theorem nonzero : sinh a.η ≠ 0 := by
  intro h
  rw [Complex.sinh] at h
  have he := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
  apply a.exp_primitive.ne_one a.denom
  rw [two_mul,Complex.exp_add]
  nth_rw 1 [he]
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

/-- The column formulas use only p, s and t of the finite-chain
model. The other fields are fixed here so they do not enter the
public hypotheses. -/
def model : Resonance.Model where
  per := true
  L := 0
  N := 0
  p := a.p
  s := a.s
  t := a.t
  b := 0
  d := 0
  w := 1
  hs := lt_trans Nat.zero_lt_one a.denom
  hp := a.st
  hn := a.nonzero
  hw := by simp

def branch (z : ℝ) (n : ℕ) : Branch (Q.hyperbolic a.t) z n :=
  thermal (Physical.sinh a.t) a.nonzero z n

def coefficients (z : ℝ) (n : ℕ) :=
  matrixCoefficients (Physical.sinh a.t) a.nonzero z n

theorem closure (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ v, 1 ≤ v → v < a.s → ∀ y,
      (a.branch z n).q (a.s+v) y b = (a.branch z n).q (a.s-v) y b +
        2*(-1:ℂ)^(a.p*n)*cosh ((a.s:ℂ)*z/2) * (a.branch z n).q v (y+a.s*a.η) b := by
  have he := QTM_closure a.model a.coprime z n
  rw [a.model.eta_zero] at he
  exact he

theorem mixed_closure (z : ℝ) {v n : ℕ} (hv : 1 ≤ v) (hvs : v < a.s)
    (y : ℂ) (S : Finset (Fin n)) :
    (a.coefficients z n).q (a.s+v) y S = (a.coefficients z n).q (a.s-v) y S +
      2*(-1:ℂ)^(a.p*n)*cosh ((a.s:ℂ)*z/2) * (a.coefficients z n).q v (y+a.s*a.η) S := by
  have he := QTM_coeff a.model a.coprime z hv hvs y S
  rw [a.model.eta_zero] at he
  exact he

theorem sector (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ x, numberDown x ≠ n → (a.branch z n).w b x = 0 :=
  QTM_sector a.model z n

theorem eigen (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ (m : ℕ) (y : ℂ),
      column (Q.hyperbolic a.t) z (ColumnTrace.shift (Q.hyperbolic a.t) b) (pairs n)
        m y ((a.branch z n).w b) =
        (a.branch z n).q (m+1) y b • (a.branch z n).w b :=
  QTM_eigen a.model z n

end Angle

#print axioms XXZ.StringsIX.QtmClose.Angle.nonzero
#print axioms XXZ.StringsIX.QtmClose.Angle.closure
#print axioms XXZ.StringsIX.QtmClose.Angle.mixed_closure
#print axioms XXZ.StringsIX.QtmClose.Angle.sector
#print axioms XXZ.StringsIX.QtmClose.Angle.eigen
end XXZ.StringsIX.QtmClose
end
