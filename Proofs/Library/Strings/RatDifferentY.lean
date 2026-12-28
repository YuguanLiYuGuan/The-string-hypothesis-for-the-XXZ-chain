import StringsIX.RatDifferentSource
import StringsIX.RatDifferentShape

/-! Cross-multiply the two sides of the exponential row identity
before differentiating in b. The four Z factors at ξ, ξ ± Dη
then give the same row in the centered coordinate δ = ξ - dη. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {W : Q.Weights} {t : ℝ}

theorem row_deriv {M N X Y L : ℝ → ℂ} {m n x y l : ℂ}
    (hm : HasDerivAt M m t) (hn : HasDerivAt N n t) (hx : HasDerivAt X x t)
    (hy : HasDerivAt Y y t) (hl : HasDerivAt L l t)
    (he : ∀ᶠ u in 𝓝 t, M u * X u = exp (L u) * (N u * Y u)) :
    cross (M t) m (N t) n (X t) x (Y t) y = l * (M t*N t*(X t*Y t)) := by
  have hd := (hm.fun_mul hx).unique
    ((hl.cexp.fun_mul (hn.fun_mul hy)).congr_of_eventuallyEq he)
  rw [cross_eq,hd,show M t*N t*(X t*Y t) = M t*X t*(N t*Y t) by ring,he.self_of_nhds]
  ring

namespace Shape
open Impurity
variable (s : Shape) (P : Source W t)

def xi (x : ℝ) : ℂ := x+I*s.phase

def Equation (T : ℝ → ℝ) :=
  ∀ x : ℝ, s.regular W ((x:ℂ)+s.center W.η) → ∃ L : ℝ → ℂ,
    HasDerivAt L (s.scale * T x) t ∧ ∀ᶠ u in 𝓝 t,
    P.Z u s.u (s.xi x) * P.Z u s.d (s.xi x) =
      exp (L u) * (P.Z u s.v (s.xi x + s.D*W.η) * P.Z u s.v (s.xi x - s.D*W.η))

theorem coordinates (Z : ℕ → ℂ → ℂ) (η : ℂ) (x : ℝ) :
    let z := (x:ℂ) + s.center η
    minor Z η s.v s.D z = Z s.u (s.xi x) ∧
    minor Z η s.D s.d z = Z s.v (s.xi x+s.D*η) ∧
    minor Z η 0 s.d z = Z s.d (s.xi x) ∧
    minor Z η 0 s.v z = Z s.v (s.xi x-s.D*η) := by
  have h₁ : ((s.D:ℤ)-s.v).toNat = s.u := by unfold D;omega
  have h₂ : ((s.d:ℤ)-s.D).toNat = s.v := by unfold d;omega
  simp only [minor,h₁,h₂,sub_zero,Int.toNat_natCast,center,xi]
  unfold d
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> ring

variable {s P} {T : ℝ → ℝ}

theorem Equation.realizes (he : s.Equation P T) (hw : Separated W 0) :
    s.Realizes (P.impurity hw) T := by
  intro x hr
  obtain ⟨L,hl,hL⟩ := he x hr
  have h₁ := P.deriv _ _ (good_pair (show (s.v:ℤ) ≤ s.D by exact_mod_cast s.v_lt.le) hr.2.1 hr.2.2.1)
  have h₂ := P.deriv _ _ (good_pair (show (s.D:ℤ) ≤ s.d by exact_mod_cast s.D_lt.le) hr.2.2.1 hr.2.2.2)
  have h₃ := P.deriv _ _ (good_pair (show (0:ℤ) ≤ s.d by omega) hr.1 hr.2.2.2)
  have h₄ := P.deriv _ _ (good_pair (show (0:ℤ) ≤ s.v by omega) hr.1 hr.2.1)
  have hd := row_deriv (M:=fun u => minor (P.Z u) W.η s.v s.D ((x:ℂ)+s.center W.η))
    (N:=fun u => minor (P.Z u) W.η s.D s.d ((x:ℂ)+s.center W.η))
    (X:=fun u => minor (P.Z u) W.η 0 s.d ((x:ℂ)+s.center W.η))
    (Y:=fun u => minor (P.Z u) W.η 0 s.v ((x:ℂ)+s.center W.η)) h₁ h₂ h₃ h₄ hl (by
    filter_upwards [hL] with u hu
    obtain ⟨e₁,e₂,e₃,e₄⟩ := s.coordinates (P.Z u) W.η x
    rw [e₁,e₂,e₃,e₄]
    exact hu)
  rw [N,R,div_eq_iff s.hscale]
  simp only [Source.impurity,F,Fb]
  exact hd.trans (by simp only [minor];ring)

end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.row_deriv
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.coordinates
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.Equation.realizes
end XXZ.AnnalsGibbs.Distinct
end
