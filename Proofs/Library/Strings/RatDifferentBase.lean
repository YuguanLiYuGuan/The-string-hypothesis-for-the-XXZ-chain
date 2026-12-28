import StringsIX.RatDifferentFirst
import StringsIX.RatDifferentRelations

/-! The row u = v = 1 has δ = x - 3η. Shift by 2η so the
two nonzero-dimensional minors in the descent are evaluated at x - η. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {z : ℂ} {J : Impurity W.η} {scale : ℂ}

def firstShape (hn : scale ≠ 0) : Shape := ⟨1,1,by decide,by decide,0,scale,hn⟩

theorem clean_shift {i : ℤ} (h : clean W (i-1) z) :
    clean W i (z + -(2*W.η)) := by
  rw [clean,show -(z + -(2*W.η))-2*i*W.η = -z-2*((i-1:ℤ):ℂ)*W.η by push_cast;ring]
  exact h

theorem first_regular (hn : scale ≠ 0) (h : FirstRegular W z) :
    (firstShape hn).regular W (z + -(2*W.η)) := by
  change clean W 0 _ ∧ clean W 1 _ ∧ clean W 2 _ ∧ clean W 3 _
  exact ⟨clean_shift h.1,clean_shift h.2.1,clean_shift h.2.2.1,clean_shift h.2.2.2⟩

theorem first_formula (hn : scale ≠ 0) {T : ℝ → ℝ} (he : (firstShape hn).Realizes J T)
    {x : ℝ} (hz : z = (x:ℂ)-W.η) (h : FirstRegular W z) :
    cross (J.F 0 1 z) (J.Fb 0 1 z) (J.F 1 2 z) (J.Fb 1 2 z)
      (J.F (-1) 2 z) (J.Fb (-1) 2 z) (J.F (-1) 0 z) (J.Fb (-1) 0 z) =
        scale * T x * (J.F 0 1 z * J.F 1 2 z * (J.F (-1) 2 z * J.F (-1) 0 z)) := by
  have hh : (x:ℂ)+(firstShape hn).center W.η = z + -(2*W.η) := by
    rw [hz,Shape.center]
    change (x:ℂ)+(I*((0:ℝ):ℂ)-(3:ℕ)*W.η) = _
    push_cast
    ring
  have hx := he x (by rw [hh];exact first_regular hn h)
  rw [hh] at hx
  change cross (J.F 1 2 _) (J.Fb 1 2 _) (J.F 2 3 _) (J.Fb 2 3 _)
    (J.F 0 3 _) (J.Fb 0 3 _) (J.F 0 1 _) (J.Fb 0 1 _) / scale =
      T x * (J.F 1 2 _ * J.F 2 3 _ * (J.F 0 3 _ * J.F 0 1 _)) at hx
  have hx' := (div_eq_iff hn).mp hx
  norm_num [F,Fb,minor_shift] at hx'
  rw [show scale * (T x:ℂ) * (J.F 0 1 z * J.F 1 2 z *
    (J.F (-1) 2 z * J.F (-1) 0 z)) = ((T x:ℂ) * (J.F 0 1 z * J.F 1 2 z *
    (J.F (-1) 2 z * J.F (-1) 0 z))) * scale by ring]
  exact hx'

namespace Source
variable {P : Source W t}

theorem Identities.one_log (h : P.Identities) (hw : Separated W 0) (hh : FirstRegular W z) :
    (P.impurity hw).F 0 1 z ≠ 0 ∧ (P.impurity hw).F (-1) 0 z ≠ 0 ∧
    (P.impurity hw).Fb 0 1 z / (P.impurity hw).F 0 1 z = Distinct.plus W z ∧
    (P.impurity hw).Fb (-1) 0 z / (P.impurity hw).F (-1) 0 z = Distinct.minus W z := by
  have h₁ := h.plus hh.2.1 hh.2.2.1
  have h₂ := h.minus hh.1 hh.2.1
  have hd₁ := (P.pair_deriv (show (0:ℤ) ≤ 1 by decide) hh.2.1 hh.2.2.1).unique
    ((real_exp_deriv (Distinct.plus W z) t).congr_of_eventuallyEq h₁)
  have hd₂ := (P.pair_deriv (show (-1:ℤ) ≤ 0 by decide) hh.1 hh.2.1).unique
    ((real_exp_deriv (Distinct.minus W z) t).congr_of_eventuallyEq h₂)
  simp only [impurity,F,Fb,h₁.self_of_nhds,h₂.self_of_nhds,hd₁,hd₂,
    true_and,mul_div_cancel_left₀ _ (exp_ne_zero _)]
  exact ⟨exp_ne_zero _,exp_ne_zero _,trivial⟩

theorem Identities.first (h : P.Identities) (hw : Separated W 0)
    (hn : scale ≠ 0) {T : ℝ → ℝ} (ht : ∀ x, 0 < T x)
    (he : (firstShape hn).Realizes (P.impurity hw) T) :
    Nonempty ((P.impurity hw).FirstRow (Distinct.plus W) (Distinct.minus W)
      (difference_meromorphic W)) := by
  apply first_of_positive (P.endpoints hw) hw.nonzero hn ht
  intro x z hh hL hR
  obtain ⟨hu,hv,hp,hm⟩ := h.one_log hw hh
  have hx := first_formula hn he (x:=x) (z:=z) rfl hh
  rw [cross_div _ _ _ _ _ _ _ _ hu hR hL hv, hp, hm] at hx
  have hq := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hu hR) (mul_ne_zero hL hv)) hx
  linear_combination hq

end Source

#print axioms XXZ.AnnalsGibbs.Distinct.first_regular
#print axioms XXZ.AnnalsGibbs.Distinct.first_formula
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.one_log
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.first
end XXZ.AnnalsGibbs.Distinct
end
