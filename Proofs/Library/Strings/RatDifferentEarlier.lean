import StringsIX.RatDifferentShape
import StringsIX.RatDifferentPhase

/-! With d increasing, the four endpoint factors for the earlier row
are regular at δ = 0 in the later row's coordinate. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Shape
open Impurity
variable {W : Q.Weights} {s q : Shape}

theorem earlier (h : Separated W (s.phase-q.phase)) (hd : q.d < s.d) :
    q.regular W (q.center W.η - s.center W.η) := by
  have hk (k : ℕ) : clean W k (q.center W.η - s.center W.η) := by
    have he := h ((q.d:ℤ)-s.d-2*k) (by omega)
    rw [clean,center,center]
    push_cast at he ⊢
    rw [show -((I*(q.phase:ℂ)-q.d*W.η) - (I*(s.phase:ℂ)-s.d*W.η)) - 2*k*W.η =
      (q.d-s.d-2*k:ℂ)*W.η + I*(s.phase-q.phase:ℂ) by ring]
    exact he
  exact ⟨hk 0,hk q.v,hk q.D,hk q.d⟩

theorem earlier_sinh {t : ℝ} (ht : Irrational (t / Real.pi))
    (hs : ∃ m : ℤ, s.phase = m*Real.pi) (hq : ∃ n : ℤ, q.phase = n*Real.pi) (hd : q.d < s.d) :
    q.regular (Q.hyperbolic t) (q.center (Q.hyperbolic t).η - s.center (Q.hyperbolic t).η) := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := hq
  apply earlier _ hd
  rw [hm,hn,← sub_mul,← Int.cast_sub]
  exact separated_sinh ht _

theorem earlier_zero (hw : Separated W 0) (hs : s.phase = 0) (hq : q.phase = 0)
    (hd : q.d < s.d) : q.regular W (q.center W.η - s.center W.η) := by
  apply earlier _ hd
  simpa [hs,hq] using hw

end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.Shape.earlier
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.earlier_sinh
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.earlier_zero
end XXZ.AnnalsGibbs.Distinct
end
