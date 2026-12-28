import XXZ.Paper93BMFactor
import XXZ.Paper93BKComplete

/-! Evaluate the four determinants on every member at the homogeneous
base, including the empty centre. No coprimality hypothesis is supplied
by the caller. -/
noncomputable section
open Polynomial Matrix Equiv Finset
namespace XXZ.Paper93B.String
open Step60.Fusion Step61 Step61.Chart
variable {s n p k a b r N : ℕ} {R : ℂ[X]}
set_option maxHeartbeats 650000
open Centre Step65.Orbits.Rational Step65.Det.Isotropic

theorem homogeneous_ratio (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d)
    (hps : q.d < q.m) (x : Limit.Point q.n) (hx : q.Φ x = 0)
    (u : polynomialFibre q.k (q.F x)) :
    let P := u.val.1
    let S := u.val.2
    let b := q.k*q.m
    let c := (-1:ℂ)^(b*(q.M+1)) * ((-1:ℂ)^q.d)^b * (res P S)^(q.m-1)
    let v := changes q.n q.k q.m q.d (q.R x) P S
    v ≠ 0 ∧ c ≠ 0 ∧ (Lmat q.n q.k q.m q.d P S).det / v = c := by
  obtain ⟨_,_,_,_,_,_,_,hu⟩ := group_properties q hn hp hps x hx
  have hs : u.val.2.natDegree ≤ q.k := by
    by_cases h : u.val.2 = 0
    · simp [h]
    exact ((natDegree_lt_iff_degree_lt h).mpr u.property.2.1).le
  have hc := change_ratio q.pos q.hk (q.R_monic x) (q.R_degree x)
    u.property.1.monic u.property.1.natDegree_eq hs (hu u) q.d
  refine ⟨?_,hc.2,hc.1⟩
  intro he
  apply hc.2
  rw [← hc.1,he,div_zero]

end XXZ.Paper93B.String
