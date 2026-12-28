import XXZ.Paper93BMChain
import XXZ.Paper93BMSwap

/-! The two determinants in (branch-lead) in the order in the paper. -/
noncomputable section
open Polynomial Filter Module
open scoped Topology
namespace XXZ.Paper93B.String
open Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step61.Orbit Step61.Site Step61.Chart.Jac
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {w : Normal n m k 0}
    {x : Param n m k 0} {a : ℂ → Param n m k 0}
set_option maxHeartbeats 1100000
open Step33 Step34 Centre Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

def reorder (q : Shape) := front (show 2*q.k+q.M ≤ 2*q.n by
  have h := q.count
  omega)

def groupMatrix (q : Shape) (x : Limit.Point q.n) :=
  (LinearMap.toMatrix' (q.dΦ x).toLinearMap).submatrix id (reorder q).symm

theorem groupMatrix_det (q : Shape) (x : Limit.Point q.n) :
    (groupMatrix q x).det = LinearMap.det (q.dΦ x).toLinearMap := by
  rw [groupMatrix,Matrix.det_permute',Equiv.Perm.sign_symm,reorder,sign_front]
  simp [LinearMap.det_toMatrix']

theorem factors_ne (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d) (hps : q.d < q.m)
    (x : Limit.Point q.n) (hx : q.Φ x = 0) (u : polynomialFibre q.k (q.F x)) :
    (groupMatrix q x).det ≠ 0 ∧ (coefficientJacobian u.val.1 u.val.2 q.k).det ≠ 0 := by
  obtain ⟨_,hi,hf,_,_,hreg,_⟩ := group_properties q hn hp hps x hx
  constructor
  · rw [groupMatrix_det]
    exact fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr hi.1)
  obtain ⟨z,rfl⟩ := (fibreEquiv hf).surjective u
  change (coefficientJacobian (first z.val) (second ordinary z.val) q.k).det ≠ 0
  rw [← auxiliary_matrix,LinearMap.det_toMatrix']
  exact fun h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr (hreg.2 z).1.1)

theorem encoded_member (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d) (hps : q.d < q.m)
    (x : Limit.Point q.n) (hx : q.Φ x = 0)
    {w : Normal q.n q.m q.k 0} {u : Param q.n q.m q.k 0}
    (ho : output w q.d (q.η,u) = baseOffset q.n) (hr : Chart.monic u.1 = q.R x)
    {V : ℂ[X]} (hv : V.degree < q.m) (hc : Corrects q.m q.d V) :
    encodeInput w q.d V u = x := by
  obtain ⟨hz,hR,_⟩ := HR.encoded_zero q.hm q.hd q.hk ho hv hc
  exact (Specialize.unique_aux (n:=q.n) (m:=q.m) (k:=q.k) (d:=q.d)
    (group_properties q hn hp hps x hx).2.1.1 (hR.trans hr).symm (hx.trans hz.symm)).symm

end XXZ.Paper93B.String
