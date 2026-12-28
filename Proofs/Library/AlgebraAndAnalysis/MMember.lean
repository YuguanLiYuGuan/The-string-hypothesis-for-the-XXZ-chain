import XXZ.Paper93BMLimit
import XXZ.Paper93BMGroup
import XXZ.Paper93BLLocal

/-! At a specified homogeneous group and a specified centre preimage,
choose an actual line and identify the complex leading coefficient of
the original Jacobian as a nonzero quotient of chart determinants. -/
noncomputable section
open Polynomial Filter Module
open scoped Topology
namespace XXZ.Paper93B.String
open Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Chart Step61.Auxiliary
open Step61.Orbit Step61.Site Step61.Chart.Jac
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {w : Normal n m k 0}
    {x : Param n m k 0} {a : ℂ → Param n m k 0}
set_option maxHeartbeats 1100000
open Step33 Step34 Centre Step65.Orbits.Rational

theorem member_chart (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d)
    (hps : q.d < q.m) {O : Mat q.n} {H : ℂ → FcMat q.n}
    {A B : Word q.n → ℂ → ℂ[X]} {τ : Word q.n → ℂ → ℂ → ℂ}
    (h : Homogeneous q.n q.m q.d O H A B τ)
    (x : Limit.Point q.n) (hx : q.Φ x = 0) (u : polynomialFibre q.k (q.F x)) :
    ∃ (i : Word q.n) (w : Normal q.n q.m q.k 0) (b : Param q.n q.m q.k 0)
      (a : ℂ → Param q.n q.m q.k 0),
      (A i q.η,B i q.η) = limitPair q.m q.d (q.R x) u.val.1 u.val.2 ∧
      Base q.d (A i q.η) (B i q.η) w b ∧ Lift q.d (A i) (B i) w b a ∧
      Directions q.d w (a q.η) ∧ Chart.monic b.1 = q.R x ∧
      first b.2.1 = u.val.1 ∧ second ordinary b.2.1 = u.val.2 := by
  obtain ⟨R,f,P,hr,ha⟩ := CT.homogeneous_attached h hn q.hm q.hd
  obtain ⟨_,_,hf,_,_,_,_,_⟩ := group_properties q hn hp hps x hx
  obtain ⟨z,rfl⟩ := (fibreEquiv hf).surjective u
  obtain ⟨i,hR,hf',hP⟩ := (group_lines q hn hp hps h hr ha x hx).2 z.val
    (fibre_equation hf z)
  obtain ⟨l,w,b,a,hb,hl,hd,hR',hf'',hP'⟩ := ha i
  have he : l = q.k := by
    have h₁ := (auxiliary_first b.2.1).natDegree_eq
    rw [←hP',hP] at h₁
    exact h₁.symm.trans (auxiliary_first z.val).natDegree_eq
  subst l
  let v : polynomialFibre q.k (f i) :=
    ⟨(first z.val,second ordinary z.val),auxiliary_first _,auxiliary_second _,
      (auxiliary_centre _).symm.trans ((fibre_equation hf z).trans hf'.symm)⟩
  let t : polynomialFibre q.k (f i) :=
    ⟨(first b.2.1,second ordinary b.2.1),auxiliary_first _,auxiliary_second _,
      (auxiliary_centre _).symm.trans hf''.symm⟩
  have heq : t = v := first_injective (hP'.symm.trans hP)
  have heq' := line_values ha q.hm i v hP
  rw [hR] at heq'
  exact ⟨i,w,b,a,heq',hb,hl,hd,hR'.symm.trans hR,hP'.symm.trans hP,
    congrArg (fun y => y.val.2) heq⟩

end XXZ.Paper93B.String
