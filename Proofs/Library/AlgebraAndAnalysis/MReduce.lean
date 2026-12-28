import XXZ.Paper93BMJac

/-! Extract the ordered group Jacobian unconditionally. The remaining
factor compares two changes of coefficients on the very same member. -/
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

def printedLead (q : Shape) (x : Limit.Point q.n)
    (u : polynomialFibre q.k (q.F x)) : ℂ :=
  signResultant q.M q.k q.m q.d u.val.1 u.val.2 *
    (coefficientJacobian u.val.1 u.val.2 q.k).det * (groupMatrix q x).det

theorem printed_nonzero (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d) (hps : q.d < q.m)
    (x : Limit.Point q.n) (hx : q.Φ x = 0) (u : polynomialFibre q.k (q.F x)) :
    printedLead q x u ≠ 0 := by
  have hf := factors_ne q hn hp hps x hx u
  exact mul_ne_zero (mul_ne_zero (homogeneous_ratio q hn hp hps x hx u).2.1 hf.2) hf.1

def changeQuotient (q : Shape)
    (l : Values q.n 0 ≃ₗ[ℂ] Param q.n q.m q.k 0)
    (w : Normal q.n q.m q.k 0) (V : ℂ[X]) (y b : Param q.n q.m q.k 0) : ℂ :=
  encodeDet l w q.d V y / jac l (baseRaw w q.d) (q.η,b)

theorem member_factor (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d) (hps : q.d < q.m)
    (x : Limit.Point q.n) (hx : q.Φ x = 0)
    {A B : Word q.n → ℂ → ℂ[X]} {e : ℂ → ℂ}
    {v : Word q.n → SiteVariables q.n → Values q.n 0}
    {u : polynomialFibre q.k (q.F x)} {i : Word q.n}
    (h : MemberLimit q A B e v x u i) :
    ∃ (w : Normal q.n q.m q.k 0) (b : Param q.n q.m q.k 0)
        (a : ℂ → Param q.n q.m q.k 0) (r : ℂ),
      Base q.d (A i q.η) (B i q.η) w b ∧ Lift q.d (A i) (B i) w b a ∧
      Chart.monic b.1 = q.R x ∧ first b.2.1 = u.val.1 ∧ second ordinary b.2.1 = u.val.2 ∧
      r ≠ 0 ∧
      Tendsto (scaledDet q.m q.k e (v i)) (𝓝[≠] (0:ℂ)) (𝓝 (r * (groupMatrix q x).det)) ∧
      (∀ (V : ℂ[X]), V.degree < q.m → Corrects q.m q.d V →
        encodeInput w q.d V (a q.η) = x ∧
        ∀ l, changeQuotient q l w V (a q.η) b = r) := by
  obtain ⟨_,w,b,a,c,hb,ha,_,hr,hP,hS,hc,ht,he⟩ := h
  have hf := (factors_ne q hn hp hps x hx u).1
  refine ⟨w,b,a,c / (groupMatrix q x).det,hb,ha,hr,hP,hS,div_ne_zero hc hf,?_,?_⟩
  · rwa [div_mul_cancel₀ _ hf]
  intro V hv hv'
  have hR : Chart.monic (a q.η).1 = q.R x := by
    have h₀ := congrArg Prod.fst ha.initial
    exact (congrArg Chart.monic h₀).trans hr
  have hm := encoded_member q hn hp hps x hx ha.solved.self_of_nhds hR hv hv'
  refine ⟨hm,fun l => ?_⟩
  have hh := he l
  change jac ((baseEquiv q.n).symm.trans l) (output w q.d) (q.η,a q.η) /
    jac l (baseRaw w q.d) (q.η,b) = c at hh
  change encodeInput w q.d V (a q.η) = x at hm
  rw [numerator q w _ hv hv' l,hm,← groupMatrix_det] at hh
  rw [←hh, changeQuotient,mul_div_assoc,mul_div_cancel_left₀ _ hf]

theorem changes_exist (q : Shape) : (∃ V : ℂ[X], V.degree < q.m ∧ Corrects q.m q.d V) ∧
    Nonempty (Values q.n 0 ≃ₗ[ℂ] Param q.n q.m q.k 0) :=
  ⟨Chart.correction q.hm q.hd,chart_exists q.hm q.hk⟩

end XXZ.Paper93B.String
