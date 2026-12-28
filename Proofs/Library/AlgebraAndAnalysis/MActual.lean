import XXZ.Paper93BMLead

/-! Specialize the limit to *every* centre preimage with no
regularity or realization input. This does not yet equate the chart
determinants to the ordered product J_f J_Φ of the paper. -/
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

def MemberLimit (q : Shape) (A B : Word q.n → ℂ → ℂ[X]) (e : ℂ → ℂ)
    (v : Word q.n → SiteVariables q.n → Values q.n 0) (x : Limit.Point q.n)
    (u : polynomialFibre q.k (q.F x)) (i : Word q.n) : Prop :=
  (A i q.η,B i q.η) = limitPair q.m q.d (q.R x) u.val.1 u.val.2 ∧
  ∃ (w : Normal q.n q.m q.k 0) (b : Param q.n q.m q.k 0)
      (a : ℂ → Param q.n q.m q.k 0) (c : ℂ),
    Base q.d (A i q.η) (B i q.η) w b ∧ Lift q.d (A i) (B i) w b a ∧
    Directions q.d w (a q.η) ∧ Chart.monic b.1 = q.R x ∧
    first b.2.1 = u.val.1 ∧ second ordinary b.2.1 = u.val.2 ∧
    c ≠ 0 ∧ Tendsto (scaledDet q.m q.k e (v i)) (𝓝[≠] (0:ℂ)) (𝓝 c) ∧
    ∀ l : Values q.n 0 ≃ₗ[ℂ] Param q.n q.m q.k 0, chartConstant l w q.d (a q.η) b = c

theorem homogeneous_leading (q : Shape) (hn : 1 ≤ q.n) (hp : 0 < q.d) (hps : q.d < q.m) :
    ∃ (O : Mat q.n) (H : ℂ → FcMat q.n) (A B : Word q.n → ℂ → ℂ[X])
      (τ : Word q.n → ℂ → ℂ → ℂ) (e : ℂ → ℂ)
      (v : Word q.n → SiteVariables q.n → Values q.n 0),
      Homogeneous q.n q.m q.d O H A B τ ∧
      e 0 = q.η ∧ AnalyticAt ℂ e 0 ∧ (∀ᶠ t in 𝓝 0, δ q.m (e t) = t) ∧
      (∀ i, JointLine q.n (A i) (B i) e (v i)) ∧ Exhaustive e v ∧
      (∃ P : Formula q.n, UnscaledRead P ∧ XXZ.Paper93B.H.Defined P ∧
        OrderedSpectrum P q.m e v ∧ SimpleLines P q.m e v) ∧
      ∀ x : Limit.Point q.n, q.Φ x = 0 → ∀ u : polynomialFibre q.k (q.F x),
        ∃! i, MemberLimit q A B e v x u i := by
  obtain ⟨O,H,A,B,τ,e,v,h,hi,_,he₀,he,her,_,hv,ha,⟨P,hP,hD⟩,_,hs⟩ :=
    homogeneous_case hn q.hm q.hd hp hps
  refine ⟨O,H,A,B,τ,e,v,h,he₀,he,her,hv,ha,⟨P,hP,hD,hs P hP hD⟩,?_⟩
  intro x hx u
  obtain ⟨i,w,b,a,hu,hb,hl,hd,hR,h₁,h₂⟩ := member_chart q hn hp hps h x hx u
  obtain ⟨l⟩ := chart_exists q.hm q.hk
  have ht := line_limit q.hm q.hd hb hl hd he₀ he her (hv i)
  exact ⟨i,⟨hu,w,b,a,_,hb,hl,hd,hR,h₁,h₂,(ht l).1,(ht l).2,
    fun l' => tendsto_nhds_unique (ht l').2 (ht l).2⟩,
    fun j hj => hi (congrArg Prod.fst (hj.1.trans hu.symm))⟩

end XXZ.Paper93B.String
