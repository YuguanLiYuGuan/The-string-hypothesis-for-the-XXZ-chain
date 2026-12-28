import XXZ.Paper93BJAll

/-! The two polynomials in (limit-pair) at the homogeneous target.
The sign in U is fixed by companion_half, before taking any derivative. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational


theorem first_separates (hr : CT.Realized A τ m d R f P) (hm : 2 ≤ m) :
    Function.Injective (fun i => A i (angle d m)) := by
  intro i j h
  have hz : 0 < (orbitLambda m d).natDegree := by
    rw [(lambda_lead (by omega : 0 < m) d).2]
    omega
  obtain ⟨hi,hi',hp,hp'⟩ := hr.1 i
  obtain ⟨hj,hj',hq,hq'⟩ := hr.1 j
  obtain ⟨he,he'⟩ := NoOrbit.unique hz hi' hj' hi hj hp.ne_zero hq.ne_zero
    (hp'.symm.trans (h.trans hq'))
  obtain ⟨a,ha⟩ := hr.2.2
  obtain ⟨⟨g,x⟩,rfl⟩ := a.index.surjective i
  obtain ⟨⟨g',y⟩,rfl⟩ := a.index.surjective j
  have hg : g=g' := Subtype.ext ((ha g x).symm.trans (he.trans (ha g' y)))
  subst g'
  rw [a.solution g x, a.solution g y] at he'
  have ht : a.fibre g x = a.fibre g y := by
    apply (fibreEquiv (a.monic g)).injective
    exact first_injective he'
  rw [(a.fibre g).injective ht]

def limitPair (m d : ℕ) (r p u : ℂ[X]) : ℂ[X] × ℂ[X] :=
  (r * p.comp (orbitLambda m d),
    Polynomial.C (-(-1:ℂ)^d) * r * u.comp (orbitLambda m d))

theorem line_values (ha : CT.Attached A B m d R f P) (hm : 2 ≤ m)
    (i : Word n) (v : polynomialFibre k (f i)) (hp : P i=v.val.1) :
    (A i (angle d m),B i (angle d m)) = limitPair m d (R i) v.val.1 v.val.2 := by
  obtain ⟨l,w,x,a,hx,_,_,hr,hf,hp'⟩ := ha i
  have he : l=k := by
    have hl := (auxiliary_first x.2.1).natDegree_eq
    rw [←hp',hp] at hl
    exact hl.symm.trans v.property.1.natDegree_eq
  subst l
  let u : polynomialFibre k (f i) :=
    ⟨(first x.2.1,second ordinary x.2.1),auxiliary_first _,auxiliary_second _,
     (auxiliary_centre _).symm.trans hf.symm⟩
  have huv : v=u := first_injective (hp.symm.trans hp')
  rw [huv,hx.first_eq,hx.second_eq,hr]
  apply Prod.ext
  · rfl
  change Chart.monic x.1 * (companion d x).comp (orbitLambda m d) =
    Polynomial.C (Nodes.sign d) * Chart.monic x.1 * (second ordinary x.2.1).comp (orbitLambda m d)
  rw [companion_half (by omega) hx.bound,Nodes.second_eq,Polynomial.mul_comp,C_comp]
  ring

theorem all_members (s : Shape) (hn : 1 ≤ s.n) (h₀ : 0 < s.d) (h₁ : s.d < s.m)
    {O : Mat s.n} {H : ℂ → FcMat s.n}
    {A B : Word s.n → ℂ → ℂ[X]} {τ : Word s.n → ℂ → ℂ → ℂ}
    {R f P : Word s.n → ℂ[X]} (h : Homogeneous s.n s.m s.d O H A B τ)
    (hr : CT.Realized A τ s.m s.d R f P) (ha : CT.Attached A B s.m s.d R f P)
    (x : Limit.Point s.n) (hx : s.Φ x=0)
    (v : polynomialFibre s.k (s.F x)) :
    ∃! j, (A j (angle s.d s.m), B j (angle s.d s.m)) =
      limitPair s.m s.d (s.R x) v.val.1 v.val.2 := by
  obtain ⟨b,_,hb⟩ := fixed_angle s.hm s.hd h₀ h₁
  obtain ⟨hf,_⟩ := (hb b le_rfl s rfl rfl hn x hx).2
  obtain ⟨u,rfl⟩ := (fibreEquiv hf).surjective v
  obtain ⟨j,hj,hf',hp⟩ := (group_lines s hn h₀ h₁ h hr ha x hx).2 u.val (fibre_equation hf u)
  let v : polynomialFibre s.k (f j) :=
    ⟨(first u.val, second ordinary u.val),auxiliary_first _,auxiliary_second _,
      (auxiliary_centre _).symm.trans ((fibre_equation hf u).trans hf'.symm)⟩
  have ht := line_values ha s.hm j v hp
  rw [hj] at ht
  refine ⟨j,ht,?_⟩
  intro l hl
  exact first_separates hr s.hm (congrArg Prod.fst (hl.trans ht.symm))

end XXZ.Paper93B.Centre
