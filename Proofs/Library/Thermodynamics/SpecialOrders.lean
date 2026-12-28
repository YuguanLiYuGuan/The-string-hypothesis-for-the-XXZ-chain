import XXZ.PhaseFourSpecialCount
import XXZ.PhaseFourSiteRank
import XXZ.PhaseFourDetFactorization

/-! Homogeneous level multiplicities from the chart obtained on the
actual columns. The total order is independent of the generic target. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem separation (g : Homogeneous n m d O H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i))
    {s : Word n → ℕ} {w : ∀ i, Normal n m (s i) 0}
    {x : ∀ i, Param n m (s i) 0} {a : ∀ i, ℂ → Param n m (s i) 0}
    (hx : ∀ i, Base d (A i (angle d m)) (B i (angle d m)) (w i) (x i))
    (ha : ∀ i, Lift d (A i) (B i) (w i) (x i) (a i)) :
    Function.Injective (fun i => coeffs (a i (angle d m))) := by
  have hc (i : Word n) : decode d (coeffs (a i (angle d m))) =
      (A i (angle d m), B i (angle d m)) := by
    rw [(hx i).first_eq,(hx i).second_eq,←(ha i).initial]
    rfl
  intro i j hj
  exact (g.injective hm hd hv) ((hc i).symm.trans ((congrArg (decode d) hj).trans (hc j)))

theorem degrees (g : Homogeneous n m d O H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i)) :
    ∃ (y : Limit.Point n) (_ : Counts m d y) (e : Word n ≃ Glue.Label m d 0 y)
      (R P V : Word n → ℂ[X]),
    (∀ i, Residual m d (A i (angle d m)) (R i)) ∧
    (∀ i, A i (angle d m) = R i * (P i).comp (orbitLambda m d)) ∧
    (∀ i, B i (angle d m) = R i * (V i).comp (orbitLambda m d)) ∧
    (∀ i, (P i).natDegree = (e i).1.val) ∧
    ∑ i, ((P i).natDegree:ℤ) = U n m := by
  have hreg (i : Word n) := (g.solution i).regularAt hm hd (hv i)
  unfold RegularAt at hreg
  choose s w x a hx ha hr using hreg
  obtain ⟨y,hy,e,he⟩ := labels hm hd (fun i => (hx i).bound) hr
    (fun i => (ha i).solved.self_of_nhds) (separation g hm hd hv hx ha)
  have he' (i : Word n) : (Auxiliary.first (x i).2.1).natDegree = (e i).1.val := by
    rw [(Nearby.first_monic _).2,he,tsub_zero]
  refine ⟨y,hy,e,fun i => Chart.monic (x i).1,fun i => Auxiliary.first (x i).2.1,
    fun i => companion d (x i),fun i => ⟨(monic_degree _).1,(hx i).noOrbit,
      _,(Nearby.first_monic _).1,(hx i).first_eq⟩,fun i => (hx i).first_eq,
      fun i => (hx i).second_eq,he',?_⟩
  let _ := hy.modelType 0
  simp_rw [he']
  exact (e.sum_comp (fun b => (b.1.val:ℤ))).trans (model_sum hy)

theorem interior (g : Homogeneous n m d O H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i)) :
    Step65.Det.AtInterior n m d := by
  obtain ⟨_,_,_,R,P,V,_,hq,ht,_,hs⟩ := degrees g hm hd hv
  exact ⟨O,H,A,B,τ,R,P,V,g,hq,ht,hv,hs⟩

end XXZ.Step61.Specialize

