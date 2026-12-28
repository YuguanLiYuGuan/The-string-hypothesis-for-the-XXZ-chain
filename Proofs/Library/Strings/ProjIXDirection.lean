import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import StringsIX.ImpJets

/-! Direction of highest weight variation, followed by the specified
mixed coefficient in the temperature shifts. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open AnnalsGibbs.Distinct.ColumnTrace Jets Filter Finset
open scoped Topology
set_option maxHeartbeats 500000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [LinearOrder ι]
  {n : ℕ} {x : E}

def dirs (e : Fin n → E) (i : Fin (n+1)) : ℂ × E :=
  Fin.lastCases ((1:ℂ),(0:E)) (fun j => (0,e j)) i

def indices (S : Finset (Fin n)) := insert (Fin.last n) (S.map Fin.castSuccEmb)

def leading (F : ℂ × E → ℂ) (b : E) := deriv (fun y => F (y,b)) 0

theorem coeff (e : Fin n → E) (F : ℂ × E → ℂ)
    (ha : AnalyticAt ℂ F (0,x)) (S : Finset (Fin n)) :
    mixed e S (leading F) x = mixed (dirs e) (indices S) F (0,x) := by
  have hd (u : E) : HasFDerivAt (fun w => ((0:ℂ),w)) ((0 : E →L[ℂ] ℂ).prod
      (ContinuousLinearMap.id ℂ E)) u :=
    (hasFDerivAt_const (0:ℂ) u).prodMk (hasFDerivAt_id u)
  induction S using Finset.induction_on_min generalizing x with
  | empty =>
    simp only [indices,Finset.map_empty,Jets.empty]
    rw [insert_min _ (by simp : ∀ j ∈ (∅:Finset (Fin (n+1))), Fin.last n < j),
      Jets.empty,partialAt,dirs,Fin.lastCases_last,leading]
    have h : HasDerivAt (fun u : ℂ => (u,x)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℂ) h).deriv
  | insert i S hi ih =>
    have hh : ∀ j ∈ indices S, i.castSucc < j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact Fin.castSucc_lt_last i
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact Fin.castSucc_lt_castSucc_iff.mpr (hi k hk)
    have ht : mixed e S (leading F) =ᶠ[𝓝 x]
        mixed (dirs e) (indices S) F ∘ (fun t => (0,t)) := by
      filter_upwards [(hd x).continuousAt.tendsto.eventually ha.eventually_analyticAt] with y hy
      exact ih hy
    have hs : indices (insert i S) = insert i.castSucc (indices S) := by
      rw [indices,Finset.map_insert,Finset.insert_comm]
      rfl
    rw [insert_min _ hi,hs,insert_min _ hh,partialAt,partialAt,ht.fderiv_eq (𝕜:=ℂ),
      fderiv_comp x (Jets.analytic _ ha _).differentiableAt (hd _).differentiableAt,
      (hd _).fderiv,show dirs e i.castSucc = (0,e i) by simp [dirs]]
    rfl

#print axioms coeff
end XXZ.StringsIX.Projected
end
