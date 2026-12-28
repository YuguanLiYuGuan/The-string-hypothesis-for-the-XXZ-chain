import ProofBond
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Order k derivatives use at most k distinct bond variables. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Filter Metric
open scoped Topology
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {R k l : ℕ} {U V S : Finset (Fin R)} {X : Product.Physical R}

theorem germ_comp {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (g : F →L[ℂ] E) (k : ℕ) (u : Fin k → F) :
    iteratedFDeriv ℂ k (f ∘ g) 0 u = iteratedFDeriv ℂ k f 0 (g ∘ u) := by
  have he : AnalyticAt ℂ f (g 0) := by rwa [map_zero]
  have hg := he.comp (g.analyticAt 0)
  obtain ⟨s,ho,hm,hd⟩ := (he.contDiffAt (n:=k)).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] at hd
  have hs : UniqueDiffOn ℂ (g ⁻¹' s) := (ho.preimage g.continuous).uniqueDiffOn
  have ht := g.iteratedFDerivWithin_comp_right hd ho.uniqueDiffOn hs hm le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs hg.contDiffAt hm,
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn he.contDiffAt hm, map_zero] at ht
  rw [ht]
  rfl

def restrictBonds (U : Finset (Fin R)) : (Fin R → ℂ) →L[ℂ] (Fin R → ℂ) :=
  ContinuousLinearMap.pi fun i => if i ∈ U then ContinuousLinearMap.proj i else 0

theorem mask (U : Finset (Fin R)) (w : Fin R → ℂ) (i : Fin R) :
    restrictBonds U w i = if i ∈ U then w i else 0 := by
  by_cases h : i ∈ U <;> simp [restrictBonds,h]

theorem sparse {f g : (Fin R → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ T : Finset (Fin R), T.card ≤ k →
       f ∘ restrictBonds T =ᶠ[𝓝 0] g ∘ restrictBonds T) (w : Fin R → ℂ) :
    iteratedDeriv k (fun x : ℂ => f (x • w)) 0 =
      iteratedDeriv k (fun x : ℂ => g (x • w)) 0 := by
  let p : ℂ →L[ℂ] (Fin R → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  change iteratedDeriv k (f ∘ p) 0 = iteratedDeriv k (g ∘ p) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    germ_comp hf,germ_comp hg]
  let a (i : Fin k) (j : Fin R) : Fin R → ℂ := Pi.single j (w j)
  have e : p ∘ (fun _ : Fin k => (1:ℂ)) = fun i => ∑ j, a i j := by
    funext i m
    simp [p,a,Finset.sum_apply,Pi.single_apply]
  rw [e]
  let A := (iteratedFDeriv ℂ k f 0).toMultilinearMap
  let B := (iteratedFDeriv ℂ k g 0).toMultilinearMap
  change A _ = B _
  rw [A.map_sum a,B.map_sum a]
  refine Finset.sum_congr rfl fun r _ => ?_
  let T := univ.image r
  let v (i : Fin k) := a i (r i)
  have ht : T.card ≤ k := card_image_le.trans (by simp)
  have hm : restrictBonds T ∘ v = v := by
    funext i j
    rw [Function.comp_apply,mask]
    by_cases h : j ∈ T
    · exact ite_eq_left h
    have hj : j ≠ r i := fun x => h (x ▸ mem_image_of_mem r (mem_univ i))
    simp [h,v,a,hj]
  have hd := congrArg (fun H : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin R → ℂ) ℂ => H v)
      ((he T ht).iteratedFDeriv (𝕜:=ℂ) k).eq_of_nhds
  change iteratedFDeriv ℂ k (f ∘ restrictBonds T) 0 v =
    iteratedFDeriv ℂ k (g ∘ restrictBonds T) 0 v at hd
  rw [germ_comp hf,germ_comp hg,hm] at hd
  exact hd

#print axioms sparse
end XXZ.StringsIX.FiniteDifference.Bonds
end
