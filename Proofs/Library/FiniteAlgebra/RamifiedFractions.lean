import XXZ.PhaseThreeRamifiedCommon

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalRamifiedFractions. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Polynomial Filter Finset Set Topology
namespace XXZ.FusionPhysicalRamifiedFractions
open FusionPhysicalFrozenRows (Germ order layer)
open FusionPhysicalTerminalTelescope (Good)
variable {I T:Type*} [Fintype I] {l:Filter T} [NeBot l]

def layerPolynomial (f:I→ℤ) (b:I→ℂ) (e:ℤ):ℂ[X]:=
  ∏i,if f i<e then C (-(b i)) else if e<f i then X else X-C (b i)

theorem layer_eval (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):
    (layerPolynomial f b e).eval y=layer f b e y:=by
  classical
  simp only [layerPolynomial,layer,eval_prod]
  apply prod_congr rfl
  intro i _
  unfold FusionPhysicalFrozenRows.factor
  by_cases h:f i<e <;> by_cases k:e<f i <;> simp [h,k]

theorem no_root {f:I→ℤ} {b:I→ℂ} (nz:∀i,b i≠0) {e:ℤ} (off:∀i,f i≠e) {y:ℂ} (ny:y≠0):
    (layerPolynomial f b e).eval y≠0:=by
  rw [layer_eval,layer]
  apply prod_ne_zero_iff.mpr
  intro i _
  rcases lt_or_gt_of_ne (off i) with le|gt
  · simpa [FusionPhysicalFrozenRows.factor,le] using neg_ne_zero.mpr (nz i)
  · simpa [FusionPhysicalFrozenRows.factor,gt,not_lt.mpr gt.le] using ny

theorem occupied {f:I→ℤ} {b:I→ℂ} (i:I):
    (layerPolynomial f b (f i)).eval (b i)=0:=by
  rw [layer_eval,layer]
  exact prod_eq_zero (mem_univ i) (by simp [FusionPhysicalFrozenRows.factor])

/-- Clearing finitely many physical rational terms and interpolating the
actual numerator preserves the evaluation at a possible nonzero pole. -/
theorem compare {K:Type*} [Fintype K] [DecidableEq K] {S:Set ℂ} (hs:S.Infinite)
    {N D:T→K→ℂ[X]} {B:K→ℂ[X]} {d:ℕ} {scale:T→ℂ} {F G:ℂ[X]}
    (degree:∀ᶠ t in l,∀k,(N t k).natDegree≤d ∧ (D t k).natDegree≤d)
    (den:∀y∈S,∀k,Tendsto (fun t=>(D t k).eval y) l (𝓝 ((B k).eval y)))
    (safe:∀y∈S,∀k,(B k).eval y≠0) (other:∀y∈S,G.eval y≠0)
    (value:∀y∈S,Tendsto (fun t=>scale t*∑k,(N t k).eval y/(D t k).eval y) l (𝓝 (F.eval y/G.eval y))) :
    ∃H:ℂ[X],H*G=F*∏k,B k:=by
  classical
  let num (t:T):=C (scale t)*(∑k,N t k*(∏i∈univ.erase k,D t i))
  have deg:∀ᶠ t in l,(num t).natDegree≤d+Fintype.card K*d:=by
    filter_upwards [degree] with t ht
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sum_le_of_forall_le
    intro k _
    apply natDegree_mul_le_of_le (ht k).1
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑_i∈univ.erase k,d:=sum_le_sum (fun i _=>(ht i).2)
      _ ≤ _:=by simp only [sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ ((Finset.card_le_card (erase_subset ..)).trans_eq Finset.card_univ)
  have identity (t:T) (y:ℂ) (non:∀k,(D t k).eval y≠0):
      scale t*(∑k,(N t k).eval y/(D t k).eval y)*(∏k,(D t k).eval y)=(num t).eval y:=by
    simp only [num,eval_mul,eval_C,eval_finsetSum,eval_prod,mul_assoc,sum_mul]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [←mul_prod_erase _ _ (mem_univ k)]
    field_simp [non k]
  obtain ⟨H,eq⟩:=FusionFrozenPolynomialLimit.interpolate (l:=l) hs deg
    (F:=fun y=>F.eval y/G.eval y*∏k,(B k).eval y) (by
      intro y hy
      apply ((value y hy).mul (tendsto_finsetProd _ (fun k _=>den y hy k))).congr'
      filter_upwards [Filter.eventually_all.mpr (fun k=>(den y hy k).eventually_ne (safe y hy k))] with t ht
      exact identity t y ht)
  refine ⟨H,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply hs.mono
  intro y hy
  change (H*G).eval y=(F*∏k,B k).eval y
  simp only [eval_mul,eval_prod,eq y hy]
  field_simp [other y hy]

end XXZ.FusionPhysicalRamifiedFractions
