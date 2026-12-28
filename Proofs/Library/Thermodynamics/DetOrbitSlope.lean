import XXZ.PhaseFourDetInterior
import XXZ.PhaseThreeChartExpand

/-! Step 65 orbit §2 (3). Subtract the determinant evaluated with
the two centre polynomials but the same moving arguments. Then the
argument derivatives cancel in the first variation. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {A B : ℂ → ℂ[X]} {U V : ℂ[X]} {α : ℂ} {p q : ℂ → ℂ}

theorem varying_value (ha : Family A α) (hu : PolySlope A α U) (hp : AnalyticAt ℂ p α) :
    HasDerivAt (fun z => (A z).eval (p z) - (A α).eval (p z)) (U.eval (p α)) α := by
  obtain ⟨N,hN⟩ := ha.bounded
  have hd := hu.bound (n:=N) (Eventually.of_forall hN)
  simp only [fun z => eval_eq_sum_range' (Nat.lt_succ_of_le (hN z)),
    eval_eq_sum_range' (Nat.lt_succ_of_le hd),←sum_sub_distrib,←sub_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have he := ((hu.coeff i).sub_const ((A α).coeff i)).mul
    ((hp.pow i).differentiableAt.hasDerivAt)
  simpa only [sub_self,zero_mul,add_zero,Pi.pow_apply] using! he

theorem varying_product (ha : Family A α) (hb : Family B α)
    (hu : PolySlope A α U) (hv : PolySlope B α V)
    (hp : AnalyticAt ℂ p α) (hq : AnalyticAt ℂ q α) :
    HasDerivAt (fun z => (B z).eval (p z)*(A z).eval (q z) -
      (B α).eval (p z)*(A α).eval (q z))
      (V.eval (p α)*(A α).eval (q α)+(B α).eval (p α)*U.eval (q α)) α := by
  have h₁ := (varying_value hb hv hp).mul (ha.value hq).differentiableAt.hasDerivAt
  have h₂ := (((B α).hasDerivAt (p α)).comp α hp.differentiableAt.hasDerivAt).mul
    (varying_value ha hu hq)
  have he := h₁.add h₂
  simp only [sub_self,zero_mul,mul_zero,add_zero,zero_add,Function.comp_apply] at he
  apply he.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply]
  ring

theorem varying_det (ha : Family A α) (hb : Family B α)
    (hu : PolySlope A α U) (hv : PolySlope B α V) (v : ℂ) :
    HasDerivAt (fun z => (1+s v)*(detShift z (B z) (A z) v - detShift z (B α) (A α) v))
      ((s (v+α/2)-s (v-α/2))*(linearW α (B α) (A α) U V).eval (s v)) α := by
  have h₁ : AnalyticAt ℂ (fun z => s (v+z/2)) α := by unfold s;fun_prop
  have h₂ : AnalyticAt ℂ (fun z => s (v-z/2)) α := by unfold s;fun_prop
  have he := ((varying_product ha hb hu hv h₁ h₂).sub
    (varying_product ha hb hu hv h₂ h₁)).const_mul (1+s v)
  rw [linearW,eval_add,mul_add,W_eval,W_eval]
  convert he using 1
  · funext z
    simp only [detShift,Pi.sub_apply]
    ring
  ring

end XXZ.Step65.Orbits.Annulus
