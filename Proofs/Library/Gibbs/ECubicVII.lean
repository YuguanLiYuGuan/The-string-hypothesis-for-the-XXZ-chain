import AnnalsGibbs.ETaylorVII

/-! Quadratic term and analytic remainder in the open-chain expansion. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount
variable {η : ℂ}

theorem sh_first (η : ℂ) :
    HasDerivAt (dslope (sh η) 0) 0 0 := by
  let F := dslope (sh η) 0
  have h : HasDerivAt F (deriv F 0) 0 := ((sh_analytic η).dslope 0).differentiableAt.hasDerivAt
  have even : (fun t => F (-t)) = F := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    apply mul_left_cancel₀ ht
    have e (x : ℂ) : x * F x = sh η x := by
      simpa [F,sh] using sub_smul_dslope (sh η) 0 x
    simpa [sh] using (show (-t)*F (-t) = -(t * F t) by rw [e,e]; simp [sh])
  have hd := (show HasDerivAt F (deriv F 0) (-0) by simpa using h).comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).neg)
  change HasDerivAt (fun t => F (-t)) _ _ at hd
  rw [even] at hd
  have e := h.unique hd
  have key : deriv F 0 = 0 := by linear_combination e/2
  rw [key] at h
  exact h

theorem quadratic (hc : sinh η ≠ 0) (F : ℂ → PS L) (hf : AnalyticAt ℂ F 0)
    (h0 : F 0 = 1) (H : PS L) (hd : HasDerivAt F ((-2:ℂ) • H) 0) :
    ∃ R : ℂ → PS L, AnalyticAt ℂ R 0 ∧ ∀ t : ℂ, (-2*sh η t) • F t =
      (-2*t) • (1:PS L) + (4*t^2) • H + t^3 • R t := by
  let G (t : ℂ) := dslope (sh η) 0 t • F t
  have e : dslope (sh η) 0 0 = 1 := by rw [dslope_same,(sh_der hc).deriv]
  have h : HasDerivAt G ((-2:ℂ) • H) 0 := by
    simpa only [e,one_smul,zero_smul,add_zero] using! (sh_first η).smul hd
  have hg : AnalyticAt ℂ G 0 := ((sh_analytic η).dslope 0).smul hf
  let D := dslope G 0
  refine ⟨fun t => (-2:ℂ) • dslope D 0 t,(analyticAt_const (v:=(-2:ℂ))).smul ((hg.dslope 0).dslope 0),?_⟩
  intro t
  have eg : G 0 = 1 := by simp only [G,e,h0,one_smul]
  have ed : D 0 = (-2:ℂ) • H := by rw [show D = dslope G 0 from rfl,dslope_same,h.deriv]
  have a : G t = 1 + t • D t := by
    have aa := sub_smul_dslope G 0 t
    rw [sub_zero,eg] at aa
    rw [show D = dslope G 0 from rfl,aa,add_sub_cancel]
  have b : D t = (-2:ℂ) • H + t • dslope D 0 t := by
    have bb := sub_smul_dslope D 0 t
    rw [sub_zero,ed] at bb
    rw [bb,add_sub_cancel]
  have o : t * dslope (sh η) 0 t = sh η t := by
    simpa [sh] using sub_smul_dslope (sh η) 0 t
  rw [← o,← smul_smul,← smul_smul,show dslope (sh η) 0 t • F t = G t from rfl,a,b]
  module

#print axioms sh_first
#print axioms quadratic

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
