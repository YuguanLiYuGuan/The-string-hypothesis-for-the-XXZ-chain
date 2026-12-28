import XXZ.PhaseFourSiteXXXPositive
import XXZ.PhaseFourDetShiftStrong

/-! Step 65, the positive endpoint counted on the actual physical
columns of the homogeneous chain. -/
noncomputable section
namespace XXZ.Step61.Site.XXX
open Step65.Det Step65.Det.Isotropic.Rational

theorem positive (n : ℕ) : AtPositive n := by
  apply positive_of_branches n
  intro m hm x hx hs
  obtain ⟨w,u,p,V,R,hb,hu,hc,hj,_,ha,_⟩ := strong hm x hx hs
  exact ⟨w,u,p,V,R,hb,hu,hc,hj,ha⟩

end XXZ.Step61.Site.XXX

end
