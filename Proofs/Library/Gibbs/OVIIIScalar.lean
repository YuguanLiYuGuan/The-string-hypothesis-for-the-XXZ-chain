import AnnalsGibbs.FuseVIIProduct

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

def ap (v : ℂ) (i k : ℕ) := e.b e.minus (e.u v (i+k))
def am (v : ℂ) (i k : ℕ) := e.b e.minus (-e.u v (i+k))
def cp (v : ℂ) (i k : ℕ) := e.b e.plus (e.u v (i+k))
def cm (v : ℂ) (i k : ℕ) := e.b e.plus (-e.u v (i+k))
def bb (v : ℂ) (i k : ℕ) := Zhou.b e.η (e.u v i) k

theorem nz (hv : v.re ≠ 0) (i k : ℕ) : e.ap v i k ≠ 0 ∧ e.am v i k ≠ 0 ∧
    e.cp v i k ≠ 0 ∧ e.cm v i k ≠ 0 ∧ e.bb v i k ≠ 0 :=
  ⟨e.b_ne _ (by rwa [e.u_re]), e.b_ne _ (by simp [e.u_re,hv]),
   e.b_ne _ (by rwa [e.u_re]), e.b_ne _ (by simp [e.u_re,hv]),
   Step61.Site.Fusion.sinh_off (by simp [e.u_re,η,hv])⟩

theorem b_plus (g : ℝ) (x y : ℂ) :
    sinh (x+y) * e.b g x + sinh (x-y) * e.b g (-x) =
      sinh (2*x) * e.b g y := by
  simp only [b,Q.boundary,show 2*x=x+x by ring,sinh_add,sinh_sub,sinh_neg,cosh_neg,div_eq_mul_inv]
  ring

theorem b_minus (g : ℝ) (x y z : ℂ) :
    sinh (x+z) * e.b g y - sinh z * e.b g (y-x) = sinh x * e.b g (y+z) := by
  simp only [b,Q.boundary,sinh_add,sinh_sub,cosh_sub,cosh_add,div_eq_mul_inv]
  ring

theorem b_switch (g : ℝ) (x y z : ℂ) :
    sinh (x+z) * e.b g (-y) - sinh z * e.b g (x-y) = sinh x * e.b g (-(y+z)) := by
  simp only [b,Q.boundary,sinh_neg,cosh_neg,sinh_add,sinh_sub,cosh_sub,cosh_add,div_eq_mul_inv]
  ring

#print axioms nz
#print axioms b_plus
#print axioms b_minus
#print axioms b_switch

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
