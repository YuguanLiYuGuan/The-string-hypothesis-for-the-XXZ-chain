import AFGBoundary
import Bridge.AxisSplitFused

/-! The boundary products are those of the finite open-chain transfer matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Finset
variable {s c v : ℂ → ℂ} {η : ℂ} {b g : ℝ}

open Inversion.Reorder.Fusion (RatEnds SineEnds)
open Q.Generic.ABA.Limit (s_zero c_zero)

theorem hyperbolic_boundary (e : Inversion.Reorder.Fusion.Ends) {v : ℂ}
    (hv : v.re ≠ 0) (m : ℕ) :
    boundary Complex.sinh Complex.cosh e.η e.plus e.minus m v = e.weight v 0 m := by
  funext k l
  have h (a : ℝ) (j : ℕ) : e.b a (e.u v j) ≠ 0 :=
    e.b_ne a (by rw [e.u_re]; exact hv)
  have hh := cancel (e.b e.minus) (e.b e.plus) (e.u v) m k l (h _) (h _)
    (Complex.sinh (2*v + m*e.η))
    (∏ r ∈ range (m+1), e.B (-e.u v r))
  simp only [Inversion.Reorder.Fusion.Ends.weight,Inversion.Reorder.Fusion.Ends.prefactor,Inversion.Reorder.Fusion.Ends.inner,Inversion.Reorder.Fusion.Ends.outer,Inversion.Reorder.Fusion.Ends.r,
    Nat.zero_add, Inversion.Reorder.Fusion.Ends.u_zero, range_zero, prod_empty, one_mul]
  exact hh.symm

theorem sine_boundary (e : SineEnds) {v : ℂ}
    (hv : Real.sin (2*v.im) ≠ 0) (m : ℕ) :
    boundary Complex.sinh Complex.cosh e.η e.plus e.minus m v = e.weight v 0 m := by
  funext k l
  have h (a : ℝ) (j : ℕ) : e.b a (e.u v j) ≠ 0 :=
    e.b_ne a (by rw [e.u_im]; exact hv)
  have hh := cancel (e.b e.minus) (e.b e.plus) (e.u v) m k l (h _) (h _)
    (Complex.sinh (2*v + m*e.η))
    (∏ r ∈ range (m+1), e.B (-e.u v r))
  simp only [SineEnds.weight,SineEnds.prefactor,SineEnds.inner,SineEnds.outer,SineEnds.r,
    Nat.zero_add, SineEnds.u_zero, range_zero, prod_empty, one_mul]
  exact hh.symm

theorem rational_boundary (e : RatEnds) {v : ℂ}
    (hv : v.re ≠ 0) (m : ℕ) :
    boundary id (fun _ => 1) Complex.I e.plus e.minus m v = e.weight v 0 m := by
  funext k l
  have h (a : ℝ) (j : ℕ) : e.bZ 0 a (e.u v j) ≠ 0 :=
    e.b_ne a (by rw [e.u_re]; exact hv)
  have hh := cancel (e.bZ 0 e.minus) (e.bZ 0 e.plus) (e.u v) m k l (h _) (h _)
    (2*v + m*Complex.I)
    (∏ r ∈ range (m+1), e.BZ 0 (-e.u v r))
  simp only [RatEnds.weight,RatEnds.weightZ,RatEnds.prefactorZ,RatEnds.innerZ,RatEnds.outerZ,RatEnds.rZ,
    Nat.zero_add, RatEnds.u_zero, range_zero, prod_empty, one_mul, s_zero, id_eq]
  simp only [RatEnds.bZ,RatEnds.BZ,s_zero,c_zero] at hh ⊢
  exact hh.symm

#print axioms hyperbolic_boundary
#print axioms sine_boundary
#print axioms rational_boundary
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
