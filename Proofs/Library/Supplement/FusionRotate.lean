import AFGWeights

/-! Rotate the open-chain transfer matrix with sine weights. At each
site, each passage contributes i. The remaining i is in the scalar
prefactor of the boundary matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Finset
variable {s c v : ℂ → ℂ} {η : ℂ} {b g : ℝ}

open Inversion.Reorder.Fusion
open Complex (I)

private theorem boundary_rotate (t b g : ℝ) (m : ℕ) (v : ℂ) (k l : Fin (m+1)) :
    boundary Complex.sin Complex.cos (t*I) b g m (v*I) k l =
      I * boundary Complex.sinh Complex.cosh t b g m v k l := by
  have hb (a : ℝ) (y : ℂ) : bEnd Complex.sin Complex.cos (t*I) a (y*I) =
      bEnd Complex.sinh Complex.cosh t a y := by
    rw [mul_comm (t:ℂ)]
    exact (SineEnds.mk t b g).boundary_mul_I a y
  have hB (y : ℂ) : BEnd Complex.sin Complex.cos (t*I) b g (y*I) =
      BEnd Complex.sinh Complex.cosh t b g y := Bridge.ends_sin t b g y
  have hu (a : ℕ) : v*I + a*(t*I) = (v + a*t)*I := by ring
  simp only [boundary,Kplus,Kminus,hu,← neg_mul,hb,hB,
    show 2*(v*I)+m*(t*I) = (2*v+m*t)*I by ring, Complex.sin_mul_I]
  ring

private theorem row_rotate (m L : ℕ) (t : ℝ) (v : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : Fin (m+1)) :
    rowF Complex.sin m (t*I) (v*I) σ i j = Complex.I^L • rowF Complex.sinh m t v σ i j := by
  ext a b
  rw [rowF,rowF,Matrix.of_apply,Matrix.smul_apply,Matrix.of_apply]
  have hh := Twisted.Trig.ordered_mul_I (t:ℂ) v (List.ofFn σ).reverse m
  rw [List.length_reverse,List.length_ofFn] at hh
  exact congrArg (fun A => A (i,a) (j,b)) hh

theorem open_rotate (t b g : ℝ) (m L : ℕ) (v : ℂ) :
    openF Complex.sin m (t*I) L (v*I) (boundary Complex.sin Complex.cos (t*I) b g m (v*I)) =
      Complex.I^(2*L+1) • openF Complex.sinh m t L v (boundary Complex.sinh Complex.cosh t b g m v) := by
  simp only [openF,Finset.smul_sum,boundary_rotate,row_rotate,smul_mul_smul_comm,smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ,two_mul,pow_add]
  congr 1
  ring

#print axioms open_rotate
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
