import StringsIX.HighestIXGerm
import StringsIX.ProjIXMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Matrix realization of the highest weight column and its normalized
restriction at the unshifted configuration of all physical pairs. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Reduction
open scoped Matrix.Norms.Operator

def linear (z : ℝ) (p : Param n) : Vec c n →ₗ[ℂ] Vec c n where
  toFun := joint c z p
  map_add' := fun a b => by simpa using affine c z n p a b 1
  map_smul' := by
    intro r w
    have h0 : joint c z p 0 = 0 := by
      have h := affine c z n p 0 0 1
      simpa using h
    change joint c z p (r • w) = r • joint c z p w
    simpa [h0] using affine c z n p 0 w r

def columnM (z : ℝ) (p : Param n) := LinearMap.toMatrix' (linear c z p)

theorem column_vec (z : ℝ) (p : Param n) (q : Vec c n) :
    columnM c z p *ᵥ q = joint c z p q :=
  LinearMap.toMatrix'_mulVec _ _

theorem column_entry (z : ℝ) (i j : Space c n) :
    AnalyticAt ℂ (fun p : Param n => columnM c z p i j) 0 := by
  have h := analytic c z (Pi.single j 1)
  exact (analyticAt_pi_iff.mp (h.comp (x:=(0:Param n))
    (f:=fun p => (p,Pi.single j 1)) (analyticAt_id.prod analyticAt_const))) i

def projector (n : ℕ) : Matrix (Space c n) (Space c n) ℂ :=
  Matrix.diagonal fun i => if i.1 = c.topHeight then 1 else 0

theorem keeps (n : ℕ) : projector c n *ᵥ ref c n = ref c n := by
  funext i
  by_cases h : i.1 = c.topHeight <;> simp [projector,Matrix.mulVec_diagonal,ref,h]

variable {c} {z : ℝ}

def Branch.scaled (v : Branch c z n) (p : Param n) :=
  (v.value p)⁻¹ • columnM c z p

theorem Branch.base (v : Branch c z n) :
    v.value 0 = c.extraEntry z c.topHeight := by rw [v.value_zero,c.extraEntry_top]

theorem Branch.scale_vec (v : Branch c z n) (p : Param n) (w : Vec c n) :
    v.scaled p *ᵥ w = (v.value p)⁻¹ • joint c z p w := by
  rw [scaled,smul_mulVec,column_vec]

theorem Branch.scale_fix (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, v.scaled p *ᵥ v.line p = v.line p := by
  filter_upwards [v.selected] with p hp
  rw [v.scale_vec,hp.eigen]
  exact inv_smul_smul₀ hp.nonzero _

theorem Branch.scale_analytic (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun u => v.scaled u i j) p := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h : v.value 0 ≠ 0 := by rw [v.base]; exact lambda_ne c z
  exact ((v.value_analytic.inv h).mul (column_entry c z i j)).eventually_analyticAt

#print axioms column_vec
#print axioms column_entry
#print axioms keeps
#print axioms Branch.scale_vec
#print axioms Branch.scale_fix
#print axioms Branch.scale_analytic
end XXZ.StringsIX.Highest
end
