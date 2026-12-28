import StringsIX.SelectChoice
import ProofLimitCompact
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! At a fixed real angle a limit of nearby homogeneous joint frames
belongs to an analytic choice, even with persistent degeneracies.
Only the projectors onto *different analytic eigenvalue germs* matter.
Use Selection.line_support and the identity theorem from Mathlib. -/
noncomputable section
namespace XXZ.Annals55.RegularLimit
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Complex Filter Metric Matrix WithLp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {t b d : ℝ} {per : Bool}
  {B : ℝ → Frame L M} {f : ℝ → Values L M}

def rotate (B : ℝ → Frame L M) (V : Frame L M) (t x : ℝ) : Frame L M :=
  V.map ((B t).repr.trans (B x).repr.symm)

theorem rotate_apply (V : Frame L M) (x : ℝ) (j : Sector L M) :
    rotate B V t x j = ∑ i, ⟪B t i,V j⟫_ℂ • B x i := by
  rw [rotate,OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
    ← OrthonormalBasis.sum_repr_symm]
  simp_rw [OrthonormalBasis.repr_apply_apply]

theorem rotate_here (V : Frame L M) : rotate B V t t = V := by
  apply DFunLike.ext
  intro j
  simp only [rotate_apply, OrthonormalBasis.sum_repr']

theorem rotate_analytic (V : Frame L M) (x : ℝ)
    (hb : ∀ i k, AnalyticAt ℝ (fun y => B y i k) x) (j k : Sector L M) :
    AnalyticAt ℝ (fun y => rotate B V t y j k) x := by
  simp only [rotate_apply,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hb i k)

theorem rotate_eigen (V : Frame L M) (x : ℝ) (j : Sector L M)
    {A : Matrix (Sector L M) (Sector L M) ℂ} {a : Sector L M → ℂ}
    (h : ∀ i, A *ᵥ (B x i).ofLp = a i • (B x i).ofLp)
    {w : ℂ} (hw : ∀ i, ⟪B t i,V j⟫_ℂ ≠ 0 → a i = w) :
    A *ᵥ (rotate B V t x j).ofLp = w • (rotate B V t x j).ofLp := by
  suffices he : A.toEuclideanLin (rotate B V t x j) = w • rotate B V t x j from
    congrArg (ofLp (p:=2)) he
  rw [rotate_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : ⟪B t i,V j⟫_ℂ = 0
  · simp [hn]
  have he : A.toEuclideanLin (B x i) = a i • B x i := ofLp_injective 2 (h i)
  rw [map_smul,he,hw i hn,smul_comm]

#print axioms rotate_eigen
#print axioms rotate_analytic
#print axioms rotate_here
end XXZ.Annals55.RegularLimit
end
