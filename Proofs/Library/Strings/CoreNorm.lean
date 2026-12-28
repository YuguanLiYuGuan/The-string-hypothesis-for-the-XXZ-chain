import StringsIX.CoreJoin
import StringsIX.CoreBounds

/-! Weighted Hilbert--Schmidt seminorms. Use mathlib's Euclidean
triangle inequality on the vector of all physical entries. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


theorem norm_gibbs {H : Product.State} (h : IsSelfAdjoint (H n)) (A : Physical n) :
    freeNorm (Gibbs.root H) A ≤ ‖A‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
  rw [weighted_trace,root_eq _ h,sq]
  exact (Complex.re_le_norm _).trans (norm_state_pair h A A)

theorem Control.of_norm {A : Physical n} {b w Δ : ℝ} (h : ‖A‖ ≤ B) :
    Control (rootAt b w Δ) A B B := by
  refine ⟨h,(norm_gibbs (free_self _ _ _ _) A).trans h,
    (norm_gibbs (free_self _ _ _ _) Aᴴ).trans ?_⟩
  rwa [Matrix.l2_opNorm_conjTranspose]

theorem Control.mono {A : Physical n} {B' C' : ℝ} (h : Control S A B C)
    (hb : B ≤ B') (hc : C ≤ C') : Control S A B' C' :=
  ⟨h.op.trans hb,h.forward.trans hc,h.backward.trans hc⟩

def entries (S : Product.State) (A : Physical n) : EuclideanSpace ℂ (Bits n × Bits n) :=
  WithLp.toLp 2 (fun i => (A * S n) i.1 i.2)

theorem free_eq (A : Physical n) : freeNorm S A = ‖entries S A‖ := by
  rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  rfl

theorem triangle (A Y : Physical n) :
    freeNorm S (A+Y) ≤ freeNorm S A + freeNorm S Y := by
  have he : entries S (A+Y) = entries S A + entries S Y := by
    ext p
    simp [entries,add_mul]
  rw [free_eq,free_eq,free_eq,he]
  exact norm_add_le _ _

theorem Control.add {A Y : Physical n} {B' C' : ℝ} (hA : Control S A B C)
    (hY : Control S Y B' C') : Control S (A+Y) (B+B') (C+C') := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hA.op hY.op),
    (triangle _ _).trans (add_le_add hA.forward hY.forward),?_⟩
  rw [Matrix.conjTranspose_add]
  exact (triangle _ _).trans (add_le_add hA.backward hY.backward)

theorem Control.zero (h : 0 ≤ B) (k : 0 ≤ C) : Control S (0 : Physical n) B C := by
  constructor <;> simp [freeNorm,weighted,square,h,k]

#print axioms norm_gibbs
#print axioms Control.add
end XXZ.StringsIX.Resonance.Model
end
