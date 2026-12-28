import StringsIX.ClusterIXBoundary
import StringsIX.ClusterIXRestriction
import StringsIX.ClusterIXPublished

/-! Unnormalized physical traces for zero, one and two insertions.
Only particle-preserving local matrices occur. Their transfer operators
depend on the local matrix and not on the exterior lengths. We derive
the physical ratios and the one-point bound at the actual bulk mean. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E} {r : Bool} {a : ℕ}

def tail (i : Fin (n-k)) := n - (i.val+k+1)
def gap (i : Fin (n-k)) (j : Fin (n-a)) := j.val - (i.val+k+1)

def tr (H : Product.State) (X : Physical n) :=
  Matrix.trace (NormedSpace.exp (H n) * X)

/-- The physical identities still needed from the representation by
records. The common prefactor includes the Perron power and the scalar
part of the field. No numerator divided by a partition function occurs
among the assumptions. -/
structure Representation (H : Product.State) (r : Bool) (F : Transfer E) (D : ℝ) where
  prefactor : ℕ → ℂ
  block : ∀ k, Physical (k+1) → E →L[ℂ] E
  bound : ∀ k (X : Physical (k+1)), Preserves X → ‖block k X‖ ≤ D^(k+2)*‖X‖
  partition : ∀ n : ℕ, 0 < n →
    (Gibbs.partition (H n) : ℂ) = prefactor n * factor F n
  one : ∀ (n k : ℕ) (i : Fin (n-k)) (X : Physical (k+1)), Preserves X →
    tr H (attach r i X) = prefactor n * single F i.val (tail i) (block k X)
  two : ∀ (n k a : ℕ) (i : Fin (n-k)) (j : Fin (n-a))
    (X : Physical (k+1)) (Y : Physical (a+1)), Preserves X → Preserves Y →
    i.val+k < j.val → tr H (attach r i X * attach r j Y) =
      prefactor n * double F i.val (gap i j) (tail j) (block k X) (block a Y)

theorem trace_ratio (X : Physical n) :
    mean (H n) X = tr H X / (Gibbs.partition (H n) : ℂ) := by
  rw [mean,state,normalized,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

namespace Representation
variable (A : Representation H r F D) (hH : ∀ n, IsSelfAdjoint (H n))
include A hH

theorem nonzero (hn : 0 < n) : A.prefactor n ≠ 0 ∧ factor F n ≠ 0 := by
  have ht := Complex.ofReal_ne_zero.mpr (partition_pos (hH n)).ne'
  rw [A.partition n hn] at ht
  exact mul_ne_zero_iff.mp ht

theorem cancel {X : Physical n} {x : ℂ} (hn : 0 < n)
    (he : tr H X = A.prefactor n * x) : mean (H n) X = x / factor F n := by
  rw [trace_ratio,A.partition n hn,he,mul_div_mul_left _ _ (A.nonzero hH hn).1]

theorem single_mean (i : Fin (n-k)) {X : Physical (k+1)} (hX : Preserves X) :
    mean (H n) (attach r i X) = single F i.val (tail i) (A.block k X) / factor F n :=
  A.cancel hH (by have := i.isLt;omega) (A.one n k i X hX)

theorem double_mean (i : Fin (n-k)) (j : Fin (n-a)) {X : Physical (k+1)}
    {Y : Physical (a+1)} (hX : Preserves X) (hY : Preserves Y) (hij : i.val+k < j.val) :
    mean (H n) (attach r i X * attach r j Y) =
      double F i.val (gap i j) (tail j) (A.block k X) (A.block a Y) / factor F n :=
  A.cancel hH (by omega) (A.two n k a i j X Y hX hY hij)

theorem boundary (h : Estimates F C γ) (hd : 0 ≤ D)
    (i : Fin (n-k)) {X : Physical (k+1)} (hX : Preserves X)
    (hp : m ≤ i.val) (hq : i.val+m < n-k) :
    ‖mean (H n) (attach r i X) - expectation F (A.block k X)‖ ≤
      base C D ^ (k+2) * ‖attach r i X‖ * Real.exp (-γ*m) := by
  have hc := h.nonneg
  have hq' : m ≤ tail i := by unfold tail;omega
  rw [attach_norm,A.single_mean hH i hX]
  refine (one_error h hp hq' (by omega : m ≤ n) (A.nonzero hH (by omega)).2 _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (A.bound _ _ hX) (show 0 ≤ oneCost C by
    unfold oneCost;positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (absorb_one hc hd (k+1)) (norm_nonneg _)

theorem one_point (h : Estimates F C γ) (hd : 0 ≤ D) {X : (k : ℕ) → Physical (k+1)}
    (hX : ∀ k, Preserves (X k)) :
    OnePoint H (translates r X) (fun k => expectation F (A.block k (X k))) (base C D) γ :=
  fun _ k _ i hp hq => A.boundary hH h hd i (hX k) hp hq

theorem bulk (h : Estimates F C γ) (hd : 0 ≤ D) {X : (k : ℕ) → Physical (k+1)}
    (hX : ∀ k, Preserves (X k)) :
    bulkMean H (translates r X) = fun k => expectation F (A.block k (X k)) :=
  bulk_unique h.pos (translates_inserted r X) (A.one_point hH h hd hX)

theorem one_bulk (h : Estimates F C γ) (hd : 0 ≤ D) {X : (k : ℕ) → Physical (k+1)}
    (hX : ∀ k, Preserves (X k)) :
    OnePoint H (translates r X) (bulkMean H (translates r X)) (base C D) γ := by
  rw [A.bulk hH h hd hX]
  exact A.one_point hH h hd hX

end Representation

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.trace_ratio
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.nonzero
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.cancel
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.single_mean
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.double_mean
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.boundary
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.one_point
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.one_bulk
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
