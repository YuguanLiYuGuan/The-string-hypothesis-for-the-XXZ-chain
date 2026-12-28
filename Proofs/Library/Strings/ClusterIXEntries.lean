import StringsIX.ClusterIXAssembly
import StringsIX.ClusterIXTensor
import StringsIX.ClusterIXBasis

/-! One equal-charge matrix-element expansion of the physical Gibbs
exponential implies the three trace identities. No inserted trace is
assumed, even for a single matrix unit. -/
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
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F : Transfer E} {r : Bool} {a : ℕ}
open Bethe
variable {U : Flow E G}

def Evaluates (U : Flow E G) (A : Segment) (B : E →L[ℂ] E) : Prop :=
  Preserves A.2 ∧ U.operator A.2 = B

namespace Evaluates
variable {P S : Segment} {A B : E →L[ℂ] E}

theorem pair (ha : Evaluates U P A) (hb : Evaluates U S B) :
    Evaluates U (cat P S) (A * B) := by
  refine ⟨ha.1.tensor hb.1,?_⟩
  change U.operator (join false P.2 S.2) = _
  rw [U.operator_tensor ha.1,ha.2,hb.2]

theorem identity (U : Flow E G) (d : ℕ) : Evaluates U (empty d) (U.transfer ^ d) :=
  ⟨Preserves.identity d,U.operator_identity d⟩

theorem unit (U : Flow E G) {x y : Bits d} (h : numberDown x = numberDown y) :
    Evaluates U (pack (basis x y)) (U.block x y) :=
  ⟨Preserves.unit h,U.operator_basis x y⟩

theorem one (U : Flow E G) (r : Bool) (i : Fin (n-k)) {x y : Bits (k+1)}
    (h : numberDown x = numberDown y) :
    Evaluates U (pack (attach r i (basis x y))) (U.transfer^i.val * U.block x y * U.transfer^(tail i)) := by
  rw [pack_attach]
  exact ((identity U _).pair (unit U h)).pair (identity U _)

theorem two (U : Flow E G) (r : Bool) (i : Fin (n-k)) (j : Fin (n-a))
    {x y : Bits (k+1)} {u v : Bits (a+1)} (hx : numberDown x = numberDown y)
    (hu : numberDown u = numberDown v) (hij : i.val+k < j.val) :
    Evaluates U (pack (attach r i (basis x y) * attach r j (basis u v)))
      (U.transfer^i.val * U.block x y * U.transfer^(gap i j) * (U.block u v * U.transfer^(tail j))) := by
  rw [pack_pair r i j hij]
  exact (((identity U _).pair (unit U hx)).pair (identity U _)).pair
    ((unit U hu).pair (identity U _))

end Evaluates

/-- The physical input. The order y,x is forced by Tr(exp(H) X). -/
structure Entries (H : Product.State) (F : Transfer E) (U : Flow E G) where
  prefactor : ℕ → ℂ
  transfer : U.transfer = F.T
  entry : ∀ n, 0 < n → ∀ x y : Bits n, numberDown x = numberDown y →
    NormedSpace.exp (H n) y x = prefactor n * F.left (U.block x y F.right)

namespace Entries
variable (A : Entries H F U)

theorem sum (hn : 0 < n) {X : Physical n} (hX : Preserves X) :
    tr H X = A.prefactor n * F.left (U.operator X F.right) := by
  simp only [tr,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Flow.operator,assemble,
    _root_.sum_apply,_root_.smul_apply,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : X x y = 0
  · rw [h,mul_zero,zero_mul,mul_zero]
  rw [A.entry n hn x y (hX x y h)]
  ring

theorem scalar (hn : 0 < n) {X : Physical n} {B : E →L[ℂ] E}
    (h : Evaluates U (pack X) B) : tr H X = A.prefactor n * F.left (B F.right) := by
  change Preserves X ∧ U.operator X = B at h
  rw [A.sum hn h.1,h.2]

theorem partition (hH : ∀ n, IsSelfAdjoint (H n)) (hn : 0 < n) :
    (Gibbs.partition (H n) : ℂ) = A.prefactor n * factor F n := by
  have he : (Gibbs.partition (H n) : ℂ) = tr H (1:Physical n) := by
    rw [tr,mul_one,Gibbs.partition]
    apply Complex.ext
    · rfl
    exact (Complex.nonneg_iff.mp (hH n).exp_nonneg.posSemidef.trace_nonneg).2
  rw [he,A.scalar hn (Evaluates.identity U n),A.transfer]
  rfl

def units (r : Bool) (hH : ∀ n, IsSelfAdjoint (H n))
    (hd : 0 ≤ D) (hs : ∀ a b, ‖U.site a b‖ ≤ D) (hr : ‖U.res‖ * ‖U.inc‖ ≤ D) :
    UnitRepresentation H r F D where
  prefactor := A.prefactor
  block _ := U.block
  bound _ x y _ := U.block_norm hd hs hr x y
  partition _ hn := A.partition hH hn
  one _ _ i _ _ h := by
    rw [A.scalar (by have := i.isLt;omega) (Evaluates.one U r i h),A.transfer]
    rfl
  two _ _ _ i j _ _ _ _ hx hu hij := by
    rw [A.scalar (by have := i.isLt;omega) (Evaluates.two U r i j hx hu hij),A.transfer]
    rfl

end Entries

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Evaluates.pair
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Evaluates.identity
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Evaluates.unit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Evaluates.one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Evaluates.two
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Entries.sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Entries.scalar
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Entries.partition
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Entries.units
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
