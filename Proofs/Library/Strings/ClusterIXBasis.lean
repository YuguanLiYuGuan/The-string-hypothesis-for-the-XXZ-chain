import StringsIX.ClusterIXUnits
import StringsIX.ClusterIXResult

/-! Passing from the inserted matrix units to all charge-preserving
operators. No hypothesis is made on an off-diagonal unit changing the
total occupation. No positivity of the inserted operator is used. -/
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
open Bethe

structure UnitRepresentation (H : Product.State) (r : Bool) (F : Transfer E) (D : ℝ) where
  prefactor : ℕ → ℂ
  block : ∀ k, Bits (k+1) → Bits (k+1) → E →L[ℂ] E
  bound : ∀ k x y, numberDown x = numberDown y → ‖block k x y‖ ≤ D^(k+2)
  partition : ∀ n : ℕ, 0 < n →
    (Gibbs.partition (H n) : ℂ) = prefactor n * factor F n
  one : ∀ (n k : ℕ) (i : Fin (n-k)) x y, numberDown x = numberDown y →
    tr H (attach r i (basis x y)) = prefactor n * single F i.val (tail i) (block k x y)
  two : ∀ (n k a : ℕ) (i : Fin (n-k)) (j : Fin (n-a)) x y u v,
    numberDown x = numberDown y → numberDown u = numberDown v →
    i.val+k < j.val → tr H (attach r i (basis x y) * attach r j (basis u v)) =
      prefactor n * double F i.val (gap i j) (tail j) (block k x y) (block a u v)

theorem expand {X : Physical d} (hX : Preserves X) (c : ℂ) {f g : Bits d → Bits d → ℂ}
    (h : ∀ x y, numberDown x = numberDown y → f x y = c * g x y) :
    (∑ x, ∑ y, X x y * f x y) = c * (∑ x, ∑ y, X x y * g x y) := by
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : X x y = 0
  · rw [hxy,zero_mul,zero_mul,mul_zero]
  rw [h x y (hX x y hxy),mul_left_comm]

namespace UnitRepresentation

variable (A : UnitRepresentation H r F D)

theorem one_full (i : Fin (n-k)) {X : Physical (k+1)} (hX : Preserves X) :
    tr H (attach r i X) = A.prefactor n *
      single F i.val (tail i) (assemble (A.block k) X) := by
  rw [tr_one,single_expand]
  exact expand hX _ (A.one n k i)

theorem two_full (i : Fin (n-k)) (j : Fin (n-a)) {X : Physical (k+1)}
    {Y : Physical (a+1)} (hX : Preserves X) (hY : Preserves Y) (hij : i.val+k < j.val) :
    tr H (attach r i X * attach r j Y) = A.prefactor n *
      double F i.val (gap i j) (tail j) (assemble (A.block k) X) (assemble (A.block a) Y) := by
  rw [tr_two,double_expand]
  refine expand hY _ (fun u v huv => ?_)
  exact expand hX _ (fun x y hxy => A.two n k a i j x y u v hxy huv hij)

def full (hD : 0 ≤ D) : Representation H r F (4*D) where
  prefactor := A.prefactor
  block k := assemble (A.block k)
  bound k _ hx := assemble_le hD (A.bound k) hx
  partition := A.partition
  one _ _ i _ hx := A.one_full i hx
  two _ _ _ i j _ _ hx hy hij := A.two_full i j hx hy hij

include A in
theorem intervals (hH : ∀ n, IsSelfAdjoint (H n)) (h : Approximation F C γ) (hD : 0 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ 0 < γ ∧
      (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
        OnePoint H (translates r X) (bulkMean H (translates r X)) K γ) ∧
      ∀ n, TwoPoint (H n) K γ :=
  (A.full hD).both hH h (by positivity)

end UnitRepresentation

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
variable {V : ι → Transfer E}
variable [Nonempty ι] [CompleteSpace E] [Nontrivial E]

theorem Family.unit_intervals (h : Family V) {L : ι → Product.State}
    (hl : ∀ t n, IsSelfAdjoint (L t n)) (hd : 0 ≤ D)
    (A : ∀ t, UnitRepresentation (L t) r (V t) D) :
    ∃ K γ : ℝ, 1 ≤ K ∧ 0 < γ ∧ ∀ t,
      (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
        OnePoint (L t) (translates r X) (bulkMean (L t) (translates r X)) K γ) ∧
      ∀ n, TwoPoint (L t n) K γ :=
  h.intervals hl (show 0 ≤ 4*D by positivity) (fun t => (A t).full hd)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.expand
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.UnitRepresentation.one_full
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.UnitRepresentation.two_full
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.UnitRepresentation.full
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.UnitRepresentation.intervals
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.unit_intervals
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
