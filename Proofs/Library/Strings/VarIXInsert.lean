import StringsIX.VarIXTrace
import AnnalsGibbs.GibbsInterval
import AnnalsGibbs.CovBond
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! Insert the local return in the full spin chain in either tensor order.
A matrix coefficient can be nonzero only at equal particle numbers.  This
gives the commutator required by ActsOn, first on the whole chain and
then on the interval. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {l d t : ℕ}

/-- Matrix embedding by exterior identities. -/
def insertHom (r : Bool) (l d t : ℕ) :
    Physical d →⋆ₙₐ[ℂ] Physical (l+d+t) where
  toFun := insertAt r l t
  map_zero' := by ext i j; simp [insertAt,join]
  map_add' X Y := by ext i j; simp [insertAt,join,mul_add,add_mul]
  map_mul' X Y := by simp [insertAt,join_mul]
  map_star' X := by simp only [Matrix.star_eq_conjTranspose,insertAt,join_adjoint,
    conjTranspose_one]
  map_smul' a X := by
    ext i j
    simp only [insertAt,join,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    rw [show (MonoidHom.id ℂ) a = a from rfl]
    ring

theorem insert_norm (r : Bool) (l t : ℕ) (X : Physical d) :
    ‖insertAt r l t X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (insertHom r l d t) X

theorem insert_away (r : Bool) (l t : ℕ) (X : Physical d) {p : ℕ}
    (hp : p < offset r l t ∨ offset r l t + d ≤ p) : Away (insertAt r l t X) p := by
  have he : X = ∑ i, ∑ j, X i j • Matrix.single i j (1:ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single X
  change Away (insertHom r l d t X) p
  rw [he]
  simp only [map_sum, map_smul]
  intro a b
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  exact Commute.smul_left (unitBlock_away r l d t i j hp a b) _

theorem insert_charge (r : Bool) (l t : ℕ) {X : Physical d}
    (h : ∀ i j, X i j ≠ 0 → Bethe.numberDown i = Bethe.numberDown j) :
    Commute (totalSz (l+d+t)) (insertAt r l t X) := by
  apply sub_eq_zero.mp
  have hc := charge_of_entries (U:=insertAt r l t X) (a:=0) (by
    intro i j hij
    simp only [insertAt,join,Matrix.of_apply,Matrix.one_apply] at hij
    split_ifs at hij with hl hr <;> simp at hij
    rw [spinSum_join r i, spinSum_join r j,
      spinSum_join r (first r (l+d) t i), spinSum_join r (first r (l+d) t j), hl, hr,
      spinSum_count (last r l d (first r (l+d) t i)),
      spinSum_count (last r l d (first r (l+d) t j)), h _ _ hij, sub_self])
  simpa only [Complex.ofReal_zero, zero_smul] using hc

theorem insert_support (r : Bool) (l t : ℕ) {X : Physical (k+1)}
    (h : ∀ i j, X i j ≠ 0 → Bethe.numberDown i = Bethe.numberDown j) :
    ActsOn (l+(k+1)+t) (offset r l t) (offset r l t + k) (insertAt r l t X) := by
  let n := l + (k+1) + t
  let s := (range n).filter fun p => offset r l t ≤ p ∧ p ≤ offset r l t + k
  have hs : ∀ p ∈ range n, p ∉ s → Away (insertAt r l t X) p := by
    intro p hp hn
    have he : ¬(offset r l t ≤ p ∧ p ≤ offset r l t + k) := fun hh =>
      hn (mem_filter.mpr ⟨hp,hh⟩)
    exact insert_away r l t X (by omega)
  exact ⟨hs,totalSz_local (filter_subset _ _) (insert_charge r l t h) hs⟩

theorem insert_freeNorm (hH : ∀ n, IsSelfAdjoint (H n)) (hc : 0 < C)
    (hcut : Cut (root H) C) (r : Bool) (l t : ℕ) (X : Physical d) :
    freeNorm (root H) (insertAt r l t X) ≤ C * freeNorm (root H) X ∧
    freeNorm (root H) (insertAt r l t X)ᴴ ≤ C * freeNorm (root H) Xᴴ := by
  have hs (n : ℕ) : (root H n * (root H n)ᴴ).trace.re = 1 := by
    rw [root_eq H (hH n), state_trace (hH n)]
  have he : (insertAt r l t X)ᴴ = insertAt r l t Xᴴ := by
    simp only [insertAt,join_adjoint,conjTranspose_one]
  rw [he]
  exact ⟨subinterval hc hcut hs r l t X,subinterval hc hcut hs r l t Xᴴ⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_norm
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_away
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_charge
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_support
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.insert_freeNorm
end XXZ.AnnalsGibbs.Gibbs.Centered
end
