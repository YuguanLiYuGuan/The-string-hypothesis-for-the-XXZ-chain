import StringsIX.RatPassMatrix
import StringsIX.OpRatEdges

/-! Rational interchange of two opposite passes. First specialize the
finite linear system, then invert its partial transpose. This avoids
taking limits of inverses at a singular normalization. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Linear
open Complex Matrix Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange
open Product.Rational (scaledL scaledL_ne scaledL_zero scaledL_cont)
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1150000
variable {M N n : ℕ} {z v w r : ℂ}
open Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Fusion.RatEnds (rowZ rowZ_scale rowZ_cont)

def crossedZ (M N : ℕ) (z v w : ℂ) := restricted M N z (v - reflected N I w)
def crossed (M N : ℕ) (v w : ℂ) := crossedZ M N 0 v w

theorem crossed_scale (M N : ℕ) (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (v w : ℂ) :
    crossedZ M N z v w = z⁻¹ ^ N • Pass.crossed M N (z*I) (z*v) (z*w) := by
  rw [crossedZ,restricted_ne _ _ hz he,Pass.crossed,
    show z * (v - reflected N I w) = z*v - reflected N (z*I) (z*w) by
      unfold reflected; ring]

theorem crossed_cont (M N : ℕ) (v w : ℂ) : Continuous fun z => crossedZ M N z v w :=
  scale_cont _ _ _

theorem crossed_unit (M : ℕ) (hx : (v - reflected N I w).re ≠ 0) :
    IsUnit (transposeA (crossed M N v w)) := trans_unit _ _ hx

theorem off (N : ℕ) (hv : v.re ≠ 0) : (v+I - reflected N I v).re ≠ 0 := by
  simp [reflected]
  exact fun e => hv (by linarith)

theorem coeff_continuous {X : Type} [TopologicalSpace X] {b : X → ℂ}
    (hb : Continuous b) (hne : ∀ t, (b t).re ≠ 0)
    (i : Fin (M+1)) (l : Fin (N+1)) (u q p : DoubleIndex M N) :
    Continuous fun t => coefficient (crossed M N (b t+I) (b t)) i l u q p := by
  have hr : Continuous fun t => crossed M N (b t+I) (b t) := by
    refine spectral_cont M N (b:=fun t => b t+I - reflected N I (b t)) ?_
    unfold reflected
    fun_prop
  exact coefficient_continuous hr (fun t => crossed_unit M (off N (hne t))) i l u q p

theorem scaled_sum {J : Type} [Fintype J] (a b : ℂ) (f g : J → ℂ) :
    (∑ j, (a*f j) * (b*(b*g j))) = (a*(b*b)) * ∑ j, f j * g j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem resolved_scale (hz : z ≠ 0) (he : sinh (z*I) ≠ 0) (hi : (z*I).re = 0)
    (hw : (z*w).re ≠ 0) (v : ℂ) (x y : Bits n)
    (i : Fin (M+1)) (l : Fin (N+1)) (q : DoubleIndex M N) :
    (∑ p : DoubleIndex M N, crossedZ M N z v w (p.1,q.2) (q.1,p.2) *
        (rowZ M z v 1 i p.1 * rowZ N z w Fin.revPerm p.2 l : Product.Physical n) x y) =
      ∑ p : DoubleIndex M N, crossedZ M N z v w (i,p.2) (p.1,l) *
        (rowZ N z w Fin.revPerm q.2 p.2 * rowZ M z v 1 p.1 q.1 : Product.Physical n) x y := by
  simp only [crossed_scale _ _ hz he,rowZ_scale _ hz,smul_mul_assoc,mul_smul_comm,
    Matrix.smul_apply,smul_eq_mul]
  rw [scaled_sum,scaled_sum]
  exact congrArg ((z⁻¹ ^ N * (z⁻¹ ^ n * z⁻¹ ^ n)) * ·)
    (congrFun (Pass.resolved_block he hi hw (z*v) x y i l) q)

theorem resolved_block (hw : w.re ≠ 0) (v : ℂ) (x y : Bits n)
    (i : Fin (M+1)) (l : Fin (N+1)) :
    let R := crossed M N v w
    transposeA R *ᵥ (fun p =>
        (rowZ M 0 v 1 i p.1 * rowZ N 0 w Fin.revPerm p.2 l : Product.Physical n) x y) =
      fun q => ∑ p : DoubleIndex M N, R (i,p.2) (p.1,l) *
        (rowZ N 0 w Fin.revPerm q.2 p.2 * rowZ M 0 v 1 p.1 q.1 : Product.Physical n) x y := by
  dsimp only
  funext q
  apply Product.Rational.at_zero
    (f:=fun z => ∑ p : DoubleIndex M N, crossedZ M N z v w (p.1,q.2) (q.1,p.2) *
        (rowZ M z v 1 i p.1 * rowZ N z w Fin.revPerm p.2 l : Product.Physical n) x y)
    (g:=fun z => ∑ p : DoubleIndex M N, crossedZ M N z v w (i,p.2) (p.1,l) *
        (rowZ N z w Fin.revPerm q.2 p.2 * rowZ M z v 1 p.1 q.1 : Product.Physical n) x y)
  · refine continuous_finsetSum _ fun p _ => ((crossed_cont M N v w).matrix_elem _ _).mul ?_
    exact ((rowZ_cont (L:=n) M v 1 i p.1).mul (rowZ_cont N w Fin.revPerm p.2 l)).matrix_elem x y
  · refine continuous_finsetSum _ fun p _ => ((crossed_cont M N v w).matrix_elem _ _).mul ?_
    exact ((rowZ_cont (L:=n) N w Fin.revPerm q.2 p.2).mul (rowZ_cont M v 1 p.1 q.1)).matrix_elem x y
  filter_upwards [Product.Rational.eventual_scale] with t ht
  exact resolved_scale ht.1 ht.2 (by simp) (by
    rw [re_ofReal_mul]
    exact mul_ne_zero (ofReal_ne_zero.mp ht.1) hw) v x y i l q

theorem resolve (n : ℕ) (hw : w.re ≠ 0)
    (hx : (v-reflected N I w).re ≠ 0) (i : Fin (M+1)) (l : Fin (N+1)) (u : DoubleIndex M N) :
    (rowZ M 0 v 1 i u.1 * rowZ N 0 w Fin.revPerm u.2 l : Product.Physical n) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N v w) i l u q p •
          (rowZ N 0 w Fin.revPerm q.2 p.2 * rowZ M 0 v 1 p.1 q.1) := by
  have hR := crossed_unit M hx
  ext x y
  have he := congrArg ((transposeA (crossed M N v w))⁻¹ *ᵥ ·)
    (resolved_block hw v x y i l)
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),
    one_mulVec] at he
  have he' := congrFun he u
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum] at he'
  rw [he']
  simp only [coefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem regroup (n : ℕ) (hw : w.re ≠ 0) (hx : (v-reflected N I w).re ≠ 0)
    (i j : Fin (M+1)) (k l : Fin (N+1)) :
    (rowZ M 0 v Fin.revPerm i j * rowZ M 0 v 1 j i) *
      (rowZ N 0 w Fin.revPerm k l * rowZ N 0 w 1 l k) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N v w) j l (i,k) q p •
          ((rowZ M 0 v Fin.revPerm i j * rowZ N 0 w Fin.revPerm q.2 p.2) *
           (rowZ M 0 v 1 p.1 q.1 * rowZ N 0 w 1 l k) : Product.Physical n) := by
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (rowZ M 0 v 1 j i),resolve n hw hx j l (i,k)]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.crossed_unit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.coeff_continuous
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.resolved_block
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.resolve
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Linear.regroup
end XXZ.AnnalsGibbs.Inversion.Reorder.Linear
end
