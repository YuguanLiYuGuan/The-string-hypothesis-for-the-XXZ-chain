import StringsIX.SpinImpReverse

/-! Ordinary periodic expectation of the perturbation. Trace out the
added spin with e^{zD_d} after passing to e^{-bJ_R} e^{bJ_R^d}.
The calculation works for non-self-adjoint perturbations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [DecidableEq D]

def extend (D : Type) [DecidableEq D] (A : Square I ℂ) : Square (I × D) ℂ :=
  Matrix.blockDiagonal fun _ => A

omit [DecidableEq I] in
theorem extend_mul (A B : Square I ℂ) :
    extend D A * extend D B = extend D (A*B) := by
  rw [extend,extend,extend,←Matrix.blockDiagonal_mul]

omit [Fintype I] [Fintype D] in
theorem extend_one : extend D (1:Square I ℂ) = 1 := Matrix.blockDiagonal_one

open scoped Matrix.Norms.Operator in
theorem extend_time (J : Square I ℂ) (t : ℂ) :
    evolution (extend D J) t = extend D (evolution J t) := by
  rw [evolution,extend,←Matrix.blockDiagonal_smul,Matrix.exp_blockDiagonal]
  unfold extend
  congr 1
  funext k
  exact Pi.coe_exp (t • fun _ : D => J) k

def partialTrace (v : D → ℂ) (B : Square (I × D) ℂ) : Square I ℂ :=
  Matrix.of fun x u => ∑ k, v k * B (x,k) (u,k)

theorem trace_out (v : D → ℂ) (z : I → ℂ) (A : Square I ℂ) (B : Square (I × D) ℂ) :
    Matrix.trace (Matrix.diagonal (fun p : I × D => v p.2 * z p.1) * (extend D A * B)) =
      Matrix.trace ((Matrix.diagonal z * A) * partialTrace v B) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]
  simp only [Matrix.mul_apply,Matrix.diagonal_apply,
    partialTrace,Matrix.of_apply,Fintype.sum_prod_type,extend,Matrix.blockDiagonal_apply]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun k _ => by ring

def correction (K : Square I ℂ) (H : Square (I × D) ℂ) (t : ℂ) :=
  evolution (extend D K) (-t) * evolution H t

theorem time_inverse (K : Square I ℂ) (t : ℂ) :
    evolution K t * evolution K (-t) = 1 := by
  rw [evolution,evolution,neg_smul,←Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

theorem separate (K : Square I ℂ) (H : Square (I × D) ℂ) (t : ℂ) :
    extend D (evolution K t) * correction K H t = evolution H t := by
  rw [correction,←extend_time,←Matrix.mul_assoc,time_inverse,one_mul]

def periodic (K : Square I ℂ) (z : I → ℂ) (t : ℂ) (A : Square I ℂ) :=
  Matrix.trace ((Matrix.diagonal z * evolution K t) * A) / partitionC K z t

theorem partial_ratio (K : Square I ℂ) (H : Square (I × D) ℂ)
    (v : D → ℂ) (z : I → ℂ) (t : ℂ) :
    partitionC H (fun p => v p.2 * z p.1) t / partitionC K z t =
      periodic K z t (partialTrace v (correction K H t)) := by
  rw [partitionC,←separate K H,trace_out]
  rfl

theorem expectation (W : Q.Weights) (z : ℝ) (R m : ℕ) (y : ℂ) (b : ℝ) :
    Chain.ratio (model W) z R (m+1) y b =
      periodic (ordinaryJ W) (ordinaryWeights R (spinWeight z)) b
        (partialTrace (columnWeight z m) (correction (ordinaryJ W) (J W y) b)) := by
  change Chain.partition (J W y) (jointField R m z) b /
      Chain.partition (ordinaryJ W) (field R z) b = _
  rw [physical_partition _ _ (commute_extra W z R m y),
    physical_partition _ _ (commute_basic W z R),←extra_weights,←basic_weights]
  exact partial_ratio (ordinaryJ (R:=R) W) (J (d:=m+1) W y) (columnWeight z m)
    (ordinaryWeights R (spinWeight z)) b

def localV (W : Q.Weights) (R d : ℕ) (y : ℂ) : Square (Basis (R+2) d) ℂ :=
  Matrix.of fun x u => (if ∀ i ∈ interior R, x.1 i=u.1 i then 1 else 0) *
    perturbation W y (ends (Fin.last (R+1)) 0 x) (ends (Fin.last (R+1)) 0 u)

theorem difference (hW : Physical W) (hw : W.s W.η ≠ 0) {y : ℂ}
    (hy : Good W d y) (R : ℕ) :
    J W y - extend (Fin d) (ordinaryJ W) = localV W R d y := by
  ext x u
  rw [Matrix.sub_apply,only_neighbours hW hw hy,extend,Matrix.blockDiagonal_apply,
    localV,Matrix.of_apply,delta]
  by_cases he : x.2=u.2 <;> simp [he]

open scoped Matrix.Norms.Operator

def conjugate (A V : Square I ℂ) (t : ℂ) :=
  evolution A (-t) * V * evolution A t

theorem initial (K : Square I ℂ) (H : Square (I × D) ℂ) :
    correction K H 0 = 1 := by
  rw [correction,neg_zero,at_time_zero,at_time_zero,one_mul]

theorem differential (K : Square I ℂ) (H : Square (I × D) ℂ) (t : ℂ) :
    HasDerivAt (correction K H)
      (conjugate (extend D K) (H-extend D K) t * correction K H t) t := by
  let A := extend D K
  have hl : HasDerivAt (fun u : ℂ => evolution A (-u)) (-(evolution A (-t) * A)) t := by
    have h := hasDerivAt_exp_smul_const (-A) t
    simp only [smul_neg,Matrix.mul_neg] at h
    simp only [evolution,neg_smul]
    exact h
  have hr : HasDerivAt (evolution H) (H * evolution H t) t := hasDerivAt_exp_smul_const' H t
  change HasDerivAt _ (conjugate A (H-A) t * (evolution A (-t) * evolution H t)) t
  rw [conjugate,Matrix.mul_assoc _ (evolution A t),←Matrix.mul_assoc (evolution A t),
    time_inverse,one_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc _ H,
    sub_eq_neg_add,←Matrix.neg_mul]
  exact hl.mul hr

theorem local_ode (hW : Physical W) (hw : W.s W.η ≠ 0) {y : ℂ}
    (hy : Good W d y) (R : ℕ) (t : ℂ) :
    HasDerivAt (correction (ordinaryJ W) (J W y))
      (conjugate (extend (Fin d) (ordinaryJ W)) (localV W R d y) t *
        correction (ordinaryJ W) (J W y) t) t := by
  rw [←difference hW hw hy R]
  exact differential _ _ _

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.initial
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.differential
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.local_ode
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.extend_time
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.trace_out
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.time_inverse
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.separate
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.partial_ratio
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.expectation
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.difference
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
