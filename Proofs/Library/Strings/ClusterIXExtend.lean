import StringsIX.ClusterIXCorrelation
import Mathlib.Analysis.Normed.Operator.Prod

/-! The trace representation is only needed in positive volumes.
The scalar at length zero may even vanish as parameters vary, so we
must avoid bounding its reciprocal uniformly. Add one coordinate on
which every step and every insertion is zero. This changes just the
length-zero normalization and leaves all physical expressions intact. -/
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
variable {F : Transfer E} {r : Bool}
open ContinuousLinearMap

def liftOp (A : E →L[ℂ] E) : E × ℂ →L[ℂ] E × ℂ :=
  (A.comp (ContinuousLinearMap.fst ℂ E ℂ)).prod 0

theorem lift_apply (A : E →L[ℂ] E) (x : E × ℂ) :
    liftOp A x = (A x.1,0) := rfl

theorem lift_norm (A : E →L[ℂ] E) : ‖liftOp A‖ ≤ ‖A‖ := by
  rw [liftOp,opNorm_prod,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _) (norm_fst_le ℂ E ℂ))

theorem lift_sub (A B : E →L[ℂ] E) : liftOp (A-B) = liftOp A - liftOp B := by
  ext x <;> simp [lift_apply]

theorem lift_power (A : E →L[ℂ] E) (n : ℕ) (x : E) :
    (liftOp A ^ n) (x,0) = ((A^n) x,0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' A]
    change liftOp A ((liftOp A ^ n) (x,0)) = _
    rw [ih]
    rfl

theorem lift_positive (A : E →L[ℂ] E) (hn : 0 < n) :
    liftOp A ^ n = liftOp (A^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply ContinuousLinearMap.ext
  intro x
  rw [pow_succ,pow_succ A]
  change (liftOp A ^ m) (A x.1,0) = _
  rw [lift_power]
  rfl

theorem lift_first (A : E →L[ℂ] E) (n : ℕ) (x : E × ℂ) :
    ((liftOp A ^ n) x).1 = (A^n) x.1 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [lift_positive A hn]
  rfl

def extended (F : Transfer E) : Transfer (E × ℂ) where
  T := liftOp F.T
  P := liftOp F.P
  left := F.left.comp (ContinuousLinearMap.fst ℂ E ℂ) + ContinuousLinearMap.snd ℂ E ℂ
  right := (F.right,1-F.left F.right)

theorem extended_amp (F : Transfer E) : amplitude (extended F) = amplitude F := by
  change F.left (F.P F.right) + 0 = _
  rw [add_zero]
  rfl

theorem extended_zero (F : Transfer E) : factor (extended F) 0 = 1 := by
  rw [factor,pow_zero]
  change F.left F.right + (1 - F.left F.right) = _
  exact add_sub_cancel _ _

theorem extended_pos (F : Transfer E) (hn : 0 < n) :
    factor (extended F) n = factor F n := by
  change (extended F).left ((liftOp F.T ^ n) _) = _
  rw [lift_positive _ hn,lift_apply]
  change F.left ((F.T^n) F.right) + 0 = _
  rw [add_zero]
  rfl

theorem extended_single (F : Transfer E) (A : E →L[ℂ] E) (p q : ℕ) :
    single (extended F) p q (liftOp A) = single F p q A := by
  change (extended F).left ((liftOp F.T ^ p)
    (liftOp A ((liftOp F.T ^ q) (extended F).right))) = _
  rw [lift_apply,lift_first,lift_power]
  change single F p q A + 0 = _
  rw [add_zero]

theorem extended_double (F : Transfer E) (A B : E →L[ℂ] E) (p n q : ℕ) :
    double (extended F) p n q (liftOp A) (liftOp B) = double F p n q A B := by
  change (extended F).left ((liftOp F.T ^ p) (liftOp A
    ((liftOp F.T ^ n) (liftOp B ((liftOp F.T ^ q) (extended F).right))))) = _
  rw [lift_apply B,lift_first,lift_power,lift_apply A,lift_power]
  change double F p n q A B + 0 = _
  rw [add_zero]

theorem extend_rank (h : rankOne F.P) : rankOne (extended F).P := by
  obtain ⟨v,u,hu⟩ := h
  refine ⟨(v,0),u.comp (ContinuousLinearMap.fst ℂ E ℂ),fun x => ?_⟩
  change (F.P x.1,0) = u x.1 • (v,(0:ℂ))
  rw [hu,Prod.smul_mk,smul_zero]

def Representation.extend (A : Representation H r F D) :
    Representation H r (extended F) D where
  prefactor := A.prefactor
  block k X := liftOp (A.block k X)
  bound k X hX := (lift_norm _).trans (A.bound k X hX)
  partition n hn := by rw [extended_pos _ hn,A.partition n hn]
  one n k i X hX := by rw [extended_single,A.one _ _ _ _ hX]
  two n k a i j X Y hX hY hs := by rw [extended_double,A.two _ _ _ _ _ _ _ hX hY hs]

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_norm
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_sub
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_power
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_positive
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.lift_first
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_amp
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_zero
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_pos
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_single
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extended_double
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.extend_rank
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Representation.extend
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
