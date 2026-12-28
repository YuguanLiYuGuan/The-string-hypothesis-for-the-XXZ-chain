import StringsIX.LinEntries
import StringsIX.OpRatContinuous
import StringsIX.RatPass

/-! Regroup the two passes before taking a norm. The auxiliary level m
is the same for equal and for adjacent auxiliary dimensions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
open Complex Finset Filter
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm
open Product.Rational (pairZ)
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
variable (e : RatEnds) {M N L : ℕ} {v : ℂ} {T : Type} [TopologicalSpace T]
def factor (m : ℕ) (v : ℂ) (s : Terms M N) : ℂ :=
  let (i,j,k,l,q,p) := s
  (e.coeff v 0 * e.coeff v (m+1))⁻¹ * e.weight v 1 M i j * e.weight v 0 N k l *
    Spin.Pass.coefficient (Reorder.Linear.crossed M N (v+I) v) j l (i,k) q p
def left (m L : ℕ) (v : ℂ) (t : Terms M N) : Product.Physical L :=
  let (i,j,_,_,q,p) := t
  pairZ M N m 0 v Fin.revPerm (i,q.2) (j,p.2)
def right (m L : ℕ) (v : ℂ) (t : Terms M N) : Product.Physical L :=
  let (_,_,k,l,q,p) := t
  pairZ M N m 0 v 1 (p.1,l) (q.1,k)


private theorem rearrange (hv : v.re ≠ 0) (L : ℕ) (c g : ℂ) (a : Weight M) (b : Weight N) :
    (c * g^2) • (transferZ L 0 (v+I) a * transferZ L 0 v b) =
    ∑ t : Terms M N,
      let (i,j,k,l,q,p) := t
      (c * a i j * b k l * Spin.Pass.coefficient (Reorder.Linear.crossed M N (v+I) v)
        j l (i,k) q p) •
      ((g • (rowZ M 0 (v+I) Fin.revPerm i j * rowZ N 0 v Fin.revPerm q.2 p.2)) *
       (g • (rowZ M 0 (v+I) 1 p.1 q.1 * rowZ N 0 v 1 l k)) : Product.Physical L) := by
  rw [transferZ,transferZ]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  rw [Reorder.Linear.regroup L hv (Reorder.Linear.off N hv)]
  simp only [Finset.smul_sum,smul_smul,Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun s _ => ?_
  exact congrArg (fun z : ℂ => z •
    ((rowZ M 0 (v+I) Fin.revPerm i j * rowZ N 0 v Fin.revPerm r s) *
     (rowZ M 0 (v+I) 1 p q * rowZ N 0 v 1 l k) : Product.Physical L))
    (by ring)

theorem reorder (hv : v.re ≠ 0) (M N m L : ℕ) :
    e.normalizedProduct L M N (m+1) v =
      ∑ t : Terms M N, e.factor m v t • (left m L v t * right m L v t) := by
  simp only [normalizedProduct, Nat.add_sub_cancel, factor, left, right, pairZ,
    Twisted.Linear.G_zero]
  exact rearrange hv L _ _ _ _

theorem factor_bound [CompactSpace T] (M N m : ℕ) {V : T → ℂ}
    (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (s : Terms M N), ‖e.factor m (V t) s‖ ≤ C := by
  have hc (s : Terms M N) : Continuous fun t => e.factor m (V t) s := by
    obtain ⟨i,j,k,l,q,p⟩ := s
    have hn (t : T) := mul_ne_zero (e.coeff_ne (hv t) 0) (e.coeff_ne (hv t) (m+1))
    have he := ((e.coeff_continuous V hV hv 0).mul
      (e.coeff_continuous V hV hv (m+1))).inv₀ hn
    exact (((he.mul (e.weight_continuous V hV hv 1 M i j)).mul
      (e.weight_continuous V hV hv 0 N k l)).mul
      (Reorder.Linear.coeff_continuous hV hv j l (i,k) q p))
  have h : Continuous fun t => ∑ s : Terms M N, ‖e.factor m (V t) s‖ :=
    continuous_finsetSum _ fun s _ => (hc s).norm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max C 0,le_max_right _ _, fun t s => ?_⟩
  exact (single_le_sum (f:=fun s : Terms M N => ‖e.factor m (V t) s‖) (fun _ _ => norm_nonneg _)
    (mem_univ s)).trans ((Real.le_norm_self _).trans ((hC t (Set.mem_univ t)).trans
      (le_max_left _ _)))

theorem operator_sum (hv : v.re ≠ 0) (M N m L : ℕ) :
    op (e.normalizedProduct L M N (m+1) v) =
      ∑ t : Terms M N, (e.factor m v t • op (left m L v t)) * op (right m L v t) := by
  rw [reorder e hv]
  simp only [op, map_sum, map_smul, map_mul, smul_mul_assoc]

#print axioms reorder
#print axioms factor_bound
#print axioms operator_sum
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds
end
