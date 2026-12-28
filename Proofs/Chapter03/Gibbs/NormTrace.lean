import AnnalsGibbs.NormPass

/-! Pass from the auxiliary test to the physical operator norm. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

variable {J : EndSpace m → EndSpace m → Mat I} {W : Bool → Bool → Mat I}

theorem single_val (A : Mat I) (i : I) (u v : ℂ) :
    val A (Pi.single i u) (Pi.single i v) = conj u * v * A i i := by
  simp [val, dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_ite_eq', mul_comm,
    mul_left_comm, mul_assoc, apply_ite (starRingEnd ℂ), mul_ite]

theorem Identity.test_trace (h : Identity η v J W) (G : EndSpace m) (r : Bits n → ℂ) :
    (∑ y, ∑ z, conj (r y) * r z * (gram J η v G y z).trace).re ≤
    Fintype.card I * ‖J G G‖ * ∑ y, ‖r y‖^2 := by
  have hi (i : I) :
      (∑ y, ∑ z, conj (r y) * r z * (gram J η v G y z) i i).re ≤
        ‖J G G‖ * ∑ y, ‖r y‖^2 := by
    simpa only [single_val, Matrix.one_apply_eq,mul_one,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] using h.test G (fun y => Pi.single i (r y))
  have he := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← Complex.re_sum,Finset.sum_comm,Finset.sum_const,card_univ,nsmul_eq_mul,
    ←mul_assoc] at he
  apply le_trans (le_of_eq _) he
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun i z =>
    conj (r y) * r z * (gram J η v G y z) i i)]
  simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum]

def out (η v : ℂ) (G : EndSpace m) (r : Bits n → ℂ) (x : Bits n) :=
  ∑ y, r y • action m η v x y G

def LinearTrace (J : EndSpace m → EndSpace m → Mat I) : Prop :=
  ∀ (n : ℕ) (r : Bits n → ℂ) (A : Bits n → EndSpace m),
    (J (∑ y, r y • A y) (∑ z, r z • A z)).trace =
    ∑ y, ∑ z, conj (r y) * r z * (J (A y) (A z)).trace

theorem Identity.out_le (h : Identity η v J W) (hl : LinearTrace J) (G : EndSpace m)
    (r : Bits n → ℂ) :
    ∑ x, (J (out η v G r x) (out η v G r x)).trace.re ≤
    Fintype.card I * ‖J G G‖ * ∑ y, ‖r y‖^2 := by
  rw [← Complex.re_sum]
  apply le_trans (le_of_eq _) (h.test_trace G r)
  simp only [out,hl n r,gram,trace_sum,Finset.mul_sum]
  apply congrArg Complex.re
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun y _ => Finset.sum_comm)

theorem Identity.coordinate (h : Identity η v J W) (hl : LinearTrace J) (G : EndSpace m)
    {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ (Z : EndSpace m) i j, ‖Z i j‖ ^ 2 ≤ C * (J Z Z).trace.re)
    (p : Equiv.Perm (Fin n)) (i j : Fin (m+1)) :
    ‖(Matrix.of fun x y => action m η v (words p x) (words p y) G i j : Physical n)‖ ≤
      Real.sqrt (C * (Fintype.card I * ‖J G G‖)) := by
  let A : Physical n := Matrix.of fun x y => action m η v (words p x) (words p y) G i j
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  let r : Bits n → ℂ := fun z => u.ofLp ((words p).symm z)
  have he (x : Bits n) : (A *ᵥ u.ofLp) x = out η v G r (words p x) i j := by
    rw [out,← Equiv.sum_comp (words p)]
    simp [Matrix.sum_apply,r,A,Matrix.mulVec,dotProduct,mul_comm]
  change ‖(EuclideanSpace.equiv _ ℂ).symm (A *ᵥ u.ofLp)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change ∑ x, ‖(A *ᵥ u.ofLp) x‖^2 ≤ _
  simp_rw [he]
  rw [Equiv.sum_comp (words p) (fun x => ‖out η v G r x i j‖^2)]
  apply (sum_le_sum (s:=univ) (fun x _ => hp (out η v G r x) i j)).trans
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (h.out_le hl G r).trans_eq
  rw [Equiv.sum_comp (words p).symm (fun y => ‖u.ofLp y‖^2)]

#print axioms Identity.coordinate
end XXZ.AnnalsGibbs.Product.PassNorm
end
