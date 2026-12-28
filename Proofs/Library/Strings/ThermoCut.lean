import AnnalsGibbs.BondOrder

/-! §3. The cost paid at a cut also controls the unnormalized
partition function. All constants are independent of both lengths. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
variable {n m : ℕ} {C : ℝ} {X Y F : Physical n}

theorem split_inequality (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (h : half X = half Y * F) (hc : ‖F‖ ≤ Real.exp (C/2)) :
    Real.log (partition X) ≤ C + Real.log (partition Y) := by
  have ht := trace_mono (factor_bound h hc)
  rw [half_sq hx,half_sq hy,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(C/2) = C by push_cast; ring] at ht
  rw [← Real.log_exp C,← Real.log_mul (Real.exp_pos _).ne' (partition_pos hy).ne']
  exact Real.log_le_log (partition_pos hx) ht

theorem split_logs (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (hc : LocalCut Y X C) :
    |Real.log (partition X)-Real.log (partition Y)| ≤ uniformCost C := by
  obtain ⟨F,G,hf,hg,hf',hg'⟩ := relative_single hc
  apply abs_le.mpr
  constructor <;> linarith [split_inequality hx hy hf hf',split_inequality hy hx hg hg']

theorem split_partition (hx : IsSelfAdjoint X) {T : Physical m} :
    partition (splitExponent false X T) = partition X * partition T := by
  have hi := (Complex.nonneg_iff.mp hx.exp_nonneg.posSemidef.trace_nonneg).2
  rw [partition,exp_split,trace_join,Complex.mul_re,← hi,zero_mul,sub_zero]
  rfl

def freeLog (b z Δ : ℝ) (L : ℕ) := Real.log (partition (freeExponent b z Δ L))

theorem freeLog_cut (b z Δ : ℝ) (hc : 16*size b z Δ ≤ C) (n m : ℕ) :
    |freeLog b z Δ (n+m) - freeLog b z Δ n - freeLog b z Δ m| ≤ uniformCost C := by
  have h := split_logs (free_self b z Δ (n+m)) (split_self b z Δ false n m)
    (free_cut b z Δ false n m hc)
  rw [split_partition (free_self _ _ _ _),
    Real.log_mul (partition_pos (free_self _ _ _ _)).ne' (partition_pos (free_self _ _ _ _)).ne',
    ← sub_sub] at h
  exact h

#print axioms split_inequality
#print axioms split_logs
#print axioms freeLog_cut
end XXZ.AnnalsGibbs.Gibbs.Bond
end
