import Bridge.CluCut

/-!
Gibbs means of a chain and the conditional expectation onto the sites to the right of a cut.

`cond L m` is the unital positive map W ↦ λ⁻¹ tr_{<m}(e^{L/2}W e^{L/2}) for an exponent L of the sites < m.  It takes values in
the operators of the sites ≥ m, and the mean of W for L + R, with R on the sites ≥ m, is the mean of `cond L m W` for R
(`mean_cond`).  With one more link V between the two parts the mean is ⟨Z⟩ = κ⟨E Z E*⟩ for the operator E of `CluCut`, and
0 < κ ≤ C² if ‖E⁻¹‖ ≤ C (`mean_cut`, `ratio_le`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ}

/-! ### Means -/

theorem state_eq (K : Physical N) : state K = ((partition K : ℝ) : ℂ)⁻¹ • NormedSpace.exp K := rfl

theorem mean_eq (K X : Physical N) : mean K X = ((partition K : ℝ) : ℂ)⁻¹ * (NormedSpace.exp K * X).trace := by
  unfold mean
  rw [state_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem mean_add (K X Y : Physical N) : mean K (X + Y) = mean K X + mean K Y := by
  unfold mean; rw [Matrix.mul_add, Matrix.trace_add]

theorem mean_sub (K X Y : Physical N) : mean K (X - Y) = mean K X - mean K Y := by
  unfold mean; rw [Matrix.mul_sub, Matrix.trace_sub]

theorem mean_smul (K : Physical N) (c : ℂ) (X : Physical N) : mean K (c • X) = c * mean K X := by
  unfold mean; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {K : Physical N}

theorem mean_unit (hK : IsSelfAdjoint K) : mean K 1 = 1 := by
  unfold mean; rw [Matrix.mul_one]; exact mean_one hK

theorem mean_norm (hK : IsSelfAdjoint K) (X : Physical N) : ‖mean K X‖ ≤ ‖X‖ := norm_state_trace hK X

theorem mean_pos (hK : IsSelfAdjoint K) {X : Physical N} (hX : 0 ≤ X) : 0 ≤ (mean K X).re := trace_pos_mul (state_pos hK) hX

theorem mean_real (hK : IsSelfAdjoint K) {X : Physical N} (hX : IsSelfAdjoint X) : mean K X = (((mean K X).re : ℝ) : ℂ) := by
  have h := mean_star hK X
  rw [show Xᴴ = X from hX] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm

theorem mean_mono (hK : IsSelfAdjoint K) {X Y : Physical N} (h : X ≤ Y) : (mean K X).re ≤ (mean K Y).re := by
  have h1 := mean_pos hK (sub_nonneg.2 h)
  rw [mean_sub, Complex.sub_re] at h1
  linarith

/-! ### Order and norm -/

theorem real_smul (c : ℝ) (X : Physical N) : ((c:ℝ):ℂ) • X = c • X := (RCLike.real_smul_eq_coe_smul (K := ℂ) c X).symm

theorem scalar_mono {a b : ℝ} (h : a ≤ b) : ((a:ℝ):ℂ) • (1 : Physical N) ≤ ((b:ℝ):ℂ) • (1 : Physical N) :=
  scale_order zero_le_one h

theorem le_scalar {W : Physical N} (hW : IsSelfAdjoint W) : W ≤ ((‖W‖ : ℝ) : ℂ) • (1 : Physical N) := by
  rw [real_smul, ← Algebra.algebraMap_eq_smul_one]
  exact IsSelfAdjoint.le_algebraMap_norm_self W hW

theorem neg_le_scalar {W : Physical N} (hW : IsSelfAdjoint W) : ((-‖W‖ : ℝ) : ℂ) • (1 : Physical N) ≤ W := by
  rw [real_smul, neg_smul, ← Algebra.algebraMap_eq_smul_one]
  exact IsSelfAdjoint.neg_algebraMap_norm_le_self W hW

theorem smul_self (c : ℝ) {W : Physical N} (hW : IsSelfAdjoint W) : IsSelfAdjoint (((c:ℝ):ℂ) • W) := by
  change (((c:ℝ):ℂ) • W)ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, show Wᴴ = W from hW]

theorem one_self : IsSelfAdjoint (1 : Physical N) := Matrix.conjTranspose_one

theorem scalar_self (c : ℝ) : IsSelfAdjoint (((c:ℝ):ℂ) • (1 : Physical N)) := smul_self c one_self

theorem norm_unit : ‖(1 : Physical N)‖ = 1 := by
  have : Nonempty (Bits N) := ⟨fun _ => false⟩
  exact CStarRing.norm_one

theorem norm_scalar (c : ℝ) : ‖((c:ℝ):ℂ) • (1 : Physical N)‖ = |c| := by
  rw [norm_smul, norm_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- An operator between -c and c has norm at most c. -/
theorem norm_le_of {W : Physical N} (hW : IsSelfAdjoint W) {c : ℝ} (hc : 0 ≤ c) (h1 : ((-c : ℝ) : ℂ) • (1 : Physical N) ≤ W)
    (h2 : W ≤ ((c:ℝ):ℂ) • (1 : Physical N)) : ‖W‖ ≤ c := by
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le h1 h2 hW
  rwa [norm_scalar, norm_scalar, abs_neg, abs_of_nonneg hc, max_self] at h

theorem smul_mono {X Y : Physical N} (h : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) : ((c:ℝ):ℂ) • X ≤ ((c:ℝ):ℂ) • Y := order_scale h hc

/-! ### The conditional expectation -/

/-- The normalized trace of e^L. -/
def lam (L : Physical N) : ℝ := partition L / 2 ^ N

theorem lam_pos {L : Physical N} (hL : IsSelfAdjoint L) : 0 < lam L := div_pos (partition_pos hL) (by positivity)

/-- The conditional expectation onto the operators of the sites ≥ m. -/
def cond (L : Physical N) (m : ℕ) : Physical N →ₗ[ℂ] Physical N :=
  ((lam L : ℝ) : ℂ)⁻¹ • (low m ∘ₗ (LinearMap.mulLeft ℂ (half L)) ∘ₗ (LinearMap.mulRight ℂ (half L)))

theorem cond_apply (L : Physical N) (m : ℕ) (W : Physical N) :
    cond L m W = ((lam L : ℝ) : ℂ)⁻¹ • low m (half L * (W * half L)) := rfl

section Cond
variable {L : Physical N} {m : ℕ} (hL : IsSelfAdjoint L) (hs : Supp {k | k < m} L) (hm : m ≤ N)
include hL

theorem partition_real : (NormedSpace.exp L).trace = ((partition L : ℝ) : ℂ) := by
  have h := mean_unit hL
  rw [mean_eq, Matrix.mul_one] at h
  have h1 : ((partition L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (partition_pos hL).ne'
  field_simp at h
  exact h

theorem cond_nonneg {W : Physical N} (hW : 0 ≤ W) : 0 ≤ cond L m W := by
  rw [cond_apply]
  have h1 : 0 ≤ half L * (W * half L) := by
    have h2 := star_right_conjugate_nonneg hW (half L)
    rwa [show star (half L) = half L from half_adjoint hL, mul_assoc] at h2
  have h3 : (0:ℂ) ≤ ((lam L : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact real_nonneg (inv_nonneg.2 (lam_pos hL).le)
  exact ((low_nonneg m h1).posSemidef.smul h3).nonneg

theorem cond_mono {X Y : Physical N} (h : X ≤ Y) : cond L m X ≤ cond L m Y := by
  have h1 := cond_nonneg (m := m) hL (sub_nonneg.2 h)
  rwa [map_sub, sub_nonneg] at h1

theorem cond_self {W : Physical N} (hW : IsSelfAdjoint W) : IsSelfAdjoint (cond L m W) := by
  have h1 : IsSelfAdjoint (half L * (W * half L)) := by
    change (half L * (W * half L))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, half_adjoint hL, show Wᴴ = W from hW, Matrix.mul_assoc]
  have h2 : IsSelfAdjoint (low m (half L * (W * half L))) := by
    change star (low m _) = _
    rw [low_star, h1.star_eq]
  rw [cond_apply, ← Complex.ofReal_inv]
  exact smul_self _ h2

include hs

theorem cond_mul {Y : Physical N} (hY : Supp {k | m ≤ k} Y) (W : Physical N) : cond L m (W * Y) = cond L m W * Y := by
  have h1 : Commute Y (half L) := (comm_of_sep m hs.half hY).symm
  rw [cond_apply, cond_apply, smul_mul_assoc, ← low_mul_right m hY]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h1.eq]

include hm

theorem cond_one : cond L m 1 = 1 := by
  rw [cond_apply, Matrix.one_mul, half_mul_half hL, low_scalar hm hs.exp, partition_real hL, smul_smul]
  have h1 : ((partition L : ℝ) : ℂ) / 2 ^ N = ((lam L : ℝ) : ℂ) := by unfold lam; push_cast; rfl
  rw [h1, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (lam_pos hL).ne'), one_smul]

theorem cond_scalar (c : ℂ) : cond L m (c • 1) = c • 1 := by rw [map_smul, cond_one hL hs hm]

theorem cond_norm {W : Physical N} (hW : IsSelfAdjoint W) : ‖cond L m W‖ ≤ ‖W‖ := by
  refine norm_le_of (cond_self hL hW) (norm_nonneg _) ?_ ?_
  · rw [← cond_scalar hL hs hm]; exact cond_mono hL (neg_le_scalar hW)
  · rw [← cond_scalar hL hs hm]; exact cond_mono hL (le_scalar hW)

theorem cond_supp {n : ℕ} (hn : m ≤ n) {W : Physical N} (hW : Supp {k | k < n} W) :
    Supp {k | m ≤ k ∧ k < n} (cond L m W) := by
  have h1 : Supp {k | k < n} (half L) := hs.half.left hn
  rw [cond_apply]
  exact (low_supp hm n (h1.mul (hW.mul h1))).smul _

variable {R : Physical N} (hR : IsSelfAdjoint R) (hRs : Supp {k | m ≤ k} R)
include hR hRs

theorem trace_cond (W : Physical N) :
    (NormedSpace.exp (L + R) * W).trace = ((lam L : ℝ) : ℂ) * (NormedSpace.exp R * cond L m W).trace := by
  let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
  have hc : Commute L R := comm_of_sep m hs hRs
  have hc1 : Commute (half L) (NormedSpace.exp R) := comm_of_sep m hs.half hRs.exp
  have h0 : ((lam L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lam_pos hL).ne'
  have h1 := trace_low hm hRs.exp (Supp.one (s := {k | m ≤ k}) (N := N)) (half L * (W * half L))
  rw [Matrix.mul_one, Matrix.mul_one] at h1
  rw [cond_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, ← h1,
    NormedSpace.exp_add_of_commute hc, ← half_mul_half hL]
  calc (half L * half L * NormedSpace.exp R * W).trace = (half L * (half L * NormedSpace.exp R * W)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (half L * NormedSpace.exp R * W * half L).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [hc1.eq]; simp only [Matrix.mul_assoc]

/-- The mean for L + R is the mean for R of the conditional expectation. -/
theorem mean_cond (W : Physical N) : mean (L + R) W = mean R (cond L m W) := by
  have h0 : ((lam L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lam_pos hL).ne'
  have h1 := trace_cond hL hs hm hR hRs 1
  rw [cond_one hL hs hm, Matrix.mul_one, Matrix.mul_one, partition_real (hL.add hR), partition_real hR] at h1
  rw [mean_eq, mean_eq, trace_cond hL hs hm hR hRs W, h1, mul_inv]
  field_simp

/-- On operators of the sites < m the conditional expectation is the mean. -/
theorem cond_left {X : Physical N} (hX : Supp {k | k < m} X) : cond L m X = mean (L + R) X • (1 : Physical N) := by
  have h1 : ∃ c : ℂ, cond L m X = c • (1 : Physical N) := by
    rw [cond_apply, low_scalar hm (hs.half.mul (hX.mul hs.half)), smul_smul]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := h1
  rw [mean_cond hL hs hm hR hRs, hc, mean_smul, mean_unit hR, mul_one]

end Cond

/-! ### One more link -/

/-- The quotient of the partition functions without and with the link V. -/
def ratio (K V : Physical N) : ℝ := partition K / partition (K + V)

section Ratio
variable {V : Physical N} (hK : IsSelfAdjoint K) (hV : IsSelfAdjoint V)
include hK hV

theorem ratio_pos : 0 < ratio K V := div_pos (partition_pos hK) (partition_pos (hK.add hV))

/-- ⟨Z⟩ with the link V is κ⟨E Z E*⟩ without it. -/
theorem mean_cut (Z : Physical N) : mean (K + V) Z = ((ratio K V : ℝ) : ℂ) * mean K (cut K V * Z * (cut K V)ᴴ) := by
  have h1 : ((partition K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (partition_pos hK).ne'
  have h2 : (NormedSpace.exp (K + V) * Z).trace = (NormedSpace.exp K * (cut K V * Z * (cut K V)ᴴ)).trace := by
    rw [exp_cut hK hV, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [mean_eq, mean_eq, h2, ratio, Complex.ofReal_div]
  field_simp

theorem ratio_le {C : ℝ} (hC : ‖cutInv K V‖ ≤ C) : ratio K V ≤ C ^ 2 := by
  have h0 := partition_pos (hK.add hV)
  have h1 : (NormedSpace.exp K).trace = (NormedSpace.exp (K + V) * (cutInv K V * (cutInv K V)ᴴ)).trace := by
    rw [exp_cutInv hK hV, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : ((ratio K V : ℝ) : ℂ) = mean (K + V) (cutInv K V * (cutInv K V)ᴴ) := by
    rw [mean_eq, ← h1, partition_real hK, ratio, Complex.ofReal_div, div_eq_inv_mul]
  have h3 := mean_norm (hK.add hV) (cutInv K V * (cutInv K V)ᴴ)
  rw [← h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ratio_pos hK hV)] at h3
  refine h3.trans ((norm_mul_le _ _).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hC 2

end Ratio

/-! ### Covariances -/

/-- ⟨ZY⟩ - ⟨Z⟩⟨Y⟩. -/
def cov (K Z Y : Physical N) : ℂ := mean K (Z * Y) - mean K Z * mean K Y

theorem cov_add (K Z W Y : Physical N) : cov K (Z + W) Y = cov K Z Y + cov K W Y := by
  unfold cov; rw [Matrix.add_mul, mean_add, mean_add]; ring

theorem cov_sub (K Z W Y : Physical N) : cov K (Z - W) Y = cov K Z Y - cov K W Y := by
  unfold cov; rw [Matrix.sub_mul, mean_sub, mean_sub]; ring

theorem cov_smul (K : Physical N) (c : ℂ) (Z Y : Physical N) : cov K (c • Z) Y = c * cov K Z Y := by
  unfold cov; rw [Matrix.smul_mul, mean_smul, mean_smul]; ring

theorem cov_scalar (hK : IsSelfAdjoint K) (c : ℂ) (Y : Physical N) : cov K (c • 1) Y = 0 := by
  unfold cov; rw [Matrix.smul_mul, Matrix.one_mul, mean_smul, mean_smul, mean_unit hK]; ring

#print axioms cond_norm
#print axioms mean_cond
#print axioms cond_left
#print axioms mean_cut
#print axioms ratio_le
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
