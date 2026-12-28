import Bridge.CluMean

/-!
One step of the contraction along the chain.

Let X ≥ 0 act on the sites < p of the chain that starts at a, and Y on the sites ≥ p + ℓ.  Cut the link j = p + r.  The mean of
XY is, up to an exponentially small error, the mean of `trans s X` * Y for the chain that starts at j + 1 (`trans_approx`).  For
s = r the operator E_s commutes with X, and `trans r X` lies between two positive multiples of its mean (`trans_bounds`).
Subtracting the smaller multiple of the identity removes a fixed fraction of the mean and does not change covariances.  Hence, if
two such X have the same mean m, the difference of their means with Y is estimated by the same difference for shorter distances
with a factor smaller than one (`CluDec`).  The corrections for s > r are of order 2^{-s} (`trans_diff`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N}

/-! ### The estimate for one distance -/

/-- The estimate for the distance ℓ: two positive operators of the sites < p with the same mean m and with norms at most T m have
nearly the same means with an operator on the sites ≥ p + ℓ. -/
def Dec (h : ℕ → Physical N) (T D ρ : ℝ) (l : ℕ) : Prop :=
  ∀ (a p : ℕ) (X X' Y : Physical N) (m : ℝ), a ≤ p → p + l ≤ N → Supp {k | k < p} X → Supp {k | k < p} X' →
    Supp {k | p + l ≤ k} Y → 0 ≤ X → 0 ≤ X' → mean (ham h a N) X = (m:ℂ) → mean (ham h a N) X' = (m:ℂ) → ‖X‖ ≤ T * m →
    ‖X'‖ ≤ T * m → ‖mean (ham h a N) (X * Y) - mean (ham h a N) (X' * Y)‖ ≤ D * ρ ^ l * m * ‖Y‖

section Use
variable {T D ρ : ℝ} {l a p : ℕ} (hh : Links J h) (H : Dec h T D ρ l) (hap : a ≤ p) (hN : p + l ≤ N)
include hh H hap hN

/-- The estimate for operators with different means, in terms of covariances. -/
theorem cov_pair (hT : 1 ≤ T) {X X' Y : Physical N} (hX : 0 ≤ X) (hX' : 0 ≤ X') (hs : Supp {k | k < p} X)
    (hs' : Supp {k | k < p} X') (hY : Supp {k | p + l ≤ k} Y) {n n' M : ℝ} (hn : mean (ham h a N) X = (n:ℂ))
    (hn' : mean (ham h a N) X' = (n':ℂ)) (hb : ‖X‖ ≤ T * n) (hb' : ‖X'‖ ≤ T * n') (hM : n ≤ M) (hM' : n' ≤ M) :
    ‖cov (ham h a N) X Y - cov (ham h a N) X' Y‖ ≤ D * ρ ^ l * M * ‖Y‖ := by
  have hK : IsSelfAdjoint (ham h a N) := ham_self hh a N
  have key : ∀ {Z : Physical N} {c : ℝ}, 0 ≤ Z → Supp {k | k < p} Z → mean (ham h a N) Z = (c:ℂ) → ‖Z‖ ≤ T * c → c ≤ M →
      0 ≤ Z + ((M - c : ℝ) : ℂ) • (1 : Physical N) ∧ Supp {k | k < p} (Z + ((M - c : ℝ) : ℂ) • (1 : Physical N)) ∧
      mean (ham h a N) (Z + ((M - c : ℝ) : ℂ) • (1 : Physical N)) = (M:ℂ) ∧
      ‖Z + ((M - c : ℝ) : ℂ) • (1 : Physical N)‖ ≤ T * M ∧
      cov (ham h a N) (Z + ((M - c : ℝ) : ℂ) • (1 : Physical N)) Y = cov (ham h a N) Z Y := by
    intro Z c h1 h2 h3 h4 h5
    have h6 : 0 ≤ M - c := sub_nonneg.2 h5
    refine ⟨add_nonneg h1 ?_, h2.add (Supp.scalar _), ?_, ?_, ?_⟩
    · have := scalar_mono (N := N) h6
      rwa [Complex.ofReal_zero, zero_smul] at this
    · rw [mean_add, mean_smul, mean_unit hK, h3]; push_cast; ring
    · refine (norm_add_le _ _).trans ?_
      rw [norm_scalar, abs_of_nonneg h6]
      nlinarith
    · rw [cov_add, cov_scalar hK, add_zero]
  obtain ⟨a1, a2, a3, a4, a5⟩ := key hX hs hn hb hM
  obtain ⟨b1, b2, b3, b4, b5⟩ := key hX' hs' hn' hb' hM'
  have h1 := H a p _ _ Y M hap hN a2 b2 hY a1 b1 a3 b3 a4 b4
  rw [← a5, ← b5]
  unfold cov
  rw [a3, b3, sub_sub_sub_cancel_right]
  exact h1

/-- The covariance of a small operator. -/
theorem cov_small (hT : 3 ≤ T) {Z Y : Physical N} (hZ : IsSelfAdjoint Z) (hs : Supp {k | k < p} Z)
    (hY : Supp {k | p + l ≤ k} Y) {ζ : ℝ} (hζ : ‖Z‖ ≤ ζ) : ‖cov (ham h a N) Z Y‖ ≤ D * ρ ^ l * (3 * ζ) * ‖Y‖ := by
  have hK : IsSelfAdjoint (ham h a N) := ham_self hh a N
  have h0 : 0 ≤ ζ := (norm_nonneg _).trans hζ
  have h1 : |(mean (ham h a N) Z).re| ≤ ζ := (Complex.abs_re_le_norm _).trans ((mean_norm hK Z).trans hζ)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have hX : ((ζ:ℝ):ℂ) • (1 : Physical N) ≤ Z + ((2 * ζ : ℝ) : ℂ) • (1 : Physical N) := by
    have e1 := (scalar_mono (N := N) (neg_le_neg hζ)).trans (neg_le_scalar hZ)
    have e2 := add_le_add_left e1 (((2 * ζ : ℝ) : ℂ) • (1 : Physical N))
    refine le_trans (le_of_eq ?_) e2
    rw [← add_smul]; congr 1; push_cast; ring
  have hX0 : 0 ≤ Z + ((2 * ζ : ℝ) : ℂ) • (1 : Physical N) := by
    refine le_trans ?_ hX
    have := scalar_mono (N := N) h0
    rwa [Complex.ofReal_zero, zero_smul] at this
  have hm : mean (ham h a N) (Z + ((2 * ζ : ℝ) : ℂ) • (1 : Physical N)) = (((mean (ham h a N) Z).re + 2 * ζ : ℝ) : ℂ) := by
    rw [mean_add, mean_smul, mean_unit hK, mean_real hK hZ, Complex.ofReal_re]; push_cast; ring
  have hm' : mean (ham h a N) ((((mean (ham h a N) Z).re + 2 * ζ : ℝ) : ℂ) • (1 : Physical N)) =
      (((mean (ham h a N) Z).re + 2 * ζ : ℝ) : ℂ) := by rw [mean_smul, mean_unit hK, mul_one]
  have hpos : 0 ≤ (((mean (ham h a N) Z).re + 2 * ζ : ℝ) : ℂ) • (1 : Physical N) := by
    have := scalar_mono (N := N) (show (0:ℝ) ≤ (mean (ham h a N) Z).re + 2 * ζ by linarith)
    rwa [Complex.ofReal_zero, zero_smul] at this
  have h4 := cov_pair hh H hap hN (by linarith) hX0 hpos (hs.add (Supp.scalar _)) (Supp.scalar _) hY hm hm'
    (by
      refine (norm_add_le _ _).trans ?_
      rw [norm_scalar, abs_of_nonneg (by linarith)]
      nlinarith)
    (by
      rw [norm_scalar, abs_of_nonneg (by linarith)]
      nlinarith) (M := 3 * ζ) (by linarith) (by linarith)
  rwa [cov_add, cov_scalar hK, cov_scalar hK, add_zero, sub_zero] at h4

end Use

/-! ### The operator to the right of the cut -/

/-- The local approximation of E for the link j. -/
def loc (h : ℕ → Physical N) (a j s : ℕ) : Physical N := cut (win h a j s) (h j)

/-- The operator on the sites > j that replaces X. -/
def trans (h : ℕ → Physical N) (a j s : ℕ) (X : Physical N) : Physical N :=
  ((ratio (rest h a j) (h j) : ℝ) : ℂ) • cond (ham h a j) (j+1) (loc h a j s * X * (loc h a j s)ᴴ)

theorem sandwich (A B Z : Physical N) {C δ : ℝ} (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) (hδ : ‖A - B‖ ≤ δ) :
    ‖A * Z * Aᴴ - B * Z * Bᴴ‖ ≤ 2 * C * δ * ‖Z‖ := by
  have e : A * Z * Aᴴ - B * Z * Bᴴ = (A - B) * Z * Aᴴ + B * Z * (A - B)ᴴ := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  have h0 : 0 ≤ C := (norm_nonneg _).trans hA
  have h0' : 0 ≤ δ := (norm_nonneg _).trans hδ
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(A - B) * Z * Aᴴ‖ ≤ δ * ‖Z‖ * C := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))) hA (norm_nonneg _) (by positivity)
  have h2 : ‖B * Z * (A - B)ᴴ‖ ≤ C * ‖Z‖ * δ := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hδ (norm_nonneg _) (by positivity)
  linarith

section Cut
variable (hh : Links J h) {a j : ℕ} (haj : a ≤ j) (hj : j < N)
include hh haj hj

theorem rest_self : IsSelfAdjoint (rest h a j) := (ham_self hh a j).add (ham_self hh (j+1) N)

theorem ratio_bound : 0 < ratio (rest h a j) (h j) ∧ ratio (rest h a j) (h j) ≤ size J ^ 2 :=
  ⟨ratio_pos (rest_self hh haj hj) (hh.self j), ratio_le (rest_self hh haj hj) (hh.self j) (cut_norm hh haj hj).2⟩

theorem loc_norm (s : ℕ) : ‖loc h a j s‖ ≤ size J := (win_norm hh haj hj s).1

theorem rest_mean (W : Physical N) : mean (rest h a j) W = mean (ham h (j+1) N) (cond (ham h a j) (j+1) W) :=
  mean_cond (ham_self hh a j) (ham_left hh a j) hj (ham_self hh (j+1) N) (ham_right hh (j+1) N) W

theorem trans_self (s : ℕ) {X : Physical N} (hX : IsSelfAdjoint X) : IsSelfAdjoint (trans h a j s X) := by
  refine smul_self _ (cond_self (ham_self hh a j) ?_)
  change (loc h a j s * X * (loc h a j s)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, show Xᴴ = X from hX,
    Matrix.mul_assoc]

theorem loc_left (s : ℕ) : Supp {k | k < j + s + 2} (loc h a j s) := (cut_win_supp hh a j s).mono fun k hk => by
  have := hk.2
  simp only [Set.mem_ofPred_eq]
  omega

theorem trans_supp (s : ℕ) {p : ℕ} (hp : p ≤ j + s + 2) {X : Physical N} (hX : Supp {k | k < p} X) :
    Supp {k | k < j + s + 2} (trans h a j s X) := by
  have h1 := loc_left hh haj hj s
  have h2 : Supp {k | k < j + s + 2} (loc h a j s * X * (loc h a j s)ᴴ) := (h1.mul (hX.left hp)).mul h1.star
  have h3 := cond_supp (ham_self hh a j) (ham_left hh a j) hj (by omega) h2
  have h4 : Supp {k | k < j + s + 2} (cond (ham h a j) (j+1) (loc h a j s * X * (loc h a j s)ᴴ)) := by
    refine Supp.mono ?_ h3
    intro k hk
    exact hk.2
  exact h4.smul _

/-- The mean of the transferred operator with an observable far to the right. -/
theorem trans_mean (s : ℕ) {X Y : Physical N} (hY : Supp {k | j + s + 2 ≤ k} Y) :
    mean (ham h (j+1) N) (trans h a j s X * Y) =
      ((ratio (rest h a j) (h j) : ℝ) : ℂ) * mean (rest h a j) (loc h a j s * (X * Y) * (loc h a j s)ᴴ) := by
  have h1 : Commute (loc h a j s)ᴴ Y := comm_of_sep _ (loc_left hh haj hj s).star hY
  have h2 : loc h a j s * (X * Y) * (loc h a j s)ᴴ = loc h a j s * X * (loc h a j s)ᴴ * Y := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Y, ← h1.eq, Matrix.mul_assoc _ (loc h a j s)ᴴ Y]
  rw [rest_mean hh haj hj, h2, cond_mul (ham_self hh a j) (ham_left hh a j) (hY.right (by omega)), trans, Matrix.smul_mul,
    mean_smul]

/-- The mean of XY is the mean of the transferred operator with Y, up to an exponentially small error. -/
theorem trans_approx (s : ℕ) {X Y : Physical N} (hY : Supp {k | j + s + 2 ≤ k} Y) :
    ‖mean (ham h a N) (X * Y) - mean (ham h (j+1) N) (trans h a j s X * Y)‖ ≤
      2 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * ‖X‖ * ‖Y‖ := by
  obtain ⟨h1, h2⟩ := ratio_bound hh haj hj
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  rw [trans_mean hh haj hj s hY, ham_cut h haj hj, mean_cut (rest_self hh haj hj) (hh.self j), ← mul_sub, ← mean_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  have h3 := (mean_norm (rest_self hh haj hj) _).trans
    (sandwich _ _ (X * Y) (cut_norm hh haj hj).1 (loc_norm hh haj hj s) (cut_close hh haj hj s))
  refine (mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans ?_
  have h4 : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := norm_mul_le _ _
  calc size J ^ 2 * (2 * size J * (tail J * (2:ℝ)⁻¹ ^ s) * ‖X * Y‖)
      ≤ size J ^ 2 * (2 * size J * (tail J * (2:ℝ)⁻¹ ^ s) * (‖X‖ * ‖Y‖)) := by gcongr
    _ = _ := by ring

theorem trans_diff (s : ℕ) {X : Physical N} (hX : IsSelfAdjoint X) :
    ‖trans h a j (s+1) X - trans h a j s X‖ ≤ 4 * size J ^ 3 * tail J * (2:ℝ)⁻¹ ^ s * ‖X‖ := by
  obtain ⟨h1, h2⟩ := ratio_bound hh haj hj
  have hS := size_pos J
  have ht := tail_nonneg hh.nonneg
  have h3 : ‖loc h a j (s+1) - loc h a j s‖ ≤ 2 * (tail J * (2:ℝ)⁻¹ ^ s) := by
    have e1 := cut_close hh haj hj (s+1)
    have e2 := cut_close hh haj hj s
    have e3 : loc h a j (s+1) - loc h a j s =
        (cut (rest h a j) (h j) - loc h a j s) - (cut (rest h a j) (h j) - loc h a j (s+1)) := by abel
    have e4 : tail J * (2:ℝ)⁻¹ ^ (s+1) ≤ tail J * (2:ℝ)⁻¹ ^ s := by
      rw [pow_succ]
      nlinarith [mul_nonneg ht (pow_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) s)]
    rw [e3]
    refine (norm_sub_le _ _).trans ?_
    unfold loc
    linarith
  have h4 := sandwich _ _ X (loc_norm hh haj hj (s+1)) (loc_norm hh haj hj s) h3
  have hc : ∀ s, IsSelfAdjoint (loc h a j s * X * (loc h a j s)ᴴ) := fun s => by
    change (loc h a j s * X * (loc h a j s)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, show Xᴴ = X from hX,
      Matrix.mul_assoc]
  unfold trans
  rw [← smul_sub, ← map_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  have h5 := (cond_norm (ham_self hh a j) (ham_left hh a j) hj ((hc (s+1)).sub (hc s))).trans h4
  refine (mul_le_mul h2 h5 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

/-- If E_r commutes with X then the transferred operator lies between two multiples of its mean. -/
theorem trans_bounds {p r : ℕ} (hp : p + r ≤ j) {X : Physical N} (hX : 0 ≤ X) (hs : Supp {k | k < p} X) :
    (((mean (ham h (j+1) N) (trans h a j r X)).re / size J ^ 4 : ℝ) : ℂ) • (1 : Physical N) ≤ trans h a j r X ∧
    trans h a j r X ≤ ((size J ^ 4 * (mean (ham h (j+1) N) (trans h a j r X)).re : ℝ) : ℂ) • (1 : Physical N) := by
  obtain ⟨h1, h2⟩ := ratio_bound hh haj hj
  have hS := size_pos J
  have hR := ham_self hh (j+1) N
  have hL := ham_self hh a j
  set κ := ratio (rest h a j) (h j) with hκ
  set F := loc h a j r with hF
  have hc : Commute X F := comm_of_sep p hs ((cut_win_supp hh a j r).mono fun k hk => by
    have := hk.1
    simp only [Set.mem_ofPred_eq]
    omega)
  have hG : 0 ≤ F * Fᴴ := (posSemidef_self_mul_conjTranspose F).nonneg
  have hcG : Commute X (F * Fᴴ) := hc.mul_right (by
    have h3 := hc.star_star
    rwa [show star X = X from (IsSelfAdjoint.of_nonneg hX).star_eq] at h3)
  have hW : F * X * Fᴴ = X * (F * Fᴴ) := by rw [← hc.eq, Matrix.mul_assoc]
  -- the two bounds for the product
  have b1 : X ≤ ((size J ^ 2 : ℝ) : ℂ) • (X * (F * Fᴴ)) := by
    have e1 : (1 : Physical N) = F * cutInv (win h a j r) (h j) := (cut_mul_inv _ _).symm
    have e2 := factor_bound e1 (win_norm hh haj hj r).2
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at e2
    have e3 := Commute.mul_nonneg hX (sub_nonneg.2 e2) ((hcG.smul_right _).sub_right (Commute.one_right _))
    rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_nonneg] at e3
  have b2 : X * (F * Fᴴ) ≤ ((size J ^ 2 : ℝ) : ℂ) • X := by
    have e2 := factor_bound (Matrix.one_mul F).symm (loc_norm hh haj hj r)
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at e2
    have e3 := Commute.mul_nonneg hX (sub_nonneg.2 e2) (((Commute.one_right X).smul_right _).sub_right hcG)
    rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_nonneg] at e3
  -- the conditional expectation of X is a multiple of the identity
  have hK := rest_self hh haj hj
  set y := (mean (rest h a j) X).re with hy
  have c1 : cond (ham h a j) (j+1) X = ((y:ℝ):ℂ) • (1 : Physical N) := by
    rw [hy, ← mean_real hK (IsSelfAdjoint.of_nonneg hX)]
    exact cond_left hL (ham_left hh a j) hj hR (ham_right hh (j+1) N) (hs.left (by omega))
  have c2 := cond_mono (m := j+1) hL b1
  have c3 := cond_mono (m := j+1) hL b2
  rw [map_smul, c1] at c2 c3
  have d0 : trans h a j r X = ((κ:ℝ):ℂ) • cond (ham h a j) (j+1) (X * (F * Fᴴ)) := by
    unfold trans; rw [← hF, hW]
  have d1 : ((κ * y : ℝ) : ℂ) • (1 : Physical N) ≤ ((size J ^ 2 : ℝ) : ℂ) • trans h a j r X := by
    have e := smul_mono c2 h1.le
    rwa [smul_smul, smul_comm, ← d0, ← Complex.ofReal_mul] at e
  have d2 : trans h a j r X ≤ ((κ * (size J ^ 2 * y) : ℝ) : ℂ) • (1 : Physical N) := by
    have e := smul_mono c3 h1.le
    rwa [← d0, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc] at e
  set μ := (mean (ham h (j+1) N) (trans h a j r X)).re with hμ
  have m1 : κ * y ≤ size J ^ 2 * μ := by
    have e := mean_mono hR d1
    rwa [mean_smul, mean_smul, mean_unit hR, mul_one, Complex.ofReal_re, Complex.re_ofReal_mul] at e
  have m2 : μ ≤ κ * (size J ^ 2 * y) := by
    have e := mean_mono hR d2
    rwa [mean_smul, mean_unit hR, mul_one, Complex.ofReal_re] at e
  constructor
  · have e1 : ((μ / size J ^ 2 : ℝ) : ℂ) • (1 : Physical N) ≤ ((size J ^ 2 : ℝ) : ℂ) • trans h a j r X := by
      refine (scalar_mono ?_).trans d1
      rw [div_le_iff₀ (by positivity)]
      linarith
    have e2 := smul_mono e1 (inv_nonneg.2 (sq_nonneg (size J)))
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
      one_smul] at e2
    refine le_trans (scalar_mono (le_of_eq ?_)) e2
    field_simp
  · refine d2.trans (scalar_mono ?_)
    have : size J ^ 2 * (κ * y) ≤ size J ^ 2 * (size J ^ 2 * μ) := mul_le_mul_of_nonneg_left m1 (sq_nonneg _)
    nlinarith

end Cut

#print axioms cov_pair
#print axioms cov_small
#print axioms trans_mean
#print axioms trans_approx
#print axioms trans_diff
#print axioms trans_bounds
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
