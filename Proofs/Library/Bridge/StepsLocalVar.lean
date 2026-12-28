import Bridge.CluDec
import AnnalsGibbs.CovBond
import AnnalsGibbs.TailApprox

/-!
Variances of sums of local operators in the free chain.

`Quasi B A` says that A_i has norm at most B and is approximated up to B·2^{-s} by operators of norm at most B on the sites
i-s-1, ..., i+s+1.  By the exponential decay of correlations of `CluDec` the covariances of A_i and A_j decay exponentially in
|i-j| (`cov_pair`), and the variance of Σ A_i over N sites is at most a constant times N (`variance_le`).  Examples are the
operators X_iX_i† with X_i = ρ^{-1/2}σ_iρ^{1/2}, where σ_i removes a down spin at the site i (`quasi_shift`), and the numbers
of down spins (`quasi_number`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered Clu
variable {N : ℕ} {K : Physical N}

/-! ### Covariances -/

theorem cov_right_sub (K X Y W : Physical N) : cov K X (Y - W) = cov K X Y - cov K X W := by
  unfold cov; rw [Matrix.mul_sub, mean_sub, mean_sub]; ring

theorem cov_norm (hK : IsSelfAdjoint K) (X Y : Physical N) : ‖cov K X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  unfold cov
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h1 := (mean_norm hK (X * Y)).trans (norm_mul_le X Y)
  have h2 := mul_le_mul (mean_norm hK X) (mean_norm hK Y) (norm_nonneg _) (norm_nonneg _)
  linarith

theorem cov_swap (hK : IsSelfAdjoint K) {X Y : Physical N} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖cov K X Y‖ = ‖cov K Y X‖ := by
  have h1 : star (cov K X Y) = cov K Y X := by
    have hx : Xᴴ = X := hX
    have hy : Yᴴ = Y := hY
    unfold cov
    rw [star_sub, star_mul, ← mean_star hK, ← mean_star hK X, ← mean_star hK Y, Matrix.conjTranspose_mul, hx, hy]
  rw [← h1, norm_star]

theorem mean_sum {ι : Type*} (u : Finset ι) (F : ι → Physical N) : mean K (∑ i ∈ u, F i) = ∑ i ∈ u, mean K (F i) := by
  unfold mean
  rw [Matrix.mul_sum, Matrix.trace_sum]

theorem cov_sum {ι : Type*} (u : Finset ι) (F : ι → Physical N) :
    cov K (∑ i ∈ u, F i) (∑ i ∈ u, F i) = ∑ i ∈ u, ∑ j ∈ u, cov K (F i) (F j) := by
  unfold cov
  rw [Matrix.sum_mul, mean_sum, mean_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, mean_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Nearly local operators, one for every site. -/
def Quasi (B : ℝ) (A : ℕ → Physical N) : Prop := ∀ i, IsSelfAdjoint (A i) ∧ ‖A i‖ ≤ B ∧ ∀ s : ℕ, ∃ Z : Physical N,
  Supp {k | i ≤ k + s + 1 ∧ k ≤ i + s + 1} Z ∧ ‖Z‖ ≤ B ∧ ‖A i - Z‖ ≤ B * (2:ℝ)⁻¹ ^ s

/-- The decay of correlations of `Clu.clustering`, as a hypothesis on K. -/
def Decays (K : Physical N) (D ρ : ℝ) : Prop := ∀ p l : ℕ, p + l ≤ N → ∀ X Y : Physical N, Supp {k | k < p} X →
  Supp {k | p + l ≤ k} Y → ‖cov K X Y‖ ≤ 6 * D * ρ ^ l * ‖X‖ * ‖Y‖

section Pair
variable (hK : IsSelfAdjoint K) {D ρ B : ℝ} (hD : 0 ≤ D) (hρ : 3/4 ≤ ρ) (hρ1 : ρ < 1) (hc : Decays K D ρ) {A : ℕ → Physical N}
  (hA : Quasi B A)
include hK hD hρ hρ1 hc hA

theorem cov_pair {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    ‖cov K (A i) (A j)‖ ≤ 6 * (1 + D) * B ^ 2 * ρ ^ ((j-i)/4) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hA 0).2.1
  have hρ0 : 0 < ρ := by linarith
  generalize hs : (j-i)/4 = s
  by_cases h3 : 3 ≤ s
  · obtain ⟨Z, hZ, hZ1, hZ2⟩ := (hA i).2.2 s
    obtain ⟨W, hW, hW1, hW2⟩ := (hA j).2.2 s
    obtain ⟨l, hl⟩ : ∃ l, i + s + 2 + l = j - s - 1 := ⟨j - s - 1 - (i+s+2), by omega⟩
    have h1 : ‖cov K Z W‖ ≤ 6 * D * ρ ^ s * B * B := by
      have h2 := hc (i+s+2) l (by omega) Z W (hZ.mono fun k hk => by
        have := hk.2; simp only [Set.mem_ofPred_eq]; omega) (hW.mono fun k hk => by
        have := hk.1; simp only [Set.mem_ofPred_eq]; omega)
      refine h2.trans ?_
      have h4 : ρ ^ l ≤ ρ ^ s := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      gcongr
    have h2 : ‖cov K (A i - Z) (A j)‖ ≤ 2 * (B * (2:ℝ)⁻¹ ^ s) * B := (cov_norm hK _ _).trans (by
      have := (hA j).2.1
      gcongr)
    have h4 : ‖cov K Z (A j - W)‖ ≤ 2 * B * (B * (2:ℝ)⁻¹ ^ s) := (cov_norm hK _ _).trans (by gcongr)
    have h5 : cov K (A i) (A j) = cov K (A i - Z) (A j) + cov K Z (A j - W) + cov K Z W := by
      rw [cov_sub, cov_right_sub]; ring
    have h6 : (2:ℝ)⁻¹ ^ s ≤ ρ ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) s
    rw [h5]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h2 h4)) h1).trans ?_)
    have h7 : B * B * (2:ℝ)⁻¹ ^ s ≤ B * B * ρ ^ s := by gcongr
    have h8 : 0 ≤ B * B * ρ ^ s := by positivity
    nlinarith
  · have h1 : ‖cov K (A i) (A j)‖ ≤ 2 * B * B := (cov_norm hK _ _).trans (by
      have := (hA i).2.1
      have := (hA j).2.1
      gcongr)
    have h2 : (1:ℝ)/3 ≤ ρ ^ s := by
      have h4 : ρ ^ 2 ≤ ρ ^ s := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      nlinarith
    have h5 : B ^ 2 * (1/3) ≤ B ^ 2 * ρ ^ s := by gcongr
    have h6 : 0 ≤ D * (B ^ 2 * ρ ^ s) := by positivity
    nlinarith

omit hK hD hc hA in
theorem sum_quarter (n : ℕ) : ∑ l ∈ range n, ρ ^ (l/4) ≤ 4 / (1 - ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ∀ m : ℕ, ∑ l ∈ range (4*m), ρ ^ (l/4) = 4 * ∑ r ∈ range m, ρ ^ r := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun r => ρ ^ r)]
      have h2 : ∑ x ∈ range 4, ρ ^ ((4*m+x)/4) = ∑ _x ∈ range 4, ρ ^ m := sum_congr rfl fun x hx => by
        have := mem_range.1 hx
        congr 1
        omega
      rw [h2, sum_const, card_range, nsmul_eq_mul]
      push_cast; ring
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show n ≤ 4*n by omega)) fun _ _ _ => by positivity).trans ?_
  rw [h1, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
  exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun _ _ => by positivity

theorem row_le {i : ℕ} (hi : i < N) :
    ∑ j ∈ range N, ‖cov K (A i) (A j)‖ ≤ 6 * (1 + D) * B ^ 2 * (8 / (1 - ρ)) := by
  have hC : 0 ≤ 6 * (1 + D) * B ^ 2 := by positivity
  have hρ0 : 0 < ρ := by linarith
  have h1 : ∑ j ∈ range i, ‖cov K (A i) (A j)‖ ≤ 6 * (1 + D) * B ^ 2 * (4 / (1 - ρ)) := by
    calc _ ≤ ∑ j ∈ range i, 6 * (1 + D) * B ^ 2 * ρ ^ ((i-1-j)/4) := sum_le_sum fun j hj => by
          have hj' := mem_range.1 hj
          rw [cov_swap hK (hA i).1 (hA j).1]
          refine (cov_pair hK hD hρ hρ1 hc hA hj'.le hi).trans (mul_le_mul_of_nonneg_left ?_ hC)
          exact pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      _ ≤ _ := by
        rw [← mul_sum, sum_range_reflect (fun l => ρ ^ (l/4)) i]
        exact mul_le_mul_of_nonneg_left (sum_quarter hρ hρ1 i) hC
  have h2 : ∑ j ∈ Ico i N, ‖cov K (A i) (A j)‖ ≤ 6 * (1 + D) * B ^ 2 * (4 / (1 - ρ)) := by
    calc _ ≤ ∑ j ∈ Ico i N, 6 * (1 + D) * B ^ 2 * ρ ^ ((j-i)/4) := sum_le_sum fun j hj =>
          cov_pair hK hD hρ hρ1 hc hA (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
      _ ≤ _ := by
        rw [← mul_sum, sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (sum_quarter hρ hρ1 _) hC
  rw [← sum_range_add_sum_Ico _ hi.le]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- The variance of the sum over the sites is at most a constant times N. -/
theorem variance_le : let Y := ∑ i ∈ range N, A i
    (mean K ((Y - ((mean K Y).re : ℂ) • 1) * (Y - ((mean K Y).re : ℂ) • 1))).re ≤ 6 * (1 + D) * B ^ 2 * (8 / (1 - ρ)) * N := by
  intro Y
  have hY : IsSelfAdjoint Y := isSelfAdjoint_sum _ fun i _ => (hA i).1
  have h1 : mean K ((Y - ((mean K Y).re : ℂ) • 1) * (Y - ((mean K Y).re : ℂ) • 1)) = cov K Y Y := by
    have h2 : ((mean K Y).re : ℂ) = mean K Y := (mean_real hK hY).symm
    rw [h2, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, mean_sub, mean_sub,
      mean_smul, mean_smul, mean_sub, mean_smul, mean_unit hK]
    unfold cov
    ring
  rw [h1, cov_sum]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum fun i hi => (norm_sum_le _ _).trans (row_le hK hD hρ hρ1 hc hA (mem_range.1 hi))).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring
end Pair

/-! ### Conjugation with the Gibbs weight -/

section Conjugation
variable (b z Δ : ℝ) {J : ℝ} (hJ : size b z Δ ≤ J)
include hJ

/-- ρ^{-1/2}Vρ^{1/2} for an operator V at one site: the norm and the local approximations. -/
theorem conj_quasi (i : ℕ) {V : Physical N} (hV : Supp {i} V) (hn : ‖V‖ ≤ 1) :
    ‖conjugate (freeExponent b z Δ N) V (2:ℝ)⁻¹‖ ≤ majorant (4*J) 2 (2:ℝ)⁻¹ ∧ ∀ s : ℕ, ∃ Z : Physical N,
      Supp {k | i ≤ k + s + 1 ∧ k ≤ i + s + 1} Z ∧ ‖Z‖ ≤ majorant (4*J) 2 (2:ℝ)⁻¹ ∧
      ‖conjugate (freeExponent b z Δ N) V (2:ℝ)⁻¹ - Z‖ ≤ 4 * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ * (2:ℝ)⁻¹ ^ s := by
  have hJ0 : 0 ≤ J := (size_nonneg b z Δ).trans hJ
  have hu : (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹ := ⟨by norm_num, le_rfl⟩
  have h4 : 4 * ((({(i:ℤ)} : Finset ℤ).card : ℕ) : ℝ) * J ≤ 4 * J := by simp
  have hT : ∀ k ∈ indices N, ‖term b z Δ N 0 k‖ ≤ J := fun k _ => (term_norm b z Δ N 0 k).trans hJ
  have hR : ∀ k ∈ indices N, ∀ j ∈ indices N, 1 < |k-j| → Commute (term b z Δ N 0 k) (term b z Δ N 0 j) :=
    fun k hk j hj => term_commute b z Δ 0 hk hj
  have hm : V ∈ supported (indices N) {(i:ℤ)} (term b z Δ N 0) 2 := by
    intro k hk hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hk
    have h1 : ¬ |(m:ℤ) - i| < 2 := fun h2 => hn' (mem_filter.2 ⟨hk, i, mem_singleton_self _, by exact_mod_cast h2⟩)
    rw [abs_lt] at h1
    change Commute V (masked b z Δ N 0 (Int.toNat (m:ℤ)))
    rw [Int.toNat_natCast]
    exact masked_comm b z Δ (hV m (by simp only [Set.mem_singleton_iff]; omega))
      (hV (m+1) (by simp only [Set.mem_singleton_iff]; omega)) 0
  have he : freeExponent b z Δ N = ∑ k ∈ indices N, term b z Δ N 0 k := sum_term b z Δ N 0
  have hp : ∀ C : ℝ, 0 ≤ majorant C 2 (2:ℝ)⁻¹ := fun C => (Real.exp_pos _).le
  refine ⟨?_, fun s => ⟨conjugate (cutAt (indices N) {(i:ℤ)} (term b z Δ N 0) (s+1)) V (2:ℝ)⁻¹, ?_, ?_, ?_⟩⟩
  · have h1 := uniform_conjugate (by positivity : (0:ℝ) ≤ 4*J) (bond_commutator hJ0 h4 hT hR) 2 V hm _ hu
    rw [← he, one_mul] at h1
    exact h1.trans (mul_le_of_le_one_left (hp _) hn)
  · have h1 : Supp {k | i ≤ k + s + 1 ∧ k ≤ i + s + 1} (cutAt (indices N) {(i:ℤ)} (term b z Δ N 0) (s+1)) := by
      refine Supp.sum fun k hk => ?_
      obtain ⟨h1, j, hj, h2⟩ := mem_filter.1 hk
      obtain ⟨m, hm, rfl⟩ := mem_image.1 h1
      rw [mem_singleton] at hj
      subst hj
      rw [abs_lt] at h2
      intro x hx a c
      change Commute (masked b z Δ N 0 (Int.toNat (m:ℤ))) _
      rw [Int.toNat_natCast]
      refine masked_away b z Δ 0 (fun h3 => hx ?_) (fun h3 => hx ?_) a c <;> simp only [Set.mem_ofPred_eq] <;> omega
    unfold conjugate
    exact ((h1.neg.rsmul _).exp.mul (hV.mono fun k hk => by
      rw [Set.mem_singleton_iff] at hk; simp only [Set.mem_ofPred_eq]; omega)).mul (h1.rsmul _).exp
  · exact (cut_estimate hJ0 h4 hT hR (s+1) 2 V hm _ hu).trans (mul_le_of_le_one_left (hp _) hn)
  · have h1 := cut_tail hJ0 h4 hT hR (s+1) 2 V hm _ hu
    rw [← he] at h1
    have h2 : tailWeight (s+1) 2 ≤ 4 * (2:ℝ)⁻¹ ^ s := by
      unfold tailWeight
      rcases s with _ | s
      · norm_num
      · rw [show s + 1 + 1 - 2 = s by omega, pow_succ]
        nlinarith [pow_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹) s]
    have h0 : 0 ≤ tailWeight (s+1) 2 := by unfold tailWeight; positivity
    refine h1.trans ?_
    calc tailWeight (s+1) 2 * ‖V‖ * majorant (2*(4*J)) 2 (2:ℝ)⁻¹
        ≤ 4 * (2:ℝ)⁻¹ ^ s * 1 * majorant (2*(4*J)) 2 (2:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul h2 hn (norm_nonneg _) (by positivity)) (hp _)
      _ = _ := by ring
end Conjugation

#print axioms variance_le
#print axioms conj_quasi
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
