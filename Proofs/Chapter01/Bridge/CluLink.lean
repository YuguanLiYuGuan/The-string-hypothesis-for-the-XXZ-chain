import Bridge.CluDec
import StringsIX.CompactIXCited

/-!
`BergamaschiChen B` for every B > 0, without a premise.

StringsIX takes two finite-volume estimates for open chains of links from the preprint arXiv:2510.08533v2: exponential decay of
correlations (`LinkClustering`) and the small influence of distant links on a prefix (`PrefixEstimate`).  The first is
`clustering` of `CluDec`.  For the second one removes the link j = d+q-1 behind the prefix of d+q sites: the mean without this
link is the mean of the shorter chain, and the two means differ by a covariance of X with a local operator near the link j, up to
an exponentially small error (`link_effect`).  The result is `bergamaschiChen`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
open XXZ.StringsIX.Resonance.Model (LinkChain LinkClustering PrefixEstimate marginalError BergamaschiChen)
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N}

/-! ### The effect of one link on the means of a prefix -/

/-- The chain with the link j removed. -/
def drop (h : ℕ → Physical N) (j : ℕ) : ℕ → Physical N := fun i => if i = j then 0 else h i

theorem drop_links (hh : Links J h) (j : ℕ) : Links J (drop h j) where
  self i := by unfold drop; split; exacts [IsSelfAdjoint.zero _, hh.self i]
  norm i := by unfold drop; split; exacts [by rw [norm_zero]; exact hh.nonneg, hh.norm i]
  supp i := by unfold drop; split; exacts [Supp.zero, hh.supp i]

theorem drop_ham (h : ℕ → Physical N) {j : ℕ} (hj : j < N) : ham (drop h j) 0 N = rest h 0 j := by
  have h1 : ham (drop h j) 0 N = rest (drop h j) 0 j + drop h j j := ham_cut _ (Nat.zero_le j) hj
  have h2 : drop h j j = 0 := by unfold drop; exact ite_eq_left rfl
  have h3 : rest (drop h j) 0 j = rest h 0 j := by
    unfold rest ham
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := (Finset.mem_Ico.1 hi).2
      unfold drop
      exact ite_eq_right (by omega)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := (Finset.mem_Ico.1 hi).1
      unfold drop
      exact ite_eq_right (by omega)
  rw [h1, h2, add_zero, h3]

/-- The change of a mean caused by one more link V, if E is close to an operator F that commutes with X. -/
theorem one_link {K V F X : Physical N} (hK : IsSelfAdjoint K) (hV : IsSelfAdjoint V) {S δ c : ℝ} (hE1 : ‖cut K V‖ ≤ S)
    (hE2 : ‖cutInv K V‖ ≤ S) (hF1 : ‖F‖ ≤ S) (hEF : ‖cut K V - F‖ ≤ δ) (hc : Commute X F)
    (hcov : ‖cov K X (F * 1 * Fᴴ)‖ ≤ c * ‖X‖) :
    ‖mean (K + V) X - mean K X‖ ≤ S ^ 2 * (4 * S * δ + c) * ‖X‖ := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hF1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hEF
  have h1 := ratio_pos hK hV
  have h2 := ratio_le hK hV hE2
  have e1 := mean_cut hK hV X
  have e2 := mean_cut hK hV 1
  rw [mean_unit (hK.add hV)] at e2
  generalize cut K V = E at *
  generalize ratio K V = κ at *
  have e3 : F * X * Fᴴ = X * (F * 1 * Fᴴ) := by rw [← hc.eq, Matrix.mul_one, Matrix.mul_assoc]
  have e4 : mean (K + V) X - mean K X = (κ:ℂ) * (mean K (E * X * Eᴴ - F * X * Fᴴ) -
      mean K X * mean K (E * 1 * Eᴴ - F * 1 * Fᴴ) + cov K X (F * 1 * Fᴴ)) := by
    unfold cov
    rw [e1, mean_sub, mean_sub, ← e3]
    linear_combination (-(mean K X)) * e2
  have b1 := (mean_norm hK _).trans (sandwich E F X hE1 hF1 hEF)
  have b2 := (mean_norm hK _).trans (sandwich E F 1 hE1 hF1 hEF)
  rw [norm_unit, mul_one (2 * S * δ)] at b2
  have b4 : ‖mean K X * mean K (E * 1 * Eᴴ - F * 1 * Fᴴ)‖ ≤ ‖X‖ * (2 * S * δ) := by
    rw [norm_mul]
    exact mul_le_mul (mean_norm hK X) b2 (norm_nonneg _) (norm_nonneg _)
  rw [e4]
  generalize mean K (E * X * Eᴴ - F * X * Fᴴ) = A₁ at b1 ⊢
  generalize mean K X * mean K (E * 1 * Eᴴ - F * 1 * Fᴴ) = A₂ at b4 ⊢
  generalize cov K X (F * 1 * Fᴴ) = A₃ at hcov ⊢
  have b5 : ‖A₁ - A₂ + A₃‖ ≤ (4 * S * δ + c) * ‖X‖ := by
    have b6 := norm_add_le (A₁ - A₂) A₃
    have b7 := norm_sub_le A₁ A₂
    nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1, mul_assoc]
  exact mul_le_mul h2 b5 (norm_nonneg _) (by positivity)

/-- The mean of an operator on the sites < d changes by an exponentially small amount if the link j is removed. -/
theorem link_effect (hh : Links J h) {ρ D : ℝ} (hρ0 : 0 ≤ ρ) (hD : 0 ≤ D)
    (H : ∀ (h : ℕ → Physical N), Links J h → ∀ (p l : ℕ), p + l ≤ N → ∀ X Y : Physical N, Supp {k | k < p} X →
      Supp {k | p + l ≤ k} Y → ‖cov (ham h 0 N) X Y‖ ≤ 6 * D * ρ ^ l * ‖X‖ * ‖Y‖)
    {d j s l : ℕ} (hj : j < N) (hs : d + l + s ≤ j) {X : Physical N} (hX : Supp {k | k < d} X) :
    ‖mean (ham h 0 N) X - mean (rest h 0 j) X‖ ≤
      size J ^ 2 * (4 * size J * (tail J * (2:ℝ)⁻¹ ^ s) + 6 * D * ρ ^ l * size J ^ 2) * ‖X‖ := by
  have hF1 : ‖loc h 0 j s‖ ≤ size J := loc_norm hh (Nat.zero_le j) hj s
  have hFs : Supp {k | d + l ≤ k} (loc h 0 j s) := (cut_win_supp hh 0 j s).mono fun k hk => by
    have := hk.1
    simp only [Set.mem_ofPred_eq]
    omega
  have hcov : ‖cov (rest h 0 j) X (loc h 0 j s * 1 * (loc h 0 j s)ᴴ)‖ ≤ 6 * D * ρ ^ l * size J ^ 2 * ‖X‖ := by
    have h3 := H (drop h j) (drop_links hh j) d l (by omega) X _ hX ((hFs.mul Supp.one).mul hFs.star)
    rw [drop_ham h hj] at h3
    have h4 : ‖loc h 0 j s * 1 * (loc h 0 j s)ᴴ‖ ≤ size J ^ 2 := by
      rw [Matrix.mul_one]
      refine (norm_mul_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hF1 2
    calc _ ≤ 6 * D * ρ ^ l * ‖X‖ * ‖loc h 0 j s * 1 * (loc h 0 j s)ᴴ‖ := h3
      _ ≤ 6 * D * ρ ^ l * ‖X‖ * size J ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  rw [ham_cut h (Nat.zero_le j) hj]
  have hE := cut_norm hh (Nat.zero_le j) hj
  exact one_link (rest_self hh (Nat.zero_le j) hj) (hh.self j) hE.1 hE.2 hF1 (cut_close hh (Nat.zero_le j) hj s)
    (comm_of_sep (d+l) (hX.left (Nat.le_add_right d l)) hFs) hcov

/-! ### Tensor factors -/

section Factors
variable {n d : ℕ}

theorem left_right (A : Physical n) (B : Physical d) : Commute (leftPart false n d A) (rightPart false n d B) := by
  change join false A 1 * join false 1 B = join false 1 B * join false A 1
  rw [join_mul, join_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

theorem left_supp (A : Physical n) : Supp {k | k < n} (leftPart false n d A) := by
  intro k hk a b
  have hk' : n ≤ k := not_lt.1 hk
  by_cases h1 : k < n + d
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk'
    have h2 := right_E false n (show i < d by omega) a b
    rw [show rightStart false n = n from rfl] at h2
    rw [← h2]
    exact left_right A _
  · rw [E_top (not_lt.1 h1)]
    exact Commute.one_right _

theorem right_supp (B : Physical d) : Supp {k | n ≤ k} (rightPart false n d B) := by
  intro k hk a b
  have hk' : k < n := not_le.1 hk
  have h2 := left_E false d hk' a b
  rw [show leftStart false d = 0 from rfl, zero_add] at h2
  rw [← h2]
  exact (left_right _ B).symm

/-- An operator on the links: the two-site operator A at the sites i, i+1. -/
theorem link_supp (i t : ℕ) (A : Physical 2) :
    Supp {k | i ≤ k ∧ k ≤ i+1} (leftPart false (i+2) t (rightPart false i 2 A)) := by
  intro k hk a b
  by_cases h1 : k < i + 2
  · have h2 : k < i := by
      by_contra h3
      exact hk ⟨by omega, by omega⟩
    have h3 := left_E false t h1 a b
    rw [show leftStart false t = 0 from rfl, zero_add] at h3
    rw [← h3]
    exact (right_supp (n := i) A k (not_le.2 h2) a b).map (leftPart false (i+2) t)
  · exact left_supp _ k h1 a b

theorem left_star (A : Physical n) : (leftPart false n d A)ᴴ = leftPart false n d Aᴴ := by
  change (join false A 1)ᴴ = join false Aᴴ 1
  rw [join_adjoint, Matrix.conjTranspose_one]

theorem right_star (B : Physical d) : (rightPart false n d B)ᴴ = rightPart false n d Bᴴ := by
  change (join false 1 B)ᴴ = join false 1 Bᴴ
  rw [join_adjoint, Matrix.conjTranspose_one]

theorem left_le (A : Physical n) : ‖leftPart false n d A‖ ≤ ‖A‖ := by
  have h1 := XXZ.StringsIX.Resonance.Model.norm_join false A (1 : Physical d)
  rwa [norm_unit, mul_one] at h1

theorem right_le (B : Physical d) : ‖rightPart false n d B‖ ≤ ‖B‖ := by
  have h1 := XXZ.StringsIX.Resonance.Model.norm_join false (1 : Physical n) B
  rwa [norm_unit, one_mul] at h1

/-- The mean of a prefix in a product of a chain with free sites. -/
theorem mean_leftPart (K Z : Physical n) : mean (leftPart false n d K) (leftPart false n d Z) = mean K Z := by
  have h0 : splitExponent false K (0 : Physical d) = leftPart false n d K := by
    unfold splitExponent
    change leftPart false n d K + rightPart false n d 0 = _
    rw [map_zero, add_zero]
  have h1 : NormedSpace.exp (leftPart false n d K) = join false (NormedSpace.exp K) (1 : Physical d) := by
    let : NormedAlgebra ℚ (Physical d) := .restrictScalars ℚ ℂ _
    rw [← h0, exp_split, NormedSpace.exp_zero]
  have h2 : ((1 : Physical d)).trace = ((2 ^ d : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have h3 : partition (leftPart false n d K) = partition K * 2 ^ d := by
    unfold partition
    rw [h1, trace_join, h2, Complex.re_mul_ofReal]
  rw [mean_eq, mean_eq, h1, h3]
  change _ * (join false (NormedSpace.exp K) 1 * join false Z 1).trace = _
  rw [join_mul, Matrix.mul_one, trace_join, h2, Complex.ofReal_mul]
  have h4 : ((2 ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  field_simp

end Factors

theorem prefix_supp {i : ℕ} {X : Physical N} (hX : OnPrefix i X) : Supp {k | k < i} X := by
  obtain ⟨d, rfl, A, rfl⟩ := hX
  exact left_supp A

theorem suffix_supp {j : ℕ} {Y : Physical N} (hY : OnSuffix j Y) : Supp {k | j ≤ k} Y := by
  obtain ⟨d, rfl, B, rfl⟩ := hY
  exact right_supp B

/-! ### Chains of links in the sense of StringsIX -/

/-- The links of the chain of n sites. -/
def linkOf (B : ℝ) (Y : ∀ n, ℕ → Physical n) (n i : ℕ) : Physical n := if i + 1 < n then (-B) • Y n i else 0

section Chain
variable {B : ℝ} {H : Product.State} {A : ℕ → Physical 2} {Y : ∀ n, ℕ → Physical n}
  (h1 : ∀ i, IsSelfAdjoint (A i) ∧ ‖A i‖ ≤ 1)
  (h2 : ∀ i t, Y (i+2+t) i = leftPart false (i+2) t (rightPart false i 2 (A i)))
  (h3 : ∀ n, 2 ≤ n → H n = (-B) • ∑ i ∈ range (n-1), Y n i)
include h1 h2

theorem linkOf_links (hB : 0 < B) (n : ℕ) : Links B (linkOf B Y n) := by
  have key : ∀ i, i + 1 < n → IsSelfAdjoint (Y n i) ∧ ‖Y n i‖ ≤ 1 ∧ Supp {k | i ≤ k ∧ k ≤ i+1} (Y n i) := by
    intro i hi
    obtain ⟨t, rfl⟩ : ∃ t, n = i + 2 + t := ⟨n - (i+2), by omega⟩
    rw [h2 i t]
    refine ⟨?_, (left_le _).trans ((right_le _).trans (h1 i).2), link_supp i t _⟩
    change (leftPart false (i+2) t (rightPart false i 2 (A i)))ᴴ = _
    rw [left_star, right_star, show (A i)ᴴ = A i from (h1 i).1]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> unfold linkOf <;> split
  · rename_i hi
    rw [← real_smul]
    exact smul_self _ (key i hi).1
  · exact IsSelfAdjoint.zero _
  · rename_i hi
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hB]
    exact mul_le_of_le_one_right hB.le (key i hi).2.1
  · rw [norm_zero]; exact hB.le
  · rename_i hi
    exact (key i hi).2.2.rsmul _
  · exact Supp.zero

include h3

omit h1 h2 in
theorem linkOf_ham {n : ℕ} (hn : 2 ≤ n) : H n = ham (linkOf B Y n) 0 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h3 _ hn, ham, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.smul_sum]
  have h4 : linkOf B Y (m+1) m = 0 := by unfold linkOf; exact ite_eq_right (by omega)
  rw [h4, add_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  unfold linkOf
  exact (ite_eq_left (by omega)).symm

/-- The links of a shorter chain. -/
theorem linkOf_left {n t i : ℕ} (hi : i + 1 < n) : leftPart false n t (linkOf B Y n i) = linkOf B Y (n+t) i := by
  have h5 : leftPart false n t (Y n i) = Y (n+t) i := by
    obtain ⟨s, rfl⟩ : ∃ s, n = i + 2 + s := ⟨n - (i+2), by omega⟩
    have e1 : Cluster.pack (Y (i+2+s+t) i) = Cluster.pack (Y (i+2+(s+t)) i) :=
      congrArg (fun m => Cluster.pack (Y m i)) (Nat.add_assoc (i+2) s t)
    have e2 : Cluster.pack (leftPart false (i+2+s) t (Y (i+2+s) i)) = Cluster.pack (Y (i+2+(s+t)) i) := by
      rw [h2 i s, h2 i (s+t)]
      change Cluster.cat (Cluster.cat (Cluster.pack (rightPart false i 2 (A i))) (Cluster.empty s)) (Cluster.empty t) =
        Cluster.cat (Cluster.pack (rightPart false i 2 (A i))) (Cluster.empty (s+t))
      rw [Cluster.cat_assoc, Cluster.cat_empty]
    exact eq_of_heq (Sigma.mk.inj_iff.1 (e2.trans e1.symm)).2
  unfold linkOf
  rw [ite_eq_left hi, ite_eq_left (show i + 1 < n + t by omega), left_real, h5]

/-- The mean of a prefix in the shorter chain is the mean in the longer chain without the link behind the shorter chain. -/
theorem short_mean (hB : 0 < B) {n t : ℕ} (hn : 2 ≤ n) (ht : 0 < t) {Z : Physical n}
    (hZ : Supp {k | k < n} (leftPart false n t Z)) :
    mean (H n) Z = mean (rest (linkOf B Y (n+t)) 0 (n-1)) (leftPart false n t Z) := by
  have hh := linkOf_links h1 h2 hB (n+t)
  have e1 : leftPart false n t (H n) = ham (linkOf B Y (n+t)) 0 (n-1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [linkOf_ham h3 hn]
    unfold ham
    rw [map_sum, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_range_succ]
    have h4 : linkOf B Y (m+1) m = 0 := by unfold linkOf; exact ite_eq_right (by omega)
    rw [h4, map_zero, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i hi => linkOf_left h1 h2 h3 (by have := Finset.mem_range.1 hi; omega)
  rw [← mean_leftPart (d := t) (H n) Z, e1]
  -- the part of the chain behind the link does not change the mean
  have hL := ham_self hh 0 (n-1)
  have hLs : Supp {k | k < n} (ham (linkOf B Y (n+t)) 0 (n-1)) := (ham_left hh 0 (n-1)).left (by omega)
  have hR := ham_self hh (n-1+1) (n+t)
  have hRs : Supp {k | n ≤ k} (ham (linkOf B Y (n+t)) (n-1+1) (n+t)) := by
    have h4 := ham_right hh (n-1+1) (n+t)
    refine Supp.right (show n ≤ n - 1 + 1 by omega) h4
  have c1 := cond_left hL hLs (by omega) hR hRs hZ
  have c2 := cond_left hL hLs (by omega) (IsSelfAdjoint.zero (Physical (n+t))) Supp.zero hZ
  rw [add_zero, c1] at c2
  have c3 := congrArg Matrix.trace c2
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at c3
  have h0 : ((1 : Physical (n+t))).trace ≠ 0 := by
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast (by positivity : 2 ^ (n+t) ≠ 0)
  exact (mul_right_cancel₀ h0 c3).symm

end Chain

/-! ### The theorem -/

/-- **The two finite-volume estimates of arXiv:2510.08533v2 that StringsIX uses hold at every inverse temperature.** -/
theorem bergamaschiChen (B : ℝ) (hB : 0 < B) : BergamaschiChen B := by
  obtain ⟨ρ, D, hρ, hρ1, hD, Hc⟩ := clustering hB.le
  have hρ0 : 0 < ρ := by linarith
  set γ := -Real.log ρ with hγ
  have hγ0 : 0 < γ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hexp : ∀ m : ℕ, ρ ^ m = Real.exp (-γ * m) := fun m => by
    rw [hγ, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]
  set C := 6 * D / ρ with hC
  have hC0 : 0 < C := by positivity
  have hS := size_pos B
  have ht := tail_nonneg hB.le
  set M := size B ^ 2 * (4 * size B * tail B + 6 * D * size B ^ 2) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨C, γ, M * Real.exp (3/2 * γ) / C, 1, 1/2, hC0, hγ0, by positivity, one_pos, by norm_num, ?_, ?_⟩
  · -- decay of correlations
    rintro H ⟨A, Y, h1, h2, h3⟩ n i j hi hij hj X Z hX hZ
    have hs : Supp {k | k < i} Xᴴ := (prefix_supp hX).star
    have hz : Supp {k | i + (j-i) ≤ k} Z := by
      have := suffix_supp hZ
      rwa [show i + (j-i) = j by omega]
    have h4 := Hc n _ (linkOf_links h1 h2 hB n) i (j-i) (by omega) _ _ hs hz
    rw [← linkOf_ham h3 (show 2 ≤ n by omega), Matrix.l2_opNorm_conjTranspose] at h4
    refine h4.trans (le_of_eq ?_)
    rw [← hexp, pow_succ, hC]
    field_simp
  · -- the influence of the links behind a prefix
    rintro H ⟨A, Y, h1, h2, h3⟩ d q Q hd hq hQ X
    obtain ⟨t, rfl⟩ : ∃ t, Q = q + t := ⟨Q - q, by omega⟩
    have hh := linkOf_links h1 h2 hB (d+q+t)
    -- both means in the algebra of d + q + t sites
    have e1 : mean (H (d+(q+t))) (join false X (1 : Physical (q+t))) =
        mean (H (d+q+t)) (leftPart false (d+q) t (leftPart false d q X)) := by
      have e2 : Cluster.pack (leftPart false (d+q) t (leftPart false d q X)) =
          Cluster.pack (join false X (1 : Physical (q+t))) := by
        change Cluster.cat (Cluster.cat (Cluster.pack X) (Cluster.empty q)) (Cluster.empty t) =
          Cluster.cat (Cluster.pack X) (Cluster.empty (q+t))
        rw [Cluster.cat_assoc, Cluster.cat_empty]
      exact (congrArg (fun W : Cluster.Segment => mean (H W.1) W.2) e2).symm
    have hXs : Supp {k | k < d} (leftPart false (d+q) t (leftPart false d q X)) := by
      intro k hk a b
      by_cases h5 : k < d + q
      · have h6 := left_E false t h5 a b
        rw [show leftStart false t = 0 from rfl, zero_add] at h6
        rw [← h6]
        exact (left_supp X k hk a b).map (leftPart false (d+q) t)
      · exact left_supp _ k h5 a b
    have e3 : mean (H (d+q)) (join false X (1 : Physical q)) =
        mean (rest (linkOf B Y (d+q+t)) 0 (d+q-1)) (leftPart false (d+q) t (leftPart false d q X)) :=
      short_mean h1 h2 h3 hB (by omega) (by omega) (left_supp _)
    rw [e1, e3, linkOf_ham h3 (show 2 ≤ d+q+t by omega), norm_sub_rev]
    set s := (q-1)/2 with hs
    have h7 := link_effect hh hρ0.le hD.le (Hc (d+q+t)) (d := d) (j := d+q-1) (s := s) (l := q-1-s) (by omega) (by omega) hXs
    refine h7.trans ?_
    have h8 : ‖leftPart false (d+q) t (leftPart false d q X)‖ ≤ ‖X‖ := (left_le _).trans (left_le _)
    have h9 : (2:ℝ)⁻¹ ^ s ≤ ρ ^ s := pow_le_pow_left₀ (by norm_num) (by linarith) s
    have h10 : ρ ^ (q-1-s) ≤ ρ ^ s := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    have h11 : size B ^ 2 * (4 * size B * (tail B * (2:ℝ)⁻¹ ^ s) + 6 * D * ρ ^ (q-1-s) * size B ^ 2) ≤ M * ρ ^ s := by
      calc _ ≤ size B ^ 2 * (4 * size B * (tail B * ρ ^ s) + 6 * D * ρ ^ s * size B ^ 2) := by gcongr
        _ = _ := by rw [hM]; ring
    have h12 : ρ ^ s ≤ Real.exp (3/2 * γ) * Real.exp (-γ * (1/2 * ((q+1 : ℕ) : ℝ))) := by
      rw [hexp, ← Real.exp_add, Real.exp_le_exp]
      have h13 : (q:ℝ) ≤ 2 * s + 2 := by exact_mod_cast (show q ≤ 2 * s + 2 by omega)
      push_cast
      nlinarith
    have h14 : M * ρ ^ s ≤ marginalError C γ (M * Real.exp (3/2 * γ) / C) 1 (1/2) (q+1) := by
      unfold marginalError
      calc M * ρ ^ s ≤ M * (Real.exp (3/2 * γ) * Real.exp (-γ * (1/2 * ((q+1 : ℕ) : ℝ)))) := mul_le_mul_of_nonneg_left h12 hM0.le
        _ = M * Real.exp (3/2 * γ) / C * (C * Real.exp (-γ * (1/2 * ((q+1 : ℕ) : ℝ)))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)
    exact mul_le_mul (h11.trans h14) h8 (norm_nonneg _) ((by positivity : 0 ≤ M * ρ ^ s).trans h14)

#print axioms link_effect
#print axioms mean_leftPart
#print axioms linkOf_left
#print axioms short_mean
#print axioms bergamaschiChen
end XXZ.AnnalsGibbs.TBA.Bridge.Clu
end
