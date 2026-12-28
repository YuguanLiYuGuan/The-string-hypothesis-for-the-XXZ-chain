import Bridge.StepsLocalCut
import Bridge.StepsLocalSeq

/-!
(3.2), second relation: ω_{b,z_L,L}(N = M) ≍ L^{-1/2} at the field z_L with p_z(b,z_L) = M/L - 1/2.

The law q_L of N in the free chain satisfies q_{N₁+N₂} ≥ κ q_{N₁} * q_{N₂} by (3.1), and its total variation is O(L^{-1/2}) by
`spread`.  The second fact gives the upper bound.  For the lower bound the chain is cut into a fixed number K of pieces; at a
field at which M/K is a median of the law of one piece, the K-fold convolution is at least cL^{-1/2} at M (`local_lower`,
`lower_some`).  Among all fields the one with p_z = M/L - 1/2 gives the largest weight of N = M up to a constant (`mass_max`).
No characteristic function and no spectral gap is used.

* `local_limit`: both bounds, uniform for b, Δ and the boundary fields in a compact set, for all twists and for M/L in a compact
  subinterval of (0,1), for the twisted periodic chain and the open chain with two boundary fields.
* `field_exists`: z_L exists, is unique, and converges to z if M/L converges to ν and p_z(b,z) = ν - 1/2.
* `local_limit_seq`: the bounds along a sequence with M_L/L → ν in (0,1).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX
open Bethe (numberDown)

/-! ### Consequences of the bound on the total variation -/

theorem mass_large {N k : ℕ} (hk : N < k) (K : Physical N) : mass k K = 0 := by
  rw [mass_eq, sector_large hk]; simp [mean]

/-- The total variation of the law of N on any interval. -/
theorem variation_le {N : ℕ} (K : Physical N) (u s : ℕ) :
    ∑ i ∈ range s, |mass (u+i+1) K - mass (u+i) K| ≤ ∑ k ∈ range (N+1), |mass (k+1) K - mass k K| := by
  have h0 : ∀ k, N < k → |mass (k+1) K - mass k K| = 0 := fun k hk => by
    rw [mass_large hk, mass_large (hk.trans (Nat.lt_succ_self k)), sub_zero, abs_zero]
  have h1 : ∑ i ∈ range s, |mass (u+i+1) K - mass (u+i) K| = ∑ k ∈ Ico u (u+s), |mass (k+1) K - mass k K| := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [h1, ← sum_filter_add_sum_filter_not (Ico u (u+s)) (fun k => k ∈ range (N+1))]
  rw [sum_eq_zero (s := (Ico u (u+s)).filter fun k => ¬ k ∈ range (N+1)) fun k hk => h0 k (by
    have := (mem_filter.1 hk).2; rw [mem_range] at this; omega), add_zero]
  exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun _ _ _ => abs_nonneg _

theorem mass_le {N : ℕ} {K : Physical N} (hK : IsSelfAdjoint K) (k : ℕ) :
    mass k K ≤ ∑ j ∈ range (N+1), |mass (j+1) K - mass j K| := by
  have h1 := sum_range_sub (fun i => mass (k+i) K) (N+1)
  have h2 : mass (k+(N+1)) K = 0 := mass_large (by omega) K
  simp only [h2, add_zero, zero_sub] at h1
  have h3 := (abs_sum_le_sum_abs (fun i => mass (k+(i+1)) K - mass (k+i) K) (range (N+1))).trans (variation_le K k (N+1))
  rw [h1, abs_neg, abs_of_nonneg (mass_nonneg hK k)] at h3
  exact h3

/-! ### The lower bound at one field -/

theorem split_le {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (h : x ≤ s * y) : min 1 s⁻¹ * x ≤ y :=
  (mul_le_mul_of_nonneg_right (min_le_right _ _) hx).trans (by rw [inv_mul_le_iff₀ hs]; exact h)

/-- The weight in a chain of K equal pieces, if m is a median of the law of one piece. -/
theorem lower_pieces {J θ : ℝ} (hJ : 0 ≤ J) (hθ : 0 < θ) : ∃ (K : ℕ) (δ : ℝ) (l₀ : ℕ), 0 < K ∧ 0 < δ ∧
    ∀ b w Δ : ℝ, size b w Δ ≤ J → ∀ l m : ℕ, l₀ ≤ l → 1 ≤ l → θ * l ≤ m →
      1/2 ≤ (∑ k ∈ range (l+1), if k ≤ m then mass k (freeExponent b w Δ l) else 0) →
      1/2 ≤ (∑ k ∈ range (l+1), if m ≤ k then mass k (freeExponent b w Δ l) else 0) →
      ∀ M, K * m ≤ M → M < K * m + K → δ / Real.sqrt l ≤ mass M (freeExponent b w Δ (K*l)) := by
  obtain ⟨C, c, hC, -, H⟩ := spread hJ
  have hs := splitC_pos J
  obtain ⟨K, δ, l₀, hK, hδ, hl⟩ := local_lower (a := 12*C) (T := C) (κ := min 1 (splitC J)⁻¹) (θ := θ) (by positivity) hC.le
    (lt_min one_pos (inv_pos.2 hs)) (min_le_left _ _) hθ
  refine ⟨K, δ, l₀, hK, hδ, fun b w Δ hsz l m hl0 hl1 hm hw1 hw2 M hM hM' => ?_⟩
  have hq0 : ∀ N k, 0 ≤ mass k (freeExponent b w Δ N) := fun N k => mass_nonneg (free_self b w Δ N) k
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.2 (Nat.cast_pos.2 hl1)
  obtain ⟨μ, -, h1, h2⟩ := H b w Δ hsz l hl1
  have hW : ∀ s : ℕ, 12*C*Real.sqrt l ≤ s → 1/4 ≤ ∑ i ∈ range s, mass (m+i) (freeExponent b w Δ l) ∧
      ∀ u, u + s = m + 1 → 1/4 ≤ ∑ i ∈ range s, mass (u+i) (freeExponent b w Δ l) := fun s hs =>
    window (hq0 l) (mul_pos hC hsl) h1 hw1 hw2 (by rw [← mul_assoc]; exact hs)
  refine hl l hl0 (fun n => mass n (freeExponent b w Δ l)) (fun k n => mass n (freeExponent b w Δ (k*l))) m hm (hq0 l)
    (fun k => hq0 _) (fun n => ?_) (fun k _ n => ?_) (fun s hs => (hW s hs).1) (fun s u hs hu => (hW s hs).2 u hu)
    (fun u s => (variation_le _ u s).trans h2) M hM hM'
  · rw [one_mul]
  · have h3 := mass_split hsz (k*l) l n
    rw [← Nat.succ_mul] at h3
    exact split_le hs (sum_nonneg fun p _ => mul_nonneg (hq0 _ _) (hq0 _ _)) h3

/-- Division with remainder of the length L and of the number M, 0 < ε ≤ M/L ≤ 1 - ε. -/
theorem divide {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 0 < K) (l₀ : ℕ) {L M : ℕ} (hL : K*(l₀ + ⌈2/ε⌉₊ + 1) ≤ L) (hM : ε * L ≤ M)
    (hM' : (M:ℝ) ≤ (1-ε) * L) : ∃ l r m : ℕ, r < K ∧ K*l + r = L ∧ l₀ ≤ l ∧ 1 ≤ l ∧ K*m ≤ M ∧ M < K*m + K ∧ ε/2 * l ≤ m ∧
      (m:ℝ) ≤ (1-ε/2) * l := by
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < K ∧ K*l + r = L := ⟨L/K, L%K, Nat.mod_lt _ hK, Nat.div_add_mod L K⟩
  obtain ⟨m, t, ht, rfl⟩ : ∃ m t, t < K ∧ K*m + t = M := ⟨M/K, M%K, Nat.mod_lt _ hK, Nat.div_add_mod M K⟩
  have hl0 : l₀ + ⌈2/ε⌉₊ + 1 ≤ l := by
    by_contra h
    have h2 := Nat.mul_le_mul_left K (show l + 1 ≤ l₀ + ⌈2/ε⌉₊ + 1 by omega)
    rw [Nat.mul_succ] at h2
    omega
  have hK' : (0:ℝ) < K := Nat.cast_pos.2 hK
  have hl1 : 1 ≤ l := by omega
  have hl2 : (1:ℝ) ≤ l := Nat.one_le_cast.2 hl1
  have hlε : 1 ≤ ε/2 * l := by
    have h1 : 2/ε ≤ l := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    rw [div_le_iff₀ hε] at h1
    linarith
  push_cast at hM hM'
  have hr' : (r:ℝ) ≤ K := Nat.cast_le.2 hr.le
  have ht' : (t:ℝ) ≤ K := Nat.cast_le.2 ht.le
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have h0 : 0 ≤ 1 - ε := by
    by_contra h
    have h1 : (1-ε) * ((K:ℝ)*l+r) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    have h2 : (0:ℝ) ≤ K*m+t := by positivity
    linarith
  refine ⟨l, r, m, hr, rfl, by omega, hl1, by omega, by omega, ?_, ?_⟩
  · have h1 : (K:ℝ) * (ε * l) ≤ K * (m + 1) := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 hK'
    linarith
  · have h1 : (K:ℝ) * m ≤ K * ((1-ε) * (l+1)) := by nlinarith
    have h2 := le_of_mul_le_mul_left h1 hK'
    linarith

/-- At some bounded field the weight of N = M is at least a constant times L^{-1/2}. -/
theorem lower_some {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) : ∃ (Z δ : ℝ) (L₀ : ℕ), 0 ≤ Z ∧ 0 < δ ∧ ∀ b Δ : ℝ, pairBound b Δ ≤ A →
    ∀ L : ℕ, L₀ ≤ L → ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L →
      ∃ w : ℝ, |w| ≤ Z ∧ δ / Real.sqrt L ≤ mass M (freeExponent b w Δ L) := by
  obtain ⟨Z, hZ, hZe⟩ : ∃ Z, 0 ≤ Z ∧ (2*A+1)/(ε/2) = Z := ⟨_, by positivity, rfl⟩
  have hJ : 0 ≤ Z + A := add_nonneg hZ hA
  obtain ⟨K, δ, l₀, hK, hδ, H⟩ := lower_pieces hJ (half_pos hε)
  have hs := splitC_pos (Z+A)
  refine ⟨Z, min 1 (splitC (Z+A))⁻¹ * (δ * (Real.exp (-(2*((Z+A)*K))) / 2^K)), K*(l₀ + ⌈2/ε⌉₊ + 1), hZ,
    mul_pos (lt_min one_pos (inv_pos.2 hs)) (by positivity), fun b Δ hb L hL M hM hM' => ?_⟩
  obtain ⟨l, r, m, hr, rfl, hl0, hl1, hm1, hm2, hm3, hm4⟩ := divide hε hK l₀ hL hM hM'
  obtain ⟨w, hw, hw1, hw2⟩ := median_field hA (half_pos hε) hb hm3 hm4
  rw [hZe] at hw
  have hsz : size b w Δ ≤ Z + A := add_le_add hw hb
  have key := H b w Δ hsz l m hl0 hl1 hm3 hw1 hw2 M hm1 hm2
  have hq0 : ∀ N k, 0 ≤ mass k (freeExponent b w Δ N) := fun N k => mass_nonneg (free_self b w Δ N) k
  have h4 := single_le_sum (s := antidiagonal M)
    (f := fun p : ℕ × ℕ => mass p.1 (freeExponent b w Δ (K*l)) * mass p.2 (freeExponent b w Δ r))
    (fun p _ => mul_nonneg (hq0 (K*l) p.1) (hq0 r p.2)) (a := (M, 0)) (mem_antidiagonal.2 (add_zero M))
  have h5 := split_le hs (mul_nonneg (hq0 (K*l) M) (hq0 r 0)) (h4.trans (mass_split hsz (K*l) r M))
  refine ⟨w, hw, le_trans ?_ h5⟩
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (lt_min one_pos (inv_pos.2 hs)).le
  have h6 := mass_zero hsz hr.le
  have h7 : δ / Real.sqrt (K*l+r : ℕ) ≤ δ / Real.sqrt l := by
    refine div_le_div_of_nonneg_left hδ.le (Real.sqrt_pos.2 (Nat.cast_pos.2 hl1)) (Real.sqrt_le_sqrt (Nat.cast_le.2 ?_))
    have := Nat.le_mul_of_pos_left l hK
    omega
  rw [mul_div_right_comm]
  exact mul_le_mul (h7.trans key) h6 (by positivity) (hq0 (K*l) M)

/-! ### Both bounds -/

/-- The free chain. -/
theorem limit_free {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) : ∃ (c C Z : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ b Δ : ℝ, pairBound b Δ ≤ A →
    ∀ L : ℕ, L₀ ≤ L → 0 < L → ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ,
      IsSubgradient (pressure b Δ) z ((M:ℝ)/L - 1/2) → |z| ≤ Z ∧
      c / Real.sqrt L ≤ mass M (freeExponent b z Δ L) ∧ mass M (freeExponent b z Δ L) ≤ C / Real.sqrt L := by
  obtain ⟨Z₁, δ, L₀, hZ₁, hδ, H₁⟩ := lower_some hA hε
  obtain ⟨Z, hZe⟩ : ∃ Z, (Real.log 2 + 2*A)/ε = Z := ⟨_, rfl⟩
  have hZ : 0 ≤ Z := by rw [← hZe]; have := Real.log_nonneg (one_le_two (α := ℝ)); positivity
  have hJ : 0 ≤ max Z₁ Z + A := add_nonneg (hZ.trans (le_max_right _ _)) hA
  obtain ⟨C, c, hC, -, H₂⟩ := spread hJ
  refine ⟨Real.exp (-(2*uniformCost (16*(max Z₁ Z + A)))) * δ, C, Z, L₀, by positivity, hC,
    fun b Δ hb L hL hL0 M hM hM' z hz => ?_⟩
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 hL0
  have hz1 : |z| ≤ Z := by
    rw [← hZe]
    refine field_le hε hb hz (abs_le.2 ⟨?_, ?_⟩)
    · have h1 : ε ≤ M/L := (le_div_iff₀ hL').2 hM
      linarith
    · have h1 : (M:ℝ)/L ≤ 1-ε := (div_le_iff₀ hL').2 hM'
      linarith
  obtain ⟨w, hw, h1⟩ := H₁ b Δ hb L hL M hM hM'
  have hsz : size b z Δ ≤ max Z₁ Z + A := add_le_add (hz1.trans (le_max_right _ _)) hb
  have hsw : size b w Δ ≤ max Z₁ Z + A := add_le_add (hw.trans (le_max_left _ _)) hb
  obtain ⟨-, -, -, h2⟩ := H₂ b z Δ hsz L hL0
  refine ⟨hz1, ?_, (mass_le (free_self b z Δ L) M).trans h2⟩
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (mass_max hsz hsw hL0 hz)

theorem pairBound_mono {b Δ R : ℝ} (hb : |b| ≤ R) (hΔ : |Δ| ≤ R) : pairBound b Δ ≤ pairBound R R := by
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  unfold pairBound
  rw [abs_mul 2 Δ, abs_mul 2 R, abs_of_nonneg hR, abs_two]
  gcongr

/-- **(3.2), second relation**, ω_{b,z_L,L}(N = M) ≍ L^{-1/2}, for the twisted periodic chain with any twist φ and for the open
chain with the boundary fields gL, gR (∓h/2 in the paper).  The constants are uniform for |b|, |Δ|, |gL|, |gR| ≤ R, for all
twists and for ε ≤ M/L ≤ 1 - ε; z is the field with p_z(b,z) = M/L - 1/2. -/
theorem local_limit (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (c C : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ b Δ gL gR φ : ℝ,
    |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (periodic : Bool) (L : ℕ), L₀ ≤ L →
    ∀ M : ℕ, ε * L ≤ M → (M:ℝ) ≤ (1-ε) * L → ∀ z : ℝ, HasDerivAt (pressure b Δ) ((M:ℝ)/L - 1/2) z →
      c / Real.sqrt L ≤ mass M (exponent b z Δ gL gR φ periodic L) ∧
      mass M (exponent b z Δ gL gR φ periodic L) ≤ C / Real.sqrt L := by
  obtain ⟨c, C, Z, L₀, hc, hC, H⟩ := limit_free (pairBound_nonneg R R) hε
  obtain ⟨P, hP⟩ : ∃ P, cutPrice (16*(Z + pairBound R R) + (2*R*R + 2*R*R)) = P := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [← hP]; unfold cutPrice; positivity
  refine ⟨c/P, P*C, L₀+1, by positivity, by positivity, fun b Δ gL gR φ hb hΔ hgL hgR periodic L hL M hM hM' z hz => ?_⟩
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hbΔ := pairBound_mono hb hΔ
  obtain ⟨hz1, h1, h2⟩ := H b Δ hbΔ L (by omega) (by omega) M hM hM' z
    (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)
  have hbd : bound b z Δ gL gR ≤ 16*(Z + pairBound R R) + (2*R*R + 2*R*R) := by
    have h3 : ∀ g : ℝ, |g| ≤ R → |2*b*g| ≤ 2*R*R := fun g hg => by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz1 hbΔ) (by norm_num)) (add_le_add (h3 gL hgL) (h3 gR hgR))
  obtain ⟨h4, h5⟩ := mass_free hbd φ periodic L M
  rw [hP] at h4 h5
  constructor
  · rw [div_right_comm, div_le_iff₀ hP0, mul_comm]
    exact h1.trans h5
  · rw [mul_div_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 hP0.le)

/-! ### Sequences M_L/L → ν -/

/-- The field z_L with p_z(b,z_L) = M_L/L - 1/2 exists and is unique for large L, and z_L → z with p_z(b,z) = ν - 1/2. -/
theorem field_exists (b Δ : ℝ) {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hM : Tendsto (fun L => (M L:ℝ)/L) atTop (𝓝 ν)) : ∃ z₀ : ℝ, HasDerivAt (pressure b Δ) (ν - 1/2) z₀ ∧
      (∀ᶠ L in atTop, ∃! z, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) z) ∧
      ∀ s : ℕ → ℝ, (∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) (s L)) → Tendsto s atTop (𝓝 z₀) := by
  obtain ⟨hmono, hrange⟩ := physical_derivative b Δ
  have ex : ∀ a : ℝ, 0 < a → a < 1 → ∃ z, HasDerivAt (pressure b Δ) (a - 1/2) z := fun a h0 h1 => by
    have h2 : a - 1/2 ∈ Set.range (deriv (pressure b Δ)) := by rw [hrange]; constructor <;> linarith
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, hz ▸ (pressure_diff b Δ z).hasDerivAt⟩
  obtain ⟨z₀, hz₀⟩ := ex ν hν hν1
  refine ⟨z₀, hz₀, ?_, fun s hs => tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩⟩
  · filter_upwards [hM.eventually (lt_mem_nhds hν), hM.eventually (gt_mem_nhds hν1)] with L h0 h1
    obtain ⟨z, hz⟩ := ex _ h0 h1
    exact ⟨z, hz, fun y hy => hmono.injective (hy.deriv.trans hz.deriv.symm)⟩
  · have h1 := hmono hu
    rw [hz₀.deriv] at h1
    filter_upwards [hs, (hM.sub_const (1/2)).eventually (lt_mem_nhds h1)] with L h2 h3
    rw [← h2.deriv] at h3
    exact hmono.lt_iff_lt.1 h3
  · have h1 := hmono hu
    rw [hz₀.deriv] at h1
    filter_upwards [hs, (hM.sub_const (1/2)).eventually (gt_mem_nhds h1)] with L h2 h3
    rw [← h2.deriv] at h3
    exact hmono.lt_iff_lt.1 h3

/-- (3.2), second relation, for a sequence M_L with M_L/L → ν in (0,1). -/
theorem local_limit_seq (b Δ gL gR : ℝ) {M : ℕ → ℕ} {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hM : Tendsto (fun L => (M L:ℝ)/L) atTop (𝓝 ν)) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ z : ℝ,
      HasDerivAt (pressure b Δ) ((M L:ℝ)/L - 1/2) z → ∀ (φ : ℝ) (periodic : Bool),
        c / Real.sqrt L ≤ mass (M L) (exponent b z Δ gL gR φ periodic L) ∧
        mass (M L) (exponent b z Δ gL gR φ periodic L) ≤ C / Real.sqrt L := by
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < ν ∧ ν < 1 - ε :=
    ⟨min ν (1-ν) / 2, by have := lt_min hν (sub_pos.2 hν1); positivity, by have := min_le_left ν (1-ν); linarith,
      by have := min_le_right ν (1-ν); linarith⟩
  obtain ⟨c, C, L₀, hc, hC, H⟩ := local_limit (max (max |b| |Δ|) (max |gL| |gR|)) hε
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hM.eventually (lt_mem_nhds hε1), hM.eventually (gt_mem_nhds hε2), eventually_ge_atTop L₀,
    eventually_gt_atTop 0] with L h1 h2 h3 h4 z hz φ periodic
  have hL : (0:ℝ) < L := Nat.cast_pos.2 h4
  exact H b Δ gL gR φ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) periodic L h3 (M L)
    ((lt_div_iff₀ hL).1 h1).le ((div_lt_iff₀ hL).1 h2).le z hz

#print axioms local_limit
#print axioms field_exists
#print axioms local_limit_seq
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
