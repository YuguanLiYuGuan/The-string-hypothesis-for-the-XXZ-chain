import Bridge.StepsLocalLaw

/-!
The third central moment of the number N of down spins in the free chain, and the derivatives of log Z_L^0 in the field z.

In the Gibbs state of the free chain the operators n_i, 1 for a down spin at the site i and 0 otherwise, commute, and
correlations decay exponentially (`Clu.clustering`).  Hence |⟨(n_i-⟨n_i⟩)(n_j-⟨n_j⟩)(n_k-⟨n_k⟩)⟩| ≤ Cρ^g, where g is the larger of
the two gaps between the three sites, and |⟨(N-⟨N⟩)³⟩| ≤ CL (`third_le`).  The derivatives of z ↦ log Z_L^0 are ⟨N⟩ - L/2,
the variance and the third central moment of N (`log_deriv`, `avg_deriv`, `cen_deriv`), so the third one is O(L)
(`cen_three_le`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered Clu
variable {N : ℕ} {K : Physical N}

/-! ### Three sites -/

/-- n_i - ⟨n_i⟩. -/
def dev (K : Physical N) (i : ℕ) : Physical N := E N i true true - mean K (E N i true true) • (1 : Physical N)

theorem dev_mean (hK : IsSelfAdjoint K) (i : ℕ) : mean K (dev K i) = 0 := by
  unfold dev; rw [mean_sub, mean_smul, mean_unit hK, mul_one, sub_self]

theorem dev_norm (hK : IsSelfAdjoint K) (i : ℕ) : ‖dev K i‖ ≤ 2 := by
  have h1 : ‖E N i true true‖ ≤ 1 := E_norm N i true true
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_unit, mul_one]
  linarith [(mean_norm hK (E N i true true)).trans h1]

theorem dev_supp (i : ℕ) : Supp {i} (dev K i) := (E_supp i true true).sub (Supp.scalar _)

theorem dev_comm (i j : ℕ) : dev K i * dev K j = dev K j * dev K i := by
  have h : Commute (E N i true true) (E N j true true) := by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact E_commute h _ _ _ _
  exact ((h.sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)).eq

section Triple
variable (hK : IsSelfAdjoint K) {D ρ : ℝ} (hD : 0 ≤ D) (hρ : 3/4 ≤ ρ) (hρ1 : ρ < 1) (hc : Decays K D ρ)
include hK hD hρ hρ1 hc

/-- The mean of a product of operators on the two sides of a gap, if one of the two has mean zero. -/
theorem gap_le {a b : ℕ} (hab : a ≤ b) (hb : b < N) {X Y : Physical N} (hX : Supp {k | k < a+1} X) (hY : Supp {k | b ≤ k} Y)
    (h0 : mean K X * mean K Y = 0) (hn : ‖X‖ * ‖Y‖ ≤ 8) : ‖mean K (X * Y)‖ ≤ 64 * (1+D) * ρ^(b-a) := by
  have hρ0 : 0 < ρ := by linarith
  rcases hab.eq_or_lt with rfl | h
  · rw [Nat.sub_self, pow_zero, mul_one]
    exact ((mean_norm hK _).trans (norm_mul_le X Y)).trans (by linarith)
  · have h1 := hc (a+1) (b-a-1) (by omega) X Y hX (hY.mono fun k hk => by simp only [Set.mem_ofPred_eq] at hk ⊢; omega)
    unfold cov at h1
    rw [h0, sub_zero] at h1
    refine h1.trans ?_
    have h2 : ρ^(b-a) = ρ^(b-a-1) * ρ := by rw [← pow_succ]; congr 1; omega
    have h3 : 0 < ρ^(b-a-1) := pow_pos hρ0 _
    calc 6 * D * ρ^(b-a-1) * ‖X‖ * ‖Y‖ = 6 * D * ρ^(b-a-1) * (‖X‖ * ‖Y‖) := by ring
      _ ≤ 6 * D * ρ^(b-a-1) * 8 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ 64 * (1+D) * (ρ^(b-a-1) * ρ) := by nlinarith [mul_nonneg hD h3.le]
      _ = _ := by rw [h2]

theorem triple_sorted {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcN : c < N) :
    ‖mean K (dev K a * dev K b * dev K c)‖ ≤ 64 * (1+D) * ρ^(b-a) ∧
    ‖mean K (dev K a * dev K b * dev K c)‖ ≤ 64 * (1+D) * ρ^(c-b) := by
  have hn := dev_norm hK
  have h4 : ∀ i j, ‖dev K i * dev K j‖ ≤ 4 := fun i j =>
    (norm_mul_le _ _).trans ((mul_le_mul (hn i) (hn j) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hs : ∀ i : ℕ, ∀ s : Set ℕ, i ∈ s → Supp s (dev K i) := fun i s h => (dev_supp i).mono (Set.singleton_subset_iff.2 h)
  constructor
  · rw [Matrix.mul_assoc]
    refine gap_le hK hD hρ hρ1 hc hab (by omega) (hs a _ (Nat.lt_succ_self a))
      ((hs b _ (le_refl b)).mul (hs c _ hbc)) (by rw [dev_mean hK, zero_mul]) ?_
    exact (mul_le_mul (hn a) (h4 b c) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · refine gap_le hK hD hρ hρ1 hc hbc hcN ((hs a _ (Nat.lt_succ_of_le hab)).mul (hs b _ (Nat.lt_succ_self b)))
      (hs c _ (le_refl c)) (by rw [dev_mean hK, mul_zero]) ?_
    exact (mul_le_mul (h4 a b) (hn c) (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- |⟨(n_i-⟨n_i⟩)(n_j-⟨n_j⟩)(n_k-⟨n_k⟩)⟩| ≤ C r^{|i-j|+|i-k|} for r⁴ = ρ. -/
theorem triple_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hr : r^4 = ρ) {i j k : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) :
    ‖mean K (dev K i * dev K j * dev K k)‖ ≤ 64 * (1+D) * (r^(i-j+(j-i)) * r^(i-k+(k-i))) := by
  have key : ∀ a b c n : ℕ, a ≤ b → b ≤ c → c < N → n ≤ 4*(b-a) ∨ n ≤ 4*(c-b) →
      ‖mean K (dev K a * dev K b * dev K c)‖ ≤ 64 * (1+D) * r^n := fun a b c n hab hbc hcN h => by
    obtain ⟨h1, h2⟩ := triple_sorted hK hD hρ hρ1 hc hab hbc hcN
    rcases h with h | h
    · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← hr, ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1 h
    · refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← hr, ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1 h
  have c1 := dev_comm (K := K)
  rw [← pow_add]
  rcases le_total i j with h1 | h1 <;> rcases le_total j k with h2 | h2 <;> rcases le_total i k with h3 | h3
  · exact key i j k _ h1 h2 hk (by omega)
  · exact key i j k _ h1 h2 hk (by omega)
  · rw [Matrix.mul_assoc, c1 j k, ← Matrix.mul_assoc]
    exact key i k j _ h3 h2 hj (by omega)
  · rw [Matrix.mul_assoc, c1 j k, ← Matrix.mul_assoc, c1 i k]
    exact key k i j _ h3 h1 hj (by omega)
  · rw [c1 i j]
    exact key j i k _ h1 h3 hk (by omega)
  · rw [c1 i j, Matrix.mul_assoc, c1 i k, ← Matrix.mul_assoc]
    exact key j k i _ h2 h3 hi (by omega)
  · rw [c1 i j]
    exact key j i k _ h1 h3 hk (by omega)
  · rw [c1 i j, Matrix.mul_assoc, c1 i k, ← Matrix.mul_assoc, c1 j k]
    exact key k j i _ h2 h1 hi (by omega)

omit hK hD hρ hρ1 hc in
theorem sum_dist {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i n : ℕ) : ∑ j ∈ range n, r^(i-j+(j-i)) ≤ 2/(1-r) := by
  have hs : ∀ m : ℕ, ∑ l ∈ range m, r^l ≤ 1/(1-r) := fun m => by
    rw [one_div, ← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ => by positivity
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_add_left n i)) fun _ _ _ => by positivity).trans ?_
  rw [sum_range_add]
  have h1 : ∑ x ∈ range i, r^(i-x+(x-i)) ≤ 1/(1-r) := by
    rw [← sum_range_reflect]
    refine (sum_le_sum fun x hx => ?_).trans (hs i)
    have := mem_range.1 hx
    exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have h2 : ∑ x ∈ range n, r^(i-(i+x)+(i+x-i)) ≤ 1/(1-r) :=
    (sum_congr rfl fun x _ => by congr 1; omega).trans_le (hs n)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

omit hD hρ hρ1 hc in
theorem dev_sum : ∑ i ∈ range N, dev K i = number N - (((mean K (number N)).re : ℝ) : ℂ) • (1 : Physical N) := by
  have h : IsSelfAdjoint (number N) := isSelfAdjoint_sum _ fun i _ => E_star N i true true
  rw [← mean_real hK h]
  unfold dev number
  rw [sum_sub_distrib, ← Finset.sum_smul, ← mean_sum]

/-- |⟨(N-⟨N⟩)³⟩| ≤ CL. -/
theorem third_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr : r^4 = ρ) :
    let Y := number N - (((mean K (number N)).re : ℝ) : ℂ) • (1 : Physical N)
    ‖mean K (Y * Y * Y)‖ ≤ 64 * (1+D) * (2/(1-r))^2 * N := by
  intro Y
  have h0 : 0 < 1 - r := by linarith
  have h1 : Y * Y * Y = ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, dev K i * dev K j * dev K k := by
    simp only [Y, ← dev_sum hK]
    rw [Matrix.sum_mul, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [show dev K i * ∑ j ∈ range N, dev K j = ∑ j ∈ range N, dev K i * dev K j from Matrix.mul_sum _ _ _, Matrix.sum_mul]
    exact sum_congr rfl fun j _ => Matrix.mul_sum _ _ _
  have h2 : ∀ i ∈ range N, ‖∑ j ∈ range N, ∑ k ∈ range N, mean K (dev K i * dev K j * dev K k)‖ ≤
      64 * (1+D) * (2/(1-r))^2 := fun i hi => by
    have hi' := mem_range.1 hi
    calc _ ≤ ∑ j ∈ range N, ∑ k ∈ range N, 64 * (1+D) * (r^(i-j+(j-i)) * r^(i-k+(k-i))) :=
          (norm_sum_le _ _).trans (sum_le_sum fun j hj => (norm_sum_le _ _).trans (sum_le_sum fun k hk =>
            triple_le hK hD hρ hρ1 hc hr0 hr1.le hr hi' (mem_range.1 hj) (mem_range.1 hk)))
      _ = 64 * (1+D) * ((∑ j ∈ range N, r^(i-j+(j-i))) * ∑ k ∈ range N, r^(i-k+(k-i))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          rw [sq]
          have h3 := sum_dist hr0.le hr1 i N
          have h4 : 0 ≤ ∑ j ∈ range N, r^(i-j+(j-i)) := sum_nonneg fun _ _ => by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h3 h4 (by positivity)) (by positivity)
  rw [h1, mean_sum]
  simp only [mean_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_))
  rw [card_range, nsmul_eq_mul]
  ring
end Triple

/-! ### Moments of N as sums over the sectors -/

theorem sector_dev (m : ℝ) (k j : ℕ) :
    sector N k * (number N - (m:ℂ) • (1 : Physical N))^j = ((((k:ℝ) - m)^j : ℝ) : ℂ) • sector N k := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Complex.ofReal_one, one_smul]
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_sub, sector_number, Matrix.mul_smul, Matrix.mul_one,
      ← sub_smul, smul_smul, pow_succ]
    push_cast
    rfl

/-- Σ_k (k-m)^j q(k) = ⟨(N-m)^j⟩, where q(k) is the weight of N = k. -/
theorem moment_eq (K : Physical N) (m : ℝ) (j : ℕ) : ∑ k ∈ range (N+1), ((k:ℝ) - m)^j * mass k K =
    (mean K ((number N - (m:ℂ) • (1 : Physical N))^j)).re := by
  have h : (number N - (m:ℂ) • (1 : Physical N))^j = ∑ k ∈ range (N+1), ((((k:ℝ) - m)^j : ℝ) : ℂ) • sector N k := by
    generalize hY : (number N - (m:ℂ) • (1 : Physical N))^j = Y
    calc Y = (∑ k ∈ range (N+1), sector N k) * Y := by rw [sector_sum, Matrix.one_mul]
      _ = ∑ k ∈ range (N+1), sector N k * Y := Matrix.sum_mul _ _ _
      _ = _ := sum_congr rfl fun k _ => hY ▸ sector_dev m k j
  rw [h, mean_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mean_smul, Complex.re_ofReal_mul, mass_eq]

/-! ### Derivatives of log Z_L^0 -/

/-- ⟨N⟩ in the free chain. -/
def avg (b Δ : ℝ) (n : ℕ) (w : ℝ) : ℝ := ∑ k ∈ range (n+1), (k:ℝ) * mass k (freeExponent b w Δ n)

/-- ⟨(N-⟨N⟩)^j⟩ in the free chain. -/
def cen (b Δ : ℝ) (n j : ℕ) (w : ℝ) : ℝ := ∑ k ∈ range (n+1), ((k:ℝ) - avg b Δ n w)^j * mass k (freeExponent b w Δ n)

section Derivatives
variable (b Δ : ℝ) (n : ℕ) (u : ℝ)

theorem cen_zero : cen b Δ n 0 u = 1 := by
  unfold cen
  simp only [pow_zero, one_mul]
  exact mass_total (free_self b u Δ n)

theorem cen_one : cen b Δ n 1 u = 0 := by
  have h := mass_total (free_self b u Δ n)
  unfold cen
  simp only [pow_one, sub_mul, sum_sub_distrib]
  rw [← Finset.mul_sum, h, mul_one]
  exact sub_self _

/-- Z(w)/Z(u) = Σ_k q_u(k) e^{(w-u)(k-L/2)}. -/
theorem exp_log (w : ℝ) : Real.exp (freeLog b w Δ n - freeLog b u Δ n) =
    ∑ k ∈ range (n+1), mass k (freeExponent b u Δ n) * Real.exp ((w-u)*((k:ℝ)-n/2)) := by
  have h := mass_total (free_self b w Δ n)
  have h1 : ∀ k, mass k (freeExponent b w Δ n) = mass k (freeExponent b u Δ n) * Real.exp ((w-u)*((k:ℝ)-n/2)) *
      Real.exp (-(freeLog b w Δ n - freeLog b u Δ n)) := fun k => by
    rw [mass_change b Δ w u n k, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp only [h1] at h
  rw [← Finset.sum_mul, Real.exp_neg, mul_inv_eq_one₀ (Real.exp_pos _).ne'] at h
  exact h.symm

/-- The first derivative of log Z_L^0 is ⟨N⟩ - L/2. -/
theorem log_deriv : HasDerivAt (fun w => freeLog b w Δ n) (avg b Δ n u - n/2) u := by
  have h1 : HasDerivAt (fun w => ∑ k ∈ range (n+1), mass k (freeExponent b u Δ n) * Real.exp ((w-u)*((k:ℝ)-n/2)))
      (∑ k ∈ range (n+1), mass k (freeExponent b u Δ n) * (Real.exp ((u-u)*((k:ℝ)-n/2)) * (1*((k:ℝ)-n/2)))) u :=
    HasDerivAt.fun_sum fun k _ => ((((hasDerivAt_id u).sub_const u).mul_const _).exp).const_mul _
  have h2 : ∑ k ∈ range (n+1), mass k (freeExponent b u Δ n) * (Real.exp ((u-u)*((k:ℝ)-n/2)) * (1*((k:ℝ)-n/2))) =
      avg b Δ n u - n/2 := by
    have h := mass_total (free_self b u Δ n)
    have h3 : ∀ k : ℕ, mass k (freeExponent b u Δ n) * (Real.exp ((u-u)*((k:ℝ)-n/2)) * (1*((k:ℝ)-n/2))) =
        (k:ℝ) * mass k (freeExponent b u Δ n) - n/2 * mass k (freeExponent b u Δ n) := fun k => by
      rw [sub_self, zero_mul, Real.exp_zero]; ring
    simp only [h3, sum_sub_distrib, ← Finset.mul_sum, h, mul_one]
    rfl
  rw [h2] at h1
  simp only [← exp_log] at h1
  have h3 := h1.log (Real.exp_pos _).ne'
  simp only [Real.log_exp, sub_self, Real.exp_zero, div_one] at h3
  exact (h3.add_const (freeLog b u Δ n)).congr_of_eventuallyEq (.of_forall fun w => by simp)

theorem mass_deriv (k : ℕ) : HasDerivAt (fun w => mass k (freeExponent b w Δ n))
    (mass k (freeExponent b u Δ n) * ((k:ℝ) - avg b Δ n u)) u := by
  have h1 : HasDerivAt (fun w => mass k (freeExponent b u Δ n) *
      Real.exp ((w-u)*((k:ℝ)-n/2) + freeLog b u Δ n - freeLog b w Δ n))
      (mass k (freeExponent b u Δ n) * (Real.exp ((u-u)*((k:ℝ)-n/2) + freeLog b u Δ n - freeLog b u Δ n) *
        (1*((k:ℝ)-n/2) - (avg b Δ n u - n/2)))) u :=
    (((((hasDerivAt_id u).sub_const u).mul_const _).add_const _).sub (log_deriv b Δ n u)).exp.const_mul _
  simp only [← mass_change] at h1
  convert h1 using 1
  rw [sub_self, zero_mul, zero_add, sub_self, Real.exp_zero]
  ring

/-- The second derivative of log Z_L^0 is the variance of N. -/
theorem avg_deriv : HasDerivAt (avg b Δ n) (cen b Δ n 2 u) u := by
  have h1 : HasDerivAt (avg b Δ n) (∑ k ∈ range (n+1), (k:ℝ) * (mass k (freeExponent b u Δ n) * ((k:ℝ) - avg b Δ n u))) u :=
    HasDerivAt.fun_sum fun k _ => (mass_deriv b Δ n u k).const_mul _
  convert h1 using 1
  have h2 := cen_one b Δ n u
  unfold cen at h2 ⊢
  rw [← sub_zero (∑ k ∈ range (n+1), (k:ℝ) * _), ← mul_zero (avg b Δ n u), ← h2, Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- The third derivative of log Z_L^0 is the third central moment of N. -/
theorem cen_deriv : HasDerivAt (cen b Δ n 2) (cen b Δ n 3 u) u := by
  have h1 : HasDerivAt (cen b Δ n 2) (∑ k ∈ range (n+1), (((2:ℕ):ℝ) * ((k:ℝ) - avg b Δ n u)^(2-1) * (0 - cen b Δ n 2 u) *
      mass k (freeExponent b u Δ n) + ((k:ℝ) - avg b Δ n u)^2 * (mass k (freeExponent b u Δ n) * ((k:ℝ) - avg b Δ n u)))) u :=
    HasDerivAt.fun_sum fun k _ => (((hasDerivAt_const u (k:ℝ)).sub (avg_deriv b Δ n u)).pow 2).mul (mass_deriv b Δ n u k)
  convert h1 using 1
  have h2 := cen_one b Δ n u
  have h3 : cen b Δ n 3 u = cen b Δ n 3 u - 2 * cen b Δ n 2 u * cen b Δ n 1 u := by rw [h2]; ring
  rw [h3]
  generalize cen b Δ n 2 u = v
  unfold cen
  rw [Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring
end Derivatives

theorem avg_eq (b Δ : ℝ) (n : ℕ) (w : ℝ) : avg b Δ n w = (mean (freeExponent b w Δ n) (number n)).re := by
  have h := moment_eq (freeExponent b w Δ n) 0 1
  simp only [sub_zero, pow_one, Complex.ofReal_zero, zero_smul] at h
  exact h

/-- |⟨(N-⟨N⟩)³⟩| ≤ CL, uniformly for bounded parameters. -/
theorem cen_three_le {J : ℝ} (hJ0 : 0 ≤ J) : ∃ C, 0 < C ∧ ∀ b w Δ : ℝ, size b w Δ ≤ J → ∀ n : ℕ, |cen b Δ n 3 w| ≤ C * n := by
  obtain ⟨ρ, D, hρ, hρ1, hD, H⟩ := clustering hJ0
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^4 = ρ := by
    refine ⟨Real.sqrt (Real.sqrt ρ), by positivity, ?_, ?_⟩
    · rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos, one_pow]; exact hρ1
    · rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hρ0.le]
  have hr2 : 0 < 1 - r := by linarith
  refine ⟨64 * (1+D) * (2/(1-r))^2, by positivity, fun b w Δ hJ n => ?_⟩
  have hK := free_self b w Δ n
  have hc : Decays (freeExponent b w Δ n) D ρ := fun p l hpl X Y hX hY => by
    have h := H n _ (free_links b w Δ hJ n) p l hpl X Y hX hY
    rwa [free_ham] at h
  have h := third_le hK hD.le hρ hρ1 hc hr0 hr1 hr
  unfold cen
  rw [avg_eq, moment_eq, pow_succ, pow_two]
  exact (Complex.abs_re_le_norm _).trans h

#print axioms third_le
#print axioms cen_deriv
#print axioms cen_three_le
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
