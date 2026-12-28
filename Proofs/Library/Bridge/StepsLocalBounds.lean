import Bridge.StepsLocalLimit
import Bridge.StepsLocalThird

/-!
Uniform bounds for the law q(k) of the number N of down spins in the free chain of L sites.

`law_bounds`: sup_k q(k) ≤ CL^{-1/2} and Σ_k (q(k+1)-q(k))² ≤ CL^{-3/2} for L ≥ 1, and Var N ≥ cL for L ≥ L₀, uniformly for
bounded parameters.  With the notation of `StepsLocalLaw` one has m(q(k+1)-q(k)) = ⟨Π_k(G-m)⟩ - (k+1-m)q(k+1), and by the
Cauchy-Schwarz inequality in the sector N = k both squares are at most sup q times a term whose sum over k is O(L)
(`sector_square`).  The lower bound of the variance follows from the bound on sup q (`second_ge`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered Clu
variable {N : ℕ} {K : Physical N}

/-- ⟨Π_kY⟩² ≤ q(k)⟨Π_kY²⟩ for a self-adjoint Y that commutes with Π_k. -/
theorem sector_square (hK : IsSelfAdjoint K) {Y : Physical N} (hY : IsSelfAdjoint Y) {k : ℕ} (hc : Commute (sector N k) Y) :
    (mean K (sector N k * Y)).re ^ 2 ≤ mass k K * (mean K (sector N k * (Y * Y))).re := by
  have key : ∀ t : ℝ, 0 ≤ mass k K * (t * t) + (-(2 * (mean K (sector N k * Y)).re)) * t +
      (mean K (sector N k * (Y * Y))).re := fun t => by
    let W : Physical N := (t:ℂ) • 1 - Y
    have hW : Wᴴ = W := (scalar_self t).sub hY
    have h3 := mean_pos hK (star_right_conjugate_nonneg (sector_nonneg k) W)
    have h4 : W * sector N k * star W =
        ((t*t : ℝ) : ℂ) • sector N k - ((2*t : ℝ) : ℂ) • (sector N k * Y) + sector N k * (Y * Y) := by
      have h5 : W * sector N k = sector N k * W := by
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hc.eq]
      have h6 : W * W = ((t*t : ℝ) : ℂ) • 1 - ((2*t : ℝ) : ℂ) • Y + Y * Y := by
        simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          smul_sub, smul_smul]
        push_cast
        module
      change W * sector N k * Wᴴ = _
      rw [hW, h5, Matrix.mul_assoc, h6, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    rw [h4, mean_add, mean_sub, mean_smul, mean_smul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← mass_eq] at h3
    linarith
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

/-- The number of integers k with |k-m| < d is at most 2d+1. -/
theorem card_window (n : ℕ) {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) :
    ((((range n).filter fun k : ℕ => |(k:ℝ) - m| < d).card : ℕ) : ℝ) ≤ 2*d + 1 := by
  have h1 : ((range n).filter fun k : ℕ => |(k:ℝ) - m| < d) ⊆ Icc ⌈m-d⌉₊ ⌊m+d⌋₊ := fun k hk => by
    have h2 := abs_lt.1 (mem_filter.1 hk).2
    exact mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  refine (Nat.cast_le.2 (card_le_card h1)).trans ?_
  rw [Nat.card_Icc]
  rcases le_total (⌊m+d⌋₊ + 1) ⌈m-d⌉₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
  · rw [Nat.cast_sub h]
    push_cast
    linarith [Nat.le_ceil (m-d), Nat.floor_le (add_nonneg hm hd)]

/-- If all weights are at most S and S is small compared with 1/d, the second moment about m is at least d²/2. -/
theorem second_ge {n : ℕ} {q : ℕ → ℝ} (hq : ∀ k, 0 ≤ q k) (h1 : ∑ k ∈ range n, q k = 1) {m d S : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hS : ∀ k, q k ≤ S) (h : (2*d+1)*S ≤ 1/2) : d^2/2 ≤ ∑ k ∈ range n, ((k:ℝ) - m)^2 * q k := by
  have hS0 : 0 ≤ S := (hq 0).trans (hS 0)
  have h2 : ∑ k ∈ (range n).filter (fun k : ℕ => |(k:ℝ) - m| < d), q k ≤ 1/2 :=
    (sum_le_card_nsmul _ _ _ fun k _ => hS k).trans (by
      rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_window n hm hd) hS0).trans h)
  have h3 := sum_filter_add_sum_filter_not (range n) (fun k : ℕ => |(k:ℝ) - m| < d) q
  calc d^2/2 ≤ d^2 * ∑ k ∈ (range n).filter (fun k : ℕ => ¬ |(k:ℝ) - m| < d), q k := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg d)
    _ = ∑ k ∈ (range n).filter (fun k : ℕ => ¬ |(k:ℝ) - m| < d), d^2 * q k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ (range n).filter (fun k : ℕ => ¬ |(k:ℝ) - m| < d), ((k:ℝ) - m)^2 * q k := sum_le_sum fun k hk => by
        refine mul_le_mul_of_nonneg_right ?_ (hq k)
        rw [← sq_abs ((k:ℝ) - m)]
        exact pow_le_pow_left₀ hd (not_lt.1 (mem_filter.1 hk).2) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => mul_nonneg (sq_nonneg _) (hq k)

/-- **The law of N in the free chain**: the bounds of the header, uniformly for bounded parameters. -/
theorem law_bounds {J : ℝ} (hJ0 : 0 ≤ J) : ∃ (C c : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ b z Δ : ℝ, size b z Δ ≤ J → ∀ L : ℕ, 1 ≤ L →
    (∀ k, mass k (freeExponent b z Δ L) ≤ C / Real.sqrt L) ∧
    ∑ k ∈ range (L+1), (mass (k+1) (freeExponent b z Δ L) - mass k (freeExponent b z Δ L))^2 ≤ C / (L * Real.sqrt L) ∧
    (L₀ ≤ L → c * L ≤ ∑ k ∈ range (L+1), ((k:ℝ) - (mean (freeExponent b z Δ L) (number L)).re)^2 *
      mass k (freeExponent b z Δ L)) := by
  obtain ⟨ρ, D, hρ, hρ1, hD, H⟩ := clustering hJ0
  obtain ⟨S, c₀, hS, hc₀, HS⟩ := spread hJ0
  have hr : 0 < 1 - ρ := by linarith
  let V := 6 * (1 + D) * (shiftB J + 1) ^ 2 * (8 / (1 - ρ))
  have hB := shiftB_pos J
  have hV : 0 < V := by positivity
  let e := 1 + majorant (4*J) 2 (2:ℝ)⁻¹ ^ 2
  have he : 0 < e := by positivity
  refine ⟨S + 4*S*V*e^2, (64*S^2)⁻¹/2, ⌈(4*S)^2⌉₊, by positivity, by positivity, fun b z Δ hJ L hL => ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have hK := free_self b z Δ L
  have hcK : Commute (totalSz L) (freeExponent b z Δ L) := totalSz_cutExponent b z Δ L 0
  have hc : Decays (freeExponent b z Δ L) D ρ := fun p l hpl X Y hX hY => by
    have h := H L _ (free_links b z Δ hJ L) p l hpl X Y hX hY
    rwa [free_ham] at h
  have q1 := quasi_shift (N := L) b z Δ hJ
  have q2 := quasi_number (N := L)
  have hm1 : (L:ℝ) * e⁻¹ ≤ (mean (freeExponent b z Δ L) (number L)).re := by
    have h1 : ∀ i ∈ range L, e⁻¹ ≤ (mean (freeExponent b z Δ L) (E L i true true)).re := fun i hi => by
      have h2 := mean_site b z Δ hJ (mem_range.1 hi)
      rw [inv_eq_one_div, div_le_iff₀ he, mul_comm]
      exact h2
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [card_range, nsmul_eq_mul, ← Complex.re_sum, ← mean_sum] at h2
    exact h2
  have hsup : ∀ k, mass k (freeExponent b z Δ L) ≤ S / Real.sqrt L := fun k => by
    obtain ⟨-, -, -, h2⟩ := HS b z Δ hJ L hL
    exact (mass_le hK k).trans h2
  generalize freeExponent b z Δ L = K at *
  let m := (mean K (number L)).re
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  have hq0 : ∀ k, 0 ≤ mass k K := mass_nonneg hK
  refine ⟨fun k => (hsup k).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsL.le), ?_, fun h0 => ?_⟩
  · let G := ∑ i ∈ range L, shift K i
    have hG : (mean K G).re = m := congrArg Complex.re (shift_mean hK)
    have hGs : IsSelfAdjoint G := isSelfAdjoint_sum _ fun i _ => shift_self K i
    have v1 : (mean K ((G - (m:ℂ) • 1) * (G - (m:ℂ) • 1))).re ≤ V * L := by
      have h1 := variance_le hK hD.le hρ hρ1 hc q1
      dsimp only at h1
      rw [show (mean K (∑ i ∈ range L, shift K i)).re = m from hG] at h1
      refine h1.trans ?_
      simp only [V]
      gcongr
      linarith
    have v2 : (mean K ((number L - (m:ℂ) • 1) * (number L - (m:ℂ) • 1))).re ≤ V * L := by
      refine (variance_le hK hD.le hρ hρ1 hc q2).trans ?_
      simp only [V]
      gcongr
      linarith
    have c1 : ∀ k, Commute (sector L k) (G - (m:ℂ) • 1) := fun k => by
      refine (Commute.sum_right _ _ _ fun i hi => sector_comm k ?_).sub_right ((Commute.one_right _).smul_right _)
      exact conjugate_mul_adjoint_commute (totalSz_selfAdjoint L) hcK (E_charge ⟨i, mem_range.1 hi⟩ false true) _
    have e1 : ∀ k, (mean K (sector L k * (G - (m:ℂ) • 1))).re = ((k+1 : ℕ):ℝ) * mass (k+1) K - m * mass k K := fun k => by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, mean_sub, mean_smul, Complex.sub_re, Complex.re_ofReal_mul,
        shift_mass hK hcK, mass_eq k]
    have hYs : IsSelfAdjoint (G - (m:ℂ) • 1) := hGs.sub (scalar_self m)
    generalize G - (m:ℂ) • 1 = Y at v1 c1 e1 hYs
    have t1 : ∑ k ∈ range (L+1), (mean K (sector L k * (Y * Y))).re ≤ V * L := by
      rw [← Complex.re_sum, ← mean_sum, ← Matrix.sum_mul, sector_sum, Matrix.one_mul]
      exact v1
    have t2 : ∑ k ∈ range (L+1), (((k+1 : ℕ):ℝ) - m)^2 * mass (k+1) K ≤ V * L := by
      have h1 := moment_eq K m 2
      rw [pow_two] at h1
      have h2 := sum_range_succ' (fun k : ℕ => ((k:ℝ) - m)^2 * mass k K) (L+1)
      have h3 := sum_range_succ (fun k : ℕ => ((k:ℝ) - m)^2 * mass k K) (L+1)
      rw [mass_large (Nat.lt_succ_self L), mul_zero, add_zero] at h3
      have h4 : 0 ≤ (((0:ℕ):ℝ) - m)^2 * mass 0 K := mul_nonneg (sq_nonneg _) (hq0 0)
      linarith
    generalize hs : S / Real.sqrt L = s at hsup
    have hs0 : 0 ≤ s := (hq0 0).trans (hsup 0)
    have t3 : ∀ k ∈ range (L+1), m^2 * (mass (k+1) K - mass k K)^2 ≤
        2*s*(mean K (sector L k * (Y * Y))).re + 2*s*((((k+1 : ℕ):ℝ) - m)^2 * mass (k+1) K) := fun k _ => by
      have h1 := sector_square hK hYs (c1 k)
      have h2 : 0 ≤ (mean K (sector L k * (Y * Y))).re := by
        have h3 := mean_pos hK (star_right_conjugate_nonneg (sector_nonneg k) Y)
        rwa [show Y * sector L k * star Y = sector L k * (Y * Y) by
          rw [show star Y = Y from hYs, ← (c1 k).eq, Matrix.mul_assoc]] at h3
      have h3 := h1.trans (mul_le_mul_of_nonneg_right (hsup k) h2)
      rw [e1] at h3
      have h4 : ((((k+1 : ℕ):ℝ) - m) * mass (k+1) K)^2 ≤ s * ((((k+1 : ℕ):ℝ) - m)^2 * mass (k+1) K) := by
        rw [mul_pow, sq (mass (k+1) K), ← mul_assoc, mul_comm s]
        exact mul_le_mul_of_nonneg_left (hsup _) (mul_nonneg (sq_nonneg _) (hq0 _))
      generalize ((k+1 : ℕ):ℝ) = a at h3 h4 ⊢
      generalize mass (k+1) K = x at h3 h4 ⊢
      generalize mass k K = y at h3 ⊢
      have h5 : m * (x - y) = (a*x - m*y) - (a-m)*x := by ring
      rw [← mul_pow, h5]
      nlinarith [sq_nonneg ((a*x - m*y) + (a-m)*x)]
    have t4 := sum_le_sum t3
    rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at t4
    have hT : 0 ≤ ∑ k ∈ range (L+1), (mass (k+1) K - mass k K)^2 := sum_nonneg fun _ _ => sq_nonneg _
    generalize ∑ k ∈ range (L+1), (mass (k+1) K - mass k K)^2 = T at t4 hT ⊢
    have t5 : m^2 * T ≤ 4*s*(V*L) := by
      have := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 2*s by positivity)
      have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 2*s by positivity)
      linarith
    have t6 : ((L:ℝ)*e⁻¹)^2 * T ≤ 4*s*(V*L) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm1 2) hT).trans t5
    rw [le_div_iff₀ (by positivity)]
    calc T * (L * Real.sqrt L) = (Real.sqrt L / L * e^2) * (((L:ℝ)*e⁻¹)^2 * T) := by field_simp
      _ ≤ (Real.sqrt L / L * e^2) * (4*s*(V*L)) := mul_le_mul_of_nonneg_left t6 (by positivity)
      _ = 4*S*V*e^2 := by rw [← hs]; field_simp
      _ ≤ _ := le_add_of_nonneg_left hS.le
  · have h1 : 4*S ≤ Real.sqrt L := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.2 h0))
    have h2 := second_ge hq0 (mass_total hK) hm0.le (d := Real.sqrt L / (8*S)) (by positivity) hsup (by
      have h3 : (2 * (Real.sqrt L / (8*S)) + 1) * (S / Real.sqrt L) = 1/4 + S / Real.sqrt L := by field_simp; ring
      rw [h3]
      have h4 : S / Real.sqrt L ≤ 1/4 := by rw [div_le_iff₀ hsL]; linarith
      linarith)
    refine le_trans (le_of_eq ?_) h2
    rw [div_pow, Real.sq_sqrt hL'.le]
    field_simp
    norm_num

#print axioms law_bounds
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
