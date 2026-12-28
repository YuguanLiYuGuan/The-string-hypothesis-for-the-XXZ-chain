import Bridge.StepsLocalShift

/-!
Smoothness of the law of the number N of down spins in the free chain.

Let q(k) be the weight of N = k in the Gibbs state of the free chain of L sites, and G = Σ X_iX_i† as in `StepsLocalShift`, so
that (k+1)q(k+1) = ⟨Π_kG⟩.  The operators X_iX_i† are nearly local (`quasi_shift`), hence the variance of G is O(L), and by the
Cauchy-Schwarz inequality Σ_k |(k+1)q(k+1) - m q(k)| = O(√L) with m = ⟨N⟩.  Since the variance of N is O(L) and m ≥ cL, the
total variation of q is O(L^{-1/2}) (`spread`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered Clu
open Bethe (numberDown)
variable {N : ℕ} {K : Physical N}

/-! ### The free chain -/

section Chain
variable (b z Δ : ℝ) {J : ℝ} (hJ : size b z Δ ≤ J)

/-- The terms of the exponent of the free chain as links in the sense of `Clu`. -/
theorem free_links (hJ : size b z Δ ≤ J) (N : ℕ) : Links J (fun i => masked b z Δ N 0 i) where
  self i := masked_star b z Δ N 0 i
  norm i := (masked_norm b z Δ N 0 i).trans hJ
  supp i := fun k hk a c => masked_away b z Δ 0 (fun h => hk (by rw [Set.mem_ofPred_eq]; omega))
    (fun h => hk (by rw [Set.mem_ofPred_eq]; omega)) a c

theorem free_ham (N : ℕ) : ham (fun i => masked b z Δ N 0 i) 0 N = freeExponent b z Δ N := by
  unfold ham
  rw [← Finset.range_eq_Ico]
  rfl

/-- The constant of `Quasi` for the operators `shift`. -/
def shiftB (J : ℝ) : ℝ := majorant (4*J) 2 (2:ℝ)⁻¹ ^ 2 +
  2 * majorant (4*J) 2 (2:ℝ)⁻¹ * (4 * majorant (2*(4*J)) 2 (2:ℝ)⁻¹)

theorem shiftB_pos (J : ℝ) : 0 < shiftB J := by unfold shiftB majorant; positivity

include hJ

theorem quasi_shift : Quasi (shiftB J) (shift (freeExponent b z Δ N)) := by
  have hp : ∀ C : ℝ, 0 < majorant C 2 (2:ℝ)⁻¹ := fun C => Real.exp_pos _
  have h0 : ∀ {X : Physical N}, ‖X‖ ≤ majorant (4*J) 2 (2:ℝ)⁻¹ → ‖X * Xᴴ‖ ≤ shiftB J := fun {X} hX => by
    refine ((norm_mul_le _ _).trans ?_).trans (le_add_of_nonneg_right (by have := hp (4*J); have := hp (2*(4*J)); positivity))
    rw [Matrix.l2_opNorm_conjTranspose, sq]
    exact mul_le_mul hX hX (norm_nonneg _) (hp _).le
  intro i
  obtain ⟨h1, h2⟩ := conj_quasi b z Δ hJ (N := N) i (E_supp i false true) (E_norm N i false true)
  refine ⟨shift_self _ i, h0 h1, fun s => ?_⟩
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := h2 s
  refine ⟨Z * Zᴴ, hZ.mul hZ.star, h0 hZ1, (square_error h1 hZ1 hZ2).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

omit hJ in
theorem quasi_number : Quasi 1 (fun i => E N i true true) := fun i =>
  ⟨E_star N i true true, E_norm N i true true, fun s => ⟨E N i true true, (E_supp i true true).mono fun k hk => by
    rw [Set.mem_singleton_iff] at hk; rw [Set.mem_ofPred_eq]; omega, E_norm N i true true, by
    rw [sub_self, norm_zero]; positivity⟩⟩

/-- The mean number of down spins at a site is bounded below. -/
theorem mean_site {i : ℕ} (hi : i < N) :
    1 ≤ (1 + majorant (4*J) 2 (2:ℝ)⁻¹ ^ 2) * (mean (freeExponent b z Δ N) (E N i true true)).re := by
  have hK := free_self b z Δ N
  generalize hC : majorant (4*J) 2 (2:ℝ)⁻¹ = C
  obtain ⟨h1, -⟩ := conj_quasi b z Δ hJ (N := N) i (E_supp i true false) (E_norm N i true false)
  rw [hC] at h1
  generalize freeExponent b z Δ N = K at h1 hK ⊢
  have h2 : E N i true false * half K = half K * conjugate K (E N i true false) (2:ℝ)⁻¹ := by
    rw [conj_half, ← Matrix.mul_assoc, ← Matrix.mul_assoc, half_inv, Matrix.one_mul]
  have h3 := factor_bound h2 h1
  have e1 : (E N i true false)ᴴ = E N i false true := E_star N i true false
  have e2 : (E N i true true)ᴴ = E N i true true := E_star N i true true
  rw [half_sq hK, Matrix.conjTranspose_mul, half_adjoint hK, e1] at h3
  have h4 := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h3).mul_mul_conjTranspose_same (E N i true true)).trace_nonneg).1
  have e3 : E N i true true * (E N i true false * half K * (half K * E N i false true)) * (E N i true true)ᴴ =
      E N i true false * (NormedSpace.exp K * E N i false true) := by
    rw [e2, ← half_mul_half hK]
    calc _ = (E N i true true * E N i true false) * half K * half K * (E N i false true * E N i true true) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [E_mul, E_mul]; simp only [Matrix.mul_assoc]
  have e4 : (E N i true true * (((C^2 : ℝ) : ℂ) • NormedSpace.exp K) * (E N i true true)ᴴ).trace =
      ((C^2 : ℝ) : ℂ) * (NormedSpace.exp K * E N i true true).trace := by
    rw [e2, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, E_mul]
  have e5 : (E N i true false * (NormedSpace.exp K * E N i false true)).trace =
      (NormedSpace.exp K * E N i false false).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc, E_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, e3, trace_sub, e4, e5, Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at h4
  have h5 : ∀ X : Physical N, (mean K X).re = (partition K)⁻¹ * (NormedSpace.exp K * X).trace.re := fun X => by
    rw [mean_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have h6 : (mean K (E N i false false)).re ≤ C ^ 2 * (mean K (E N i true true)).re := by
    rw [h5, h5, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (partition_pos hK).le)
  have h7 : mean K (E N i true true) + mean K (E N i false false) = 1 := by
    rw [← mean_add, ← mean_unit hK, ← E_sum hi, Fintype.sum_bool]
  have h8 := congrArg Complex.re h7
  rw [Complex.add_re, Complex.one_re] at h8
  linarith
end Chain

/-- **The law of N in the free chain.**  Uniformly for bounded parameters b, z, Δ there is m, cL ≤ m, with
Σ_k |k - m|q(k) ≤ C√L, and the total variation of q is at most C/√L; q(k) is the weight of N = k. -/
theorem spread {J : ℝ} (hJ0 : 0 ≤ J) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b z Δ : ℝ, size b z Δ ≤ J → ∀ L : ℕ, 1 ≤ L →
    ∃ m : ℝ, c * L ≤ m ∧
    ∑ k ∈ range (L+1), |(k:ℝ) - m| * mass k (freeExponent b z Δ L) ≤ C * Real.sqrt L ∧
    ∑ k ∈ range (L+1), |mass (k+1) (freeExponent b z Δ L) - mass k (freeExponent b z Δ L)| ≤ C / Real.sqrt L := by
  obtain ⟨ρ, D, hρ, hρ1, hD, H⟩ := clustering hJ0
  have hr : 0 < 1 - ρ := by linarith
  let V := 6 * (1 + D) * (shiftB J + 1) ^ 2 * (8 / (1 - ρ))
  have hB := shiftB_pos J
  have hV : 0 < V := by positivity
  let e := 1 + majorant (4*J) 2 (2:ℝ)⁻¹ ^ 2
  have he : 0 < e := by positivity
  refine ⟨Real.sqrt V + 2 * Real.sqrt V * e, e⁻¹, by positivity, by positivity, fun b z Δ hJ L hL => ?_⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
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
  generalize hKe : freeExponent b z Δ L = K at *
  let m := (mean K (number L)).re
  let G := ∑ i ∈ range L, shift K i
  have hG : (mean K G).re = m := congrArg Complex.re (shift_mean hK)
  have hGs : IsSelfAdjoint G := isSelfAdjoint_sum _ fun i _ => shift_self K i
  have hNs : IsSelfAdjoint (number L) := isSelfAdjoint_sum _ fun i _ => E_star L i true true
  have v1 : (mean K ((G - (m:ℂ) • 1) * (G - (m:ℂ) • 1))).re ≤ V * L := by
    have h1 := variance_le hK hD.le hρ hρ1 hc q1
    dsimp only at h1
    rw [show (mean K (∑ i ∈ range L, shift K i)).re = m from hG] at h1
    refine h1.trans ?_
    simp only [V]
    gcongr
    linarith
  have v2 : (mean K ((number L - (m:ℂ) • 1) * (number L - (m:ℂ) • 1))).re ≤ V * L := by
    have h1 := variance_le hK hD.le hρ hρ1 hc q2
    refine h1.trans ?_
    simp only [V]
    gcongr
    linarith
  have hVL : 0 < V * L := by positivity
  have hsq : Real.sqrt (V * L) = Real.sqrt V * Real.sqrt L := Real.sqrt_mul hV.le _
  have c1 : ∀ k, Commute (sector L k) (G - (m:ℂ) • 1) := fun k => by
    refine (Commute.sum_right _ _ _ fun i hi => sector_comm k ?_).sub_right ((Commute.one_right _).smul_right _)
    exact conjugate_mul_adjoint_commute (totalSz_selfAdjoint L) hcK (E_charge ⟨i, mem_range.1 hi⟩ false true) _
  have c2 : ∀ k, Commute (sector L k) (number L - (m:ℂ) • 1) := fun k => by
    refine Commute.sub_right ?_ ((Commute.one_right _).smul_right _)
    rw [number_eq]
    exact Matrix.commute_diagonal _ _
  have s1 := sector_cauchy hK (hGs.sub (scalar_self m)) c1 hVL v1
  have s2 := sector_cauchy hK (hNs.sub (scalar_self m)) c2 hVL v2
  rw [hsq] at s1 s2
  have e1 : ∀ k, (mean K (sector L k * (G - (m:ℂ) • 1))).re = ((k+1 : ℕ):ℝ) * mass (k+1) K - m * mass k K := fun k => by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, mean_sub, mean_smul, Complex.sub_re, Complex.re_ofReal_mul,
      shift_mass hK hcK, mass_eq k]
  have hq0 : ∀ k, 0 ≤ mass k K := mass_nonneg hK
  have e2 : ∀ k : ℕ, |(mean K (sector L k * (number L - (m:ℂ) • 1))).re| = |(k:ℝ) - m| * mass k K := fun k => by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sector_number, mean_sub, mean_smul, mean_smul, Complex.sub_re,
      Complex.re_ofReal_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, ← mass_eq, ← sub_mul, abs_mul,
      abs_of_nonneg (hq0 k)]
  simp only [e1] at s1
  simp only [e2] at s2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm1
  refine ⟨m, by rw [mul_comm]; exact hm1, s2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (Real.sqrt_nonneg _)), ?_⟩
  have s3 : ∑ k ∈ range (L+1), |((k+1 : ℕ):ℝ) - m| * mass (k+1) K ≤ Real.sqrt V * Real.sqrt L := by
    refine le_trans ?_ s2
    have h1 := sum_range_succ' (fun k : ℕ => |(k:ℝ) - m| * mass k K) (L+1)
    have h2 := sum_range_succ (fun k : ℕ => |(k:ℝ) - m| * mass k K) (L+1)
    have h3 : mass (L+1) K = 0 := by rw [mass_eq, sector_large (Nat.lt_succ_self L)]; simp [mean]
    rw [h3, mul_zero, add_zero] at h2
    have h4 : 0 ≤ |((0:ℕ):ℝ) - m| * mass 0 K := mul_nonneg (abs_nonneg _) (hq0 0)
    linarith
  have s4 : m * ∑ k ∈ range (L+1), |mass (k+1) K - mass k K| ≤ 2 * (Real.sqrt V * Real.sqrt L) := by
    rw [mul_sum, two_mul]
    refine le_trans (sum_le_sum fun k _ => ?_) ((sum_add_distrib (f := fun k => |((k+1 : ℕ):ℝ) * mass (k+1) K - m * mass k K|)
      (g := fun k => |((k+1 : ℕ):ℝ) - m| * mass (k+1) K)).trans_le (add_le_add s1 s3))
    calc m * |mass (k+1) K - mass k K| = |m * (mass (k+1) K - mass k K)| := by rw [abs_mul, abs_of_pos hm0]
      _ = |(((k+1 : ℕ):ℝ) * mass (k+1) K - m * mass k K) - (((k+1 : ℕ):ℝ) - m) * mass (k+1) K| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by rw [abs_mul (((k+1 : ℕ):ℝ) - m), abs_of_nonneg (hq0 (k+1))])
  have hS : 0 < Real.sqrt L := Real.sqrt_pos.2 hL'
  have hT : 0 ≤ ∑ k ∈ range (L+1), |mass (k+1) K - mass k K| := sum_nonneg fun _ _ => abs_nonneg _
  have s5 : (L:ℝ) * e⁻¹ * ∑ k ∈ range (L+1), |mass (k+1) K - mass k K| ≤ 2 * (Real.sqrt V * Real.sqrt L) :=
    (mul_le_mul_of_nonneg_right hm1 hT).trans s4
  have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL'.le
  rw [le_div_iff₀ hS]
  refine le_trans ?_ (le_add_of_nonneg_left (Real.sqrt_nonneg V))
  have h9 : Real.sqrt L * ((∑ k ∈ range (L+1), |mass (k+1) K - mass k K|) * Real.sqrt L) ≤
      Real.sqrt L * (2 * Real.sqrt V * e) := by
    generalize ∑ k ∈ range (L+1), |mass (k+1) K - mass k K| = T at s5 ⊢
    calc Real.sqrt L * (T * Real.sqrt L) = Real.sqrt L * Real.sqrt L * T := by ring
      _ = e * ((L:ℝ) * e⁻¹ * T) := by rw [hLL]; field_simp
      _ ≤ e * (2 * (Real.sqrt V * Real.sqrt L)) := mul_le_mul_of_nonneg_left s5 he.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h9 hS

#print axioms spread
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
