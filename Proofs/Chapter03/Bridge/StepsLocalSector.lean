import Bridge.StepsLocalMean

/-!
**Local observables at fixed density**, 03_gibbs.tex:110-125, for the finite chains.

The chain is divided into two adjacent pieces I and J with N and D sites, D ≥ δ(N+D); `join o X 1` is X ⊗ 1 for an operator X on
I, where I is the left piece for o = false and the right piece for o = true.  `condState M K` is the normalized conditional state
ρ_M = Π_MωΠ_M/ω(N = M), ω = e^K/Tr e^K.  For X ≥ 0

  Tr ρ_M(X ⊗ 1) ≤ C sup_k ω_J⁰(N_J = k)/ω(N = M) · ω_I⁰(X) ≤ C_δ ω_I⁰(X)

at the field z_L with p_z(b,z_L) = M/L - 1/2, for the twisted periodic chain and the open chain with two boundary fields
(`piece_bound`).  The constants are uniform for bounded parameters, for all twists and for M/L in a compact subinterval of (0,1).
The first inequality is (3.1) on the sector N = M (`piece_le`, for every field and every M); the second one uses the bound of the
total variation of the law of N_J (`spread`) and the lower bound in (3.2).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX Clu
open Bethe (numberDown)
variable {L N D : ℕ} {K : Physical L}

/-! ### The conditional state -/

/-- The normalized conditional state ρ_M = Π_MωΠ_M/ω(N = M), ω = e^K/Tr e^K. -/
def condState (M : ℕ) (K : Physical L) : Physical L := ((mass M K : ℝ) : ℂ)⁻¹ • (sector L M * state K * sector L M)

theorem sector_mono {X Y : Physical L} (h : X ≤ Y) (M : ℕ) : sector L M * X * sector L M ≤ sector L M * Y * sector L M := by
  have h1 := star_right_conjugate_le_conjugate h (sector L M)
  rwa [show star (sector L M) = sector L M from sector_star L M] at h1

/-- Π_n on two pieces. -/
theorem sector_join (o : Bool) (N D n : ℕ) :
    sector (N+D) n = ∑ p ∈ antidiagonal n, join o (sector N p.1) (sector D p.2) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [sector, join, of_apply, diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [ite_true]
    rw [down_add o x]
    generalize numberDown (first o N D x) = u
    generalize numberDown (last o N D x) = v
    by_cases h1 : u + v = n
    · rw [ite_eq_left h1, sum_eq_single (u, v)]
      · simp
      · intro p _ hp
        by_cases h2 : u = p.1
        · have h3 : v ≠ p.2 := fun h3 => hp (Prod.ext h2.symm h3.symm)
          simp [h3]
        · simp [h2]
      · exact fun h2 => absurd (mem_antidiagonal.2 h1) h2
    · rw [ite_eq_right h1, sum_eq_zero fun p hp => ?_]
      by_cases h2 : u = p.1
      · have h3 : v ≠ p.2 := fun h3 => h1 (by rw [h2, h3]; exact mem_antidiagonal.1 hp)
        simp [h3]
      · simp [h2]
  · rw [ite_eq_right h, sum_eq_zero fun p _ => ?_]
    have h1 : first o N D x ≠ first o N D y ∨ last o N D x ≠ last o N D y := by
      by_contra h2
      rw [not_or, not_not, not_not] at h2
      exact h ((pieces o N D).injective (Prod.ext h2.1 h2.2))
    rcases h1 with h1 | h1 <;> simp [h1]

/-- Tr Π_n(A ⊗ B)Π_n(X ⊗ 1), if A and B conserve the number of down spins. -/
theorem piece_trace (o : Bool) {A : Physical N} {B : Physical D} (hA : ∀ k, Commute (sector N k) A)
    (hB : ∀ k, Commute (sector D k) B) (X : Physical N) (n : ℕ) :
    (sector (N+D) n * join o A B * sector (N+D) n * join o X 1).trace =
      ∑ p ∈ antidiagonal n, (A * (sector N p.1 * X)).trace * (B * sector D p.2).trace := by
  have h1 : sector (N+D) n * join o A B = join o A B * sector (N+D) n := by
    rw [sector_join o, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun p _ => by rw [join_mul, join_mul, (hA p.1).eq, (hB p.2).eq]
  rw [h1, Matrix.mul_assoc (join o A B), sector_sq, sector_join o, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  exact sum_congr rfl fun p _ => by rw [join_mul, join_mul, trace_join, Matrix.mul_one, Matrix.mul_assoc]

/-! ### The bound -/

theorem sector_mean_nonneg (hK : IsSelfAdjoint K) (hc : ∀ k, Commute (sector L k) (state K)) {X : Physical L} (hX : 0 ≤ X)
    (k : ℕ) : 0 ≤ (mean K (sector L k * X)).re := by
  have h0 := sector_mono (state_pos hK) k
  rw [Matrix.mul_zero, Matrix.zero_mul, (hc k).eq, Matrix.mul_assoc (state K), sector_sq] at h0
  have h1 := trace_pos_mul h0 hX
  rwa [Matrix.mul_assoc] at h1

theorem free_comm (b z Δ : ℝ) (L k : ℕ) : Commute (sector L k) (state (freeExponent b z Δ L)) := by
  let : NormedAlgebra ℚ (Physical L) := .restrictScalars ℚ ℂ _
  have h : Commute (totalSz L) (freeExponent b z Δ L) := totalSz_cutExponent b z Δ L 0
  rw [state_eq]
  exact (sector_comm k h).exp_right.smul_right _

/-- Σ_{i+j=n} a_i b_j ≤ S Σ_{i≤N} a_i if a ≥ 0 vanishes beyond N and b ≤ S. -/
theorem antidiagonal_le {a c : ℕ → ℝ} {S : ℝ} {N : ℕ} (ha : ∀ k, 0 ≤ a k) (h0 : ∀ k, N < k → a k = 0) (hc : ∀ k, c k ≤ S)
    (hS : 0 ≤ S) (n : ℕ) : ∑ p ∈ antidiagonal n, a p.1 * c p.2 ≤ S * ∑ k ∈ range (N+1), a k := by
  have h1 : ∑ p ∈ antidiagonal n, a p.1 * c p.2 ≤ ∑ p ∈ antidiagonal n, a p.1 * S :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc p.2) (ha p.1)
  refine h1.trans ?_
  rw [← Finset.sum_mul, mul_comm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine mul_le_mul_of_nonneg_left ?_ hS
  rw [← sum_filter_add_sum_filter_not (range (n+1)) (fun k => k ∈ range (N+1)),
    sum_eq_zero (s := (range (n+1)).filter fun k => ¬ k ∈ range (N+1)) fun k hk => h0 k (by
      have := (mem_filter.1 hk).2; rw [mem_range] at this; omega), add_zero]
  exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun k _ _ => ha k

/-- Tr ρ_M(X ⊗ 1) ≤ C sup_k ω_J⁰(N_J = k)/ω(N = M) · ω_I⁰(X) for X ≥ 0 on I, for every field z and every M. -/
theorem piece_le {b z Δ gL gR C : ℝ} (hc : bound b z Δ gL gR ≤ C) (φ : ℝ) (periodic o : Bool) (N D M : ℕ) {S : ℝ}
    (hS : ∀ k, mass k (freeExponent b z Δ D) ≤ S) {X : Physical N} (hX : 0 ≤ X) :
    (condState M (exponent b z Δ gL gR φ periodic (N+D)) * join o X 1).trace.re ≤
      (((Real.exp (uniformCost C/2))^2)^2)^2 * (S / mass M (exponent b z Δ gL gR φ periodic (N+D))) *
        (mean (freeExponent b z Δ N) X).re := by
  have hK := exponent_self b z Δ gL gR φ periodic (N+D)
  have hN := free_self b z Δ N
  have hD := free_self b z Δ D
  have h1 := sector_mono (xxz_order b z Δ gL gR φ periodic o N D hc).1 M
  have hS0 : 0 ≤ S := (mass_nonneg hD 0).trans (hS 0)
  have hq := mass_nonneg hK M
  have hJ : 0 ≤ join o X (1 : Physical D) := join_pos o hX zero_le_one
  have h2 := trace_pos_mul (sub_nonneg.2 h1) hJ
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_nonneg, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, piece_trace o (free_comm b z Δ N) (free_comm b z Δ D), Complex.re_sum] at h2
  have h3 : ∑ p ∈ antidiagonal M, ((state (freeExponent b z Δ N) * (sector N p.1 * X)).trace *
      (state (freeExponent b z Δ D) * sector D p.2).trace).re ≤ S * (mean (freeExponent b z Δ N) X).re := by
    have h4 : ∀ p : ℕ × ℕ, ((state (freeExponent b z Δ N) * (sector N p.1 * X)).trace *
        (state (freeExponent b z Δ D) * sector D p.2).trace).re =
        (mean (freeExponent b z Δ N) (sector N p.1 * X)).re * mass p.2 (freeExponent b z Δ D) := fun p => by
      have h5 : (state (freeExponent b z Δ D) * sector D p.2).trace = ((mass p.2 (freeExponent b z Δ D) : ℝ) : ℂ) := by
        rw [mass_eq]; exact mean_real hD (sector_star D p.2)
      rw [h5, mul_comm, Complex.re_ofReal_mul, mul_comm]
      rfl
    rw [sum_congr rfl fun p _ => h4 p]
    refine (antidiagonal_le (N := N) (sector_mean_nonneg hN (free_comm b z Δ N) hX) (fun k hk => ?_) hS hS0 M).trans
      (le_of_eq ?_)
    · rw [sector_large hk, Matrix.zero_mul]; simp [mean]
    · rw [← Complex.re_sum, ← mean_sum, ← Finset.sum_mul, sector_sum, Matrix.one_mul]
  unfold condState
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (inv_nonneg.2 hq)).trans
    (le_of_eq ?_)
  ring

/-- **Local observables at fixed density** (03_gibbs.tex:110-125): both inequalities for X ≥ 0 on a piece I, |J| ≥ δL. -/
theorem piece_bound (R : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ (C C' : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < C' ∧
    ∀ b Δ gL gR φ : ℝ, |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (periodic o : Bool) (N D : ℕ), L₀ ≤ N+D →
    δ * (N+D : ℕ) ≤ D → ∀ M : ℕ, ε * (N+D : ℕ) ≤ M → (M:ℝ) ≤ (1-ε) * (N+D : ℕ) → ∀ z : ℝ,
    HasDerivAt (pressure b Δ) ((M:ℝ)/(N+D : ℕ) - 1/2) z → ∀ X : Physical N, 0 ≤ X →
      (condState M (exponent b z Δ gL gR φ periodic (N+D)) * join o X 1).trace.re ≤
        C * ((⨆ k, mass k (freeExponent b z Δ D)) / mass M (exponent b z Δ gL gR φ periodic (N+D))) *
          (mean (freeExponent b z Δ N) X).re ∧
      C * ((⨆ k, mass k (freeExponent b z Δ D)) / mass M (exponent b z Δ gL gR φ periodic (N+D))) *
          (mean (freeExponent b z Δ N) X).re ≤ C' * (mean (freeExponent b z Δ N) X).re := by
  obtain ⟨c₁, C₁, Z, L₁, -, -, H₁⟩ := limit_free (pairBound_nonneg R R) hε
  obtain ⟨c, C₂, L₂, hc, -, H₂⟩ := local_limit R hε
  have hA := pairBound_nonneg R R
  obtain ⟨C₀, c₃, hC₀, -, H₃⟩ := spread (J := max Z 0 + pairBound R R) (add_nonneg (le_max_right _ _) hA)
  obtain ⟨P, hP⟩ : ∃ P, (((Real.exp (uniformCost (16*(Z + pairBound R R) + (2*R*R + 2*R*R))/2))^2)^2)^2 = P := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [← hP]; positivity
  refine ⟨P, P * (C₀ / (Real.sqrt δ * c)), max L₁ L₂ + 1, hP0, by positivity,
    fun b Δ gL gR φ hb hΔ hgL hgR periodic o N D hL hD M hM hM' z hz X hX => ?_⟩
  have hL1 : L₁ ≤ N+D := by have := le_max_left L₁ L₂; omega
  have hL2 : L₂ ≤ N+D := by have := le_max_right L₁ L₂; omega
  have hL0 : 0 < N+D := by omega
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hbΔ := pairBound_mono hb hΔ
  obtain ⟨hz1, -, -⟩ := H₁ b Δ hbΔ (N+D) hL1 hL0 M hM hM' z (subgradient_of_hasDerivAt (pressure_convex b Δ) hz)
  obtain ⟨h1, -⟩ := H₂ b Δ gL gR φ hb hΔ hgL hgR periodic (N+D) hL2 M hM hM' z hz
  have hbd : bound b z Δ gL gR ≤ 16*(Z + pairBound R R) + (2*R*R + 2*R*R) := by
    have h3 : ∀ g : ℝ, |g| ≤ R → |2*b*g| ≤ 2*R*R := fun g hg => by
      rw [abs_mul, abs_mul, abs_two]
      gcongr
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz1 hbΔ) (by norm_num)) (add_le_add (h3 gL hgL) (h3 gR hgR))
  have hL' : (0:ℝ) < (N+D : ℕ) := Nat.cast_pos.2 hL0
  have hD0 : (0:ℝ) < D := (mul_pos hδ hL').trans_le hD
  have hsz : size b z Δ ≤ max Z 0 + pairBound R R := add_le_add (hz1.trans (le_max_left _ _)) hbΔ
  obtain ⟨-, -, -, h2⟩ := H₃ b z Δ hsz D (Nat.cast_pos.1 hD0)
  have hK := free_self b z Δ D
  have h3 : ∀ k, mass k (freeExponent b z Δ D) ≤ C₀ / Real.sqrt D := fun k => (mass_le hK k).trans h2
  have h4 : BddAbove (Set.range fun k => mass k (freeExponent b z Δ D)) := ⟨_, by rintro _ ⟨k, rfl⟩; exact h3 k⟩
  have h5 := piece_le hbd φ periodic o N D M (le_ciSup h4) hX
  rw [hP] at h5
  refine ⟨h5, mul_le_mul_of_nonneg_right ?_ (mean_pos (free_self b z Δ N) hX)⟩
  refine mul_le_mul_of_nonneg_left ?_ hP0.le
  have hs : 0 < Real.sqrt (N+D : ℕ) := Real.sqrt_pos.2 hL'
  have hsD : Real.sqrt δ * Real.sqrt (N+D : ℕ) ≤ Real.sqrt D := by
    rw [← Real.sqrt_mul hδ.le]; exact Real.sqrt_le_sqrt hD
  have hsδ := Real.sqrt_pos.2 hδ
  have h6 : (⨆ k, mass k (freeExponent b z Δ D)) ≤ C₀ / (Real.sqrt δ * Real.sqrt (N+D : ℕ)) :=
    ciSup_le fun k => (h3 k).trans (div_le_div_of_nonneg_left hC₀.le (by positivity) hsD)
  calc _ ≤ C₀ / (Real.sqrt δ * Real.sqrt (N+D : ℕ)) / (c / Real.sqrt (N+D : ℕ)) :=
        div_le_div₀ (by positivity) h6 (by positivity) h1
    _ = _ := by field_simp

#print axioms sector_join
#print axioms piece_le
#print axioms piece_bound
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
