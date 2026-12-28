import Bridge.StepsLocalLaw
import StringsIX.ThermoMass
import StringsIX.ThermoCosh
import StringsIX.ThermoConclusion
import AnnalsGibbs.MedianTilt

/-!
Weights of the sectors N = k in chains of different lengths, at different fields and with different ends.

`mass_split` is (3.1) for the weights: the weight of N = n in the free chain of N₁ + N₂ sites is at least a constant times
Σ_{i+j=n} q_{N₁}(i)q_{N₂}(j).  `median_field` is a field at which N has the median m, bounded for εL ≤ m ≤ (1-ε)L.  At the field
with p_z = M/L - 1/2 the weight of N = M is, up to a constant, the largest one among all fields (`mass_max`).  `mass_free`
compares the free chain with the twisted periodic chain and with the open chain with two boundary fields.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered StringsIX.SlopeIX
open Bethe (numberDown)
variable {N D : ℕ} {K : Physical N}

/-! ### Two pieces -/

theorem down_add (o : Bool) (x : Bits (N+D)) :
    numberDown x = numberDown (first o N D x) + numberDown (last o N D x) := by
  have h := spinSum_join o x
  simp only [spinSum_count, Nat.cast_add] at h
  have he : (numberDown x : ℝ) = (numberDown (first o N D x) : ℝ) + (numberDown (last o N D x) : ℝ) := by linarith
  exact_mod_cast he

theorem sector_trace (n : ℕ) (X : Physical N) :
    (sector N n * X * (sector N n)ᴴ).trace.re = ∑ x : Bits N, if numberDown x = n then (X x x).re else 0 := by
  rw [sector_star, trace_mul_comm, ← Matrix.mul_assoc, sector_sq]
  simp only [sector, Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem join_trace (o : Bool) {A : Physical N} (B : Physical D) (hA : ∀ x, (A x x).im = 0) (n : ℕ) :
    (sector (N+D) n * join o A B * (sector (N+D) n)ᴴ).trace.re =
      ∑ p ∈ antidiagonal n, (sector N p.1 * A * (sector N p.1)ᴴ).trace.re * (sector D p.2 * B * (sector D p.2)ᴴ).trace.re := by
  have h1 : (sector (N+D) n * join o A B * (sector (N+D) n)ᴴ).trace.re =
      ∑ u : Bits N, ∑ v : Bits D, if numberDown u + numberDown v = n then (A u u).re * (B v v).re else 0 := by
    rw [sector_trace, ← Fintype.sum_prod_type' (f := fun (u : Bits N) (v : Bits D) =>
      if numberDown u + numberDown v = n then (A u u).re * (B v v).re else 0), ← (pieces o N D).sum_comp]
    refine sum_congr rfl fun x _ => ?_
    change _ = if numberDown (first o N D x) + numberDown (last o N D x) = n then
      (A (first o N D x) (first o N D x)).re * (B (last o N D x) (last o N D x)).re else 0
    rw [← down_add]
    simp only [join, of_apply, Complex.mul_re, hA, zero_mul, sub_zero]
  rw [h1]
  simp only [sector_trace, sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : numberDown u + numberDown v = n
  · rw [sum_eq_single (numberDown u, numberDown v)]
    · simp [h]
    · intro p _ hp
      by_cases h2 : numberDown u = p.1
      · have h3 : numberDown v ≠ p.2 := fun h3 => hp (Prod.ext h2.symm h3.symm)
        simp [h3]
      · simp [h2]
    · exact fun h2 => absurd (mem_antidiagonal.2 h) h2
  · rw [sum_eq_zero fun p hp => ?_]
    · simp [h]
    · by_cases h2 : numberDown u = p.1
      · have h3 : numberDown v ≠ p.2 := fun h3 => h (by rw [h2, h3]; exact mem_antidiagonal.1 hp)
        simp [h3]
      · simp [h2]

/-- The constant of `mass_split`. -/
def splitC (J : ℝ) : ℝ := (((Real.exp (uniformCost (16*J)/2))^2)^2)^2

theorem splitC_pos (J : ℝ) : 0 < splitC J := by unfold splitC; positivity

/-- (3.1) for the weights of the sectors. -/
theorem mass_split {b z Δ J : ℝ} (hJ : size b z Δ ≤ J) (N D n : ℕ) :
    ∑ p ∈ antidiagonal n, mass p.1 (freeExponent b z Δ N) * mass p.2 (freeExponent b z Δ D) ≤
      splitC J * mass n (freeExponent b z Δ (N+D)) := by
  have hc : bound b z Δ 0 0 ≤ 16*J := by
    unfold bound
    simp only [mul_zero, abs_zero, add_zero]
    linarith
  have h := (xxz_order b z Δ 0 0 0 false false N D hc).2
  rw [free_ends] at h
  have h1 := compare_mass n h
  rw [join_trace false _ (fun x => ((Complex.nonneg_iff.mp
    ((state_pos (free_self b z Δ N)).posSemidef.diag_nonneg (i := x))).2).symm)] at h1
  exact h1

/-- The weights of a chain with ends and of the free chain. -/
theorem mass_free {b z Δ gL gR C : ℝ} (hc : bound b z Δ gL gR ≤ C) (φ : ℝ) (periodic : Bool) (n m : ℕ) :
    mass m (exponent b z Δ gL gR φ periodic n) ≤ cutPrice C * mass m (freeExponent b z Δ n) ∧
    mass m (freeExponent b z Δ n) ≤ cutPrice C * mass m (exponent b z Δ gL gR φ periodic n) := by
  have h₀ := exponent_self b z Δ gL gR φ periodic n
  have h₁ := free_self b z Δ n
  have h := relative_bound (half_sq h₀) (half_sq h₁) (partition_pos h₀) (partition_pos h₁)
    (relative_single (boundary_local b z Δ gL gR φ periodic n hc))
  exact ⟨compare_mass m h.1, compare_mass m h.2⟩

/-! ### The median -/

theorem sum_mass (K : Physical N) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ range (N+1), (if P k then mass k K else 0) =
      ∑ x : Bits N, if P (numberDown x) then (state K x x).re else 0 := by
  have h : ∀ k, (if P k then mass k K else 0) =
      ∑ x : Bits N, if numberDown x = k then (if P (numberDown x) then (state K x x).re else 0) else 0 := fun k => by
    rw [sector_diagonal]
    by_cases hk : P k
    · simp only [hk, ite_true]
      refine sum_congr rfl fun x _ => ?_
      unfold atCount diagProb
      by_cases hx : numberDown x = k <;> simp [hx, hk]
    · simp only [hk, ite_false]
      symm
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : numberDown x = k <;> simp [hx, hk]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq (range (N+1)) (numberDown x)]
  simp [range_number x]

/-- A field at which m is a median of the number of down spins of the free chain. -/
theorem median_field {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) {b Δ : ℝ} (hb : pairBound b Δ ≤ A) {n m : ℕ} (hm : ε*n ≤ m)
    (hm' : (m:ℝ) ≤ (1-ε)*n) : ∃ z : ℝ, |z| ≤ (2*A+1)/ε ∧
      1/2 ≤ (∑ k ∈ range (n+1), if k ≤ m then mass k (freeExponent b z Δ n) else 0) ∧
      1/2 ≤ ∑ k ∈ range (n+1), if m ≤ k then mass k (freeExponent b z Δ n) else 0 := by
  have h : ∀ (x : Bits n) (z : ℝ),
      Real.exp (-A*n + z*((numberDown x:ℝ)-n/2)) ≤ (NormedSpace.exp (freeExponent b z Δ n) x x).re ∧
      (NormedSpace.exp (freeExponent b z Δ n) x x).re ≤ Real.exp (A*n + z*((numberDown x:ℝ)-n/2)) := fun x z => by
    have h1 : ‖freeExponent b 0 Δ n‖ ≤ A * n := (free_norm b 0 Δ n).trans
      (mul_le_mul_of_nonneg_right (by unfold Gibbs.Bond.size; rwa [abs_zero, zero_add]) (Nat.cast_nonneg n))
    have h2 := exp_diagonal_bounds (free_self b 0 Δ n) h1 x
    rw [free_shift_diagonal, neg_mul, Real.exp_add, Real.exp_add]
    exact ⟨mul_le_mul_of_nonneg_right h2.1 (Real.exp_pos _).le, mul_le_mul_of_nonneg_right h2.2 (Real.exp_pos _).le⟩
  let Z := (2*A+1)/ε
  have hz : 0 ≤ Z := by positivity
  have hze : Z*ε = 2*A+1 := div_mul_cancel₀ _ hε.ne'
  let L (z : ℝ) := ∑ x : Bits n, if numberDown x ≤ m then (state (freeExponent b z Δ n) x x).re else 0
  let R (z : ℝ) := ∑ x : Bits n, if m ≤ numberDown x then (state (freeExponent b z Δ n) x x).re else 0
  have hlo : R (-Z) ≤ L (-Z) := by
    refine tilt_tail (free_self b (-Z) Δ n) (fun x => h x (-Z)) (fun x => m ≤ numberDown x) (fun x => numberDown x ≤ m)
      (fun _ => false) (by simp [numberDown]) fun x hx => ?_
    have he : numberDown (fun _ : Fin n => false) = 0 := by simp [numberDown]
    have hn : ε*n ≤ (numberDown x:ℝ) := hm.trans (by exact_mod_cast hx)
    rw [he, Nat.cast_zero, zero_sub, neg_mul_neg, ← hze, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hz
  have hhi : L Z ≤ R Z := by
    have he : numberDown (fun _ : Fin n => true) = n := by simp [numberDown]
    have hmn : m ≤ n := by
      have hmn' : (m:ℝ) ≤ n := by linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
      exact_mod_cast hmn'
    refine tilt_tail (free_self b Z Δ n) (fun x => h x Z) (fun x => numberDown x ≤ m) (fun x => m ≤ numberDown x)
      (fun _ => true) (by rwa [he]) fun x hx => ?_
    have hn : (numberDown x:ℝ) ≤ m := by exact_mod_cast hx
    rw [he, ← hze, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm', hn]) hz
  have hc : Continuous (fun z => L z - R z) := (tilt_tail_continuous b Δ (fun x : Bits n => numberDown x ≤ m)).sub
    (tilt_tail_continuous b Δ (fun x : Bits n => m ≤ numberDown x))
  obtain ⟨z, hz', he⟩ := intermediate_value_Icc' (neg_le_self hz) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (L Z - R Z) (L (-Z) - R (-Z)) from ⟨sub_nonpos.mpr hhi, sub_nonneg.mpr hlo⟩)
  have he' : L z = R z := sub_eq_zero.mp he
  have h1 : 1 ≤ L z + R z := by
    have hK := free_self b z Δ n
    rw [← diag_sum hK, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h2 := diag_nonneg hK x
    rcases le_total (numberDown x) m with h3 | h3
    · have h4 : 0 ≤ (if m ≤ numberDown x then (state (freeExponent b z Δ n) x x).re else 0) := by
        split
        exacts [h2, le_rfl]
      simp only [h3, ite_true]
      exact le_add_of_nonneg_right h4
    · have h4 : 0 ≤ (if numberDown x ≤ m then (state (freeExponent b z Δ n) x x).re else 0) := by
        split
        exacts [h2, le_rfl]
      simp only [h3, ite_true]
      exact le_add_of_nonneg_left h4
  refine ⟨z, abs_le.2 hz', ?_, ?_⟩
  · rw [sum_mass _ (fun k => k ≤ m)]
    change 1/2 ≤ L z
    linarith
  · rw [sum_mass _ (fun k => m ≤ k)]
    change 1/2 ≤ R z
    linarith

/-! ### The field with p_z = M/L - 1/2 -/

theorem pressure_near (b Δ z : ℝ) : |pressure b Δ z - Real.log (2*Real.cosh (z/2))| ≤ pairBound b Δ := by
  have h := pressure_error b Δ z
  rwa [show |b| * (2+5/2*|Δ|) = pairBound b Δ by unfold pairBound; rw [abs_mul, abs_two]; ring] at h

/-- The field is bounded if the density stays away from 0 and 1. -/
theorem field_le {A ε b Δ z a : ℝ} (hε : 0 < ε) (hb : pairBound b Δ ≤ A) (h : IsSubgradient (pressure b Δ) z a)
    (ha : |a| ≤ 1/2 - ε) : |z| ≤ (Real.log 2 + 2*A)/ε := by
  obtain ⟨h1, h2⟩ := linear_bounds fun x => (pressure_near b Δ x).trans hb
  have h3 := h1 z
  have h4 := h2 0
  have h5 := h 0
  have h6 : z*a ≤ |z| * (1/2 - ε) := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  rw [abs_zero, zero_div, zero_add] at h4
  rw [zero_mul, sub_zero] at h5
  rw [le_div_iff₀ hε]
  linarith

/-- At the field with p_z = M/L - 1/2 the weight of N = M is at least a constant times the weight at any other field. -/
theorem mass_max {b Δ z u J : ℝ} (hz : size b z Δ ≤ J) (hu : size b u Δ ≤ J) {L M : ℕ} (hL : 0 < L)
    (h : IsSubgradient (pressure b Δ) z ((M:ℝ)/L - 1/2)) :
    Real.exp (-(2*uniformCost (16*J))) * mass M (freeExponent b u Δ L) ≤ mass M (freeExponent b z Δ L) := by
  have hL' : (0:ℝ) < L := Nat.cast_pos.2 hL
  have h1 := abs_le.1 ((pressure_rate b Δ z (C := 16*J) (by linarith)).2 L hL)
  have h2 := abs_le.1 ((pressure_rate b Δ u (C := 16*J) (by linarith)).2 L hL)
  have h3 : 0 ≤ (z-u)*((M:ℝ) - L/2) + pressure b Δ u * L - pressure b Δ z * L := by
    have h4 := mul_nonneg (sub_nonneg.2 (h u)) hL'.le
    have h5 : ((M:ℝ)/L - 1/2) * L = M - L/2 := by field_simp
    calc (0:ℝ) ≤ _ := h4
      _ = (z-u)*(((M:ℝ)/L - 1/2) * L) + pressure b Δ u * L - pressure b Δ z * L := by ring
      _ = _ := by rw [h5]
  rw [mass_change b Δ z u, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mass_nonneg (free_self b u Δ L) M)
  linarith [h1.2, h2.1]

/-! ### The empty chain -/

/-- The weight of N = 0 in a short chain. -/
theorem mass_zero {b z Δ J : ℝ} (hJ : size b z Δ ≤ J) {n k : ℕ} (hn : n ≤ k) :
    Real.exp (-(2*(J*k))) / 2^k ≤ mass 0 (freeExponent b z Δ n) := by
  have hJ0 : 0 ≤ J := (size_nonneg b z Δ).trans hJ
  have hK := free_self b z Δ n
  have h1 : ‖freeExponent b z Δ n‖ ≤ J * k := (free_norm b z Δ n).trans
    (mul_le_mul hJ (Nat.cast_le.2 hn) (Nat.cast_nonneg n) hJ0)
  have h2 := exp_diagonal_bounds hK h1
  let x₀ : Bits n := fun _ => false
  have h3 : diagProb (freeExponent b z Δ n) x₀ ≤ mass 0 (freeExponent b z Δ n) := by
    rw [sector_diagonal]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x => atCount (diagProb (freeExponent b z Δ n)) 0 x)
      (fun x _ => ?_) (mem_univ x₀))
    · simp [atCount, x₀, numberDown]
    · unfold atCount
      split
      exacts [diag_nonneg hK x, le_rfl]
  have h4 : partition (freeExponent b z Δ n) ≤ 2^k * Real.exp (J*k) := by
    unfold partition Matrix.trace
    rw [Complex.re_sum]
    refine (sum_le_card_nsmul _ _ _ fun x _ => (h2 x).2).trans ?_
    rw [nsmul_eq_mul, card_univ]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h5 : Fintype.card (Bits n) = 2^n := by simp [Bits]
    rw [h5]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) hn
  refine le_trans ?_ h3
  unfold diagProb
  rw [state_diagonal_re, div_le_iff₀ (by positivity), mul_right_comm]
  have hp := partition_pos hK
  calc Real.exp (-(2*(J*k))) = Real.exp (-(J*k)) * Real.exp (-(J*k)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ (partition (freeExponent b z Δ n))⁻¹ * 2^k * (NormedSpace.exp (freeExponent b z Δ n) x₀ x₀).re := by
      refine mul_le_mul ?_ (h2 x₀).1 (Real.exp_pos _).le (by positivity)
      rw [inv_mul_eq_div, le_div_iff₀ hp]
      calc _ ≤ Real.exp (-(J*k)) * (2^k * Real.exp (J*k)) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = 2^k * (Real.exp (-(J*k)) * Real.exp (J*k)) := by ring
        _ = 2^k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

#print axioms mass_split
#print axioms mass_free
#print axioms median_field
#print axioms mass_max
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
