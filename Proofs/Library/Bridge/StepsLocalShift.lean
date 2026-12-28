import Bridge.StepsLocalVar
import StringsIX.ThermoMass

/-!
Weights of the sectors N = k of the number of down spins.

Let ρ = e^K/Tr e^K, where K commutes with the magnetization, let Π_k be the projection onto N = k and q(k) its weight, and let
σ_i remove a down spin at the site i.  With X_i = ρ^{-1/2}σ_iρ^{1/2} and G = Σ X_iX_i† one has (k+1)q(k+1) = ⟨Π_kG⟩
(`shift_mass`) and ⟨G⟩ = ⟨N⟩ (`shift_mean`).  `sector_cauchy` is the Cauchy-Schwarz inequality Σ_k |⟨Π_kY⟩| ≤ ⟨Y²⟩^{1/2} for a
self-adjoint operator Y that commutes with all Π_k.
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

/-! ### Projections onto N = k -/

theorem sector_comm (k : ℕ) {A : Physical N} (h : Commute (totalSz N) A) : Commute (sector N k) A := by
  have h1 := totalSz_numberDown h
  ext x y
  have h2 := congrArg (fun X : Physical N => X x y) h1.eq
  simp only [diagonal_mul, mul_diagonal] at h2
  simp only [sector, diagonal_mul, mul_diagonal]
  by_cases h3 : A x y = 0
  · rw [h3, mul_zero, zero_mul]
  · have h4 : (numberDown x : ℂ) = numberDown y := by
      rw [mul_comm] at h2
      exact mul_left_cancel₀ h3 h2
    have h5 : numberDown x = numberDown y := by exact_mod_cast h4
    rw [h5, mul_comm]

theorem sector_nonneg (k : ℕ) : 0 ≤ sector N k := by
  have h := (posSemidef_self_mul_conjTranspose (sector N k)).nonneg
  rwa [sector_star, sector_sq] at h

theorem sector_sum : ∑ k ∈ range (N+1), sector N k = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst h
    simp [sector, range_number x]
  · simp [sector, h]

theorem sector_large {k : ℕ} (hk : N < k) : sector N k = 0 := by
  ext x y
  have h1 : numberDown x ≠ k := by have := mem_range.1 (range_number x); omega
  by_cases h : x = y
  · subst h; simp [sector, h1]
  · simp [sector, h]

theorem mass_eq (k : ℕ) (K : Physical N) : mass k K = (mean K (sector N k)).re := by
  unfold mass mean
  rw [sector_star, trace_mul_comm, ← Matrix.mul_assoc, sector_sq, trace_mul_comm]

/-- The operator that removes a down spin at the site i. -/
def drop1 (N i : ℕ) : Physical N := E N i false true

theorem drop1_star (i : ℕ) : (drop1 N i)ᴴ = E N i true false := E_star N i false true

theorem drop1_sector {i : ℕ} (hi : i < N) (k : ℕ) : drop1 N i * sector N (k+1) = sector N k * drop1 N i := by
  ext x y
  simp only [sector, diagonal_mul, mul_diagonal]
  by_cases h : drop1 N i x y = 0
  · rw [h, zero_mul, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := E_support (i := ⟨i, hi⟩) h
    have h4 : numberDown y = numberDown x + 1 := by
      unfold numberDown
      rw [← Finset.add_sum_erase _ _ (mem_univ (⟨i, hi⟩ : Fin N)), ← Finset.add_sum_erase univ (fun j => if x j then 1 else 0)
        (mem_univ (⟨i, hi⟩ : Fin N)), ← h1, ← h2]
      have h5 : ∑ j ∈ univ.erase (⟨i, hi⟩ : Fin N), (if y j then 1 else 0) =
          ∑ j ∈ univ.erase (⟨i, hi⟩ : Fin N), if x j then 1 else 0 :=
        sum_congr rfl fun j hj => by rw [h3 j (ne_of_mem_erase hj)]
      rw [h5]
      simp; ring
    rw [h4, mul_comm]
    simp only [Nat.add_right_cancel_iff]

/-- X_iX_i† for X_i = ρ^{-1/2}σ_iρ^{1/2}. -/
def shift (K : Physical N) (i : ℕ) : Physical N :=
  conjugate K (drop1 N i) (2:ℝ)⁻¹ * (conjugate K (drop1 N i) (2:ℝ)⁻¹)ᴴ

theorem conj_half (K V : Physical N) : conjugate K V (2:ℝ)⁻¹ = half (-K) * V * half K := rfl

theorem trace_cycle {n : Type*} [Fintype n] [DecidableEq n] {S R P P' a a' : Matrix n n ℂ} (h1 : S * R = 1) (h2 : R * S = 1)
    (hc : P * S = S * P) (h : P' * a' = a' * P) :
    (S * S * (P' * (a' * a))).trace = (S * S * (P * (R * a * S * (S * (a' * R))))).trace := by
  have e1 : S * S * (P' * (a' * a)) = S * S * a' * (P * a) := by
    rw [← Matrix.mul_assoc P', h]; simp only [Matrix.mul_assoc]
  have e2 : S * S * (P * (R * a * S * (S * (a' * R)))) = S * (P * a * (S * S * a') * R) := by
    have e3 : S * (P * R) = P := by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, h1, Matrix.mul_one]
    calc _ = S * (S * (P * R) * a * (S * S * a') * R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e3]
  rw [e1, e2, trace_mul_comm S, Matrix.mul_assoc _ R, h2, Matrix.mul_one, trace_mul_comm (P * a)]

theorem shift_eq (hK : IsSelfAdjoint K) (i : ℕ) :
    shift K i = half (-K) * drop1 N i * half K * (half K * (E N i true false * half (-K))) := by
  unfold shift
  rw [conj_half, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, half_adjoint hK.neg, half_adjoint hK, drop1_star]

/-- ⟨P' σ_i†σ_i⟩ = ⟨P X_iX_i†⟩ if P commutes with the exponent and P' σ_i† = σ_i† P. -/
theorem shift_trace (hK : IsSelfAdjoint K) {P P' : Physical N} (hP : Commute P K) {i : ℕ}
    (h : P' * E N i true false = E N i true false * P) :
    mean K (P' * E N i true true) = mean K (P * shift K i) := by
  have hc : Commute P (half K) := by
    let : NormedAlgebra ℚ (Physical N) := .restrictScalars ℚ ℂ _
    exact (hP.smul_right _).exp_right
  have h4 := half_inv (-K)
  rw [neg_neg] at h4
  have e1 : E N i true true = E N i true false * drop1 N i := (E_mul N i true false true).symm
  rw [mean_eq, mean_eq, shift_eq hK, e1, ← half_mul_half hK]
  exact congrArg _ (trace_cycle (half_inv K) h4 hc.eq h)

theorem raise_sector {i : ℕ} (hi : i < N) (k : ℕ) : sector N (k+1) * E N i true false = E N i true false * sector N k := by
  have h := congrArg Matrix.conjTranspose (drop1_sector hi k)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sector_star, sector_star, drop1_star] at h

theorem shift_self (K : Physical N) (i : ℕ) : IsSelfAdjoint (shift K i) := by
  change (_ * _)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rfl

/-- The number of down spins. -/
def number (N : ℕ) : Physical N := ∑ i ∈ range N, E N i true true

theorem number_eq (N : ℕ) : number N = diagonal fun x : Bits N => (numberDown x : ℂ) := by
  unfold number
  rw [← Fin.sum_univ_eq_sum_range (fun i => E N i true true)]
  ext x y
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [E_diagonal, numberDown, true_and, ite_true, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  · simp [E_diagonal, h]

theorem sector_number (k : ℕ) : sector N k * number N = (k:ℂ) • sector N k := by
  rw [number_eq]
  ext x y
  simp only [sector, diagonal_mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    by_cases h1 : numberDown x = k
    · simp [h1]
    · simp [h1]
  · simp [h]

/-- (k+1) q(k+1) = ⟨Π_k G⟩, G = Σ X_iX_i†. -/
theorem shift_mass (hK : IsSelfAdjoint K) (hc : Commute (totalSz N) K) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * mass (k+1) K = (mean K (sector N k * ∑ i ∈ range N, shift K i)).re := by
  have h1 : mean K (sector N (k+1) * number N) = mean K (sector N k * ∑ i ∈ range N, shift K i) := by
    unfold number
    rw [Matrix.mul_sum, Matrix.mul_sum, mean_sum, mean_sum]
    exact sum_congr rfl fun i hi => shift_trace hK (sector_comm k hc) (raise_sector (mem_range.1 hi) k)
  rw [← h1, sector_number, mean_smul, mass_eq, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]

theorem shift_mean (hK : IsSelfAdjoint K) : mean K (∑ i ∈ range N, shift K i) = mean K (number N) := by
  unfold number
  rw [mean_sum, mean_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := shift_trace hK (P := 1) (P' := 1) (Commute.one_left K) (i := i) (by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.one_mul, Matrix.one_mul] at h
  exact h.symm

/-! ### The Cauchy-Schwarz inequality on the sectors -/

/-- Σ_k |⟨Π_k Y⟩| ≤ √V if Y is self-adjoint, commutes with all Π_k and ⟨Y²⟩ ≤ V. -/
theorem sector_cauchy (hK : IsSelfAdjoint K) {Y : Physical N} (hY : IsSelfAdjoint Y) (hc : ∀ k, Commute (sector N k) Y) {V : ℝ}
    (hV : 0 < V) (h : (mean K (Y * Y)).re ≤ V) : ∑ k ∈ range (N+1), |(mean K (sector N k * Y)).re| ≤ Real.sqrt V := by
  let t := Real.sqrt V
  have ht : 0 < t := Real.sqrt_pos.2 hV
  have htt : t * t = V := Real.mul_self_sqrt hV.le
  have key : ∀ k, 2 * t * |(mean K (sector N k * Y)).re| ≤
      t * t * (mean K (sector N k)).re + (mean K (sector N k * (Y * Y))).re := fun k => by
    have h1 : ∀ e : ℝ, e * e = 1 → 0 ≤ t * t * (mean K (sector N k)).re - 2 * t * (e * (mean K (sector N k * Y)).re) +
        (mean K (sector N k * (Y * Y))).re := fun e he => by
      let W : Physical N := (t:ℂ) • 1 - (e:ℂ) • Y
      have hW : Wᴴ = W := (scalar_self t).sub (smul_self e hY)
      have h2 : 0 ≤ W * sector N k * Wᴴ := star_right_conjugate_nonneg (sector_nonneg k) W
      have h3 := mean_pos hK h2
      have h4 : W * sector N k * Wᴴ =
          ((t*t : ℝ) : ℂ) • sector N k - ((2*t*e : ℝ) : ℂ) • (sector N k * Y) + sector N k * (Y * Y) := by
        have h5 : W * sector N k = sector N k * W := by
          simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
            (hc k).eq]
        have h6 : W * W = ((t*t : ℝ) : ℂ) • 1 - ((2*t*e : ℝ) : ℂ) • Y + Y * Y := by
          have h7 : ((e:ℂ)) * e = 1 := by exact_mod_cast he
          simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
            smul_sub, smul_smul, h7, one_smul]
          push_cast
          module
        rw [hW, h5, Matrix.mul_assoc, h6, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      rw [h4, mean_add, mean_sub, mean_smul, mean_smul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul] at h3
      linarith
    have h2 := h1 1 (by norm_num)
    have h3 := h1 (-1) (by norm_num)
    rcases abs_cases (mean K (sector N k * Y)).re with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] <;> linarith
  have h1 := sum_le_sum fun k (_ : k ∈ range (N+1)) => key k
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← Complex.re_sum, ← mean_sum, ← mean_sum, ← Finset.sum_mul,
    sector_sum, Matrix.one_mul, mean_unit hK, Complex.one_re, mul_one, htt] at h1
  have h2 : 2 * t * ∑ k ∈ range (N+1), |(mean K (sector N k * Y)).re| ≤ 2 * t * t := by linarith [h1, h]
  exact le_of_mul_le_mul_left h2 (by positivity)

#print axioms shift_mass
#print axioms shift_mean
#print axioms sector_cauchy
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
