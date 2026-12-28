import ReadScatterPair
import AnnalsGibbs.ClaudeTBAMainD
import AnnalsGibbs.ClaudeTBAMainG

/-! §7.1 in the notation used in the S8 statements. -/
noncomputable section
open Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Scatter
open Raw Scat

open Main Plane

/-- The 1-based quotient printed in §7.1. -/
def members (ϕ : ℂ → ℂ) (t φ ψ : ℝ) (i j : ℕ) (z : ℂ) : ℂ :=
  ∏ r ∈ Icc 1 i, ∏ k ∈ Icc 1 j,
    ϕ (z + (φ - ψ : ℝ) * Complex.I + (2*r - 2*k - i + j + 2) * (t * Complex.I)) /
    ϕ (z + (φ - ψ : ℝ) * Complex.I + (2*r - 2*k - i + j - 2) * (t * Complex.I))

theorem members_eq (ϕ : ℂ → ℂ) (t φ ψ : ℝ) (i j : ℕ) (z : ℂ) :
    members ϕ t φ ψ i j z =
      top (shift ϕ t (φ - ψ)) i j z / bot (shift ϕ t (φ - ψ)) i j z := by
  have e : ∀ (f : ℕ → ℂ) (n : ℕ), ∏ r ∈ Icc 1 n, f r = ∏ r ∈ range n, f (r+1) :=
    fun f n => by rw [range_eq_Ico, prod_Ico_add' f 0 n 1]; rfl
  unfold members top bot
  rw [Finset.prod_comm, e, ← prod_div_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [e, ← prod_div_distrib]
  refine prod_congr rfl fun k _ => ?_
  unfold shift
  push_cast
  rfl

/-- Agreement in a complex punctured neighbourhood and equality of kernels. -/
theorem members_kernel {ϕ : ℂ → ℂ} {t φ ψ : ℝ} {i j : ℕ} {F : ℂ → ℂ} {x : ℝ} {b : ℂ}
    (h : Pair ϕ t φ ψ i j F x b) :
    AnalyticAt ℂ F (x:ℂ) ∧ F x ≠ 0 ∧ F =ᶠ[𝓝[≠] (x:ℂ)] members ϕ t φ ψ i j ∧
    -(1 / (2 * π * Complex.I)) * logDeriv F x = b := by
  refine ⟨h.hol, h.nz, ?_, h.kernel⟩
  filter_upwards [h.agree] with z hz
  exact hz.2.trans (members_eq ..).symm

theorem eq_7_2_line (n : ℕ) (x : ℝ) :
    ∃ F, Reduced (shift phiR 1 0 n) (shift phiR 1 0 (-n : ℤ)) F x (aLin n x) := by
  obtain ⟨F, H⟩ := line n x
  refine ⟨F, H.hol, H.nz, H.agree, ?_⟩
  rw [H.kernel, Main.eq_7_2_isotropic]
  simp [rawA, phiR]

theorem eq_7_2_circle {t : ℝ} (ht : 0 < t) (n : ℕ) (x : ℝ) :
    ∃ F, Reduced (shift phiT t 0 n) (shift phiT t 0 (-n : ℤ)) F x (aCir t n (x : Circ)) := by
  obtain ⟨F, H⟩ := circle ht n x
  refine ⟨F, H.hol, H.nz, H.agree, ?_⟩
  rw [H.kernel, Main.eq_7_2_easyAxis ht]
  simp [rawA, phiT]

theorem eq_7_2_plane (α : ℝ) (n : ℕ) (m : ℤ) (x : ℝ) :
    ∃ F, Reduced (shift phiH (π * α) (m * π) n) (shift phiH (π * α) (m * π) (-n : ℤ))
      F x (scatA α n (m * π) x) := by
  obtain ⟨F, H⟩ := plane (π * α) m n x
  refine ⟨F, H.hol, H.nz, H.agree, ?_⟩
  rw [H.kernel, Main.eq_7_2_easyPlane]
  simp [rawA, phiH]

theorem eq_7_3_line {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) (x : ℝ) :
    ∃ F, Pair phiR 1 0 0 i j F x (scatB aLin i j x) := by
  have H := pair_line hj hij x
  rw [rawB_line (hj.trans hij) hj, ← scatB_eq lineModel aLin_zero (hj.trans hij) hj] at H
  exact H

theorem eq_7_3_circle {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ)
    {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) (x : ℝ) :
    ∃ F, Pair phiT t 0 0 i j F x (scatB (aCir t) i j (x : Circ)) := by
  subst t
  have H := pair_circle (Real.arcosh_pos hΔ) hj hij x
  rw [rawB_circle hΔ (hj.trans hij) hj,
      ← scatB_eq (circleModel Δ hΔ) (aCir_zero _) (hj.trans hij) hj] at H
  exact H

theorem eq_7_3_plane {α : ℝ} {i j : ℕ} (hi : Listed α i) (hj : Listed α j)
    (hij : (entry α j).u ≤ (entry α i).u) (x : ℝ) :
    ∃ F, Pair phiH (π * α) (phase α i) (phase α j) (entry α i).u (entry α j).u F x
      (scatTwo α i j x) := by
  have h1 := one_le_len hj
  obtain ⟨k, hk⟩ := phase_mem hi
  obtain ⟨l, hl⟩ := phase_mem hj
  have H := pair_plane (π * α) k l h1 hij x
  rw [← hk, ← hl, (entry_eq hi).1, (entry_eq hj).1, phase_eq hi, phase_eq hj, rawB_plane] at H
  rw [(entry_eq hi).1, (entry_eq hj).1, phase_eq hi, phase_eq hj, scatTwo_eq hi hj]
  exact H

/-- For two XXX strings of length 2, totalized division would erase the kernel at x = 0. -/
theorem two_two :
    rawS phiR 1 2 2 0 0 0 = 0 ∧
    (∃ F, Pair phiR 1 0 0 2 2 F 0 (5 / (4 * π))) ∧ (5 / (4 * π) : ℂ) ≠ 0 := by
  refine ⟨rawS_totalized ?_, ?_, ?_⟩
  · norm_num [bot, shift, phiR, prod_range_succ]
  · have h : scatB aLin 2 2 0 = 5 / (4 * π) := by
      norm_num [scatB, aLin, sum_range_succ]
      ring
    have H := eq_7_3_line (j := 2) (i := 2) (by decide) le_rfl 0
    rw [h] at H
    push_cast at H
    exact H
  · exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))

#print axioms members_eq
#print axioms members_kernel
#print axioms eq_7_2_line
#print axioms eq_7_2_circle
#print axioms eq_7_2_plane
#print axioms eq_7_3_line
#print axioms eq_7_3_circle
#print axioms eq_7_3_plane
#print axioms two_two
end XXZ.AnnalsGibbs.TBA.Scatter
end
