import StringsIX.FlipIXSigns
import StringsIX.FlipIXGibbs

/-! Spin reversal conjugates the twist. The alternating transformation contributes
a minus sign on each bulk exchange and the residual phase exp(iπn) at the seam. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

theorem phase_neg (φ : ℝ) : phase (-φ) = star (phase φ) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_length (φ : ℝ) (n : ℕ) :
    phase (φ + Real.pi * n) = phase φ * (-1:ℂ)^n := by
  unfold phase
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,add_mul,Complex.exp_add,
    show (Real.pi:ℂ) * n * Complex.I = (n:ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]

theorem phase_even (φ : ℝ) (k : ℕ) :
    phase (φ + Real.pi * ((2*k:ℕ):ℝ)) = phase φ := by
  simp only [phase_length,pow_mul,neg_sq,one_pow,mul_one]

theorem phase_odd (φ : ℝ) (k : ℕ) :
    phase (φ + Real.pi * ((2*k+1:ℕ):ℝ)) = phase (φ + Real.pi) := by
  have h : phase (φ + Real.pi) = phase φ * (-1:ℂ) := by
    simpa using phase_length φ 1
  rw [h,phase_length,pow_succ,pow_mul]
  simp

theorem reversal_complex (c : ℂ) (X : Physical n) :
    reversal n (c • X) = c • reversal n X := rfl

theorem reversal_interaction (Δ φ : ℝ) (n i j : ℕ) :
    reversal n (interactionEnergy Δ φ n i j) = interactionEnergy Δ (-φ) n i j := by
  simp only [interactionEnergy, map_add,map_sub,map_one,map_smul,reversal_complex,map_mul,
    reversal_E,reversal_Sz,Bool.not_false,Bool.not_true,neg_mul_neg,phase_neg,star_star]
  rw [add_comm (star (phase φ) • _)]

theorem alternating_hop (hi : i < n) (hj : j < n) (a : Bool) :
    alternating n (E n i a (!a) * E n j (!a) a) =
      ((-1:ℂ)^i * (-1:ℂ)^j) • (E n i a (!a) * E n j (!a) a) := by
  rw [map_mul, alternating_E hi, alternating_E hj, smul_mul_assoc, mul_smul_comm, smul_smul]
  cases a <;> simp [colour]

theorem alternating_interaction (hi : i < n) (hj : j < n) (Δ φ ψ : ℝ)
    (hψ : phase ψ = -(phase φ * ((-1:ℂ)^i * (-1:ℂ)^j))) :
    alternating n (interactionEnergy Δ φ n i j) = -interactionEnergy (-Δ) ψ n i j := by
  have hc : star (phase ψ) = -(star (phase φ) * ((-1:ℂ)^i * (-1:ℂ)^j)) := by
    rw [hψ,star_neg,star_mul]
    simp only [star_mul,star_pow,star_neg,star_one]
    ring
  have h₁ := alternating_hop hi hj false
  have h₂ := alternating_hop hi hj true
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  rw [interactionEnergy,interactionEnergy,map_add,map_smul,map_smul,map_add,
    alternating_complex,alternating_complex,h₁,h₂,smul_smul,smul_smul,
    map_sub,map_mul,alternating_Sz hi,alternating_Sz hj,map_smul,map_one,hc,hψ]
  simp only [neg_smul,←neg_add,smul_neg,neg_neg]

theorem alternating_bulk (hi : i+1 < n) (Δ : ℝ) :
    alternating n (interactionEnergy Δ 0 n i (i+1)) =
      -interactionEnergy (-Δ) 0 n i (i+1) := by
  apply alternating_interaction (by omega) hi
  have h : (-1:ℂ)^i * (-1:ℂ)^i = 1 := colour_sq i true
  rw [pow_succ,←mul_assoc ((-1:ℂ)^i),h]
  simp

theorem alternating_seam (hn : 2 ≤ n) (Δ φ : ℝ) :
    alternating n (interactionEnergy Δ φ n (n-1) 0) =
      -interactionEnergy (-Δ) (φ + Real.pi * n) n (n-1) 0 := by
  apply alternating_interaction (by omega) (by omega)
  rw [phase_length,pow_zero,mul_one]
  have hs : (-1:ℂ)^n = (-1:ℂ)^(n-1)*(-1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hs]
  ring

theorem reversal_centered (n : ℕ) :
    reversal n (centeredNumber n) = -centeredNumber n := by
  simp only [centeredNumber,map_neg,map_sum,reversal_Sz,sum_neg_distrib]

theorem alternating_centered (n : ℕ) :
    alternating n (centeredNumber n) = centeredNumber n := by
  rw [centeredNumber,map_neg,map_sum]
  congr 1
  exact sum_congr rfl fun _ h => alternating_Sz (mem_range.mp h)

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.phase_neg
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.phase_length
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.phase_even
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.phase_odd
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_complex
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_interaction
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_hop
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_interaction
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_seam
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reversal_centered
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_centered
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
