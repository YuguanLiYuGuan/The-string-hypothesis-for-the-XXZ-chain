import XXZ.PhaseFourMinorCost

/-! Finite inequality in the precise scaling used for the window limit. -/
noncomputable section
open Matrix Real
namespace XXZ.Step70.Volume
variable {m N : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]
set_option maxHeartbeats 700000

theorem Conditions.error {n b : ℕ} {C B : ℝ} {w : m → ℝ} {J : Matrix N N ℂ}
    {U : Matrix N m ℂ} {V : Matrix m N ℂ}
    (h : Conditions n b C B w J U V) (hC : 2 ≤ C) (hB : C ≤ B)
    (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ log n) :
    ∃ D : Finset m, D.card ≤ 2*b ∧
      |log ‖J.det‖ + log (columns U) + log (rows V)| / (n:ℝ)^2 ≤
        small B n + 24*C*(b/n) + 12*C*((∑ i ∈ D, w i)/n) := by
  obtain ⟨hN,hd,hw,hJ,h₁,h₂,h₃,I,S,T,r,W,Z,F,hr,hr',hi,hs,ht,hf,hb,hp,hq,h₄,h₅,he⟩ := h
  have hN' : (Fintype.card N:ℝ) = 2*n := by exact_mod_cast hN
  have hn' : 2 ≤ (Fintype.card N:ℝ) := by linarith
  letI : Nonempty N := Fintype.card_pos_iff.mp (by exact_mod_cast
    (show (0:ℝ) < Fintype.card N by linarith))
  obtain ⟨hR,hP,hK,hZ⟩ := scale_bounds (hC.trans hB) hC hB hn hl
  have hcn : 0 ≤ C*n := mul_nonneg (by linarith) (by positivity)
  obtain ⟨D,hD,hT⟩ := selected (2*b) hd J I U V S T W Z F hi hs ht hf w
    (by simpa using hr) hn' (hN'.trans_le hR) (hN'.trans_le hP) hK hZ
    (show 0 ≤ poly B n by unfold poly; positivity) hcn hw hJ hb hp hq h₄ h₅ he h₁ h₂ h₃
  rw [hN', Fintype.card_fin] at hT
  simp only [scale,price,poly,log_exp,Nat.cast_mul,Nat.cast_ofNat] at hT
  refine ⟨D,hD,?_⟩
  have hpos : 0 < (n:ℝ) := by linarith
  rw [div_le_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
  apply hT.trans
  have hZ' : 0 ≤ B*n*log n :=
    mul_nonneg (mul_nonneg (by linarith) hpos.le) (by linarith)
  calc
    _ ≤ 5*(2*n)*(B*log n) + 18*(B*log n^2)*(B*n*log n) + 12*(2*b)*(C*n) +
        12*(C*n)*(∑ i ∈ D, w i) := by linarith only [mul_le_mul_of_nonneg_right hr' hZ']
    _ = _ := by unfold small; field_simp; ring

end XXZ.Step70.Volume
end

