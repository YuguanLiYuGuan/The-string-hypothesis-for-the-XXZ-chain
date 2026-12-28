import XXZ.PhaseFourMinorErrors

/-! Two-sided finite price of deleting d directions and a rank-r correction. -/
noncomputable section
open Real
namespace XXZ.Step70.Volume
variable {m N r : Type} [Fintype m] [Fintype N] [Fintype r]
set_option maxHeartbeats 600000

theorem bounded (r N : Type) [Fintype r] [Fintype N] (d : ℕ) (u v : m → ℝ)
    (hd : Fintype.card m+d = Fintype.card N)
    (hb : Fintype.card r ≤ Fintype.card m)
    (hn : 2 ≤ (Fintype.card N:ℝ))
    {R K H z p : ℝ} (hR : (Fintype.card N:ℝ) ≤ R)
    (hp : (Fintype.card N:ℝ) ≤ p)
    (hk : R ≤ K) (hh : R ≤ H) (hz : z ≤ K) (hz' : 0 ≤ z)
    (hu : ∀ i, 1 ≤ u i) (hv : ∀ i, 1 ≤ v i) :
    max (penalty m N r d R K z p) (allowance N d R H u v) ≤
      3*Fintype.card N*log p + 18*Fintype.card r*log K + 12*d*log H +
        (∑ i, log (v i)) + (∑ i, log (u i)) := by
  have hn₁ : 1 ≤ (Fintype.card N:ℝ) := by linarith
  have hR₁ := hn₁.trans hR
  have hK := log_nonneg (hR₁.trans hk)
  have hH := log_nonneg (hR₁.trans hh)
  have hP := log_nonneg (hn₁.trans hp)
  have hr₀ := zero_le_one.trans hR₁
  have hm : Fintype.card m ≤ Fintype.card N := by omega
  have hem : (Fintype.card m : ℝ) ≤ Fintype.card N := Nat.cast_le.mpr hm
  have hc : (d:ℝ) ≤ Fintype.card N := by exact_mod_cast (show d ≤ Fintype.card N by omega)
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hH
  have ht' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card r)) hK
  have hv' : 0 ≤ ∑ i, log (v i) := Finset.sum_nonneg fun i _ => log_nonneg (hv i)
  have hu' : 0 ≤ ∑ i, log (u i) := Finset.sum_nonneg fun i _ => log_nonneg (hu i)
  refine max_le ?_ ?_
  · have hA := adj_bound N m d ((hn.trans hR).trans hk) ((hc.trans hR).trans hk)
      ((hem.trans hR).trans hk) (hR.trans hk) hk hr₀ hz hz'
    have hs : log (Fintype.card N * R) ≤ 2 * log H := by
      rw [log_mul (by positivity) (by positivity)]
      linarith only [log_le_log (by positivity) (hR.trans hh), log_le_log (by positivity) hh]
    unfold penalty
    linarith only [hv',hu',ht,
      factorial_cost (hn₁.trans hp) (show Fintype.card r + d ≤ Fintype.card N by omega) hp,
      factorial_cost (hn₁.trans hp) hm hp, mul_le_mul_of_nonneg_right hem hP,
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (Fintype.card r)),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)]
  · have ha := comp_bound N ((hn.trans hR).trans hh) (hR.trans hh) hh hr₀
    unfold allowance
    linarith only [ht',factorial_cost (hn₁.trans hp) le_rfl hp,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card N)) hP,
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)]

end XXZ.Step70.Volume
end

