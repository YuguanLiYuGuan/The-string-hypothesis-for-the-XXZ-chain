import XXZ.PhaseFourMinorLog

/-! Two-sided logarithmic form of the completed matrix estimate. -/
noncomputable section
open Matrix Real
namespace XXZ.Step70.Volume
variable {m N r : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype r] [DecidableEq r]
theorem logarithmic (d : ℕ) (hd : Fintype.card m + d = Fintype.card N)
    (J I : Matrix N N ℂ) (U : Matrix N m ℂ) (V : Matrix m N ℂ)
    (S : Matrix m N ℂ) (T : Matrix N m ℂ)
    (W : Matrix m r ℂ) (Z : Matrix r m ℂ) (F : Matrix m m ℂ)
    (hi : J*I = 1) (hs : S*U=1) (ht : V*T=1) (hf : (V*J*U-W*Z)*F=1)
    (u v : m → ℝ) {R H K z p : ℝ}
    (hR : 0 < R) (hh : 1 ≤ H) (hK : 0 ≤ K) (hz : 0 ≤ z) (hpp : 0 < p)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hj : Entry J (R*R)) (hb : Entry I (R*R)) (hp : Entry S K) (hq : Entry T K)
    (hw : Entry W z) (hx : Entry Z z) (he : Entry F p)
    (h₁ : ∀ i j, ‖(V*J*U) i j‖ ≤ v i * u j)
    (h₂ : ∀ i a, ‖V i a‖ ≤ v i*H) (h₃ : ∀ a j, ‖U a j‖ ≤ u j*H) :
    |log ‖J.det‖ + log (columns U) + log (rows V)| ≤
      max (penalty m N r d R K z p) (allowance N d R H u v) := by
  obtain ⟨hl,ha⟩ := comparison d hd J I U V S T W Z F hi hs ht hf u v
    hR.le hh hK hz hpp.le (fun i => (hu i).le) (fun i => (hv i).le)
    hj hb hp hq hw hx he h₁ h₂ h₃
  obtain ⟨hc,hlog⟩ := log_charge m N r d hR hK hz hpp
  have ht' := pos_of_mul_pos_left (zero_lt_one.trans_le hl) hc.le
  have hne := mul_ne_zero_iff.mp ht'.ne'
  have hx' := mul_ne_zero_iff.mp hne.1
  have h₄ := log_le_log ht' ha
  have h₅ := log_nonneg hl
  rw [log_mul ht'.ne' hc.ne',hlog] at h₅
  rw [log_bound N d u v hh hu hv] at h₄
  rw [log_mul hne.1 hne.2,log_mul hx'.1 hx'.2] at h₄ h₅
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith only [h₅]),
    le_trans (by linarith only [h₄]) (le_max_right _ _)⟩

end XXZ.Step70.Volume
end
