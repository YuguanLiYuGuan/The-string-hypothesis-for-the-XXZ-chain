import AFXNorm
import AFXCut

/-! The supremum recurrence before the exponential induction. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N} {l : ℕ}

variable {H : ∀ N, ℕ → Physical N} (hH : ∀ n, Links J (H n))
include hH

theorem gapSup_dec (n l : ℕ) : Dec (H n) (capT J) (gapSup H J l) 1 l := by
  intro a p X X' Y m hap hN hXs hXs' hY hX hX' hm hm' hb hb'
  rw [one_pow, mul_one]
  have ht := capT_ge (hH n).nonneg
  have hm0 : 0 ≤ m := by
    have := (norm_nonneg X).trans hb
    by_contra h0
    nlinarith
  rcases hm0.eq_or_lt with rfl | hm0
  · rw [mul_zero] at hb hb'
    rw [norm_le_zero_iff.mp hb, norm_le_zero_iff.mp hb']
    simp
  rcases eq_zero_or_norm_pos Y with rfl | hy
  · simp
  let u := ((m⁻¹ : ℝ) : ℂ)
  let v := ((‖Y‖⁻¹ : ℝ) : ℂ)
  have hu : ‖u‖ = m⁻¹ := by simp [u, abs_of_pos hm0]
  have hv : ‖v‖ = ‖Y‖⁻¹ := by simp [v]
  have normX {Z : Physical n} (hZ : ‖Z‖ ≤ capT J * m) : ‖u • Z‖ ≤ capT J := by
    rw [norm_smul, hu, inv_mul_le_iff₀ hm0, mul_comm m]
    exact hZ
  have posX {Z : Physical n} (hZ : 0 ≤ Z) : 0 ≤ u • Z := by
    simpa only [smul_zero] using smul_mono hZ (inv_nonneg.mpr hm0.le)
  have unitX {Z : Physical n} (hZ : mean (ham (H n) a n) Z = (m:ℂ)) :
      mean (ham (H n) a n) (u • Z) = 1 := by
    rw [mean_smul, hZ, show u = (m:ℂ)⁻¹ by simp [u], inv_mul_cancel₀ (by exact_mod_cast hm0.ne')]
  have normY : ‖v • Y‖ ≤ 1 := by rw [norm_smul, hv, inv_mul_cancel₀ hy.ne']
  have h := le_csSup (s := gapValues H J l) ⟨2, gapValues_le hH l⟩
    (show ‖mean (ham (H n) a n) ((u • X) * (v • Y)) -
        mean (ham (H n) a n) ((u • X') * (v • Y))‖ ∈ gapValues H J l from
      ⟨n,a,p,_,_,_,hap,hN,hXs.smul u,hXs'.smul u,hY.smul v,posX hX,posX hX',
        unitX hm,unitX hm',normX hb,normX hb',normY,rfl⟩)
  simp only [Matrix.smul_mul, Matrix.mul_smul, mean_smul, ← mul_sub, norm_mul, hu, hv] at h
  rw [inv_mul_le_iff₀ hy, inv_mul_le_iff₀ hm0] at h
  exact h.trans (le_of_eq (by unfold gapSup; ring))

theorem gapSup_le_of_dec {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ n, Dec (H n) (capT J) D 1 l) : gapSup H J l ≤ D := by
  refine csSup_le ⟨0,gapValues_zero hH l⟩ ?_
  rintro _ ⟨n,a,p,X,X',Y,hap,hN,hs,hs',hy,hx,hx',hm,hm',h1,h2,h3,rfl⟩
  have h := hb n a p X X' Y 1 hap hN hs hs' hy hx hx' (by simpa using hm)
    (by simpa using hm') (by simpa using h1) (by simpa using h2)
  simpa using h.trans (mul_le_mul_of_nonneg_left h3 (by simpa using hd))

/-- The sum starts at r and ends at l−r−3 inclusive. Ico gives the empty
sum at l = 2r+2, including when r=0. -/
theorem gapSup_recurrence {r : ℕ} (hr : errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2)
    (hl : 2*r+2 ≤ l) :
    gapSup H J l ≤ (1 - gain J / 2) * gapSup H J (l - 2*r - 2) +
      12 * errC J * (∑ s ∈ Ico r (l-r-2), (2:ℝ)⁻¹ ^ s * gapSup H J (l-r-s-3)) +
      12 * errC J * (2:ℝ)⁻¹ ^ (l-r-2) := by
  have hj := (hH 0).nonneg
  have he := errC_nonneg hj
  have hg := gain_le hj
  have hc (q : ℕ) := (gapSup_mem hH q).1
  have hsum : 0 ≤ gapSum (gapSup H J) l r (l - (2*r+2)) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (hc _)
  have hpos : 0 ≤ 1 + errC J * (2:ℝ)⁻¹ ^ r - gain J := by
    have : 0 ≤ errC J * (2:ℝ)⁻¹ ^ r := by positivity
    linarith
  have h1 := gapSup_le_of_dec hH (l := l) (hb := fun n =>
    gap_dec (hH n) hl (by linarith) (gapSup_dec hH n))
    (add_nonneg (add_nonneg (mul_nonneg hpos (hc _)) (mul_nonneg (by positivity) hsum)) (by positivity))
  have es : (∑ s ∈ Ico r (l-r-2), (2:ℝ)⁻¹ ^ s * gapSup H J (l-r-s-3)) =
      gapSum (gapSup H J) l r (l - (2*r+2)) := by
    rw [sum_Ico_eq_sum_range,show l-r-2-r = l-(2*r+2) by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [show l-r-(r+i)-3 = l-(2*r+i+3) by omega]
  rw [es, show l-2*r-2 = l-(2*r+2) by omega, show l-r-2 = l-(r+2) by omega]
  exact h1.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hc _)) le_rfl)
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

#print axioms gapSup_dec
#print axioms gapSup_recurrence
end XXZ.AnnalsGibbs.TBA.Bridge.Clu

