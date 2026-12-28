import XXZ.PhaseFourGAnglePhaseConverse
import XXZ.PhaseFourGAnglePhaseExtension

/-! Step 70, step70_assignment.md §2. For a fixed compact interval
with a fixed buffer, every nearby zero is simple and is attached
to a unique half-integer level of the real phase. The sharper
distance exp(−n^(3/4)) follows after absorbing constants into n. -/
noncomputable section
open Real Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour.Extension

variable {α σ n l M c C D r δ a : ℝ} {j : ℕ} {F : ℕ → Factors}
  {f : ℂ → ℂ} {z : ℂ}

theorem Band.cover (h : Band f σ n l M r c C)
    (hδ : 0 < δ) (hr : δ < r) (ha : a ∈ Icc (l+δ) (M-δ))
    (hz : z ∈ closedBall (a:ℂ) (min δ (c*δ/C))) (he : 1+f z = 0) :
    deriv (fun w => 1+f w) z ≠ 0 ∧
    ∃! x : ℝ, x ∈ Icc l M ∧ Booking.Numbered (realPhase σ n l f) n x ∧
      dist z (x:ℂ) ≤ fusionError n := by
  have hi : Icc (a-δ) (a+δ) ⊆ Icc l M :=
    Icc_subset_Icc (by linarith [ha.1]) (by linarith [ha.2])
  have hh := le_min_iff.mp (mem_closedBall.mp hz)
  obtain ⟨x,hx,hN,hx'⟩ := h.project_zero hδ hr hi (mem_closedBall.mpr hh.1)
    (by rw [mul_comm]; exact (le_div_iff₀ h.upper).mp hh.2) he
  obtain ⟨_,_,_,hD,hU⟩ := h.zero_near_center hx hN
  rw [← hU z (hx'.trans h.error) he] at hD
  refine ⟨hD,x,⟨hx,hN,hx'⟩,?_⟩
  rintro y ⟨hy,hyN,hy'⟩
  exact h.center_unique hy hx hyN hN (hy'.trans h.error) (hx'.trans h.error)

theorem Limits.band (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hmod : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, |‖(F n).psi a‖ - 1| ≤ D * fusionError n) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Band (F n).psi (atRow hα hi j).σ n l M ρ c C := by
  let t := atRow hα hi j
  have hf : ∀ᶠ n in atTop, OnSegment (F n).psi l M := by
    filter_upwards [hd] with n hn a ha
    have hp := hn a ha _ (mem_ball_self hr)
    exact ⟨hp.1,hp.2.1⟩
  have ha : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, AnalyticAt ℂ (F n).psi x :=
    hf.mono (fun _ hn x hx => (hn x hx).1)
  obtain ⟨c,_,hc,_,hs⟩ := phaseDerivative_bounds hα hi j hl (h.realPhase_deriv ha)
  obtain ⟨ρ,hρ,hu,hq⟩ := uniform_lower_radius hr hc hC
  have ht : Tendsto (fun n : ℕ => (π*(c/2))*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos pi_pos (half_pos hc))
  refine ⟨ρ,c/2,hρ,half_pos hc,?_⟩
  filter_upwards [hd,hf,hs,required_radius (half_pos hc) hD hρ C,hmod,fusionError_le,
    ht.eventually (eventually_ge_atTop (2*D))] with n hn hseg hpos hsize he hle hD'
  obtain ⟨hN,hR,hdiam,hδ,_⟩ := hsize
  refine ⟨t.sign,Nat.cast_pos.mpr hN,half_pos hc,hC,hR,hdiam,?_,?_,?_⟩
  · refine hle.trans ?_
    rw [← assignmentError_sq,sq]
    exact mul_le_of_le_one_right (exp_pos _).le
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num)))
  · intro a ha
    apply (log_modulus_bound (he a ha) hδ).trans
    have hp : 0 ≤ fusionError n := (exp_pos _).le
    linarith [mul_le_mul_of_nonneg_right hD' hp]
  intro x hx z hz
  let q := fun w => scale t.σ n (logDeriv (F n).psi w)
  have hdiff (w : ℂ) (hw : w ∈ ball (x:ℂ) r) : DifferentiableAt ℂ q w := by
    obtain ⟨h1,h2,_⟩ := hn x hx w hw
    exact ((h1.deriv.differentiableAt.div h1.differentiableAt h2).const_mul _).div_const _
  have hv : c < (q x).re := by
    have h0 := (hpos x hx).1
    rw [hseg.phase_deriv hx,rate] at h0
    unfold q
    rw [scale_re]
    exact h0.trans_eq (by ring)
  obtain ⟨h₁,h₂,h₃⟩ := hn x hx z (ball_subset_ball hu.le hz)
  exact ⟨h₁,h₂,hq q x hdiff (fun w hw => (hn x hx w hw).2.2) hv z hz,h₃⟩

theorem Limits.band_of_inversion (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ D*fusionError n ∧
      ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ D*fusionError n) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Band (F n).psi (atRow hα hi j).σ n l M ρ c C := by
  refine h.band hα hi hl hr hC hD hd ?_
  filter_upwards [h.reg,hinv] with n hn hu a ha
  exact (hn a ha).modulus (hu a ha).1 (hu a ha).2

theorem Limits.cover_of_inversion (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ D*fusionError n ∧
      ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ D*fusionError n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc (l+δ) (M-δ),
      ∀ z ∈ closedBall (a:ℂ) b, 1+(F n).psi z = 0 →
        deriv (fun w => 1+(F n).psi w) z ≠ 0 ∧
          ∃! x : ℝ, x ∈ Icc l M ∧
            Booking.Numbered (realPhase (atRow hα hi j).σ n l (F n).psi) n x ∧
            dist z (x:ℂ) ≤ fusionError n := by
  obtain ⟨ρ,c,hρ,hc,hb⟩ := h.band_of_inversion hα hi hl hr hC hD hd hinv
  let R := min (ρ/2) δ
  have hp : 0 < R := lt_min (half_pos hρ) hδ
  have h1 : R ≤ δ := min_le_right _ _
  have h2 : R < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  refine ⟨min R (c*R/C),lt_min hp (div_pos (mul_pos hc hp) hC),?_⟩
  filter_upwards [hb] with n hn a ha z hz he
  exact hn.cover hp h2 ⟨by linarith [ha.1],by linarith [ha.2]⟩ hz he

end XXZ.Step70.Angles.Phase
end
