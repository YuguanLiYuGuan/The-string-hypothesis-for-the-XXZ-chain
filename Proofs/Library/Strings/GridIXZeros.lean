import StringsIX.GridIXSegment
import StringsIX.GridIXLevels

/-! The phase-zero lemma up to the uniform estimate off the zeros.
Real positions are indexed by their integer labels. Uniqueness in the
complex rectangle is at a fixed label. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {k j : ℤ} {a d : ℝ}

theorem vertical_identity (z : ℂ) : z - z.re = z.im * I := by
  rw [sub_eq_iff_eq_add,add_comm,Complex.re_add_im]

theorem norm_vertical (z : ℂ) : ‖z - z.re‖ = |z.im| := by
  rw [vertical_identity,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem Bounds.real_lower (h : Bounds P U b M) (hx : (x:ℂ) ∈ U)
    (hy : (y:ℂ) ∈ U) (hxy : x ≤ y) :
    b * (y-x) ≤ (P y).re - (P x).re := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have hs := h.slope hx hy (fun he => hlt.ne' (Complex.ofReal_inj.mp he))
  rw [← ofReal_sub,div_ofReal_re,sub_re] at hs
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hs

theorem Bounds.real_strict (h : Bounds P U b M) (hx : (x:ℂ) ∈ U)
    (hy : (y:ℂ) ∈ U) (hxy : x < y) : (P x).re < (P y).re :=
  sub_pos.mp ((mul_pos h.pos (sub_pos.mpr hxy)).trans_le (h.real_lower hx hy hxy.le))

theorem Bounds.real_continuous (h : Bounds P U b M)
    (hi : ∀ x ∈ Icc a d, (x:ℂ) ∈ U) : ContinuousOn (fun x : ℝ => (P x).re) (Icc a d) :=
  Complex.continuous_re.comp_continuousOn (h.hol.continuousOn.comp
    Complex.continuous_ofReal.continuousOn hi)

theorem Bounds.vertical (h : Bounds P U b M) (hz : z ∈ U) (hx : (z.re:ℂ) ∈ U) :
    b * |z.im| ≤ |(P z).im - (P z.re).im| := by
  by_cases hi : z.im = 0
  · simp [hi]
  have hn : z ≠ (z.re:ℂ) := by
    intro he
    exact hi ((congrArg Complex.im he).trans (ofReal_im _))
  have hs := h.slope hx hz hn
  rw [vertical_identity,div_mul_eq_div_div_swap,div_ofReal_re] at hs
  have he : b ≤ ((P z).im - (P z.re).im) / z.im := by
    simpa [Complex.div_I] using hs
  have ht := mul_le_mul_of_nonneg_right he (abs_nonneg z.im)
  rwa [← abs_of_nonneg (h.pos.le.trans he),← abs_mul,div_mul_cancel₀ _ hi] at ht

theorem Bounds.spacing (h : Bounds P U b M) (hn : 0 < n)
    (hx : (x:ℂ) ∈ U) (hy : (y:ℂ) ∈ U) (px : Position P n k x)
    (py : Position P n j y) (hk : k ≠ j) : 1 / (n*M) ≤ |x-y| := by
  have hm := h.pos.trans_le (h.le hx)
  have hu := (Complex.abs_re_le_norm _).trans (h.upper hy hx)
  unfold Position at px py
  rw [sub_re,px,py,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hu
  rw [← div_div,div_le_iff₀ hm,mul_comm]
  exact (level_gap hn hk).trans hu

theorem Bounds.near (h : Bounds P U b M) (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (px : Position P n k x) (he : |(P x).im| ≤ E)
    (hr : E / b < R) (hd : closedBall (x:ℂ) R ⊆ U) :
    ∃ w ∈ U, P w = (level n k:ℂ) ∧ ‖w - x‖ ≤ E / b ∧ equation P σ n w = 0 ∧
      deriv (equation P σ n) w ≠ 0 ∧ ∀ z ∈ U, P z = (level n k:ℂ) → z = w := by
  have hr' : 0 < R := lt_of_le_of_lt
    (div_nonneg ((abs_nonneg _).trans he) h.pos.le) hr
  have hx := hd (mem_closedBall_self hr'.le)
  have ht : ‖(level n k:ℂ) - P x‖ ≤ E := by
    unfold Position at px
    rw [norm_sub_rev,← px,norm_vertical]
    exact he
  have hh : (level n k:ℂ) ∈ ball (P x) (b*R) :=
    mem_ball_iff_norm.mpr (ht.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ h.pos).mp hr))
  obtain ⟨w,hw,hp⟩ := h.ball_image hr' hd hh
  have hw' := hd (ball_subset_closedBall hw)
  refine ⟨w,hw',hp,?_,(equation_iff hσ hn).mpr ⟨k,hp⟩,
    equation_simple hσ hn (h.hol _ hw').differentiableAt (h.deriv_ne hw'),
    fun _ hz hz' => h.injective hz hw' (hz'.trans hp.symm)⟩
  rw [le_div_iff₀ h.pos,mul_comm]
  exact (h.lower hx hw').trans (hp.symm ▸ ht)

theorem Bounds.project (h : Bounds P U b M) (hz : z ∈ U) (hx : (z.re:ℂ) ∈ U)
    (hp : P z = (level n k:ℂ)) (he : |(P z.re).im| ≤ E) :
    |z.im| ≤ E / b ∧ |level n k - (P z.re).re| ≤ M * (E / b) := by
  have hb := h.vertical hz hx
  rw [hp,ofReal_im,zero_sub,abs_neg] at hb
  have hv : |z.im| ≤ E / b := by
    rw [le_div_iff₀ h.pos,mul_comm]
    exact hb.trans he
  have hu := (Complex.abs_re_le_norm _).trans (h.upper hx hz)
  rw [norm_vertical,sub_re,hp,ofReal_re] at hu
  exact ⟨hv,hu.trans (mul_le_mul_of_nonneg_left hv (h.pos.le.trans (h.le hx)))⟩

theorem Bounds.converse (h : Bounds P U b M) (hz : z ∈ U)
    (hi : ∀ x ∈ Icc a d, (x:ℂ) ∈ U) (hx : z.re ∈ Icc a d)
    (hp : P z = (level n k:ℂ)) (he : |(P z.re).im| ≤ E)
    (ha : M * E / b^2 ≤ z.re - a) (hd : M * E / b^2 ≤ d - z.re) :
    ∃ x ∈ Icc a d, Position P n k x := by
  have ht := abs_le.mp (h.project hz (hi _ hx) hp he).2
  have hg (r : ℝ) (hr : M * E / b^2 ≤ r) : M * (E/b) ≤ b*r := by
    rw [← mul_div_assoc,← div_le_iff₀' h.pos,div_div,← sq]
    exact hr
  have had := hx.1.trans hx.2
  have hs := h.real_lower (hi a ⟨le_rfl,had⟩) (hi _ hx) hx.1
  have ht' := h.real_lower (hi _ hx) (hi d ⟨had,le_rfl⟩) hx.2
  exact intermediate_value_Icc had (h.real_continuous hi)
    (show level n k ∈ Icc (P a).re (P d).re from
      ⟨by linarith only [ht.1,hs,hg _ ha],by linarith only [ht.2,ht',hg _ hd]⟩)

theorem Bounds.zero_free (h : Bounds P U b M) (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hr : 0 < R) (hd : closedBall z R ⊆ U)
    (ha : ∀ w ∈ ball z R, equation P σ n w ≠ 0) (k : ℤ) :
    b*R ≤ ‖P z - (level n k:ℂ)‖ := by
  rw [norm_sub_rev]
  by_contra! hf
  obtain ⟨w,hw,hp⟩ := h.ball_image hr hd (mem_ball_iff_norm.mpr hf)
  exact ha w hw ((equation_iff hσ hn).mpr ⟨k,hp⟩)

#print axioms XXZ.StringsIX.GridIX.vertical_identity
#print axioms XXZ.StringsIX.GridIX.norm_vertical
#print axioms XXZ.StringsIX.GridIX.Bounds.real_lower
#print axioms XXZ.StringsIX.GridIX.Bounds.real_strict
#print axioms XXZ.StringsIX.GridIX.Bounds.real_continuous
#print axioms XXZ.StringsIX.GridIX.Bounds.vertical
#print axioms XXZ.StringsIX.GridIX.Bounds.spacing
#print axioms XXZ.StringsIX.GridIX.Bounds.near
#print axioms XXZ.StringsIX.GridIX.Bounds.project
#print axioms XXZ.StringsIX.GridIX.Bounds.converse
#print axioms XXZ.StringsIX.GridIX.Bounds.zero_free
end XXZ.StringsIX.GridIX
end
