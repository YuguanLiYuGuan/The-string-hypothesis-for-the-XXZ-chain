import AnnalsGibbs.ClaudeTBACut
import AnnalsGibbs.ClaudeTBATargetC
import AnnalsGibbs.ClaudeTBAPlaneEq
import AnnalsGibbs.ClaudeTBAScatS

/-!
The energy from the rapidities (14_limits.tex, end of Section 7.1) at Δ = 1, Δ > 1 and Δ < 1.  The limiting measure is
the right side of (1.6) and the energy is e' of (4.8) or (4.33).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Raw

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ r ∈ range n, f (r+1) := by
  refine (Finset.sum_nbij' (fun r => r+1) (fun k => k-1) ?_ ?_ ?_ ?_ ?_).symm
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro r _; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro r _; rfl

/-- Reindexing of the energy: the row j = 0 does not contribute. -/
theorem tsum_rows (f : ℕ → ℝ) : (∑' i : ℕ, if 1 ≤ i then f i else 0) = ∑' j : ℕ, f (j+1) := by
  have h := (add_left_injective 1 : Function.Injective fun j : ℕ => j + 1).tsum_eq
    (f := fun i : ℕ => if 1 ≤ i then f i else 0) (fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · exact absurd (by simp) hi
      · exact ⟨i - 1, by simp only; omega⟩)
  rw [← h]
  exact tsum_congr fun j => ite_eq_left (by omega)

section AxisCommon
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {H T : ℕ → X → ℝ}

theorem Dn.of_competitor (C : Competitor μ M.S.s H T) : Dn μ (fun j : ℕ => j) (fun j x => T j x - H j x) :=
  let D := Axis.Densities.of_competitor C
  ⟨D.intρ, D.nonneg, D.summ⟩

end AxisCommon

/-! ### Δ = 1 -/

theorem re_ne {w : ℂ} (h : 0 < |w.re|) (v : ℝ) : w + v * Complex.I ≠ 0 := by
  intro e
  have h1 := congrArg Complex.re e
  simp at h1
  rw [h1, abs_zero] at h
  exact lt_irrefl _ h

theorem bareR_eq {w : ℂ} (h : 0 < |w.re|) : bare phiR 1 1 w = 4 / (1 + w^2) := by
  refine bare_line ?_ ?_
  · have := re_ne h 1; rwa [Complex.ofReal_one, one_mul] at this
  · have := re_ne h (-1); rwa [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at this

theorem bareR_cont : ContinuousOn (bare phiR 1 1) {w | 0 < |w.re|} := by
  have a1 : ContinuousOn (fun _ : ℂ => (4:ℂ)) {w | 0 < |w.re|} := continuousOn_const
  have a2 : ContinuousOn (fun w : ℂ => 1 + w^2) {w | 0 < |w.re|} := Continuous.continuousOn (by fun_prop)
  have a3 : ∀ w ∈ {w : ℂ | 0 < |w.re|}, 1 + w^2 ≠ 0 := by
    intro w hw
    have h2 := re_ne hw 1
    have h3 := re_ne hw (-1)
    have h4 : (1 + w^2) = (w + ((1:ℝ):ℂ) * Complex.I) * (w + ((-1:ℝ):ℂ) * Complex.I) := by
      push_cast; linear_combination Complex.I_sq
    rw [h4]; exact mul_ne_zero h2 h3
  have h1 := a1.div a2 a3
  exact h1.congr fun w hw => bareR_eq hw

theorem bareR_bound {δ : ℝ} (hδ : 0 < δ) (w : ℂ) (hw : δ ≤ |w.re|) : ‖bare phiR 1 1 w‖ ≤ 4 / δ^2 := by
  have h0 : 0 < |w.re| := hδ.trans_le hw
  have h4 : (1 + w^2) = (w + ((1:ℝ):ℂ) * Complex.I) * (w + ((-1:ℝ):ℂ) * Complex.I) := by
    push_cast; linear_combination Complex.I_sq
  have h5 : ∀ v : ℝ, δ ≤ ‖w + v * Complex.I‖ := fun v => by
    refine hw.trans ?_
    have := Complex.abs_re_le_norm (w + v * Complex.I)
    simpa using this
  rw [bareR_eq h0, h4, norm_div, norm_mul]
  have h6 : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h6]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (h5 1) (h5 (-1)) hδ.le (norm_nonneg _)

theorem null_abs (δ : ℝ) : volume {x : ℝ | |x| = δ} = 0 := by
  refine (Set.Finite.subset (Set.toFinite {δ, -δ}) fun x hx => ?_).measure_zero _
  change |x| = δ at hx
  rcases abs_choice x with h | h
  · left; rw [← hx, h]
  · right; change x = -δ; rw [← hx, h, neg_neg]

theorem ae_abs_pos : ∀ᵐ x : ℝ, 0 < |x| := by
  have h : volume {x : ℝ | |x| = 0} = 0 := null_abs 0
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  exact le_antisymm (not_lt.1 hx) (abs_nonneg x)

/-- **Energy from the rapidities, Δ = 1**, for every competitor of Section 4.1: rapidities in ℂ, the cut
|Re w| ≥ δ, the bare energy 4/(1+w²) and the measure in (1.6). -/
theorem cutEnergy_isotropic {H T : ℕ → ℝ → ℝ} (C : Competitor volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) H T) :
    CutEnergy (bare phiR 1 1) (fun w : ℂ => |w.re|)
      (Axis.target volume 1 (fun j x => T j x - H j x) fun x v => (x:ℂ) + v * Complex.I)
      (energyTBA volume (fun j x => j / (π * (x^2 + (j:ℝ)^2))) 1 H T) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at C
  have D := Dn.of_competitor C
  have hr : Continuous fun w : ℂ => |w.re| := by fun_prop
  have hp : ∀ (j k : ℕ), Measurable fun x : ℝ => (x:ℂ) + (((2*(k:ℝ) - j - 1) * 1 : ℝ):ℂ) * Complex.I := fun j k => by fun_prop
  have h0 : ∀ (j k : ℕ) (x : ℝ), |((x:ℂ) + (((2*(k:ℝ) - j - 1) * 1 : ℝ):ℂ) * Complex.I).re| = |x| := fun j k x => by simp
  have e : Axis.target volume 1 (fun j x => T j x - H j x) (fun x v => (x:ℂ) + v * Complex.I) =
      strT volume (fun j : ℕ => j) (fun j k (x:ℝ) => (x:ℂ) + (((2*(k:ℝ) - j - 1) * 1 : ℝ):ℂ) * Complex.I)
        (fun j x => T j x - H j x) := rfl
  have hb : ∀ δ, 0 < δ → ∃ C, ∀ w : ℂ, δ ≤ |w.re| → ‖bare phiR 1 1 w‖ ≤ C := fun δ hδ => ⟨_, bareR_bound hδ⟩
  refine ⟨hb, fun δ _ => ?_, ?_, fun δ ν hδ hν => ?_⟩
  · rw [e]; exact strT_null hp hr.measurable h0 (null_abs δ)
  · rw [e]
    have h1 := tendsto_cut (a := fun (j:ℕ) x => 4 * π * aLine j x) (M := 4) D hp (fun δ hδ => cut_meas hr bareR_cont hδ) hb
      continuous_abs.measurable ae_abs_pos h0 (fun j _ x hx => ?_) (fun j hj => ?_) (fun j hj x => ?_)
    · have h3 : (∑' i : ℕ, if 1 ≤ i then ∫ x, 4 * π * aLine i x * (T i x - H i x) else 0) =
          energyTBA volume (fun j x => j / (π * (x^2 + (j:ℝ)^2))) 1 H T := by
        rw [tsum_rows fun i => ∫ x, 4 * π * aLine i x * (T i x - H i x)]
        unfold energyTBA
        rw [mul_one, ← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change 4 * π * aLine ((j+1:ℕ):ℝ) x * (T (j+1) x - H (j+1) x) = 4 * π * (_ * (T (j+1) x - H (j+1) x))
        unfold aLine; ring
      rw [← h3]; exact h1
    · rw [sum_Icc_one]
      have h2 := bare_string_line j (abs_pos.1 hx)
      rw [← h2]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 2
      push_cast; ring
    · unfold aLine; fun_prop
    · have h4 : (0:ℝ) < j := by exact_mod_cast hj
      have h5 : (1:ℝ) ≤ j := by exact_mod_cast hj
      have h6 := aLine_pos h4 x
      rw [abs_of_nonneg (by positivity)]
      calc 4 * π * aLine j x ≤ 4 * π * (1 / (π * j)) := mul_le_mul_of_nonneg_left (aLine_le h4 x) (by positivity)
        _ = 4 / j := by field_simp
        _ ≤ 4 := div_le_self (by norm_num) h5
  · exact cut_continuousAt hr bareR_cont hb hδ (by rw [hν, e]; exact strT_null hp hr.measurable h0 (null_abs δ))

/-! ### Δ > 1 -/

/-- |sin(a+ib)| ≥ |sin a|. -/
theorem abs_sin_le (a b : ℝ) : |Real.sin a| ≤ ‖Complex.sin (a + b * Complex.I)‖ := by
  have h1 : (Complex.sin (a + b * Complex.I)).re = Real.sin a * Real.cosh b := by
    have h : Complex.sin (a + b * Complex.I) = ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sin_add_mul_I]; push_cast; ring
    rw [h]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero,
      zero_mul, sub_zero, add_zero]
  calc |Real.sin a| ≤ |Real.sin a| * Real.cosh b := le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_cosh b)
    _ = |(Complex.sin (a + b * Complex.I)).re| := by rw [h1, abs_mul, abs_of_pos (Real.cosh_pos b)]
    _ ≤ _ := Complex.abs_re_le_norm _

/-- |sinh(a+ib)| ≥ |sinh a|. -/
theorem abs_sinh_le (a b : ℝ) : |Real.sinh a| ≤ ‖Complex.sinh (a + b * Complex.I)‖ := by
  have h1 : Complex.sinh (a + b * Complex.I) = ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; push_cast; ring
  have h2 : ‖Complex.sinh (a + b * Complex.I)‖ ^ 2 = Real.sinh a ^ 2 + Real.sin b ^ 2 := by
    rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
    have h3 := Real.cosh_sq a
    have h4 := Real.sin_sq_add_cos_sq b
    nlinarith [h3, h4]
  exact abs_le_of_sq_le_sq (by rw [h2]; nlinarith [sq_nonneg (Real.sin b)]) (norm_nonneg _) |> fun h => h

/-- The bare energy as a function on the cylinder, Δ > 1. -/
theorem bareC_per (t v : ℝ) : Function.Periodic (fun x : ℝ => bare phiT (Real.sinh t) t (x + v * Complex.I)) (2 * π) := by
  intro x
  change bare phiT (Real.sinh t) t (((x + 2 * π : ℝ) : ℂ) + v * Complex.I) = bare phiT (Real.sinh t) t (x + v * Complex.I)
  rw [show (((x + 2 * π : ℝ) : ℂ) + v * Complex.I) = (x + v * Complex.I) + 2 * π by push_cast; ring, bare_perT]

/-- The bare energy 2 sinh² t/(cosh t - cos w) at w = u + iv, u on the circle. -/
def bareC (t : ℝ) (p : Circ × ℝ) : ℂ := (bareC_per t p.2).lift p.1

theorem bareC_coe (t x v : ℝ) : bareC t ((x : Circ), v) = bare phiT (Real.sinh t) t (x + v * Complex.I) :=
  Function.Periodic.lift_coe _ x

/-- A representative of least absolute value. -/
theorem circ_rep (u : Circ) : ∃ x : ℝ, (x : Circ) = u ∧ |x| = ‖u‖ ∧ |x| ≤ π := by
  haveI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have h1 := (AddCircle.equivIoc (2*π) (-π) u).2
  refine ⟨(AddCircle.equivIoc (2*π) (-π) u : ℝ), AddCircle.coe_equivIoc, ?_, ?_⟩
  · have h2 : |((AddCircle.equivIoc (2*π) (-π) u : ℝ))| ≤ |2 * π| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, abs_le]; constructor <;> linarith [h1.1, h1.2]
    have h3 := (AddCircle.norm_coe_eq_abs_iff (2*π) Real.two_pi_pos.ne').2 h2
    rw [← h3, AddCircle.coe_equivIoc]
  · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- |sin(x/2)| ≥ |x|/π for |x| ≤ π. -/
theorem abs_sin_ge {x : ℝ} (hx : |x| ≤ π) : |x| / π ≤ |Real.sin (x/2)| := by
  have h1 : |Real.sin (x/2)| = |Real.sin (|x|/2)| := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, abs_neg]
  have h2 := Real.mul_le_sin (show 0 ≤ |x|/2 by positivity) (by linarith)
  rw [h1]
  refine le_trans (le_of_eq ?_) (h2.trans (le_abs_self _))
  field_simp

theorem sinT_ne {x v s : ℝ} (hx : 0 < |Real.sin (x/2)|) : Complex.sin ((x + v * Complex.I + s * Complex.I) / 2) ≠ 0 := by
  have e : ((x:ℂ) + v * Complex.I + s * Complex.I) / 2 = ((x/2 : ℝ):ℂ) + (((v+s)/2 : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [e]
  exact norm_pos_iff.1 (hx.trans_le (abs_sin_le _ _))

theorem bareT_eq (t : ℝ) {x v : ℝ} (hx : 0 < |Real.sin (x/2)|) : bare phiT (Real.sinh t) t (x + v * Complex.I) =
    Real.sinh t ^ 2 / (Complex.sin ((x + v * Complex.I + t * Complex.I) / 2) * Complex.sin ((x + v * Complex.I - t * Complex.I) / 2)) := by
  have h1 := sinT_ne (v := v) (s := t) hx
  have h2 := sinT_ne (v := v) (s := -t) hx
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  rw [bare_circle t h1 h2, den_T, mul_div_mul_left _ _ two_ne_zero]

theorem bareT_bound (t : ℝ) {x v : ℝ} (hx : 0 < |Real.sin (x/2)|) :
    ‖bare phiT (Real.sinh t) t (x + v * Complex.I)‖ ≤ Real.sinh t ^ 2 / |Real.sin (x/2)| ^ 2 := by
  have h : ∀ s : ℝ, |Real.sin (x/2)| ≤ ‖Complex.sin ((x + v * Complex.I + s * Complex.I) / 2)‖ := fun s => by
    have e : ((x:ℂ) + v * Complex.I + s * Complex.I) / 2 = ((x/2 : ℝ):ℂ) + (((v+s)/2 : ℝ):ℂ) * Complex.I := by push_cast; ring
    rw [e]; exact abs_sin_le _ _
  have h2 := h (-t)
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  rw [bareT_eq t hx, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (h t) h2 (abs_nonneg _) (norm_nonneg _)

theorem bareC_cont (t : ℝ) : ContinuousOn (bareC t) {p | 0 < ‖p.1‖} := by
  intro p hp
  obtain ⟨u, v⟩ := p
  obtain ⟨x, rfl, hx1, hx2⟩ := circ_rep u
  refine ContinuousAt.continuousWithinAt ?_
  have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → Circ) (id : ℝ → ℝ)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk).prodMap IsOpenQuotientMap.id
  have h1 : ContinuousAt (bareC t ∘ Prod.map ((↑) : ℝ → Circ) (id : ℝ → ℝ)) (x, v) := by
    have e : bareC t ∘ Prod.map ((↑) : ℝ → Circ) (id : ℝ → ℝ) = fun p : ℝ × ℝ => bare phiT (Real.sinh t) t (p.1 + p.2 * Complex.I) :=
      funext fun p => bareC_coe t p.1 p.2
    rw [e]
    have h2 : 0 < |x| := by rw [hx1]; exact hp
    have h3 : 0 < |Real.sin (x/2)| := lt_of_lt_of_le (by positivity) (abs_sin_ge hx2)
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, v), 0 < |Real.sin (p.1/2)| :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ => |Real.sin (p.1/2)|)).mem_nhds h3
    have a0 : ContinuousAt (fun _ : ℝ × ℝ => (Real.sinh t : ℂ) ^ 2) (x, v) := continuousAt_const
    have a1 : ContinuousAt (fun p : ℝ × ℝ => Complex.sin ((p.1 + p.2 * Complex.I + t * Complex.I) / 2) *
        Complex.sin ((p.1 + p.2 * Complex.I - t * Complex.I) / 2)) (x, v) := Continuous.continuousAt (by fun_prop)
    have h6 := sinT_ne (v := v) (s := -t) h3
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h6
    have h5 := a0.div a1 (mul_ne_zero (sinT_ne h3) h6)
    refine h5.congr ?_
    filter_upwards [h4] with p hp'
    exact (bareT_eq t hp').symm
  exact hq.continuousAt_comp_iff.1 h1

theorem bareC_bound (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : Circ × ℝ) (hp : δ ≤ ‖p.1‖) :
    ‖bareC t p‖ ≤ Real.sinh t ^ 2 / (δ / π) ^ 2 := by
  obtain ⟨u, v⟩ := p
  obtain ⟨x, rfl, hx1, hx2⟩ := circ_rep u
  have h1 : δ / π ≤ |Real.sin (x/2)| := by
    refine le_trans ?_ (abs_sin_ge hx2)
    rw [hx1]
    exact div_le_div_of_nonneg_right hp Real.pi_pos.le
  have h0 : 0 < δ / π := by positivity
  rw [bareC_coe]
  refine (bareT_bound t (h0.trans_le h1)).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le h1 2)

theorem null_circ (δ : ℝ) : volume {u : Circ | ‖u‖ = δ} = 0 := by
  haveI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  refine (Set.Finite.subset (Set.toFinite {((δ:ℝ) : Circ), ((-δ:ℝ) : Circ)}) fun u hu => ?_).measure_zero _
  obtain ⟨x, rfl, hx1, hx2⟩ := circ_rep u
  have hu' : |x| = δ := hx1.trans hu
  rcases abs_choice x with h | h
  · left; rw [← hu', h]
  · right
    change (x : Circ) = ((-δ : ℝ) : Circ)
    rw [← hu', h, neg_neg]

theorem circ_pos_iff {u : Circ} : 0 < ‖u‖ ↔ u ≠ 0 := norm_pos_iff

theorem ae_norm_pos : ∀ᵐ u : Circ, 0 < ‖u‖ := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) (null_circ 0)
  exact le_antisymm (not_lt.1 hu) (norm_nonneg u)

/-- **Energy from the rapidities, Δ > 1**, for every competitor of Section 4.1: rapidities on the cylinder
ℝ/2πℤ × ℝ, the cut dist(Re w, 0) ≥ δ on the circle, the bare energy 2 sinh² t/(cosh t - cos w) and the measure in (1.6). -/
theorem cutEnergy_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {H T : ℕ → Circ → ℝ} (C : Competitor volume (sCirc (Real.arcosh Δ)) H T) :
    CutEnergy (bareC (Real.arcosh Δ)) (fun p : Circ × ℝ => ‖p.1‖)
      (Axis.target volume (Real.arcosh Δ) (fun j x => T j x - H j x) fun x v => (x, v))
      (energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) H T) := by
  have D := Dn.of_competitor (M := circleModel Δ hΔ) C
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  set t := Real.arcosh Δ with ht'
  have hg : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hr : Continuous fun p : Circ × ℝ => ‖p.1‖ := by fun_prop
  have hp : ∀ (j k : ℕ), Measurable fun x : Circ => (x, (2*(k:ℝ) - j - 1) * t) := fun j k => measurable_id.prodMk measurable_const
  have e : Axis.target volume t (fun j x => T j x - H j x) (fun (x : Circ) (v : ℝ) => (x, v)) =
      strT volume (fun j : ℕ => j) (fun j k (x:Circ) => (x, (2*(k:ℝ) - j - 1) * t)) (fun j x => T j x - H j x) := rfl
  have hb : ∀ δ, 0 < δ → ∃ C, ∀ p : Circ × ℝ, δ ≤ ‖p.1‖ → ‖bareC t p‖ ≤ C := fun δ hδ => ⟨_, bareC_bound t hδ⟩
  refine ⟨hb, fun δ _ => ?_, ?_, fun δ ν hδ hν => ?_⟩
  · rw [e]; exact strT_null (r₀ := fun x : Circ => ‖x‖) hp hr.measurable (fun _ _ _ => rfl) (null_circ δ)
  · rw [e]
    have h1 := tendsto_cut (r₀ := fun x : Circ => ‖x‖) (a := fun (j:ℕ) x => 4 * π * Real.sinh t * aCirc (j * t) x)
      (M := 4 * π * Real.sinh t * (Real.cosh (t / 2) / Real.sinh (t / 2) / (2 * π))) D hp
      (fun δ hδ => cut_meas hr (bareC_cont t) hδ) hb
      continuous_norm.measurable ae_norm_pos (fun _ _ _ => rfl) (fun j _ x hx => ?_) (fun j hj => ?_) (fun j hj x => ?_)
    · have h3 : (∑' i : ℕ, if 1 ≤ i then ∫ x, 4 * π * Real.sinh t * aCirc (i * t) x * (T i x - H i x) else 0) =
          energyTBA volume (fun j => aCirc (j * t)) (Real.sinh t) H T := by
        rw [tsum_rows fun i => ∫ x, 4 * π * Real.sinh t * aCirc (i * t) x * (T i x - H i x)]
        unfold energyTBA
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change 4 * π * Real.sinh t * aCirc (((j+1:ℕ):ℝ) * t) x * (T (j+1) x - H (j+1) x) =
          4 * π * Real.sinh t * (aCirc (((j+1:ℕ):ℝ) * t) x * (T (j+1) x - H (j+1) x))
        ring
      rw [← h3]; exact h1
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      change ∑ k ∈ Finset.Icc 1 j, bareC t ((y : Circ), (2*(k:ℝ) - j - 1) * t) = ((4 * π * Real.sinh t * aCirc (j * t) (y : Circ) : ℝ) : ℂ)
      rw [sum_Icc_one, ← bare_string_circle ht j (circ_pos_iff.1 hx)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [bareC_coe]
      congr 2
      push_cast; ring
    · have h4 : (0:ℝ) < j := by exact_mod_cast hj
      exact (continuous_aCirc (by positivity)).measurable.const_mul _
    · have h4 : (0:ℝ) < j := by exact_mod_cast hj
      have h5 : (1:ℝ) ≤ j := by exact_mod_cast hj
      have h6 := aCirc_pos (show 0 < (j:ℝ) * t by positivity) x
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (aCirc_le ht (by nlinarith) x) (by positivity)
  · exact cut_continuousAt hr (bareC_cont t) hb hδ
      (by rw [hν, e]; exact strT_null (r₀ := fun x : Circ => ‖x‖) hp hr.measurable (fun _ _ _ => rfl) (null_circ δ))

/-! ### Δ < 1 -/

theorem bareP_per (t x : ℝ) : Function.Periodic (fun v : ℝ => bare phiH (Real.sin t) t (x + v * Complex.I)) (2 * π) := by
  intro v
  change bare phiH (Real.sin t) t (x + ((v + 2 * π : ℝ) : ℂ) * Complex.I) = bare phiH (Real.sin t) t (x + v * Complex.I)
  rw [show ((x:ℂ) + ((v + 2 * π : ℝ) : ℂ) * Complex.I) = (x + v * Complex.I) + 2 * π * Complex.I by push_cast; ring, bare_perH]

/-- The bare energy 2 sin² t/(cosh w - cos t) at w = x + iθ, θ on the circle. -/
def bareP (t : ℝ) (p : ℝ × Circ) : ℂ := (bareP_per t p.1).lift p.2

theorem bareP_coe (t x v : ℝ) : bareP t (x, (v : Circ)) = bare phiH (Real.sin t) t (x + v * Complex.I) :=
  Function.Periodic.lift_coe _ v

theorem abs_sinh_ge (x : ℝ) : |x| / 2 ≤ |Real.sinh (x/2)| := by
  have h1 : |x| / 2 = |x/2| := by rw [abs_div, abs_two]
  rw [h1, Real.abs_sinh]
  exact Real.self_le_sinh_iff.2 (abs_nonneg _)

theorem sinhT_ne {x v s : ℝ} (hx : 0 < |Real.sinh (x/2)|) : Complex.sinh ((x + v * Complex.I + s * Complex.I) / 2) ≠ 0 := by
  have e : ((x:ℂ) + v * Complex.I + s * Complex.I) / 2 = ((x/2 : ℝ):ℂ) + (((v+s)/2 : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [e]
  exact norm_pos_iff.1 (hx.trans_le (abs_sinh_le _ _))

theorem bareH_eq (t : ℝ) {x v : ℝ} (hx : 0 < |Real.sinh (x/2)|) : bare phiH (Real.sin t) t (x + v * Complex.I) =
    Real.sin t ^ 2 / (Complex.sinh ((x + v * Complex.I + t * Complex.I) / 2) * Complex.sinh ((x + v * Complex.I - t * Complex.I) / 2)) := by
  have h1 := sinhT_ne (v := v) (s := t) hx
  have h2 := sinhT_ne (v := v) (s := -t) hx
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  rw [bare_plane t h1 h2, den_H, mul_div_mul_left _ _ two_ne_zero]

theorem bareH_bound (t : ℝ) {x v : ℝ} (hx : 0 < |Real.sinh (x/2)|) :
    ‖bare phiH (Real.sin t) t (x + v * Complex.I)‖ ≤ Real.sin t ^ 2 / |Real.sinh (x/2)| ^ 2 := by
  have h : ∀ s : ℝ, |Real.sinh (x/2)| ≤ ‖Complex.sinh ((x + v * Complex.I + s * Complex.I) / 2)‖ := fun s => by
    have e : ((x:ℂ) + v * Complex.I + s * Complex.I) / 2 = ((x/2 : ℝ):ℂ) + (((v+s)/2 : ℝ):ℂ) * Complex.I := by push_cast; ring
    rw [e]; exact abs_sinh_le _ _
  have h2 := h (-t)
  rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2
  rw [bareH_eq t hx, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (h t) h2 (abs_nonneg _) (norm_nonneg _)

theorem bareP_cont (t : ℝ) : ContinuousOn (bareP t) {p | 0 < |p.1|} := by
  intro p hp
  obtain ⟨x, u⟩ := p
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ContinuousAt.continuousWithinAt ?_
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) ((↑) : ℝ → Circ)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  have h1 : ContinuousAt (bareP t ∘ Prod.map (id : ℝ → ℝ) ((↑) : ℝ → Circ)) (x, v) := by
    have e : bareP t ∘ Prod.map (id : ℝ → ℝ) ((↑) : ℝ → Circ) = fun p : ℝ × ℝ => bare phiH (Real.sin t) t (p.1 + p.2 * Complex.I) :=
      funext fun p => bareP_coe t p.1 p.2
    rw [e]
    have h2 : 0 < |x| := hp
    have h3 : 0 < |Real.sinh (x/2)| := lt_of_lt_of_le (by positivity) (abs_sinh_ge x)
    have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, v), 0 < |Real.sinh (p.1/2)| :=
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ => |Real.sinh (p.1/2)|)).mem_nhds h3
    have a0 : ContinuousAt (fun _ : ℝ × ℝ => (Real.sin t : ℂ) ^ 2) (x, v) := continuousAt_const
    have a1 : ContinuousAt (fun p : ℝ × ℝ => Complex.sinh ((p.1 + p.2 * Complex.I + t * Complex.I) / 2) *
        Complex.sinh ((p.1 + p.2 * Complex.I - t * Complex.I) / 2)) (x, v) := Continuous.continuousAt (by fun_prop)
    have h6 := sinhT_ne (v := v) (s := -t) h3
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h6
    have h5 := a0.div a1 (mul_ne_zero (sinhT_ne h3) h6)
    refine h5.congr ?_
    filter_upwards [h4] with p hp'
    exact (bareH_eq t hp').symm
  exact hq.continuousAt_comp_iff.1 h1

theorem bareP_bound (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × Circ) (hp : δ ≤ |p.1|) :
    ‖bareP t p‖ ≤ Real.sin t ^ 2 / (δ / 2) ^ 2 := by
  obtain ⟨x, u⟩ := p
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hp' : δ ≤ |x| := hp
  have h1 : δ / 2 ≤ |Real.sinh (x/2)| := (div_le_div_of_nonneg_right hp' (by norm_num)).trans (abs_sinh_ge x)
  have h0 : 0 < δ / 2 := by positivity
  change ‖bareP t (x, (v : Circ))‖ ≤ _
  rw [bareP_coe]
  refine (bareH_bound t (h0.trans_le h1)).trans ?_
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ h0.le h1 2)

end XXZ.AnnalsGibbs.TBA.Raw

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species Raw
variable {α : ℝ} {N : ℕ∞} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

instance : Countable Species := by
  have h : Function.Injective (fun i : Species => match i with
    | U j => (Sum.inl j : ℕ ⊕ ℕ)
    | V j => Sum.inr j) := by
    intro i i' e
    cases i <;> cases i' <;> simp_all
  exact h.countable

/-- The angles of Definition 1.1: θ_{i,r} = -π(1 - σ_i A_i) + (2r-1)πα, r = 1, …, u_i. -/
def angle (α : ℝ) (i : Species) (r : ℕ) : ℝ := -(π * (1 - i.sg α * i.wid α)) + (2*r-1) * (π*α)

/-- Modulo 2π these are the ideal positions φ_i + (2r-1-u_i)πα. -/
theorem angle_eq (α : ℝ) (i : Species) (r : ℕ) :
    ((angle α i r : ℝ) : Circ) = ((i.phase α + (2*r - 1 - i.len α) * (π*α) : ℝ) : Circ) := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨m, ?_⟩
  rw [zsmul_eq_mul]
  have h : i.phase α + (2*r - 1 - i.len α) * (π*α) - angle α i r = 2 * i.phase α := by
    unfold angle phase; ring
  rw [h, hm]; ring

/-- The densities of the species from those of the rows and of the last species -. -/
def spd (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Species → ℝ → ℝ
  | U j => ρ j
  | V _ => τ

/-- The right side of (1.6) for Δ < 1: Σ_i Σ_{r=1}^{u_i} (x ↦ x + iθ_{i,r})_*(ρ_i dx) on ℝ × ℝ/2πℤ, over all
species of the table, including + and - of the terminal row. -/
def target (α : ℝ) (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Measure (ℝ × Circ) :=
  strT volume (fun i : Sp N => i.1.len α) (fun i r x => (x, ((angle α i.1 r : ℝ) : Circ))) (fun i => spd ρ τ i.1)

theorem Dn_of_competitor (hL : IsLen α N) (C : Competitor α N T ρ τ) :
    Dn volume (fun i : Sp N => i.1.len α) (fun i => spd ρ τ i.1) := by
  refine ⟨fun i _ => ?_, fun i _ => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := i
    cases i with
    | U j => exact C.int_ρ j hi.1 hi.2
    | V j => exact C.int_τ j hi.2
  · obtain ⟨i, hi⟩ := i
    cases i with
    | U j => exact (C.ρ_mem j hi.1 hi.2).mono fun _ hx => hx.1
    | V j => exact (C.τ_mem j hi.2).mono fun _ hx => hx.1
  · exact (summable_sp (f := fun i => (i.len α : ℝ) * ∫ x, spd ρ τ i x)).2 (Competitor.summable_nu hL C)

theorem wid_bounds (hL : IsLen α N) (i : Sp N) : 0 < i.1.wid α ∧ i.1.wid α ≤ 1 - α := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U j =>
    have hI := (hL.adm hi.1 hi.2).inv j le_rfl
    exact ⟨hI.c_pos.trans_le hI.c_le, hL.A_le hi.1 hi.2⟩
  | V j =>
    have hI := (hL.adm hi.1 hi.2.le).inv j le_rfl
    exact ⟨hI.c_pos, hI.c_le.trans (hL.A_le hi.1 hi.2.le)⟩

/-- 0 < K_{A_i} ≤ cot(πα/2)/(2π) for every species. -/
theorem KK_species (hL : IsLen α N) (i : Sp N) (x : ℝ) :
    0 < KK (i.1.wid α) x ∧ KK (i.1.wid α) x ≤ Real.cos (π*α/2) / Real.sin (π*α/2) / (2 * π) := by
  have h0 := hL.pos
  have hw := wid_bounds hL i
  have h1 : i.1.wid α < 1 := by linarith [hw.2]
  refine ⟨KK_pos hw.1 h1 x, (KK_le hw.1 h1 x).trans ((KK_zero_mono hw.1 hw.2 (by linarith)).trans (le_of_eq ?_))⟩
  rw [KK_zero (by linarith [hL.le_half]) (by linarith), Real.tan_eq_sin_div_cos,
    show π * (1-α) / 2 = π/2 - π*α/2 by ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- **Energy from the rapidities, Δ < 1**, for every competitor on a finite or an infinite table: rapidities on
ℝ × ℝ/2πℤ, the cut |Re w| ≥ δ, the bare energy 2 sin² t/(cosh w - cos t), t = πα, and the measure in (1.6). -/
theorem cutEnergy_easyPlane (hL : IsLen α N) (C : Competitor α N T ρ τ) :
    CutEnergy (bareP (π*α)) (fun p : ℝ × Circ => |p.1|) (target α N ρ τ) (enS α N ρ τ) := by
  have h0 := hL.pos
  have h12 := hL.le_half
  have D := Dn_of_competitor hL C
  have hs : 0 < Real.sin (π*α) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hr : Continuous fun p : ℝ × Circ => |p.1| := by fun_prop
  have hp : ∀ (i : Sp N) (k : ℕ), Measurable fun x : ℝ => (x, ((angle α i.1 k : ℝ) : Circ)) :=
    fun i k => measurable_id.prodMk measurable_const
  have hb : ∀ δ, 0 < δ → ∃ C, ∀ p : ℝ × Circ, δ ≤ |p.1| → ‖bareP (π*α) p‖ ≤ C := fun δ hδ => ⟨_, bareP_bound (π*α) hδ⟩
  have hlen : ∀ i : Sp N, 1 ≤ i.1.len α := fun i => (data hL i.1 (idx_mem i.2)).len_pos
  refine ⟨hb, fun δ _ => ?_, ?_, fun δ ν hδ hν => ?_⟩
  · exact strT_null (r₀ := fun x : ℝ => |x|) hp hr.measurable (fun _ _ _ => rfl) (null_abs δ)
  · have h1 := tendsto_cut (r₀ := fun x : ℝ => |x|)
      (a := fun (i : Sp N) x => 4 * π * Real.sin (π*α) * (i.1.sg α * KK (i.1.wid α) x))
      (M := 4 * π * Real.sin (π*α) * (Real.cos (π*α/2) / Real.sin (π*α/2) / (2 * π))) D hp
      (fun δ hδ => cut_meas hr (bareP_cont (π*α)) hδ) hb
      continuous_abs.measurable ae_abs_pos (fun _ _ _ => rfl) (fun i _ x hx => ?_) (fun i _ => ?_) (fun i _ x => ?_)
    · have h3 : (∑' i : Sp N, if 1 ≤ i.1.len α then
          ∫ x, 4 * π * Real.sin (π*α) * (i.1.sg α * KK (i.1.wid α) x) * spd ρ τ i.1 x else 0) = enS α N ρ τ := by
        have h4 := (hasSum_sp (N := N) (f := fun i => i.sg α * ∫ x, KK (i.wid α) x * spd ρ τ i x)).2 (Competitor.energy_eq hL C).1.hasSum
        unfold enS
        rw [← h4.tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [ite_eq_left (hlen i), ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change 4 * π * Real.sin (π*α) * (i.1.sg α * KK (i.1.wid α) x) * spd ρ τ i.1 x =
          4 * π * Real.sin (π*α) * (i.1.sg α * (KK (i.1.wid α) x * spd ρ τ i.1 x))
        ring
      rw [← h3]; exact h1
    · change ∑ k ∈ Finset.Icc 1 (i.1.len α), bareP (π*α) (x, ((angle α i.1 k : ℝ) : Circ)) = _
      rw [sum_Icc_one, ← bare_string_plane α i.1 (abs_pos.1 hx)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [angle_eq, bareP_coe]
      congr 1
      push_cast; ring
    · have hw := wid_bounds hL i
      exact ((continuous_KK hw.1 (by linarith [hw.2])).measurable.const_mul _).const_mul _
    · obtain ⟨k1, k2⟩ := KK_species hL i x
      have h6 : |i.1.sg α| = 1 := by rcases i.1.sg_cases (α := α) with h | h <;> rw [h] <;> norm_num
      rw [abs_mul (4 * π * Real.sin (π*α)), abs_mul (i.1.sg α), h6, one_mul, abs_of_pos k1, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left k2 (by positivity)
  · exact cut_continuousAt hr (bareP_cont (π*α)) hb hδ
      (by rw [hν]; exact strT_null (r₀ := fun x : ℝ => |x|) hp hr.measurable (fun _ _ _ => rfl) (null_abs δ))

/-! ### At equilibrium -/

/-- **The energy from the rapidities at equilibrium, Δ < 1.**  If the measures of the rapidities converge in
probability to the right side of (1.6) and the energies per site to e = -P_b, then
lim_{δ↓0} limsup_L P(|E/L - ∫_{|Re w| ≥ δ} 𝓔 dμ_L| > ε) = 0 for every ε > 0. -/
theorem energy_check_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {ν₀ : FiniteMeasure (ℝ × Circ)}
    (hν : (ν₀ : Measure (ℝ × Circ)) = target α (len α) (rhoE (len α) α b z) (tauE (len α) α b z))
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (Pb : ∀ L, Measure (Ω L)) (m : ∀ L, Ω L → FiniteMeasure (ℝ × Circ))
    (e : ∀ L, Ω L → ℝ) (hm : ∀ O ∈ 𝓝 ν₀, Tendsto (fun L => Pb L {ω | m L ω ∉ O}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => Pb L {ω | ε < |e L ω - enE (len α) α b z|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => Pb L {ω | ε < ‖(e L ω : ℂ) -
      ∫ p, cut (bareP (π*α)) (fun p => |p.1|) δ p ∂(m L ω : Measure (ℝ × Circ))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hL := isLen_len h0 h
  have h1 := cutEnergy_easyPlane hL (eqComp hL b z)
  rw [← hν] at h1
  exact h1.in_probability Pb m e hm he hε

end XXZ.AnnalsGibbs.TBA.Plane

namespace XXZ.AnnalsGibbs.TBA.Raw

/-- The same at Δ = 1, for the solution (l, T) of (4.2)-(4.4) and the energy e of Proposition 4.3. -/
theorem energy_check_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {ν₀ : FiniteMeasure ℂ}
    (hν : (ν₀ : Measure ℂ) = Axis.target volume 1 (fun j x => T j x - holes l T j x) fun x v => (x:ℂ) + v * Complex.I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (Pb : ∀ L, Measure (Ω L)) (m : ∀ L, Ω L → FiniteMeasure ℂ)
    (e : ∀ L, Ω L → ℝ) (hm : ∀ O ∈ 𝓝 ν₀, Tendsto (fun L => Pb L {ω | m L ω ∉ O}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => Pb L {ω | ε <
      |e L ω - energyTBA volume (fun j x => j / (π * (x^2 + (j:ℝ)^2))) 1 (holes l T) T|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => Pb L {ω | ε < ‖(e L ω : ℂ) -
      ∫ w, cut (bare phiR 1 1) (fun w => |w.re|) δ w ∂(m L ω : Measure ℂ)‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have C : Competitor volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (holes l T) T := by
    rw [← hs] at hl hT ⊢
    exact Axis.equilibrium_competitor lineModel hl hT
  have h1 := cutEnergy_isotropic C
  rw [← hν] at h1
  exact h1.in_probability Pb m e hm he hε

/-- The same for Δ > 1. -/
theorem energy_check_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {ν₀ : FiniteMeasure (Circ × ℝ)}
    (hν : (ν₀ : Measure (Circ × ℝ)) = Axis.target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) fun x v => (x, v))
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (Pb : ∀ L, Measure (Ω L)) (m : ∀ L, Ω L → FiniteMeasure (Circ × ℝ))
    (e : ∀ L, Ω L → ℝ) (hm : ∀ O ∈ 𝓝 ν₀, Tendsto (fun L => Pb L {ω | m L ω ∉ O}) atTop (𝓝 0))
    (he : ∀ ε, 0 < ε → Tendsto (fun L => Pb L {ω | ε < |e L ω -
      energyTBA volume (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (holes l T) T|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ => limsup (fun L => Pb L {ω | ε < ‖(e L ω : ℂ) -
      ∫ p, cut (bareC (Real.arcosh Δ)) (fun p => ‖p.1‖) δ p ∂(m L ω : Measure (Circ × ℝ))‖}) atTop) (𝓝[>] 0) (𝓝 0) := by
  have C : Competitor volume (sCirc (Real.arcosh Δ)) (holes l T) T :=
    Axis.equilibrium_competitor (circleModel Δ hΔ) hl hT
  have h1 := cutEnergy_easyAxis hΔ C
  rw [← hν] at h1
  exact h1.in_probability Pb m e hm he hε

#print axioms cutEnergy_isotropic
#print axioms cutEnergy_easyAxis
#print axioms Plane.cutEnergy_easyPlane
#print axioms energy_check_isotropic
#print axioms energy_check_easyAxis
#print axioms Plane.energy_check_easyPlane
end XXZ.AnnalsGibbs.TBA.Raw
