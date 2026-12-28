import AnnalsGibbs.ClaudeTBAGapB8

/-!
The construction in the proof of Lemma 4.5 (08_easyplane.tex:113-122): the pointwise inversion l - l⁰ = BY + A(Y), Y = h - h⁰, the
resolvent of A, the strict contraction in L² for 0 < λ < 2c₀/‖B - 𝒦‖², its fixed points, and inf q_j > 0 on a finite table.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α z : ℝ} {J : ℕ}

/-! ### Inversion of l ↦ h -/

theorem hP_ref (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : hP α z j (lP0 α z j) = (row α j).refH z := by
  rw [hP_eq α z hj, sub_self, phi_zero, add_zero]

theorem hP_gt (α z : ℝ) (j : ℕ) (t : ℝ) : 0 < hP α z j t ∧ t ≤ hP α z j t := by
  have h1 := Real.exp_pos t
  unfold hP
  split_ifs
  · have h2 := Real.one_le_cosh ((row α j).gam z)
    have h3 := Real.exp_pos (2*t)
    have h4 : Real.exp t ≤ 1 + 2 * Real.cosh ((row α j).gam z) * Real.exp t + Real.exp (2*t) := by nlinarith
    refine ⟨Real.log_pos (by nlinarith), ?_⟩
    rw [Real.le_log_iff_exp_le (h1.trans_le h4)]; exact h4
  · refine ⟨Real.log_pos (by linarith), ?_⟩
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith

theorem hP_strictMono (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : StrictMono (hP α z j) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_hP α z hj) fun s => (qP_mem α z j s).1

theorem hP_atBot (α z : ℝ) (j : ℕ) : Tendsto (hP α z j) atBot (𝓝 0) := by
  have h1 := Real.tendsto_exp_atBot
  have h2 : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) := by
    have h3 := h1.pow 2
    rw [zero_pow two_ne_zero] at h3
    exact h3.congr fun t => by rw [← Real.exp_nat_mul]; norm_num
  unfold hP
  split_ifs
  · have h3 : Tendsto (fun t : ℝ => 1 + 2 * Real.cosh ((row α j).gam z) * Real.exp t + Real.exp (2*t)) atBot (𝓝 1) := by
      have := ((h1.const_mul (2 * Real.cosh ((row α j).gam z))).const_add 1).add h2
      simpa using this
    simpa using h3.log one_ne_zero
  · have h3 : Tendsto (fun t : ℝ => 1 + Real.exp t) atBot (𝓝 1) := by simpa using h1.const_add 1
    simpa using h3.log one_ne_zero

/-- l ↦ h_j is a bijection of ℝ onto (0,∞). -/
theorem hP_range (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : range (hP α z j) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩; exact (hP_gt α z j t).1
  · intro hy
    obtain ⟨a, ha⟩ := ((hP_atBot α z j).eventually (gt_mem_nhds (show (0:ℝ) < y from hy))).exists
    exact mem_range_of_exists_le_of_exists_ge (continuous_hP α z hj) ⟨a, ha.le⟩ ⟨y, (hP_gt α z j y).2⟩

/-- h_j⁻¹ on (0,∞). -/
def hinv (α z : ℝ) (j : ℕ) (y : ℝ) : ℝ := Function.invFun (hP α z j) y

theorem hinv_hP (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) : hinv α z j (hP α z j t) = t :=
  Function.leftInverse_invFun (hP_strictMono α z hj).injective t

theorem hP_hinv (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : 0 < y) : hP α z j (hinv α z j y) = y :=
  Function.invFun_eq (by have : y ∈ range (hP α z j) := by rw [hP_range α z hj]; exact hy
                         exact this)

/-- h_j⁻¹ tends to -∞ at zero and to +∞ at infinity (08_easyplane.tex:116-117). -/
theorem hinv_tendsto (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (hinv α z j) (𝓝[>] 0) atBot ∧ Tendsto (hinv α z j) atTop atTop := by
  have hm := hP_strictMono α z hj
  constructor
  · refine tendsto_atBot.2 fun M => ?_
    filter_upwards [Ioo_mem_nhdsGT (hP_gt α z j M).1] with y hy
    exact (hm.le_iff_le).1 (by rw [hP_hinv α z hj hy.1]; exact hy.2.le)
  · refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (hP α z j M)] with y hy
    exact (hm.le_iff_le).1 (by rw [hP_hinv α z hj ((hP_gt α z j M).1.trans_le hy)]; exact hy)

/-- The function A_j of l - l⁰ = Y/m_j + A_j(Y), defined for Y > -h_j⁰. -/
def Aj (α z : ℝ) (j : ℕ) (y : ℝ) : ℝ := hinv α z j ((row α j).refH z + y) - lP0 α z j - y / mr α j

theorem mr_pos (α : ℝ) (j : ℕ) : 0 < mr α j := by unfold mr; split_ifs <;> norm_num

/-- **l - l⁰ = Y/m_j + A_j(Y) for Y = h - h⁰** (08_easyplane.tex:114). -/
theorem Aj_hP (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) : t - lP0 α z j =
    (hP α z j t - (row α j).refH z) / mr α j + Aj α z j (hP α z j t - (row α j).refH z) := by
  unfold Aj
  rw [add_sub_cancel, add_sub_cancel, hinv_hP α z hj]

theorem slope_mono (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : StrictMono fun t => t - hP α z j t / mr α j :=
  strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id t).sub ((hasDerivAt_hP α z hj t).div_const (mr α j))) fun t => by
    have h1 := (qP_mem α z j t).2
    rw [sub_pos, div_lt_one (mr_pos α j)]; exact h1

/-- **A_j is increasing and vanishes at zero** (08_easyplane.tex:115). -/
theorem Aj_mono (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : StrictMonoOn (Aj α z j) (Ioi (-(row α j).refH z)) ∧ Aj α z j 0 = 0 := by
  constructor
  · intro y hy y' hy' hyy
    have a1 : 0 < (row α j).refH z + y := by have : -(row α j).refH z < y := hy; linarith
    have a2 : 0 < (row α j).refH z + y' := by have : -(row α j).refH z < y' := hy'; linarith
    have b1 := hP_hinv α z hj a1
    have b2 := hP_hinv α z hj a2
    have h1 : hinv α z j ((row α j).refH z + y) < hinv α z j ((row α j).refH z + y') :=
      (hP_strictMono α z hj).lt_iff_lt.1 (by rw [b1, b2]; linarith)
    have h2 := slope_mono α z hj h1
    simp only [b1, b2, add_div] at h2
    unfold Aj
    linarith
  · have h1 := Aj_hP α z hj (lP0 α z j)
    rw [hP_ref α z hj, sub_self, sub_self, zero_div, zero_add] at h1
    exact h1.symm

/-! ### The resolvent -/

/-- Y + λ A_j(Y) as a function of l. -/
def Fl (α z : ℝ) (j : ℕ) (lam t : ℝ) : ℝ := (hP α z j t - (row α j).refH z) + lam * Aj α z j (hP α z j t - (row α j).refH z)

theorem Fl_eq (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (lam t : ℝ) : Fl α z j lam t = (hP α z j t - (row α j).refH z) +
    lam * (t - lP0 α z j - (hP α z j t - (row α j).refH z) / mr α j) := by
  unfold Fl; have := Aj_hP α z hj t; rw [show Aj α z j (hP α z j t - (row α j).refH z) =
    t - lP0 α z j - (hP α z j t - (row α j).refH z) / mr α j by linarith]

theorem Fl_bij (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (h0 : 0 < lam) : Function.Bijective (Fl α z j lam) := by
  have hm := mr_pos α j
  have hc : Continuous (Fl α z j lam) := by
    have : Fl α z j lam = fun t => (hP α z j t - (row α j).refH z) +
        lam * (t - lP0 α z j - (hP α z j t - (row α j).refH z) / mr α j) := funext (Fl_eq α z hj lam)
    rw [this]
    have := continuous_hP α z hj
    fun_prop
  -- the increments are at least min(λ, m) times those of l
  have key : ∀ t s, s ≤ t → min lam (mr α j) * (t - s) ≤ Fl α z j lam t - Fl α z j lam s := fun t s hts => by
    have h1 : 0 ≤ hP α z j t - hP α z j s := sub_nonneg.2 ((hP_strictMono α z hj).monotone hts)
    have h2 : 0 ≤ (t - s) - (hP α z j t - hP α z j s) / mr α j := by
      have : s - hP α z j s / mr α j ≤ t - hP α z j t / mr α j := (slope_mono α z hj).monotone hts
      rw [sub_div]; linarith
    have e : Fl α z j lam t - Fl α z j lam s = mr α j * ((hP α z j t - hP α z j s) / mr α j) +
        lam * ((t - s) - (hP α z j t - hP α z j s) / mr α j) := by
      rw [Fl_eq α z hj, Fl_eq α z hj, mul_div_cancel₀ _ hm.ne']; ring
    rw [e]
    have h3 : 0 ≤ (hP α z j t - hP α z j s) / mr α j := div_nonneg h1 hm.le
    have h4 := mul_le_mul_of_nonneg_right (min_le_right lam (mr α j)) h3
    have h5 := mul_le_mul_of_nonneg_right (min_le_left lam (mr α j)) h2
    nlinarith
  have hp : 0 < min lam (mr α j) := lt_min h0 hm
  refine ⟨StrictMono.injective fun s t hst => ?_, hc.surjective ?_ ?_⟩
  · have := key t s hst.le
    have h1 : 0 < min lam (mr α j) * (t - s) := mul_pos hp (sub_pos.2 hst)
    linarith
  · refine tendsto_atTop_mono' atTop ?_ (((tendsto_id (α := ℝ)).const_mul_atTop hp).atTop_add
      (tendsto_const_nhds (x := Fl α z j lam 0)))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have := key t 0 ht
    rw [sub_zero] at this
    change min lam (mr α j) * t + Fl α z j lam 0 ≤ _
    linarith
  · refine tendsto_atBot_mono' atBot ?_ (((tendsto_id (α := ℝ)).const_mul_atBot hp).atBot_add
      (tendsto_const_nhds (x := Fl α z j lam 0)))
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have := key 0 t ht
    change _ ≤ min lam (mr α j) * t + Fl α z j lam 0
    linarith

/-- The resolvent (I + λA_j)⁻¹. -/
def res (α z : ℝ) (j : ℕ) (lam s : ℝ) : ℝ := hP α z j (Function.invFun (Fl α z j lam) s) - (row α j).refH z

/-- **The resolvent is defined on the whole line** (08_easyplane.tex:115-117): y = (I + λA_j)⁻¹ s is the only y > -h_j⁰ with
y + λA_j(y) = s, and it vanishes at s = 0. -/
theorem res_spec (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (h0 : 0 < lam) (s : ℝ) :
    (-(row α j).refH z < res α z j lam s ∧ res α z j lam s + lam * Aj α z j (res α z j lam s) = s) ∧
      (∀ y, -(row α j).refH z < y → y + lam * Aj α z j y = s → y = res α z j lam s) ∧ res α z j lam 0 = 0 := by
  have hb := Fl_bij α z hj h0
  have h1 : Fl α z j lam (Function.invFun (Fl α z j lam) s) = s := Function.invFun_eq (hb.2 s)
  have h2 : ∀ s y, -(row α j).refH z < y → y + lam * Aj α z j y = s → y = res α z j lam s := fun s y a b => by
    have h3 := hP_hinv α z hj (show 0 < (row α j).refH z + y by linarith)
    have h4 : Fl α z j lam (hinv α z j ((row α j).refH z + y)) = s := by
      unfold Fl; rw [h3, add_sub_cancel_left]; exact b
    have h5 : Function.invFun (Fl α z j lam) s = hinv α z j ((row α j).refH z + y) := by
      rw [← h4]; exact Function.leftInverse_invFun hb.1 _
    unfold res
    rw [h5, h3, add_sub_cancel_left]
  refine ⟨⟨by unfold res; linarith [(hP_gt α z j (Function.invFun (Fl α z j lam) s)).1], h1⟩, h2 s, ?_⟩
  refine (h2 0 0 ?_ ?_).symm
  · have := (hP_gt α z j (lP0 α z j)).1
    rw [hP_ref α z hj] at this; linarith
  · rw [(Aj_mono α z hj).2]; ring

/-- **The resolvent is nonexpansive** (08_easyplane.tex:116). -/
theorem res_nonexp (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (h0 : 0 < lam) (s s' : ℝ) :
    |res α z j lam s - res α z j lam s'| ≤ |s - s'| := by
  have hb := Fl_bij α z hj h0
  have hm := mr_pos α j
  have h1 : Fl α z j lam (Function.invFun (Fl α z j lam) s) = s := Function.invFun_eq (hb.2 s)
  have h2 : Fl α z j lam (Function.invFun (Fl α z j lam) s') = s' := Function.invFun_eq (hb.2 s')
  set t := Function.invFun (Fl α z j lam) s with ht
  set t' := Function.invFun (Fl α z j lam) s' with ht'
  have e : res α z j lam s - res α z j lam s' = hP α z j t - hP α z j t' := by unfold res; ring
  rw [Fl_eq α z hj] at h1 h2
  have h3 := (hP_pair α z hj t t').1
  rw [e]
  set D := hP α z j t - hP α z j t' with hD
  have e2 : s - s' = D + lam * ((t - t') - D / mr α j) := by rw [← h1, ← h2, hD]; ring
  have h4 : 0 ≤ D * ((t - t') - D / mr α j) := by
    have : D * ((t - t') - D / mr α j) = (mr α j * ((t - t') * D) - D ^ 2) / mr α j := by field_simp
    rw [this]; exact div_nonneg (by linarith) hm.le
  have h5 : D ^ 2 ≤ D * (s - s') := by rw [e2]; nlinarith
  rcases eq_or_ne D 0 with h6 | h6
  · rw [h6, abs_zero]; exact abs_nonneg _
  · have h7 : |D| * |D| ≤ |D| * |s - s'| := by
      rw [← abs_mul, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg D)]; exact h5.trans (le_abs_self _)
    exact le_of_mul_le_mul_left h7 (abs_pos.2 h6)

/-! ### The bound inf q > 0 -/

/-- **On a finite table the fillings at equilibrium are bounded below** (08_easyplane.tex:121-122): inf_{j,x} q_j(x) > 0. -/
theorem filling_inf (α b z : ℝ) (J : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ j, 1 ≤ j → j ≤ J → ∀ x, δ ≤ qE α b z j x := by
  induction J with
  | zero => exact ⟨1, one_pos, fun j h1 h2 => by omega⟩
  | succ J ih =>
    obtain ⟨δ, h1, h2⟩ := ih
    have hj : 1 ≤ J + 1 := by omega
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := lP0 α z (J+1) - ‖dev α b z (J+1)‖)
      (b := lP0 α z (J+1) + ‖dev α b z (J+1)‖)).exists_isMinOn
      ⟨lP0 α z (J+1), by constructor <;> linarith [norm_nonneg (dev α b z (J+1))]⟩ (continuous_qP α z hj).continuousOn
    refine ⟨min δ (qP α z (J+1) t), lt_min h1 (qP_mem α z (J+1) t).1, fun j a b' x => ?_⟩
    rcases b'.lt_or_eq with h3 | rfl
    · exact (min_le_left _ _).trans (h2 j a (by omega) x)
    · rw [qE_apply α b z a]
      refine (min_le_right _ _).trans (ht ?_)
      have h4 := abs_le.1 ((dev α b z (J+1)).abs_le_norm x)
      rw [lE_apply]
      constructor <;> linarith [h4.1, h4.2]

#print axioms hinv_tendsto
#print axioms Aj_mono
#print axioms res_spec
#print axioms res_nonexp
#print axioms filling_inf
end XXZ.AnnalsGibbs.TBA.Plane
end
