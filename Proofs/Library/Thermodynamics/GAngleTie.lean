import XXZ.PhaseFourGAngle

/-! Step 69 §3. In a fixed term after a tie, the small remainder is subtracted repeatedly.
Its derivative multiplies dH(q)-dH(0), independently of the number of subtractions. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

def J (x : ℝ) : ℝ := dH x - dH 0

theorem J_eq {x : ℝ} (hx : 0 < x) : J x = 2 - 2 * π * x * cot (π * x) := by
  rw [J, dH_zero, dH_eq hx]
  ring

theorem J_pos {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) : 0 < J x := by
  have h0 : 0 < π*x := mul_pos pi_pos hx.1
  have h1 : π*x ≤ π/2 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]
  have hs : 0 < sin (π*x) := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have he : π*x*cos (π*x) < sin (π*x) := by
    rcases h1.eq_or_lt with h | h
    · rw [h,cos_pi_div_two,sin_pi_div_two]
      norm_num
    have hc := cos_pos_of_mem_Ioo (show π*x ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],h⟩)
    have ht := Real.lt_tan h0 h
    rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
    exact ht
  rw [J_eq hx.1, cot_eq_cos_div_sin, sub_pos, ← mul_div_assoc, div_lt_iff₀ hs]
  linarith only [he]

def sideWeight (u v : ℕ) : ℕ → ℝ
  | 0 => w u v
  | k + 1 => w (v + k * (u+v)) (u+v)

theorem sideWeight_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    0 < sideWeight u v k := by
  cases k <;> simp only [sideWeight] <;> apply w_pos <;> omega

variable {x da db : ℝ} {A B : ℝ → ℝ} {S : Set ℝ}

theorem hasDerivAt_D_of_zero (ha : HasDerivAt A da x) (hb : HasDerivAt B db x)
    (hA : A x ∈ Ioo (0:ℝ) 1) (hB : B x = 0) :
    HasDerivAt (fun t => D (A t) (B t)) (J (A x)*db) x := by
  have h1 := (hasDerivAt_H (Ioo_subset_Ico_self hA)).comp x ha
  have h2 := (hasDerivAt_H (show B x ∈ Ico (0:ℝ) 1 by rw [hB]; exact ⟨le_rfl,one_pos⟩)).comp x hb
  have h3 := (hasDerivAt_H (show (A-B) x ∈ Ico (0:ℝ) 1 by
    rw [Pi.sub_apply,hB,sub_zero]; exact Ioo_subset_Ico_self hA)).comp x (ha.sub hb)
  convert (h1.sub h2).sub h3 using 1
  · rfl
  · simp only [J,Pi.sub_apply,hB,sub_zero]
    ring

theorem hasDerivAt_term_of_zero (ha : HasDerivAt A da x) (hb : HasDerivAt B db x)
    (hA : A x ∈ Ioo (0:ℝ) 1) (hB : B x = 0) (u v k : ℕ) :
    HasDerivAt (fun y => term k u v (A y) (B y))
      (w (u+k*v) v * (J (A x)*db)) x := by
  have he := hb.continuousAt.eventually_lt ha.continuousAt (show B x < A x by rw [hB]; exact hA.1)
  induction k generalizing A da u with
  | zero =>
    rw [zero_mul, add_zero]
    apply ((hasDerivAt_D_of_zero ha hb hA hB).const_mul (w u v)).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [term, ite_eq_left hy.le]
  | succ k ih =>
    have hA' : (A - B) x ∈ Ioo (0:ℝ) 1 := by rw [Pi.sub_apply, hB, sub_zero]; exact hA
    have ht := ih (ha.sub hb) hA' (u+v)
    have ht' : B x < (A-B) x := by rw [Pi.sub_apply,hB,sub_zero]; exact hA.1
    specialize ht (hb.continuousAt.eventually_lt (ha.sub hb).continuousAt ht')
    rw [Pi.sub_apply, hB, sub_zero, show u+v+k*v = u+(k+1)*v by ring] at ht
    apply ht.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [term, ite_eq_left hy.le]
    rfl

theorem hasDerivWithinAt_term_of_tie (ha : HasDerivAt A da x) (hb : HasDerivAt B db x)
    (hA : A x ∈ Ioo (0:ℝ) 1) (he : A x = B x) (hS : ∀ᶠ y in 𝓝[S] x, B y ≤ A y)
    (u v k : ℕ) :
    HasDerivWithinAt (fun y => term k u v (A y) (B y))
      (sideWeight u v k * (J (A x)*(da-db))) S x := by
  have hzero : (A-B) x = 0 := sub_eq_zero.mpr he
  cases k with
  | zero =>
    have h := (hasDerivAt_D_of_zero ha (ha.sub hb) hA hzero).const_mul (w u v)
    apply h.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hS] with y hy
      rw [term, ite_eq_left hy]
      simp only [D,Pi.sub_apply,sub_sub_cancel]
      ring
    · rw [term,ite_eq_left he.ge]
      simp only [D,Pi.sub_apply,sub_sub_cancel]
      ring
  | succ k =>
    have hB : B x ∈ Ioo (0:ℝ) 1 := he ▸ hA
    have h := hasDerivAt_term_of_zero hb (ha.sub hb) hB hzero v (u+v) k
    rw [← he] at h
    apply h.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [hS] with y hy
      rw [term, ite_eq_left hy, term_swap _ _ _ (sub_nonneg.mpr hy)]
      rfl
    · rw [term,ite_eq_left he.ge, term_swap _ _ _ (sub_nonneg.mpr he.ge)]
      rfl

end XXZ.Step70.Angles
