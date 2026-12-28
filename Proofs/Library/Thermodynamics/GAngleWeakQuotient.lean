import XXZ.PhaseFourGAnglePotentialTransfer
import XXZ.PhaseFourGAngleRoucheRows

/-! Step 70, step70_assignment.md §6, (8).
A and B are the actual positions on the centre line obtained by
subtracting the prescribed imaginary shifts of the last and first
members. An analytic divided difference removes each linear factor.
The formula is also valid for strings of length one. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Fusion Contour Phase

variable {α a x δ : ℝ} {n : ℕ} {A B z : ℂ} {P : ℂ[X]}
  {t : Contour.Extension α} {K : Set ℂ}

def smoothed (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (A B z : ℂ) :=
  sites t n P a t.v z * dslope (vertices t n P a (t.u+t.v)) A z *
    vertices t n P a (t.u+t.v+1) z /
  (sites t n P a (t.u+t.v) z * vertices t n P a t.v z *
    dslope (vertices t n P a (t.v+1)) B z)

def endpointRatio (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (z : ℂ) :=
  (sites t n P a t.v z / (vertices t n P a t.v z * vertices t n P a (t.v+1) z)) /
  (sites t n P a (t.u+t.v) z /
    (vertices t n P a (t.u+t.v) z * vertices t n P a (t.u+t.v+1) z))

theorem divided_eq {f : ℂ → ℂ} (h : f A = 0) (hz : z ≠ A) :
    dslope f A z = f z / (z-A) := by
  rw [eq_div_iff (sub_ne_zero.mpr hz),mul_comm,←smul_eq_mul,sub_smul_dslope,h,sub_zero]

theorem endpointRatio_eq (ha : vertices t n P a (t.u+t.v) A = 0)
    (hb : vertices t n P a (t.v+1) B = 0) (hA : z ≠ A) (hB : z ≠ B) :
    endpointRatio t n P a z = smoothed t n P a A B z * ((z-A)/(z-B)) := by
  rw [endpointRatio,smoothed,divided_eq ha hA,divided_eq hb hB]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have h₁ := sub_ne_zero.mpr hA
  have h₂ := sub_ne_zero.mpr hB
  field_simp

theorem relative_error {u v : ℂ} (h : ‖u-v‖ ≤ 16*δ*‖v‖) (hu : u ≠ 0)
    (hδ : δ ≤ 1/32) : ‖v/u-1‖ ≤ 32*δ := by
  rw [div_sub_one hu,norm_div,norm_sub_rev,div_le_iff₀ (norm_pos_iff.mpr hu)]
  have hv : 0 < ‖v‖ := by
    by_contra! h'
    have he := norm_eq_zero.mp (le_antisymm h' (norm_nonneg v))
    simp [he,hu] at h
  have hd : 0 ≤ δ :=
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hv)
      (by norm_num)
  have hh := norm_sub_norm_le v u
  rw [norm_sub_rev] at hh
  have h₁ : ‖v‖ ≤ 2*‖u‖ := by
    linarith [mul_le_mul_of_nonneg_right hδ hv.le]
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left h₁ hd])

theorem endpoint_close (d : Step65.Physical.Data n a) (ha : a ∈ Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (hα : Irrational α)
    (hc : IsCompact K) (hx : ∀ z ∈ K, z.re ≠ 0)
    (hr : ∀ z ∈ frontier K, bandRegular t n (Q n (d.w r)) a z)
    (hu : (physicalSegment t d ha hi r hc hx hr).Dominates t.H (fusionError n))
    (hd : (((t.u+2*t.v:ℕ):ℝ)+1)*fusionError n ≤ δ) (hδ : δ ≤ 1/32) (hz : z ∈ frontier K) :
    endpointRatio t n (Q n (d.w r)) a z ≠ 0 ∧
    ‖(actualFactors t d r).psi z / endpointRatio t n (Q n (d.w r)) a z-1‖ ≤ 32*δ := by
  let D := physicalSegment t d ha hi r hc hx hr
  have he : endpointRatio t n (Q n (d.w r)) a z = D.Y t.v z / D.Y (t.u+t.v) z := rfl
  rw [he,←physicalSegment_psi t d ha hi r hc hx hr (hc.isClosed.frontier_subset hz)]
  have hn := div_ne_zero (D.Y_ne (Nat.zero_le t.v) (by omega) hz)
    (D.Y_ne (Nat.zero_le (t.u+t.v)) (by omega) hz)
  exact ⟨hn,relative_error (D.phase_close (t.geometry hα) hu (exp_pos _).le hd (by linarith) hz)
    hn hδ⟩

theorem circle_scale (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((R:ℝ)+1)*fusionError n ≤ 1/32 ∧
      32*(((R:ℝ)+1)*fusionError n) ≤ assignmentError n/(1/(n:ℝ)^5) := by
  have h₀ : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  have h₁ : Tendsto (fun n : ℕ => ((R:ℝ)+1)*assignmentError n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul ((R:ℝ)+1)
  have h₂ := (tendsto_pow_atTop (α:=ℝ) (by norm_num : (5:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually_le_const (by norm_num : (0:ℝ) < 1/32), component_size 0,
    h₂.eventually (eventually_ge_atTop (32*((R:ℝ)+1)))] with n hu hv hw
  simp only [zero_mul,zero_add] at hv
  have he := mul_le_mul_of_nonneg_left hv (show 0 ≤ (R:ℝ)+1 by positivity)
  refine ⟨he.trans hu,?_⟩
  rw [one_div,div_inv_eq_mul]
  change 32*((R:ℝ)+1) ≤ (n:ℝ)^5 at hw
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 32)).trans (by
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ assignmentError n from (exp_pos _).le)])

end XXZ.Step70.Angles.Potential
end
