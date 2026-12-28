import XXZ.PhaseThreeNearGrid
import XXZ.PhaseThreeNearHeight

/-! Step 65, orbit (1) and limits §2. The real interval estimate is
an explicit hypothesis. Near a reduced node its logarithmic loss is
controlled by the two endpoint terms already bounded in NearHeight. -/

noncomputable section
open Finset Real
namespace XXZ.Arithmetic.Near

def sigma (x : ℝ) := √(1 - x^2/4)

/-- Step 65, orbit (1), for one length and one numerical constant. -/
def IntervalEstimate (n : ℕ) (C : ℝ) : Prop :=
  ∀ x : ℝ, -2 < x → x < 2 → ∀ z ∈ zeros n,
    exp (-(C * n * (1 + log (1 / sigma x)))) ≤ ‖(x:ℂ)-z‖

theorem nodes_sigma {s : ℕ} {x : ℝ} (hx : x ∈ nodes s) :
    -2 < x ∧ x < 2 ∧ 2 / (s:ℝ) ≤ sigma x := by
  obtain ⟨k,hk,hks,_,rfl⟩ := nodes_mem hx
  let u := (k:ℝ) * π / s
  have hs : 0 < (s:ℝ) := by exact_mod_cast hk.trans hks
  have hp : 0 < u := by unfold u; positivity
  have hu : u < π := by
    unfold u
    rw [div_lt_iff₀ hs,mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hks) pi_pos
  have h₁ := cos_lt_cos_of_nonneg_of_le_pi hp.le le_rfl hu
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.le hp
  rw [cos_pi] at h₁
  rw [cos_zero] at h₂
  have he : sigma (node s k) = sin u := by
    unfold sigma
    rw [sin_eq_sqrt_one_sub_cos_sq hp.le hu.le]
    change √(1-(2*cos u)^2/4) = _
    congr 1
    ring
  rw [he]
  change -2 < 2*cos u ∧ 2*cos u < 2 ∧ _
  refine ⟨by linarith,by linarith,?_⟩
  have hlow : π / s ≤ u := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left pi_pos.le
      (by exact_mod_cast hk : (1:ℝ) ≤ k)) hs.le
  have hhigh : π / s ≤ π-u := by
    rw [le_sub_iff_add_le]
    unfold u
    rw [← add_div,div_le_iff₀ hs]
    have h : (k:ℝ)+1 ≤ s := by exact_mod_cast hks
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have he' : 2 / (s:ℝ) = 2 / π * (π / s) := by
    have := pi_pos
    field_simp
  rw [he']
  rcases le_total u (π/2) with h|h
  · exact (mul_le_mul_of_nonneg_left hlow (by positivity)).trans (mul_le_sin hp.le h)
  · rw [← sin_pi_sub u]
    exact (mul_le_mul_of_nonneg_left hhigh (by positivity)).trans
      (mul_le_sin (by linarith) (by linarith))

theorem sigma_log_le {n : ℕ} {x : ℝ} {z : ℂ} (hz : z ∈ zeros n)
    (hl : -2 < x) (hu : x < 2) (hx : ‖(x:ℂ)-z‖ ≤ sigma x ^ 2) :
    1 + log (1 / sigma x) ≤ (2 + log 5) * H z := by
  have hs : 0 < sigma x := by
    unfold sigma
    exact Real.sqrt_pos.mpr (by nlinarith)
  have he : sigma x^2 = 1 - x^2/4 := sq_sqrt (by nlinarith)
  have hs' : sigma x^2 ≤ sigma x := by nlinarith [sq_nonneg x]
  have hm : ∃ e : ℝ, (e = 2 ∨ e = -2) ∧ |e-x| ≤ 4*sigma x^2 := by
    rcases le_total 0 x with h|h
    · refine ⟨2, Or.inl rfl, ?_⟩
      rw [abs_of_pos (by linarith : 0 < 2-x)]
      nlinarith
    · refine ⟨-2, Or.inr rfl, ?_⟩
      rw [abs_of_neg (by linarith : -2-x < 0)]
      nlinarith
  obtain ⟨e,he',hd⟩ := hm
  have hne : 0 < ‖(e:ℂ)-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro h
    exact xxzPoly_noReal n z hz (by rw [←h]; simp)))
  have hdist : ‖(e:ℂ)-z‖ ≤ 5 * sigma x := by
    have h := norm_add_le ((e:ℂ)-x) ((x:ℂ)-z)
    rw [sub_add_sub_cancel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hneg : -log ‖(e:ℂ)-z‖ ≤ H z := by
    have ha : -log ‖(e:ℂ)-z‖ ≤ neg e z := by
      rw [neg,Real.posLog_apply,log_inv]
      exact le_max_right _ _
    have hp : 0 ≤ neg 2 z := Real.posLog_nonneg
    have hm' : 0 ≤ neg (-2) z := Real.posLog_nonneg
    unfold H
    rcases he' with rfl|rfl <;> linarith
  have h := log_le_log hne hdist
  rw [log_mul (by norm_num) hs.ne'] at h
  rw [one_div,log_inv]
  linarith [one_le_H z,mul_le_mul_of_nonneg_left (one_le_H z)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 5))]

theorem IntervalEstimate.local_bound {n : ℕ} {C R r : ℝ}
    (h : IntervalEstimate n C) (hc : 0 ≤ C) (hR : 1 ≤ R)
    (hr : 2*r ≤ 4*(1/R^2)^2) {D : Finset ℕ} (hD : ∀ s ∈ D, (s:ℝ) ≤ R)
    {x : ℝ} (hx : x ∈ D.biUnion nodes) {z : ℂ} (hz : z ∈ zeros n)
    (hd : ‖(x:ℂ)-z‖ < r) :
    exp (-((2 + log 5) * C * n * H z)) ≤ ‖(x:ℂ)-z‖ := by
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hl,hu,hσ⟩ := nodes_sigma hx
  have hs' : 0 < (s:ℝ) := by
    obtain ⟨k,hk,hks,_⟩ := nodes_mem hx
    exact_mod_cast hk.trans hks
  have h₁ : 2/R ≤ sigma x :=
    (div_le_div_of_nonneg_left (by norm_num) hs' (hD _ hs)).trans hσ
  have h₂ : ‖(x:ℂ)-z‖ ≤ sigma x ^ 2 := by
    refine hd.le.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁ 2))
    have ht := (div_le_one (show 0 < R^2 by positivity)).mpr (one_le_pow₀ hR)
    rw [div_pow,show 2^2/R^2 = 4 * (1/R^2) by ring]
    have hp : 0 ≤ 1/R^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht hp]
  have hh := mul_le_mul_of_nonneg_left (sigma_log_le hz hl hu h₂)
    (by positivity : 0 ≤ C * (n:ℝ))
  refine (exp_le_exp.mpr ?_).trans (h x hl hu z hz)
  linarith

end XXZ.Arithmetic.Near
