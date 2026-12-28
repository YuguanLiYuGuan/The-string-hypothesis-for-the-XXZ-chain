import XXZ.Paper93BHRRemainder
import XXZ.Paper93BHRGroup

/-! Appendix A.6. For lengths n < s the exact root of unity is a
regular point. There is no restriction to a selected physical family. -/
noncomputable section
open Real Set Polynomial
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.HR
open Step37.FcWronskian Step61.Limit Step65.Det Step65.Orbits.Rational
open Step65.Orbits.Nodes Step65.Orbits.Annulus Step65.Station Arithmetic.Near
variable {n s p : ℕ}

theorem short_regular (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) (hn : n < s) :
    Arithmetic.Near.node s p ∉ GB.exceptions n := by
  have hx := (node_data h₀ h₁).1
  intro he
  simp only [GB.exceptions,Finset.mem_insert] at he
  rcases he with h|h|h
  · exact (ne_of_gt hx.1) h
  · exact (ne_of_lt hx.2) h
  obtain ⟨r,hr,ht⟩ := Finset.mem_biUnion.mp h
  have hr' := Finset.mem_range.mp hr
  have hs : Arithmetic.Near.node s p ∈ nodes s :=
    Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h₀,h₁⟩,hp⟩,rfl⟩
  have hd : Disjoint (nodes r) (nodes s) := nodes_disjoint {r,s}
    (show r ∈ (↑({r,s} : Finset ℕ) : Set ℕ) by simp)
    (show s ∈ (↑({r,s} : Finset ℕ) : Set ℕ) by simp) (by omega)
  exact Finset.disjoint_left.mp hd ht hs

theorem zero_site (a : Shape) (hk : a.k = 0) (x : Point a.n) (hx : a.Φ x = 0) :
    site a.M (Complex.cosh a.η) (a.pr x) = X^(2*a.M) := by
  have he : E a.n a.M a.η (a.pr x) = 0 := by
    change a.EAt (X^(2*a.n)) (a.pr x) = 0
    rw [a.project_site,sub_self,add_zero,hx]
    have hz : lower (0 : Point a.n) = 0 := by ext; simp [lower_coeff]
    rw [hz,zero_modByMonic]
    funext i
    exact coeff_zero _
  rw [full_remainder (show a.M = a.n by simp [Shape.M,hk]) a.angle_ne] at he
  apply sub_eq_zero.mp
  rw [← Step70.Volume.Window.site_output,he,map_zero]

set_option maxHeartbeats 600000 in
private theorem estimates (a : Shape) (hk : a.k = 0) (x : Point a.n) (hx : a.Φ x = 0)
    {K : ℝ} (hj : (J (Complex.cosh a.η) (a.pr x)).det ≠ 0)
    (hu : euclidean (Q a.M (a.pr x)) + euclidean (T a.M (a.pr x)) +
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (J (Complex.cosh a.η) (a.pr x))‖ +
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) ((J (Complex.cosh a.η) (a.pr x))⁻¹)‖ ≤ K) :
    groupEstimates a x (5*K) := by
  have hq : 0 ≤ euclidean (Q a.M (a.pr x)) := Real.sqrt_nonneg _
  rw [companion_length] at hu
  have ht : 0 ≤ length₂ (a.pr x ∘ Sum.inr) := Real.sqrt_nonneg _
  have h₁ := norm_nonneg (Matrix.toEuclideanCLM (𝕜:=ℂ) (J (Complex.cosh a.η) (a.pr x)))
  have h₂ := norm_nonneg (Matrix.toEuclideanCLM (𝕜:=ℂ) ((J (Complex.cosh a.η) (a.pr x))⁻¹))
  have hD : a.dE x = fderiv ℂ (mapCoeff a.M (Complex.cosh a.η)) (a.pr x) := by
    rw [Shape.dE,full_remainder (show a.M = a.n by simp [Shape.M,hk]) a.angle_ne]
  have hf (t) : length₂ (a.dE x t) ≤ K * length₂ t := by
    rw [hD]
    exact (derivative_lengths _ hj t).1.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hi (t) : length₂ t ≤ K * length₂ (a.dE x t) := by
    rw [hD]
    exact (derivative_lengths _ hj t).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  obtain ⟨h₃,h₄,h₅,h₆⟩ := zero_derivatives a hk x hx hf hi
  exact ⟨K,by linarith,by linarith,h₃,h₄,hf,hi,h₅,h₆⟩

private theorem fixed_cost {D : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ D) :
    5*D ≤ exp ((10*D)*n*log (2*n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1/2 ≤ log (2*n) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 2) (by linarith))
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  refine le_trans ?_ (add_one_le_exp _)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hn' hl (by norm_num) (by positivity)) hd
  linarith

/-- All homogeneous groups with n < s, over a fixed reduced angle p/s. -/
theorem short_groups (hp : p.Coprime s) (h₀ : 0 < p) (h₁ : p < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Shape, a.m = s → a.d = p → 1 ≤ a.n → a.n < s →
      ∀ x : Point a.n, a.Φ x = 0 →
        a.k = 0 ∧ groupEstimates a x (exp (C*a.n*log (2*a.n))) := by
  let y := Arithmetic.Near.node s p
  obtain ⟨hy,hα⟩ := node_data h₀ h₁
  obtain ⟨B,_,h⟩ := regular_bounds (I:={y}) isCompact_singleton (singleton_subset_iff.mpr hy)
  let L (n : ℕ) := exp (B*n)*max 1 (GB.gap n y)⁻¹
  let D := ∑ j ∈ Finset.range s, L j
  have hL (j) : 0 ≤ L j := mul_nonneg (exp_pos _).le (le_max_of_le_left zero_le_one)
  have hd : 0 ≤ D := Finset.sum_nonneg fun j _ => hL j
  refine ⟨10*D,by positivity,?_⟩
  intro a hm hp' hn hns x hx
  have hk : a.k = 0 := by
    by_contra hne
    have := (Nat.le_mul_of_pos_left a.m (Nat.pos_of_ne_zero hne)).trans a.hk
    omega
  have hM : a.M = a.n := by simp [Shape.M,hk]
  have he : (y:ℂ)/2 = Complex.cosh a.η := by
    rw [Shape.η,hm,hp',← hα,show (y:ℂ) = 2*Complex.cosh (param y) from param_eq hy,
      mul_div_cancel_left₀ _ two_ne_zero]
  have hz := zero_site a hk x hx
  rw [←he] at hz
  obtain ⟨hj,hu⟩ := h a.M (by omega) y (mem_singleton _) (short_regular hp h₀ h₁ (by omega))
    (a.pr x) hz
  rw [he] at hj hu
  obtain ⟨U,hU,hu',hrest⟩ := estimates a hk x hx hj hu
  have ht : L a.M ≤ D := Finset.single_le_sum (f:=L) (fun j _ => hL j)
    (Finset.mem_range.mpr (by omega))
  exact ⟨hk,U,hU,hu'.trans ((mul_le_mul_of_nonneg_left ht (by norm_num)).trans
    (fixed_cost hn hd)),hrest⟩

end XXZ.Paper93B.HR
