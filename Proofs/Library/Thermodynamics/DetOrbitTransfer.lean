import XXZ.PhaseFourDetOrbitExpand
import XXZ.PhaseFourDetOrbitApprox

/-! Step 65 orbit §2. Return from λ to the original variable and
apply Parseval to obtain the Euclidean norm in (4). -/
noncomputable section
open Polynomial Finset
open scoped Real
namespace XXZ.Step65.Orbits.Annulus
variable {s m a N : ℕ} {L R G P : ℂ[X]} {r g : Rows s} {B K H A δ : ℝ} {z : ℂ}

def euclidean (P : ℂ[X]) := Real.sqrt (∑ j ∈ P.support, ‖P.coeff j‖^2)

theorem euclidean_le (hB : 0 ≤ B) (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) :
    euclidean P ≤ B := by
  rw [euclidean,Real.sqrt_le_iff,P.sum_sq_norm_coeff_eq_circleAverage]
  refine ⟨hB,Real.circleAverage_mono_on_of_le_circle ?_ ?_⟩
  · exact ContinuousOn.circleIntegrable' (by fun_prop)
  intro z hz
  exact pow_le_pow_left₀ (norm_nonneg _) (hp z (by simpa [Metric.mem_sphere] using hz)) _

theorem Expanded.degree (h : Expanded L R r m) (hs : 0 < s) (i : Fin s) :
    (r i).natDegree ≤ m := by
  by_cases hz : r i = 0
  · simp [hz]
  exact (Nat.le_mul_of_pos_left _ hs).trans ((Nat.le_add_left _ _).trans (h.bound i hz))

theorem Expanded.row_bound (h : Expanded L R r m) (hs : 0 < s)
    (hA : 0 ≤ A) (hc : ∀ i j, ‖(r i).coeff j‖ ≤ A)
    (hB : 1 ≤ B) (hz : ‖z‖ ≤ B^s) (i : Fin s) :
    ‖(r i).eval z‖ ≤ (m+1:ℝ)*A*B^m := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (h.degree hs i))]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ range (m+1), A*B^m)
  · refine sum_le_sum fun j _ => ?_
    rw [norm_mul]
    by_cases hj : (r i).coeff j = 0
    · rw [hj,norm_zero,zero_mul]
      positivity
    have he : s*j ≤ m := by
      have hr : r i ≠ 0 := by intro he; exact hj (by rw [he,coeff_zero])
      have hn := Nat.mul_le_mul_left s (le_natDegree_of_ne_zero hj)
      exact hn.trans ((Nat.le_add_left _ _).trans (h.bound i hr))
    rw [norm_pow]
    apply mul_le_mul (hc i j) _ (by positivity) hA
    apply (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    rw [←pow_mul]
    exact pow_le_pow_right₀ hB he
  simp [mul_assoc]

theorem Expanded.transfer (h : Expanded L R r m) (hs : 0 < s)
    (hA : 0 ≤ A) (hc : ∀ i j, ‖(r i).coeff j‖ ≤ A)
    (hB : 1 ≤ B) (hL : ∀ z : ℂ, ‖z‖ = 1 → ‖L.eval z‖ ≤ B^s) :
    euclidean R ≤ s*(m+1:ℝ)*A*B^m := by
  have hb := zero_le_one.trans hB
  apply euclidean_le (by positivity)
  intro z hz
  rw [h.eq,eval_finsetSum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin s, (m+1:ℝ)*A*B^m)
  · refine sum_le_sum fun i _ => ?_
    rw [eval_mul,norm_mul,eval_pow,eval_X,norm_pow,hz,one_pow,one_mul,eval_comp]
    exact h.row_bound hs hA hc hB (hL z hz) i
  simp [mul_assoc]

theorem distance_bound (hs : 0 < s) (hn : N+1 = m+a*s)
    (hr : Expanded L R r m) (hg : Expanded L G g N)
    (hL : ∀ z : ℂ, ‖z‖ = 1 → ‖L.eval z‖ ≤ (2:ℝ)^s)
    (hH : 0 ≤ H) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (h : ∀ z, AtPoint r g z (b s z^m) (b s z^N) K H δ)
    (hc : ∀ i, ∑ l ∈ (r i).support, ‖(r i).coeff l‖ ≤ A) :
    ∃ P : ℂ[X], P.degree < a ∧ euclidean (G-P.comp L*R) ≤
      (s*(N+1:ℝ)*loss s a N K A*2^N)*δ := by
  obtain ⟨P,hP,he⟩ := row_approx hs hn hH hδ h hc
  have hl : 0 ≤ loss s a N K A := by unfold loss; positivity
  exact ⟨P,hP,((hg.subtract hr hs hn hP).transfer hs (mul_nonneg hl hδ) he
    (by norm_num) hL).trans (le_of_eq (by ring))⟩

end XXZ.Step65.Orbits.Annulus
