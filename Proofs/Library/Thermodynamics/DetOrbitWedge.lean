import XXZ.PhaseFourDetOrbitGrowth

/-! Step 65 orbit §2. Extend the bound on the coefficients of the
minors to the entire plane and discharge the upper bounds in (5). -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N a d : ℕ} {z : ℂ} {L R G P : ℂ[X]} {r g : Rows s} {A K δ : ℝ}

def minor (r g : Rows s) (i j : Fin s) := r i * g j - g i * r j

theorem product_degree (hr : Expanded L R r m) (hg : Expanded L G g N)
    (i j : Fin s) (h : r i * g j ≠ 0) :
    i.val+j.val+s*(r i*g j).natDegree ≤ m+N := by
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp h
  rw [natDegree_mul hi hj,Nat.mul_add]
  have hx := hr.bound i hi
  have hy := hg.bound j hj
  omega

theorem minor_degree (hr : Expanded L R r m) (hg : Expanded L G g N)
    (i j : Fin s) (h : minor r g i j ≠ 0) :
    i.val+j.val+s*(minor r g i j).natDegree ≤ m+N := by
  unfold minor at h ⊢
  by_cases he : r i * g j = 0
  · rw [he,zero_sub,natDegree_neg,Nat.add_comm m N]
    apply product_degree hg hr
    intro he'
    exact h (by rw [he,he',sub_zero])
  by_cases he' : g i * r j = 0
  · rw [he',sub_zero]
    exact product_degree hr hg i j he
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left s (natDegree_sub_le _ _)) _).trans
  rcases max_choice (r i * g j).natDegree (g i * r j).natDegree with hx | hx
  · rw [hx]
    exact product_degree hr hg i j he
  rw [hx,Nat.add_comm m N]
  exact product_degree hg hr i j he'

theorem wedge (hr : Expanded L R r m) (hg : Expanded L G g N)
    (hs : 0 < s) (i j : Fin s) (h : coeffSum (minor r g i j) ≤ δ) (z : ℂ) :
    (b s z^i.val*b s z^j.val) *
    ‖(r i).eval z * (g j).eval z - (g i).eval z * (r j).eval z‖ ≤
      δ*(b s z^m*b s z^N) := by
  have he := growth hs (minor_degree hr hg i j) z
  rw [minor,eval_sub,eval_mul,eval_mul,pow_add,pow_add] at he
  exact he.trans (mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg (b_pos _ _).le _) (pow_nonneg (b_pos _ _).le _)))

theorem distance_of_minors (hs : 0 < s) (hn : N+1 = m+a*s)
    (hr : Expanded L R r m) (hg : Expanded L G g N)
    (hL : ∀ z : ℂ, ‖z‖ = 1 → ‖L.eval z‖ ≤ (2:ℝ)^s)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hc : ∀ i, coeffSum (r i) ≤ K)
    (hl : ∀ z, (b s z^m)^2 ≤ K * ∑ i, (b s z^i.val * ‖(r i).eval z‖)^2)
    (hw : ∀ i j, coeffSum (minor r g i j) ≤ δ) :
    ∃ P : ℂ[X], P.degree < a ∧ euclidean (G-P.comp L*R) ≤
      (s*(N+1:ℝ)*loss s a N ((2*m+1)*K) K*2^N)*δ := by
  obtain ⟨H,hH,hh⟩ := hg.family_growth hs
  apply distance_bound hs hn hr hg hL hH hδ hK _ hc
  intro z
  have hk : K ≤ (2*(m:ℝ)+1)*K := le_mul_of_one_le_left hK (by simp)
  have hb := pow_nonneg (b_pos s z).le m
  refine ⟨pow_pos (b_pos s z) _,hK.trans hk,?_,?_,?_,hh z,
    fun i j => wedge hr hg hs i j (hw i j) z⟩
  · exact (hl z).trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => sq_nonneg _))
  · intro i
    exact (growth hs (hr.bound i) z).trans (mul_le_mul_of_nonneg_right ((hc i).trans hk) hb)
  intro i
  apply (growth_derivative hs (hr.bound i) z).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (hc i) (coeffSum_nonneg _) (by positivity)) hb

end XXZ.Step65.Orbits.Annulus
