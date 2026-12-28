import XXZ.PhaseThreeGeneratingProbability

/-! Step 61 arithmetic §2. Compare 4^k with dₖ via the exact ratio of
successive central binomial coefficients. The quotient aₖ = 4^k/dₖ
increases, whereas aₖ/(k+1) decreases. Its relative change from the
value at floor(n/s²) is controlled by the concentration already proved. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.PhaseThreeCount

namespace Main

def ratio (k : ℕ) : ℝ := 4^k / (k.centralBinom:ℝ)

theorem ratio_pos (k : ℕ) : 0 < ratio k :=
  div_pos (by positivity) (by exact_mod_cast Nat.centralBinom_pos k)

theorem ratio_succ (k : ℕ) :
    (2*(k:ℝ)+1) * ratio (k+1) = (2*(k:ℝ)+2) * ratio k := by
  have hc : ((k:ℝ)+1) * (Nat.centralBinom (k+1):ℝ) =
      2 * (2*(k:ℝ)+1) * k.centralBinom := by exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h1 : (k.centralBinom:ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  have h2 : (Nat.centralBinom (k+1):ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.centralBinom_pos (k+1)).ne'
  rw [ratio,ratio,pow_succ]
  field_simp
  linear_combination -2 * hc

theorem ratio_mono : Monotone ratio := by
  apply monotone_nat_of_le_succ
  intro k
  apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ)+1 by positivity)
  rw [ratio_succ]
  linarith [ratio_pos k]

theorem ratio_anti : Antitone (fun k : ℕ => ratio k / (k+1:ℝ)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [Nat.cast_add,Nat.cast_one,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ)+1 by positivity)
  rw [← mul_assoc,ratio_succ]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (ratio_pos k).le]

theorem ratio_error (k m : ℕ) :
    |ratio k / ratio m - 1| ≤ |(k:ℝ) - m| / (m+1:ℝ) := by
  have hp := ratio_pos m
  rcases le_total k m with h|h
  · have e := ratio_anti h
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at e
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr (ratio_mono h))),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    field_simp
    linarith
  have e := ratio_anti h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at e
  rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hp).mpr (ratio_mono h))),
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  field_simp
  linarith

def center (n s : ℕ) := ⌊(1/(s:ℝ)^2)*n⌋₊
def relative (n s k : ℕ) := ratio k / ratio (center n s)

theorem relative_error {n s : ℕ} (hs : 0 < s) (hn : 0 < n) (k : ℕ) :
    |relative n s k - 1| ≤ (|(k:ℝ)/n - 1/(s:ℝ)^2| + 1/n) / (1/(s:ℝ)^2) := by
  let μ := 1/(s:ℝ)^2
  let m := center n s
  have hμ : 0 < μ := by unfold μ; positivity
  have hn' : (0:ℝ) < n := by positivity
  have hl : (m:ℝ) ≤ μ*n := Nat.floor_le (by positivity)
  have hu : μ*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine (ratio_error k m).trans ((div_le_div_of_nonneg_left (abs_nonneg _)
    (mul_pos hμ hn') hu.le).trans ?_)
  change |(k:ℝ)-m| / (μ*n) ≤ (|(k:ℝ)/n-μ| + 1/n) / μ
  rw [div_mul_eq_div_div_swap,div_le_div_iff_of_pos_right hμ,div_sub' hn'.ne',
    abs_div,abs_of_pos hn', ← add_div,div_le_div_iff_of_pos_right hn',mul_comm (n:ℝ) μ]
  exact (abs_sub_le _ (μ*n) _).trans
    (add_le_add_right (by rw [abs_of_nonneg (sub_nonneg.mpr hl)]; linarith) _)

end Main
open Main

namespace Fibres
variable {s : ℕ}

theorem positive_card {n : ℕ} (D : Fibres n s) : 0 < (Fintype.card (D.branch 0):ℝ) := by
  rw [D.degree 0 (Nat.zero_le _),zero_mul,Nat.sub_zero,← Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast Nat.centralBinom_pos n

theorem abs_density (hs : 0 < s) (D : ∀ n, Fibres n s) :
    Tendsto (fun n => (∑ b : (D n).branch 0, |((D n).level b:ℝ)/n - 1/(s:ℝ)^2|) /
      (Fintype.card ((D n).branch 0):ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(level_probability hs (half_pos he) D).eventually
    (gt_mem_nhds (half_pos he)),eventually_gt_atTop (0:ℕ)] with n hp hn
  let f (b : (D n).branch 0) := |((D n).level b:ℝ)/n - 1/(s:ℝ)^2|
  have hD := (D n).positive_card
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h (b : (D n).branch 0) : f b ≤ ε/2 + if ε/2 ≤ f b then 1 else 0 := by
    split
    · have hl : (D n).level b < n/s+1 := Fin.isLt _
      have le : ((D n).level b:ℝ)/n ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul]
        exact_mod_cast (Nat.le_of_lt_succ hl).trans (Nat.div_le_self n s)
      have hm : 1/(s:ℝ)^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      unfold f
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ ((D n).level b:ℝ)/n by positivity,
        show 0 ≤ 1/(s:ℝ)^2 by positivity]
    · next h' => linarith
  have hnz : 0 ≤ (∑ b, f b) / Fintype.card ((D n).branch 0) :=
    div_nonneg (sum_nonneg fun b _ => abs_nonneg _) hD.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnz]
  have ha := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole] at ha
  refine (div_le_div_of_nonneg_right ha hD.le).trans_lt ?_
  rw [add_div,mul_div_cancel_left₀ _ hD.ne']
  change ((univ.filter fun b => ε/2 ≤ f b).card:ℝ) / Fintype.card ((D n).branch 0) < ε/2 at hp
  linarith

theorem relative_limit (hs : 0 < s) (D : ∀ n, Fibres n s) :
    Tendsto (fun n => (∑ b : (D n).branch 0, |relative n s ((D n).level b) - 1|) /
      (Fintype.card ((D n).branch 0):ℝ)) atTop (𝓝 0) := by
  have lim := ((abs_density hs D).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop)).div_const (1/(s:ℝ)^2)
  rw [add_zero,zero_div] at lim
  refine squeeze_zero' (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_ lim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hD := (D n).positive_card
  have h := sum_le_sum (s := univ) fun b _ => relative_error hs hn ((D n).level b)
  refine (div_le_div_of_nonneg_right h hD.le).trans_eq ?_
  have hd (g : (D n).branch 0 → ℝ) (a : ℝ) :
      ∑ b, g b / a = (∑ b, g b) / a := by simp only [div_eq_mul_inv,← sum_mul]
  rw [hd, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,div_right_comm,
    add_div,mul_div_cancel_left₀ _ hD.ne']

end Fibres
end XXZ.PhaseThreeCount
