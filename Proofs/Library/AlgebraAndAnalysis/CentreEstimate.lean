import XXZ.Paper93BCentreLog

/-!
# Lower estimate for the logarithm of the finite centre product, §8.5

The sum of absolute products in the denominator of lemma 8.4 is bounded
by the sum over all subsets. This costs a sum of independent node logarithms.
-/
noncomputable section
open Finset Polynomial Lagrange Real
namespace XXZ.Paper93B.Centre

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {k : ℕ}
  {P S : α → ℂ[X]} {w : α → ℕ} {z : ι → ℂ} {l : ι → ℝ}

omit [DecidableEq ι] in
theorem denominator_bound (k : ℕ) (z : ι → ℂ) :
    (∑ I ∈ subsets ι k, ‖L z I‖) ≤ ∏ i, (1 + ‖z i‖) := by
  simp only [L, Complex.norm_prod, Finset.prod_one_add]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ _ => mem_powerset.mpr (subset_univ _)
  · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq ι] in
theorem denominator_pos (hn : Fintype.card ι = 2*k) (hz0 : ∀ i, z i ≠ 0) :
    0 < ∑ I ∈ subsets ι k, ‖L z I‖ := by
  apply Finset.sum_pos
  · exact fun I _ => norm_pos_iff.mpr (prod_ne_zero_iff.mpr fun i _ => hz0 i)
  exact powersetCard_nonempty.mpr (by rw [card_univ, hn]; omega)

omit [DecidableEq ι] in
theorem log_denominator (hn : Fintype.card ι = 2*k) (hz0 : ∀ i, z i ≠ 0) :
    log (∑ I ∈ subsets ι k, ‖L z I‖) ≤ ∑ i, log (1 + ‖z i‖) := by
  have h := log_le_log (denominator_pos hn hz0) (denominator_bound k z)
  rw [log_prod (fun _ _ => by positivity)] at h
  exact h

theorem log_nodeDet_lower {p q : ℂ[X]}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : p.IsMonicOfDegree k) (hs : q.degree < k)
    (hf : centre p q = nodal univ (fun i => (l i:ℂ))) :
    let z := fun i => (l i:ℂ)
    log ‖(nodal univ z).eval 0‖ / 2 + 2 * log (k.factorial:ℝ) -
      (∑ i, log (1 + ‖z i‖)) ≤ log ‖nodeDet z p q‖ := by
  let z := fun i => (l i:ℂ)
  have hz0 : ∀ i, z i ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr
    (hl.elim (fun h => (h i).ne') (fun h => (h i).ne))
  have hf0 : 0 < ‖(nodal univ z).eval 0‖ :=
    norm_pos_iff.mpr (eval_nodal_not_at_node fun i _ => (hz0 i).symm)
  have hd := denominator_pos hn hz0
  have hk0 : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h := log_le_log (div_pos (mul_pos (sqrt_pos.mpr hf0) (pow_pos hk0 2)) hd)
    (lim_squares hn hk hl hz hp hs hf).2
  rw [log_div (by positivity) hd.ne', log_mul (by positivity) (by positivity),
    log_sqrt hf0.le, log_pow, Nat.cast_ofNat] at h
  exact le_trans (sub_le_sub_left (log_denominator hn hz0) _) h

/-- The exact mean lower bound counts repeated preimages with their weights.
    The node product is the one in the given input equation, not a free scalar. -/
theorem logDifference_lower (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ (fun i => (l i:ℂ)))
    (hw : ∑ a, w a = k.centralBinom) :
    let z := fun i => (l i:ℂ)
    log ‖(nodal univ z).eval 0‖ / 2 + 2 * log (k.factorial:ℝ) -
      (∑ i, log (1 + ‖z i‖)) ≤ logDifference k P S w := by
  let z := fun i => (l i:ℂ)
  let L₀ := log ‖(nodal univ z).eval 0‖ / 2 + 2 * log (k.factorial:ℝ) -
    (∑ i, log (1 + ‖z i‖))
  have hd : (0:ℝ) < k.centralBinom := Nat.cast_pos.mpr (Nat.centralBinom_pos k)
  change L₀ ≤ _
  rw [logDifference_real hn hk hl hz hp hs hf w, le_div_iff₀ hd, mul_comm L₀,
    ← hw, Nat.cast_sum, sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (log_nodeDet_lower hn hk hl hz (hp a) (hs a) (hf a)) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem sum_node_log (hn : Fintype.card ι = 2*k) {B : ℝ}
    (hb : ∀ i, ‖z i‖ ≤ B) :
    (∑ i, log (1 + ‖z i‖)) ≤ (2*(k:ℝ)) * log (1+B) := by
  calc
    _ ≤ ∑ _ : ι, log (1+B) := sum_le_sum fun i _ =>
      log_le_log (by positivity) (add_le_add_right (hb i) 1)
    _ = _ := by rw [sum_const, card_univ, hn, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- When the roots have modulus ≤ B, no factorial estimate is needed
    for the bound below. -/
theorem logDifference_lower_of_radius (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hp : ∀ a, (P a).IsMonicOfDegree k) (hs : ∀ a, (S a).degree < k)
    (hf : ∀ a, centre (P a) (S a) = nodal univ (fun i => (l i:ℂ)))
    (hw : ∑ a, w a = k.centralBinom)
    {B : ℝ} (hb : ∀ i, ‖(l i:ℂ)‖ ≤ B) :
    log ‖(nodal univ (fun i => (l i:ℂ))).eval 0‖ / 2 - (2*(k:ℝ)) * log (1+B) ≤
      logDifference k P S w := by
  have hh : 1 ≤ (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hf' := log_nonneg hh
  refine le_trans ?_ (logDifference_lower hn hk hl hz hp hs hf hw)
  exact sub_le_sub (le_add_of_nonneg_right (by positivity)) (sum_node_log hn hb)

end XXZ.Paper93B.Centre
end
