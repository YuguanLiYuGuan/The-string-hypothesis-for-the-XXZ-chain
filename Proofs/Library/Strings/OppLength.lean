import StringsIX.OppTwoEst

/-! Cutting off a segment of ceiling square-root length on either side
retains the square-root scale of the centred bulk estimate. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}


lemma choose_cuts (hδ : 0 < δ) (n : ℕ) (h : 16 ≤ n) :
    ∃ m k : ℕ, n = m + (k+m) ∧
      (m:ℝ) ≤ (2+δ⁻¹) * Real.sqrt (n+1) ∧
      ((k+m:ℕ):ℝ) * Real.exp (-δ*m) ≤ (2+δ⁻¹) * Real.sqrt (n+1) := by
  let m := ⌈Real.sqrt n⌉₊
  have hm : Real.sqrt n ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hx : (16:ℝ) ≤ n := by exact_mod_cast h
  have hx' : (4:ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact h
  have he := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)
  have ht : 2*m ≤ n := by
    have a : 2*(m:ℝ) ≤ (n:ℝ) := by nlinarith
    exact_mod_cast a
  let k := n-2*m
  have eq : n = m+(k+m) := by unfold k; omega
  have hs : Real.sqrt n ≤ Real.sqrt (n+1) := Real.sqrt_le_sqrt (by linarith)
  have i := inv_pos.mpr hδ
  refine ⟨m,k,eq,?_,?_⟩
  · exact (show (m:ℝ) ≤ 2 * Real.sqrt n by linarith).trans (by gcongr; linarith)
  have hu : δ * Real.sqrt n ≤ Real.exp (δ*m) := calc
    _ ≤ δ * m + 1 := by nlinarith
    _ ≤ _ := Real.add_one_le_exp _
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
  have hkm : ((k+m:ℕ):ℝ) ≤ n := by exact_mod_cast (show k+m ≤ n by omega)
  have hf : (n:ℝ) ≤ δ⁻¹ * Real.sqrt n * Real.exp (δ*m) := by
    calc
      (n:ℝ) = δ⁻¹ * Real.sqrt n * (δ * Real.sqrt n) := by
        field_simp
        nlinarith
      _ ≤ _ := by gcongr
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (hkm.trans (hf.trans (by gcongr; linarith)))

theorem Caps.grow (h : Caps hp u b w Δ B K δ) (hg : Spin.scalar M η u ≠ 0)
    {d : ℂ} {H T : ℝ} (hd : 1+‖d‖ ≤ H) (hT : 0 < T)
    (ht : ∀ n : ℕ, Both (rootAt b w Δ) (traceD hp u d n) (T * Real.sqrt (n+1)))
    (n : ℕ) (hn : 16 ≤ n) (i j : Aux M) :
    Both (rootAt b w Δ) (derivPass M η u d n i j)
      (twoCost M B K H T * ((2+δ⁻¹) * Real.sqrt (n+1))) := by
  have hδ := h.dg
  obtain ⟨m,k,eq,hm,hk⟩ := choose_cuts hδ n hn
  rw [eq] at hm hk ⊢
  apply h.two hg hd hm hk _ i j
  refine (ht _).le (mul_le_mul_of_nonneg_left ?_ hT.le)
  nth_rw 1 [← one_mul (Real.sqrt _)]
  apply mul_le_mul (by linarith [inv_pos.mpr hδ]) _ (Real.sqrt_nonneg _) (by positivity)
  exact Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) _)

#print axioms Caps.grow
end XXZ.StringsIX.Resonance.Opp
end
