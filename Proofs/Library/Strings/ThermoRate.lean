import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith

/-! Pressure estimates for additive sequences with bounded splitting cost.
Apply the two forms of Fekete's lemma with opposite signs. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Filter
open scoped Topology
variable {f : ℕ → ℝ} {C : ℝ}

theorem split_upper (h : ∀ n m, |f (n+m)-f n-f m| ≤ C) :
    ∃ p, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → p*n ≤ f n + C := by
  have ha : Subadditive (fun n => f n + C) := by
    intro n m
    linarith [(abs_le.mp (h n m)).2]
  have hb : ∀ n : ℕ, (n:ℝ) * (f 1 - C) ≤ f n + C := by
    intro n
    induction n with
    | zero =>
      have := (abs_le.mp (h 0 0)).2
      simp only [Nat.cast_zero,zero_mul,Nat.add_zero] at *
      linarith
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [(abs_le.mp (h n 1)).1]
  have hc : BddBelow (Set.range (fun n : ℕ => (f n + C) / n)) := by
    refine ⟨min 0 (f 1 - C),?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · refine (min_le_right _ _).trans ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr ?_)
      rw [mul_comm];exact hb n
  refine ⟨ha.lim,?_,fun n hn => (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp
    (ha.lim_le_div hc hn.ne')⟩
  have he : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (ha.tendsto_lim hc).sub he
  simp only [Pi.sub_def,add_div,add_sub_cancel_right,sub_zero] at ht
  exact ht

theorem split_rate (h : ∀ n m, |f (n+m)-f n-f m| ≤ C) :
    ∃ p, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 p) ∧
      ∀ n : ℕ, 0 < n → |f n - p*n| ≤ C := by
  obtain ⟨p,hp,hu⟩ := split_upper h
  have hn : ∀ n m, |(-f (n+m))-(-f n)-(-f m)| ≤ C := by
    intro n m
    rw [show -f (n+m) - -f n - -f m = -(f (n+m)-f n-f m) by ring,abs_neg]
    exact h n m
  obtain ⟨p',hp',hv⟩ := split_upper (f:=fun n => -f n) hn
  have eq : p' = -p := tendsto_nhds_unique hp' (by simpa [neg_div] using hp.neg)
  subst p'
  exact ⟨p,hp,fun n hn' => abs_le.mpr (by constructor <;> linarith [hu n hn',hv n hn'])⟩

#print axioms split_rate
end XXZ.StringsIX.Thermo
end
