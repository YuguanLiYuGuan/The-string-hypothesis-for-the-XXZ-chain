import XXZ.PhaseFourMinorFinal

/-! The constants of the inverse interpolation do not multiply the number
of omitted coordinates. Section 4.2 of the determinant proof. -/
noncomputable section
open Real
namespace XXZ.Step70.Volume

lemma factorial_cost {k n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hk : k ≤ n) (hn : (n:ℝ) ≤ p) :
    log (k.factorial:ℝ) ≤ n * log p := by
  have h : (k.factorial:ℝ) ≤ p^n := by
    apply le_trans (b:=(k:ℝ)^k)
    · exact_mod_cast Nat.factorial_le_pow k
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hk).trans hn) k).trans
      (pow_le_pow_right₀ hp hk)
  rw [←log_pow]
  exact log_le_log (by positivity) h

lemma loss_bound (N : Type) [Fintype N] (d : ℕ) {K : ℝ}
    (hk : 2 ≤ K) (hd : (d:ℝ) ≤ K) (hn : (Fintype.card N:ℝ) ≤ K) :
    loss N (Fin d) K ≤ K^4 := by
  have hK : 1 ≤ K := by linarith
  unfold loss
  simp only [Fintype.card_fin, mul_one]
  calc
    _ ≤ K + K*(K*K) := by gcongr
    _ ≤ K^3 + K^3 := by
      rw [show K*(K*K)=K^3 by ring]
      gcongr
      exact le_self_pow₀ hK (by decide)
    _ = 2*K^3 := by ring
    _ ≤ K*K^3 := by gcongr
    _ = _ := by ring

lemma adj_bound (N m : Type) [Fintype N] [Fintype m] (d : ℕ)
    {K R z : ℝ} (hk : 2 ≤ K) (hd : (d:ℝ) ≤ K)
    (hm : (Fintype.card m:ℝ) ≤ K) (hn : (Fintype.card N:ℝ) ≤ K)
    (hr : R ≤ K) (hr' : 0 ≤ R) (hz : z ≤ K) (hz' : 0 ≤ z) :
    log (adjCost m z (Fintype.card N * R * loss N (Fin d) K)) ≤ 9 * log K := by
  have hK : 1 ≤ K := by linarith
  have hh : 0 ≤ loss N (Fin d) K := by unfold loss; positivity
  have hl := loss_bound N d hk hd hn
  have h : adjCost m z (Fintype.card N * R * loss N (Fin d) K) ≤ K^9 := by
    unfold adjCost
    calc
      _ ≤ 1 + K*K*(K*K*K^4) := by gcongr
      _ ≤ K^8 + K^8 := by
        rw [show K*K*(K*K*K^4)=K^8 by ring]
        exact add_le_add (one_le_pow₀ hK) le_rfl
      _ = 2*K^8 := by ring
      _ ≤ K*K^8 := by gcongr
      _ = _ := by ring
  have he := log_le_log (by unfold adjCost; positivity) h
  rw [log_pow] at he
  exact_mod_cast he

lemma comp_bound (N : Type) [Fintype N] {H R : ℝ} (hH : 2 ≤ H)
    (hn : (Fintype.card N:ℝ) ≤ H) (hr : R ≤ H) (hr' : 0 ≤ R) :
    log (compCost N (R*R) H) ≤ 6 * log H := by
  have hh : 1 ≤ H := by linarith
  have h : compCost N (R*R) H ≤ H^6 := by
    unfold compCost
    calc
      _ ≤ 1 + H^2*(H*H)*H := by gcongr
      _ ≤ H^5 + H^5 := by
        rw [show H^2*(H*H)*H=H^5 by ring]
        exact add_le_add (one_le_pow₀ hh) le_rfl
      _ = 2*H^5 := by ring
      _ ≤ H*H^5 := by gcongr
      _ = _ := by ring
  have he := log_le_log (by unfold compCost; positivity) h
  rw [log_pow] at he
  exact_mod_cast he

end XXZ.Step70.Volume
end

