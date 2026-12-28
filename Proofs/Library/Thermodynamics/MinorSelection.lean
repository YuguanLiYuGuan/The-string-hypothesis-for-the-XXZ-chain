import XXZ.PhaseFourMinorTail

/-! The inverse cost K occurs with r, not d. In the column and row
estimates only d possibly large endpoint weights are paid. -/
noncomputable section
open Matrix Real Finset
namespace XXZ.Step70.Volume

lemma entry_split {x t p A R : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ A) (hr : 0 ≤ R) :
    p*R*exp (A*x) ≤ p*exp (A*excess x t) * (R*exp (A*t)) := by
  rw [mul_mul_mul_comm p,←exp_add,←mul_add]
  have h : x ≤ excess x t + t := by
    rw [←sub_le_iff_le_add]; exact le_max_left _ _
  gcongr

set_option maxHeartbeats 700000
variable {m N r : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype r] [DecidableEq r]

theorem selected (d : ℕ) (hd : Fintype.card m + d = Fintype.card N)
    (J I : Matrix N N ℂ) (U : Matrix N m ℂ) (V : Matrix m N ℂ)
    (S : Matrix m N ℂ) (T : Matrix N m ℂ)
    (W : Matrix m r ℂ) (Z : Matrix r m ℂ) (F : Matrix m m ℂ)
    (hi : J*I = 1) (hs : S*U=1) (ht_1 : V*T=1) (hf : (V*J*U-W*Z)*F=1)
    (w : m → ℝ) {A R K z p : ℝ}
    (hr : Fintype.card r ≤ Fintype.card m)
    (hn : 2 ≤ (Fintype.card N:ℝ))
    (hR : (Fintype.card N:ℝ) ≤ R) (hpp : (Fintype.card N:ℝ) ≤ p)
    (hK : R ≤ K) (hz : z ≤ K) (hz' : 0 ≤ z)
    (ha : 0 ≤ A) (h : ∀ i, 0 ≤ w i)
    (hj : Entry J (R*R)) (hb : Entry I (R*R)) (hp : Entry S K) (hq : Entry T K)
    (hw : Entry W z) (hx : Entry Z z) (he : Entry F p)
    (h₁ : Entry (V*J*U) (p*p))
    (h₂ : ∀ i a, ‖V i a‖ ≤ p*R*exp (A*w i)) (h₃ : ∀ a j, ‖U a j‖ ≤ p*R*exp (A*w j)) :
    ∃ D : Finset m, D.card ≤ d ∧
      |log ‖J.det‖ + log (columns U) + log (rows V)| ≤
        5*Fintype.card N*log p + 18*Fintype.card r*log K + 12*d*log R +
          12*A*(∑ i ∈ D, w i) := by
  obtain ⟨t,D,ht,hD,hsum⟩ := cutoff d w h
  let H := R * exp (A*t)
  let f (i : m) := p * exp (A*excess (w i) t)
  have hR' : 1 ≤ R := by linarith
  have hp' : 1 ≤ p := by linarith
  have hK' : 0 ≤ K := by linarith
  have he₁ : R ≤ H := le_mul_of_one_le_right (by linarith) (one_le_exp_iff.mpr (by positivity))
  have he₂ (i) : p ≤ f i := le_mul_of_one_le_right (by linarith)
    (one_le_exp_iff.mpr (mul_nonneg ha (le_max_right _ _)))
  have he₃ (i) := hp'.trans (he₂ i)
  have hf₀ (i) := zero_lt_one.trans_le (he₃ i)
  have hp₀ := zero_lt_one.trans_le hp'
  have hR₀ := zero_lt_one.trans_le hR'
  refine ⟨D,hD,?_⟩
  have he₄ (i j) := (h₁ i j).trans
    (mul_le_mul (he₂ i) (he₂ j) hp₀.le (hf₀ i).le)
  have he₅ (i a) : ‖V i a‖ ≤ f i*H :=
    (h₂ i a).trans (entry_split hp₀.le ha hR₀.le)
  have he₆ (a j) : ‖U a j‖ ≤ f j*H :=
    (h₃ a j).trans (entry_split hp₀.le ha hR₀.le)
  refine (logarithmic d hd J I U V S T W Z F hi hs ht_1 hf f f hR₀ (hR'.trans he₁) hK'
    hz' hp₀ hf₀ hf₀ hj hb hp hq hw hx he he₄ he₅ he₆).trans
      ((bounded r N d f f hd hr hn hR hpp hK he₁ hz hz' he₃ he₃).trans ?_)
  have eq : ∑ i, log (f i) = Fintype.card m*log p + A*∑ i, excess (w i) t := by
    simp only [f,log_mul hp₀.ne' (exp_pos _).ne',log_exp,sum_add_distrib,sum_const,
      card_univ,nsmul_eq_mul,Finset.mul_sum]
  have hl : log H=log R+A*t := by rw [log_mul hR₀.ne' (exp_pos _).ne',log_exp]
  have hem : (Fintype.card m:ℝ) ≤ Fintype.card N := by exact_mod_cast
    (show Fintype.card m ≤ Fintype.card N by omega)
  have ht₀ : 0 ≤ ∑ i, excess (w i) t := sum_nonneg fun _ _ => le_max_right _ _
  rw [eq,hl,←hsum]
  linarith only [mul_le_mul_of_nonneg_right hem (log_nonneg hp'),mul_nonneg ha ht₀]

end XXZ.Step70.Volume
end

