import XXZ.PhaseFourSiteJacDiagonal

noncomputable section
open Matrix Finset Real
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift
variable {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}
    {n N q b p a : ℕ} {l B K : ℝ} {w : Window n q b p a} {A : w.Arrangement d}
    {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

/-! Polynomial upper bound after the row operation of Step 68 (9).
The phase derivatives need no lower bound for this estimate. -/
def compressedBound (N q b : ℕ) (K : ℝ) :=
  (2*q)^2 * (3+(3+2*q)*rowCost N q b K)

theorem changed (h : w.Acts N M) (hn : Nonzero w) (r : w.Strip l B K)
    (s : A.Shifted K) (hg : ∀ j, ‖w.γ j‖ ≤ 1) :
    Entry (A.adjust*M*A.write) (3+(3+2*q)*rowCost N q b K) := by
  have h₀ := zero_le_one.trans r.one
  have hh : 0 ≤ rowCost N q b K := by unfold rowCost;positivity
  have hh' : 0 ≤ q*rowCost N q b K := by positivity
  intro i k
  rcases i with (g|i)|x
  · have hd : ‖-diagGap g k‖ ≤ 1 := by unfold diagGap;split <;> simp
    have hc := (A.scale_cancel h g k (hn _ _) (hg (A.edge g))).trans
      (mul_le_of_le_one_left (by positivity) (hg (A.edge g)))
    rw [norm_sub_rev] at hc
    have ht := norm_add_le
      ((A.adjust*M*A.write) (.inl (.inl g)) k - -diagGap g k) (-diagGap g k)
    rw [sub_add_cancel] at ht
    linarith only [ht,hd,hc,s.left_bound r N g k,hh,hh']
  · linarith only [s.phase_bound r h hn i k,hh]
  linarith only [s.transfer_bound r h hn x k,hh,hh']

theorem uncompressed (h : w.Acts N M) (hn : Nonzero w) (r : w.Strip l B K)
    (s : A.Shifted K) (hg : ∀ j, ‖w.γ j‖ ≤ 1) :
    Entry M (compressedBound N q b K) := by
  have hw : A.write*A.read=1 := (Matrix.mul_eq_one_comm_of_equiv A.rows).mp A.read_write
  have hu := A.changes
  have hc := (hu.targetBack.prod (changed h hn r s hg)).prod hu.sourceBack
  have he : A.restore*(A.adjust*M*A.write)*A.read=M := by
    rw [←Matrix.mul_assoc A.restore,←Matrix.mul_assoc A.restore,hu.rev,Matrix.one_mul,
      Matrix.mul_assoc,hw,Matrix.mul_one]
  have hd : Fintype.card (Label d)=2*q :=
    (Fintype.card_congr A.rows).trans (Fintype.card_fin _)
  rw [he] at hc
  apply hc.weaken
  rw [hd,compressedBound]
  push_cast
  exact le_of_eq (by ring)

end XXZ.Step70.Volume.Window.Arrangement

end

noncomputable section
open Matrix Finset Real
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift
variable {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}
    {n N q b p a : ℕ} {l B K : ℝ} {w : Window n q b p a} {A : w.Arrangement d}
    {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

theorem row_bound (hK : 10 ≤ K) (hN : 2*N ≤ K) (hq : 2*q ≤ K) (hb : b ≤ K) :
    rowCost N q b K ≤ K^5 := by
  have h₀ : 0 ≤ K := by linarith
  have h₁ : 1 ≤ K := by linarith
  have hq' : (q:ℝ) ≤ K := by linarith
  calc
    _ ≤ K*(K*K^2)+K*K^2+K*(K*K)+K*((K+K)*K)+K*K*(1+1)+1 := by
      unfold rowCost
      gcongr
    _ ≤ 8*K^4 := by
      linarith only [pow_le_pow_right₀ h₁ (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ h₁ (show 2 ≤ 4 by decide),one_le_pow₀ (n:=4) h₁]
    _ ≤ _ := by rw [pow_succ K 4,mul_comm];gcongr;linarith

theorem changed_bound (hK : 10 ≤ K) (hN : 2*N ≤ K) (hq : 2*q ≤ K) (hb : b ≤ K) :
    3+(3+2*q)*rowCost N q b K ≤ K^7 := by
  have h₀ : 0 ≤ K := by linarith
  have h₁ : 1 ≤ K := by linarith
  calc
    _ ≤ 3+(3+K)*K^5 := by
      have hh : 0 ≤ rowCost N q b K := by unfold rowCost;positivity
      have h := row_bound hK hN hq hb
      gcongr
    _ ≤ 7*K^6 := by
      linarith only [pow_le_pow_right₀ h₁ (show 5 ≤ 6 by decide),one_le_pow₀ (n:=6) h₁]
    _ ≤ _ := by rw [pow_succ K 6,mul_comm];gcongr;linarith

theorem compressed_bound (hK : 10 ≤ K) (hN : 2*N ≤ K) (hq : 2*q ≤ K) (hb : b ≤ K) :
    compressedBound N q b K ≤ K^9 := by
  have h₀ : 0 ≤ K := by linarith
  unfold compressedBound
  have hh : 0 ≤ 3+(3+2*q)*rowCost N q b K := by unfold rowCost;positivity
  exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hq 2)
    (changed_bound hK hN hq hb) hh (sq_nonneg _)).trans_eq (by ring)

theorem uncompressed_power (h : w.Acts N M) (hn : Nonzero w) (r : w.Strip l B K)
    (s : A.Shifted K) (hg : ∀ j, ‖w.γ j‖ ≤ 1)
    (hK : 10 ≤ K) (hN : 2*N ≤ K) (hq : 2*q ≤ K) (hb : b ≤ K) :
    Entry M (K^9) :=
  (uncompressed h hn r s hg).weaken (compressed_bound hK hN hq hb)

end XXZ.Step70.Volume.Window.Arrangement

end

noncomputable section
open Matrix Finset Real
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift
variable {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}
    {n N q b p a : ℕ} {l B K : ℝ} {w : Window n q b p a} {A : w.Arrangement d}
    {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

/-! A polynomial bound for the three lower-triangular blocks, given
the lower bound on the diagonal phase derivatives. -/
omit [DecidableEq I] in
theorem triangular_power (A : w.Arrangement d) (hK : 10 ≤ K) (hq : 2*q ≤ K) :
    triBound d (Edge d) K⁻¹ (K^7) ≤ K^21 := by
  have hc := Fintype.card_congr A.rows
  have hd : (Fintype.card (Label d):ℝ) ≤ K :=
    le_trans (by exact_mod_cast (hc.trans (Fintype.card_fin (2*q))).le) hq
  simp only [Label,Index,Fintype.card_sum,Nat.cast_add] at hd
  have h₁ : 1 ≤ K := by linarith
  have h₀ : 0 ≤ K := by linarith
  have he : (Fintype.card (Edge d):ℝ) ≤ K := by
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I),Nat.cast_nonneg (α:=ℝ) (Fintype.card (Mark d))]
  have hi : (Fintype.card I:ℝ) ≤ K := by
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Edge d)),Nat.cast_nonneg (α:=ℝ) (Fintype.card (Mark d))]
  have he' : (Fintype.card (Edge d ⊕ I):ℝ) ≤ K := by
    rw [Fintype.card_sum,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Mark d))]
  have hm : (Fintype.card (Mark d):ℝ) ≤ K := by
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Edge d)),Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  let C := triCost (Edge d) I 1 K (K^7)
  have hC₀ : 0 ≤ C := by unfold C triCost;positivity
  have hC : C ≤ K^11 := by
    calc
      _ ≤ 1+K+K*(K*(K*K^7)*1) := by unfold C triCost;gcongr
      _ ≤ 3*K^10 := by
        linarith only [one_le_pow₀ (n:=10) h₁,le_self_pow₀ h₁ (show 10 ≠ 0 by decide)]
      _ ≤ _ := by rw [pow_succ K 10,mul_comm];gcongr;linarith
  rw [triBound,inv_inv]
  calc
    _ ≤ K^11+1+K*(K*(1*K^7)*K^11) := by
      change C+1+Fintype.card (Edge d ⊕ I)*(Fintype.card (Mark d)*(1*K^7)*C) ≤ _
      gcongr
    _ ≤ 3*K^20 := by
      linarith only [one_le_pow₀ (n:=20) h₁,pow_le_pow_right₀ h₁ (show 11 ≤ 20 by decide)]
    _ ≤ _ := by rw [pow_succ K 20,mul_comm];gcongr;linarith

end XXZ.Step70.Volume.Window.Arrangement
