import XXZ.Paper93BNorm
import XXZ.PhaseFourRayPhysical
/-! 93B, §8, leading coefficient at a reduced rational angle. Separate
the full primitive factor, not just a single complex zero. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Paper93B.Rational
open Step65 Step65.Ray Step70 Step70.Poles Arithmetic PhaseThreeCount
open Integrality
variable {n s p : ℕ}

/-- The denominator with the factor for the entire denominator s removed. -/
def remDen (n s : ℕ) :=
  ∏ d ∈ (Icc 2 n).erase s, Angle.psi d ^ kPole n d

theorem reconstruct (hs : s ∈ Icc 2 n) :
    holes n = Angle.psi s ^ kPole n s * remDen n s :=
  (mul_prod_erase _ (fun d => Angle.psi d ^ kPole n d) hs).symm

theorem rem_nonzero (n : ℕ) (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s) :
    (remDen n s).eval (Angle.node s p : ℂ) ≠ 0 := by
  rw [remDen, eval_prod]
  refine prod_ne_zero_iff.mpr ?_
  intro d hd
  rw [eval_pow]
  apply pow_ne_zero
  rw [Angle.psi, eval_prod]
  refine prod_ne_zero_iff.mpr ?_
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun e => (mem_erase.mp hd).1
    (Angle.unique (mem_Icc.mp (mem_erase.mp hd).2).1 hj hs hp
      (ofReal_injective e.symm)).1

theorem free (hn : 2 ≤ n) : holes n = remDen n 2 := by
  have hw : kPole n 2 = 0 := by simp [kPole,orderSum]
  rw [reconstruct (mem_Icc.mpr ⟨le_rfl,hn⟩),hw,pow_zero,one_mul]

theorem free_nonzero (hn : 2 ≤ n) : (holes n).eval 0 ≠ 0 := by
  rw [free hn]
  simpa [Angle.node] using rem_nonzero n (s := 2) (p := 1) le_rfl (by decide)

/-- K uses the scalar determined by the actual representative. -/
def leadingAt (n s p : ℕ) (u : ℂ) : ℂ :=
  (numerator n u).eval (Angle.node s p : ℂ) /
  (remDen n s).eval (Angle.node s p : ℂ)

theorem limit_leading {A B : ℂ[X]} (h : Represents n A B)
    (hs : s ∈ Icc 2 n) (hp : p ∈ Angle.numerators s) :
    Tendsto (fun z : ℂ => (Angle.psi s).eval z ^ kPole n s * (A.eval z / B.eval z))
      (𝓝[≠] (Angle.node s p:ℂ)) (𝓝 (leadingAt n s p (A.leadingCoeff/B.leadingCoeff))) := by
  let z₀ : ℂ := Angle.node s p
  let u := A.leadingCoeff/B.leadingCoeff
  have ht : ContinuousAt (fun z => (numerator n u).eval z / (remDen n s).eval z) z₀ :=
    ((numerator n u).continuous.continuousAt).div ((remDen n s).continuous.continuousAt)
      (rem_nonzero n (mem_Icc.mp hs).1 hp)
  refine ht.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [(eventually_eval_ne_zero_cofinite h.1).filter_mono (nhdsNE_le_cofinite z₀),
    ((remDen n s).continuous.continuousWithinAt.eventually_ne
      (rem_nonzero n (mem_Icc.mp hs).1 hp))] with z hb hr
  have e := congrArg (Polynomial.eval z) (norm_identity h).1
  simp only [reconstruct hs,eval_mul,eval_pow] at e
  rw [← mul_div_assoc, div_eq_div_iff hr hb]
  exact e.symm.trans (by ring)

theorem log_rem (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s) :
    Real.log ‖(remDen n s).eval (Angle.node s p:ℂ)‖ =
      ∑ q ∈ (idx n).filter (fun q => q.1 ≠ s), term n (Angle.node s p) q := by
  have hd (d) (hd : d ∈ (Icc 2 n).erase s) (j) (hj : j ∈ Angle.numerators d) :
      Angle.node s p - Angle.node d j ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_erase.mp hd).1
      (Angle.unique (mem_Icc.mp (mem_erase.mp hd).2).1 hj hs hp e.symm).1
  have hh := norm_ne_zero_iff.mpr (rem_nonzero n hs hp)
  rw [remDen,eval_prod,norm_prod] at hh
  have hset : (idx n).filter (fun q => q.1 ≠ s) =
      ((Icc 2 n).erase s).sigma Angle.numerators := by
    ext ⟨d,j⟩
    simp [idx,and_comm,and_assoc]
  rw [remDen,eval_prod,norm_prod,Real.log_prod (prod_ne_zero_iff.mp hh),hset,sum_sigma]
  refine sum_congr rfl fun d h => ?_
  rw [eval_pow,norm_pow,Real.log_pow,Angle.psi,eval_prod,norm_prod,Real.log_prod,mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    have he : (kPole n d:ℝ) = weight n d := by
      simpa [weight] using congrArg (Int.cast : ℤ → ℝ)
        (pole_cast (n:=n) (mem_Icc.mp (mem_erase.mp h).2).1)
    rw [eval_sub,eval_X,eval_C,←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,he]
    rfl
  intro j hj
  rw [eval_sub,eval_X,eval_C,←ofReal_sub]
  exact norm_ne_zero_iff.mpr (ofReal_ne_zero.mpr (hd d h j hj))

theorem rem_bound (hs : s ∈ Icc 2 n) (hp : p ∈ Angle.numerators s) :
    |Real.log ‖(remDen n s).eval (Angle.node s p:ℂ)‖ / Near.W n| ≤
    (5/2)*(Real.log 4+4*Real.log n)/Real.sqrt n := by
  have hn : 0 < n := by have := mem_Icc.mp hs; omega
  have hl := (mem_Icc.mp hs).1
  let x := Angle.node s p
  have hm : (⟨s,p⟩ : Poles.Index) ∈ Poles.close n x := by
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hs,hp⟩, ?_⟩
    change |x-x| < Poles.gap n
    rw [sub_self,abs_zero,Poles.gap]
    positivity
  have sub : (idx n).filter (fun q => q.1 ≠ s) ⊆ far n x := by
    intro q hq
    obtain ⟨hmq,hne⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨hmq, fun h => hne (congrArg Sigma.fst
      (card_le_one.mp (close_card n x) _ h _ hm))⟩
  rw [log_rem hl hp,abs_div,W_eq,abs_of_pos (by have := Nat.centralBinom_pos n; positivity :
    0 < (n.centralBinom:ℝ)*(n:ℝ)^2)]
  have hb : 0 < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlgn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  apply (div_le_iff₀ (by positivity)).mpr
  have hw : (∑ q ∈ (idx n).filter (fun q => q.1 ≠ s), weight n q.1)
      ≤ 5/2*(n:ℝ)*Real.sqrt n*n.centralBinom :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hi _ =>
      Poles.nonneg (Poles.mem hi).1)).trans (Poles.total hn)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ hq =>
    far_bound hn (Set.Ioo_subset_Icc_self (Angle.interior hl hp)) (sub hq)).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hw (by
    have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity)).trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem leading_log {u : ℂ} (hu : u ≠ 0) (n : ℕ)
    (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s) :
    leadingAt n s p u ≠ 0 ∧
    Real.log ‖leadingAt n s p u‖ =
      Real.log ‖u / (polyC (xxzPoly n)).leadingCoeff‖ +
      Real.log (Near.value n (Angle.node s p)) +
      (endpointPower n:ℝ) * Real.log |(Angle.node s p)^2-4| -
      Real.log ‖(remDen n s).eval (Angle.node s p:ℂ)‖ := by
  have hx := Angle.interior hs hp
  let x := Angle.node s p
  have ht : 0 < 4-x^2 := by
    have hi : (x+2)*(2-x) > 0 := mul_pos (by dsimp [x]; linarith [hx.1]) (by dsimp [x]; linarith [hx.2])
    linarith
  have ho : |x^2-4| ≠ 0 := abs_ne_zero.mpr (by linarith)
  have hc := norm_ne_zero_iff.mpr (div_ne_zero hu (lead n))
  have hv := (Near.value_pos n x).ne'
  have hd := norm_ne_zero_iff.mpr (rem_nonzero n hs hp)
  rw [← norm_ne_zero_iff,leadingAt,numerator,norm_div,eval_mul,eval_mul,eval_C,
    norm_mul,norm_mul,← Near.value_coe,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Near.value_pos n _),ends,eval_pow,eval_sub,eval_pow,eval_X,eval_ofNat,
    norm_pow,← ofReal_pow,← ofReal_ofNat,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht' := pow_ne_zero (endpointPower n).toNat ho
  exact ⟨div_ne_zero (mul_ne_zero (mul_ne_zero hc hv) ht') hd, by
    rw [Real.log_div (mul_ne_zero (mul_ne_zero hc hv) ht') hd,
      Real.log_mul (mul_ne_zero hc hv) ht', Real.log_mul hc hv, Real.log_pow,
      ← Int.cast_natCast, Int.toNat_of_nonneg (end_nonneg n)]⟩

def principalRatio (n s p : ℕ) : ℂ :=
  leadingAt n s p 1 / leadingAt n 2 1 1

theorem cancel_scale {u : ℂ} (hu : u ≠ 0) (n s p : ℕ) :
    leadingAt n s p u / leadingAt n 2 1 u = principalRatio n s p := by
  have e (m k : ℕ) : leadingAt n m k u = u * leadingAt n m k 1 := by
    simp only [leadingAt, numerator, eval_mul, eval_C]
    ring
  rw [e,e,mul_div_mul_left _ _ hu]
  rfl

theorem exact_log (hs : s ∈ Icc 2 n) (hp : p ∈ Angle.numerators s) :
    Near.W n * Gfinite n ((p:ℝ)/s) =
      Real.log ‖principalRatio n s p‖ +
      (endpointPower n:ℝ) * Real.log (4 / (4-(Angle.node s p)^2)) -
      Real.log ‖(holes n).eval 0‖ +
      Real.log ‖(remDen n s).eval (Angle.node s p:ℂ)‖ := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hs
  have hn : 2 ≤ n := hl.trans hh
  obtain ⟨ha,he⟩ := leading_log one_ne_zero n hl hp
  obtain ⟨hb,hf⟩ := leading_log one_ne_zero n (s:=2) (p:=1) le_rfl (by decide)
  have h0 : Angle.node 2 1 = 0 := by simp [Angle.node]
  rw [h0, ofReal_zero,←free hn] at hf
  norm_num only [zero_pow (by decide : 2 ≠ 0),zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)] at hf
  have e : 2*point ((p:ℝ)/s) = Angle.node s p := by
    rw [point, Angle.node,←mul_div_assoc, mul_comm Real.pi]
  have hx := Angle.interior hl hp
  have ht : 0 < 4 - (Angle.node s p)^2 := by
    nlinarith [mul_pos (show 0 < Angle.node s p + 2 by linarith [hx.1])
      (show 0 < 2 - Angle.node s p by linarith [hx.2])]
  rw [Gfinite,traceValue,mul_div_cancel₀ _ (Near.W_pos n hn).ne', e,
    Real.log_div (Near.value_pos n _).ne' (Near.value_pos n _).ne',
    principalRatio, norm_div,Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
    he,hf,abs_of_neg (by linarith : (Angle.node s p)^2-4 < 0),neg_sub,
    Real.log_div (by norm_num) ht.ne']
  ring

end XXZ.Paper93B.Rational

