import StringsIX.AcrossIXSide
import StringsIX.MuIXPhysical

/-! Arbitrary spatial translates of insertions at all temperatures,
including both free ends. See checks/StringsIX/MuIX.md. -/
noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

theorem Interval.side_gap (h : Interval b z Δ ε d C) (hx : |x| ≤ 1)
    (hB : 0 < B) (hU : ‖U k‖ ≤ B) (hn : 2*(k+1) ≤ n) (e : Bool) (j : ℕ) :
    let H := freeExponent (b+ε*x) z Δ
    ‖mean (H (n+1)) (side U k e j (n+1)) - mean (H n) (side U k e j n)‖ ≤
      B * bulkCost C d * Real.exp (-16*d*n) := by
  intro H
  have hd := h.pos
  have hc : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  let l := n-k-1
  let i := offset e j l
  let i' := offset e j (l+1)
  have hi : i ≤ l := offset_le ..
  have ho := h.inside hx false (k+1) (U k) (by omega) i (l-i) (n/8)
  rw [side_place (by omega : k < n+1) H,side_place (by omega : k < n) H,norm_sub_rev]
  have hn' : n+1-k-1 = l+1 := by dsimp [l]; omega
  rw [hn',show n-(offset e j (n-k-1)+k+1)=l-i by dsimp [l,i];omega]
  refine le_trans (b := C * ‖U k‖ * Real.exp (-(128*d)*↑(n/8))) ?_ ?_
  · have hx' : 2*(n/8) ≤ l/2 := by dsimp [l];omega
    have ht : n+1-(i'+k+1) = l+1-i' := by dsimp [l];omega
    change ‖window H false (U k) i (l-i) - window H false (U k) i' _‖ ≤ _
    rw [ht]
    rcases (show (i'=i+1 ∧ l/2 ≤ i) ∨ (i'=i ∧ l/2 ≤ l-i) from offset_step e j l) with he|he
    · rw [show l+1-i'=l-i by omega]
      exact ho.1 (by omega) _ (by omega)
    · rw [he.1]
      exact ho.2 (by omega) _ (by omega)
  · have hn' : (n:ℝ) ≤ 8*↑(n/8)+8 := by exact_mod_cast (show n ≤ 8*(n/8)+8 by omega)
    have hr : Real.exp (-(128*d)*↑(n/8)) ≤ Real.exp (128*d)*Real.exp (-16*d*n) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      nlinarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hU hc.le) hr
        (Real.exp_pos _).le (by positivity)).trans ?_
    unfold bulkCost Cluster.cost
    have hq : 1 ≤ Real.exp (64*d) := Real.one_le_exp_iff.mpr (by positivity)
    have ht := mul_le_mul_of_nonneg_left hq
      (by positivity : 0 ≤ C * B * (Real.exp (128*d) * Real.exp (-16*d*n)))
    linarith [show 0 ≤ C * B * (Real.exp (128*d) * Real.exp (-16*d*n)) by positivity]

#print axioms Interval.side_gap
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

theorem Fast.tail (h : Fast Z A d B) (hd : 0 < d) (ht : ‖t‖ ≤ 1/16)
    (hz : ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖) (ha : ratios Z A 0 t = 0) {m n : ℕ}
    (hm : m ≤ n) :
    dist (ratios Z A n t) (value Z A t) ≤ B * overhead d * Real.exp (-4*d)^m := by
  let q := Real.exp (-4*d)
  let x := B / Real.exp (-d)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < q := Real.exp_pos _
  have hx : 0 < x := div_pos h.pos (Real.exp_pos _)
  have hs (n : ℕ) : dist (ratios Z A n t) (ratios Z A (n+1) t) ≤ x * q^n := by
    rw [dist_comm,dist_eq_norm]
    exact ratio_bound (Real.exp_pos _) (hz _) (hz _) (h.spread hd ht n)
  have heq : B * overhead d = x/(1-q) := by unfold overhead x q; ring
  rw [heq]
  have hw := (h.point hd ht hz (by rw [ha,norm_zero];norm_num)).1
  refine (dist_le_of_le_geometric_of_tendsto q x hq hs hw n).trans ?_
  conv_rhs => rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hq.le hm) hx.le) (sub_nonneg.mpr hq.le)

theorem Fast.shared {A' : ℕ → ℂ → ℂ} (h : Fast Z A d B) (h' : Fast Z A' d B)
    (hd : 0 < d) (ht : ‖t‖ ≤ 1/16)
    (hz : ∀ n, Real.exp (-d)^n ≤ ‖Z n t‖)
    (ha : ratios Z A 0 t = 0) (ha' : ratios Z A' 0 t = 0)
    (he : ratios Z A m t = ratios Z A' m t) (hm : m ≤ n) (hj : j ≤ m) :
    dist (ratios Z A n t) (value Z A' t) ≤ (3 * (B * overhead d)) * Real.exp (-4*d)^j := by
  have h₁ := h.tail hd ht hz ha (hj.trans hm)
  have h₂ := h.tail hd ht hz ha hj
  have h₃ := h'.tail hd ht hz ha' hj
  rw [← he] at h₃
  have hv := dist_triangle_right (ratios Z A n t) (ratios Z A m t) (value Z A t)
  linarith [dist_triangle (ratios Z A n t) (ratios Z A m t) (value Z A' t)]

#print axioms Fast.tail
#print axioms Fast.shared
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

theorem Interval.side_num (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (e : Bool) (j k n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖numerator b z Δ ε (side U k e j) n w‖ ≤
    B*Real.exp (-δ*k)*Real.exp (d*n) := by
  let W := NormedSpace.exp ((ε*w) • Energy.bonds Δ n)
  have hs : ‖W‖ ≤ Real.exp (d*n) := by
    refine (exp_operator_bound _).trans ?_
    rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Real.exp_le_exp]
    refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg ε) hw) (bonds_norm Δ n)
      (norm_nonneg _) (abs_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h.scale (Nat.cast_nonneg _)
  rw [mul_comm (B * _)]
  exact (mean_le_freeNorm (free_self b z Δ n) (W * side U k e j n)).trans
    ((left_norm _ _ _ _).trans (mul_le_mul hs (side_return a hB k n e j)
      (Real.sqrt_nonneg _) (Real.exp_pos _).le))

theorem Interval.disk_side (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (e : Bool) (j k n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖delta (part b z Δ ε) (numerator b z Δ ε (side U k e j)) n w‖ ≤
      (2*B*Real.exp d) * Real.exp (-δ*k) * Real.exp (3*d*n) := by
  apply fast_disk h.pos le_rfl h.norm_part (h.side_num a hB e j k) _ n w hw
  exact le_of_eq (by ring)

theorem Interval.side_long (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (e : Bool) (j k n : ℕ) (hx : |x| ≤ 1) (hn : 2*(k+1) ≤ n) :
    ‖delta (part b z Δ ε) (numerator b z Δ ε (side U k e j)) n x‖ ≤
      spend B C d * Real.exp (-d*k) * Real.exp (-9*d*n) := by
  have hd := h.pos
  have ht : ‖(x:ℂ)‖ ≤ 1 := by simpa using hx
  rw [delta,num_real,num_real,mul_assoc,mul_assoc _ (part b z Δ ε n x),mul_comm (part b z Δ ε n x),
    ←sub_mul,norm_mul,norm_mul]
  have hc := h.side_gap hx hB (middle_bound a k) hn e j
  have hz := (h.both hB).2
  refine (mul_le_mul hc (mul_le_mul (h.norm_part (n+1) x ht)
    (h.norm_part n x ht) (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
      ((norm_nonneg _).trans hc)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hz (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hb : 0 < bulkCost C d := by unfold bulkCost Cluster.cost; positivity
  push_cast
  simp only [mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hb.le) hB.le
  rw [Real.exp_le_exp]
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem Interval.side_fast (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ) (e : Bool) (j k : ℕ) :
    Fast (part b z Δ ε) (numerator b z Δ ε (side U k e j)) d
      (spend B C d * Real.exp (-d*k)) := by
  have hd := h.pos
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
  have hc : 0 < bulkCost C d := by unfold bulkCost Cluster.cost; positivity
  have hA : 2*B*Real.exp d*Real.exp (12*d) ≤ spend B C d := by
    unfold spend
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le) (Real.exp_pos _).le
  refine ⟨by unfold spend; positivity,
    delta_diff (diff_num b z Δ ε 1) (diff_num b z Δ ε (side U k e j)),?_,?_⟩
  · intro n t ht
    refine (h.disk_side a hB e j k n t ht).trans ?_
    have hx : Real.exp (-δ*k) ≤ Real.exp (-d*k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h.both hB).1 hx
      (Real.exp_pos _).le (by unfold spend; positivity)) (Real.exp_pos _).le
  intro n x hx
  by_cases hk : 2*(k+1) ≤ n
  · exact h.side_long a hB e j k n hx hk
  exact (h.disk_side a hB e j k n x (by simpa using hx)).trans
    (small_span hd hδ (by positivity) hA (lt_of_not_ge hk))

#print axioms Interval.side_fast
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

theorem edge_powers (hp : 0 < q) (hq : q < 1) (l : ℕ) :
    ∑ i ∈ range l, q^min i (l-1-i) ≤ 2 * (1-q)⁻¹ := by
  have hb := (hasSum_geometric_of_lt_one hp.le hq).summable.sum_le_tsum (range l)
    (fun i _ => pow_nonneg hp.le i)
  rw [(hasSum_geometric_of_lt_one hp.le hq).tsum_eq] at hb
  refine le_trans (b:=∑ i ∈ range l, (q^i + q^(l-1-i))) ?_ ?_
  · apply sum_le_sum
    intro i _
    rcases min_choice i (l-1-i) with h|h
    · rw [h];exact le_add_of_nonneg_right (by positivity)
    · rw [h];exact le_add_of_nonneg_left (by positivity)
  rw [sum_add_distrib,sum_range_reflect (fun i => q^i)]
  exact (add_le_add hb hb).trans_eq (two_mul _).symm

theorem edge_average {F : ℕ → ℕ → ℂ} {w : ℂ}
    (hp : 0 < q) (hq : q < 1) (hB : 0 ≤ B) (k : ℕ)
    (hf : ∀ n i, i < n-k → dist (F n i) w ≤ 3*B*q^min i (n-k-1-i)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range (n-k), F n i)/(n:ℂ)) atTop (𝓝 w) := by
  let T := 3*B*(2*(1-q)⁻¹) + k*‖w‖
  have he (n : ℕ) (hn : k < n) :
      ‖(∑ i ∈ range (n-k), F n i)/(n:ℂ) - w‖ ≤ T/n := by
    have hz : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [div_sub' hz,norm_div,Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let x := ∑ i ∈ range (n-k), (F n i-w)
    have hx : ‖x‖ ≤ 3*B*(2*(1-q)⁻¹) := by
      refine (norm_sum_le _ _).trans ?_
      have hi := sum_le_sum (s:=range (n-k)) fun i h => hf n i (mem_range.mp h)
      simp only [dist_eq_norm,← Finset.mul_sum] at hi
      exact hi.trans (mul_le_mul_of_nonneg_left (edge_powers hp hq _) (by positivity))
    have hv : ‖(k:ℂ)*w‖ = k*‖w‖ := by rw [norm_mul,Complex.norm_natCast]
    refine le_trans (b:=‖x-(k:ℂ)*w‖) ?_ ((norm_sub_le _ _).trans (add_le_add hx hv.le))
    apply le_of_eq
    congr 1
    simp only [x,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn.le]
    ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_gt_atTop k).mono fun n hn => he n hn)
      ((tendsto_const_nhds (x:=T)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))))

#print axioms edge_powers
#print axioms edge_average
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

def readSite (U : (k : ℕ) → Physical (k+1)) (k i : ℕ) : ChainOp :=
  fun n => if h : i < n-k then translates false U n k ⟨i,h⟩ else 0

theorem side_at (hi : i < n-k) :
    ∃ e : Bool, let j := min i (n-k-1-i)
                j+(k+1)+j ≤ n ∧ side U k e j n = readSite U k i n := by
  obtain ⟨e,he⟩ : ∃ e, offset e (min i (n-k-1-i)) (n-k-1) = i := by
    by_cases h : 2*i ≤ n-k-1
    · exact ⟨true,by simp [offset];omega⟩
    · exact ⟨false,by simp [offset];omega⟩
  refine ⟨e, by omega, ?_⟩
  rw [readSite,dite_eq_left hi,side,dite_eq_left (show k < n by omega)]
  congr 2

def siteRead (b z Δ ε : ℝ) (U : (k : ℕ) → Physical (k+1)) (k i n : ℕ) (w : ℂ) :=
  ratios (part b z Δ ε) (numerator b z Δ ε (readSite U k i)) n (shift b ε w)

theorem Interval.read_bound (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    (hr : r ≤ 1/16) (hl : Lower b z Δ ε d r)
    (hi : i < n-k) {w : ℂ} (hw : w ∈ ball (b:ℂ) (ε*r)) :
    let H := spend B C d * overhead d * Real.exp (-d*k)
    ‖siteRead b z Δ ε U k i n w‖ ≤ H ∧
    dist (siteRead b z Δ ε U k i n w) (evalLimit b z Δ ε U k w) ≤
      (3*H) * Real.exp (-4*d) ^ (min i (n-k-1-i)) := by
  let j := min i (n-k-1-i)
  obtain ⟨e,hj,hs⟩ := side_at (U:=U) hi
  have hu := shift_ball h.small b r hw
  have hv := (mem_ball_zero_iff.mp hu).le.trans hr
  have ht := h.side_fast a hB hδ e j k
  have h₀ : ratios (part b z Δ ε) (numerator b z Δ ε (side U k e j)) 0
      (shift b ε w) = 0 := by simp [side,ratios,numerator,mean]
  have he : ratios (part b z Δ ε) (numerator b z Δ ε (side U k e j)) (j+(k+1)+j)
      (shift b ε w) = evalAt b z Δ ε U k (j+(k+1)+j) w := by
    unfold evalAt ratios numerator
    rw [side_center]
  have he' : siteRead b z Δ ε U k i n w =
      ratios (part b z Δ ε) (numerator b z Δ ε (side U k e j)) n (shift b ε w) := by
    unfold siteRead ratios numerator
    rw [show side U k e j n = _ from hs]
  dsimp only
  rw [he',mul_right_comm (spend ..)]
  exact ⟨ht.finite h.pos hv (hl _ hu) h₀ n,ht.shared (h.middle_fast a hB hδ k)
    h.pos hv (hl _ hu) h₀ (empty_mean ..) he hj (show j ≤ j+(k+1)+j by omega)⟩

#print axioms side_at
#print axioms Interval.read_bound
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

def spatial (b z Δ ε : ℝ) (U : (k : ℕ) → Physical (k+1)) (k n : ℕ) (w : ℂ) :=
    (∑ i ∈ range (n-k), siteRead b z Δ ε U k i n w)/(n:ℂ)

theorem Interval.spatial_diff (h : Interval b z Δ ε d C)
    (hl : Lower b z Δ ε d r) (k n : ℕ) :
    DifferentiableOn ℂ (spatial b z Δ ε U k n) (ball (b:ℂ) (ε*r)) := by
  refine DifferentiableOn.div_const (DifferentiableOn.fun_sum ?_) _
  intro i _
  have hn : DifferentiableOn ℂ
      (ratios (part b z Δ ε) (numerator b z Δ ε (readSite U k i)) n) (ball 0 r) :=
    fun t hw => ((diff_num b z Δ ε (readSite U k i) n t).div (diff_num b z Δ ε 1 n t)
      (norm_pos_iff.mp ((pow_pos (Real.exp_pos _) _).trans_le (hl _ hw n)))).differentiableWithinAt
  exact hn.comp (by unfold shift; fun_prop) (shift_ball h.small b r)

theorem Interval.spatial_limit (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    (hr : r ≤ 1/16) (hl : Lower b z Δ ε d r) (k : ℕ)
    {w : ℂ} (hw : w ∈ ball (b:ℂ) (ε*r)) :
    let K := spend B C d * overhead d * Real.exp (-d*k)
    (∀ n, ‖spatial b z Δ ε U k n w‖ ≤ K) ∧
    Tendsto (fun n => spatial b z Δ ε U k n w) atTop (𝓝 (evalLimit b z Δ ε U k w)) := by
  have hv := h.values a hB hδ hr hl
  let K := spend B C d * overhead d * Real.exp (-d*k)
  have hk : 0 ≤ K := (norm_nonneg _).trans ((hv k 0).2 w hw).1
  have hf (n i : ℕ) (hi : i < n-k) := h.read_bound a hB hδ hr hl hi hw
  refine ⟨?_,edge_average (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith [h.pos]))
    hk k (fun n i hi => (hf n i hi).2)⟩
  intro n
  rcases eq_zero_or_pos n with rfl|hn
  · simpa [spatial,K] using hk
  rw [spatial,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have he := sum_le_sum (s:=range (n-k)) fun i hi => (hf n i (mem_range.mp hi)).1
  refine he.trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n k)) hk

def density (b z Δ : ℝ) (U : (k : ℕ) → Physical (k+1)) (k n : ℕ) :=
    (∑ i ∈ range (n-k), mean (freeExponent b z Δ n) (readSite U k i n))/(n:ℂ)

theorem spatial_eval (h : 0 < ε) (u z Δ : ℝ) (k n : ℕ) :
    spatial b z Δ ε U k n u = density u z Δ U k n := by
  have he : b+ε*((u-b)/ε) = u := by rw [mul_div_cancel₀ _ h.ne'];ring
  unfold spatial density
  refine congrArg (· / (n:ℂ)) (sum_congr rfl fun i _ => ?_)
  rw [siteRead,shift,←Complex.ofReal_sub,←Complex.ofReal_div,ratios,num_real,he,
    mul_div_cancel_right₀]
  rw [part_real]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

#print axioms Interval.spatial_diff
#print axioms Interval.spatial_limit
#print axioms spatial_eval
end XXZ.StringsIX.TraceLimit
end

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}

variable {e : Bool} {i j l : ℕ}

theorem Interval.spatial_derivative (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t =>
        ∑ k ∈ range (l n), density t z Δ U k n) b)
      atTop (𝓝 (iteratedDeriv m (fun t =>
        ∑' k, bulkMean (freeExponent t z Δ) (translates false U) k) b)) := by
  obtain ⟨r,hr,hr',hZ⟩ := h.lower
  have hv := h.values a hB hδ hr' hZ
  let K (k : ℕ) := spend B C d * overhead d * Real.exp (-d*k)
  have hK : Summable K := (geoms h.pos (spend B C d * overhead d) 0).summable
  have h0 := mem_ball_self (x:=(b:ℂ)) (mul_pos h.small hr)
  have hk (k : ℕ) : 0 ≤ K k := (norm_nonneg _).trans ((hv k 0).2 b h0).1
  let F := fun k n => spatial b z Δ ε U k n
  obtain ⟨hd,ht⟩ := truncated (F:=F) (g:=evalLimit b z Δ ε U) isOpen_ball hl hK hk
    (fun k n => h.spatial_diff hZ k n)
    (fun k n w hw => (h.spatial_limit a hB hδ hr' hZ k hw).1 n)
    (fun k w hw => (h.spatial_limit a hB hδ hr' hZ k hw).2)
  refine jets isOpen_ball h0 ht hd ?_ ?_ m
  · intro n
    refine Eventually.of_forall fun u => sum_congr rfl fun k _ => ?_
    exact (spatial_eval h.small u z Δ k n).symm
  filter_upwards [(Complex.continuous_ofReal.tendsto b)
    (ball_mem_nhds (b:ℂ) (mul_pos h.small hr))] with u hu
  have hw := shift_ball h.small b r hu
  rw [mem_ball_zero_iff,shift,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.norm_real,
    Real.norm_eq_abs] at hw
  have hu' := h.inside (show |(u-b)/ε| ≤ 1 by linarith)
  rw [mul_div_cancel₀ _ h.small.ne',show b+(u-b)=u by ring] at hu'
  refine tsum_congr fun k => tendsto_nhds_unique (middle_tendsto hu'
    (by linarith [h.coeff]) (by have hd' := h.pos; positivity) k) ?_
  exact (((hv k 0).2 u hu).2).congr fun n => evaluation h.small u z Δ k n

theorem averaged_derivative
    (hr : LocalReturns (freeExponent b z Δ) U B δ)
    (hB : 0 < B) (hd : 0 < δ)
    (hc : BergamaschiChen (linkTemperature b z Δ))
    {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t =>
        ∑ k ∈ range (l n), density t z Δ U k n) b)
      atTop (𝓝 (iteratedDeriv m (fun t =>
        ∑' k, bulkMean (freeExponent t z Δ) (translates false U) k) b)) := by
  have hp := cutConstant_pos (16*Bond.size b z Δ)
  have ha := hr.translates (free_self b z Δ) hB.le hp (xxz_cut le_rfl) false
  obtain ⟨ε,d,C,h⟩ := links hc
  obtain ⟨η,a,hi,hs'⟩ := h.shrink hd
  exact hi.spatial_derivative ha (by positivity) hs' hl m

theorem spatial_mu {c : XXZ.StringsIX.Resonance.Model} (h : c.strip) (a : Bool)
    (hc : BergamaschiChen (linkTemperature b z Δ))
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t =>
        ∑ k ∈ range (l n), density t z Δ (c.localOps false a) k n) b)
      atTop (𝓝 (iteratedDeriv m (fun t => c.mu a t z Δ) b)) := by
  obtain ⟨T,γ,hT,hg,ha⟩ := uniform_returns h false a b z Δ
  unfold mu localSeries
  rw [translated_array]
  exact averaged_derivative ha.self_of_nhds hT hg hc hl m

#print axioms Interval.spatial_derivative
#print axioms averaged_derivative
#print axioms spatial_mu
end XXZ.StringsIX.TraceLimit
end

