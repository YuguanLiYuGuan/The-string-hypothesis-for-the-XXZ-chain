import XXZ.PhaseFourLineLimits
import XXZ.PhaseFourGAngleLineDifference
import XXZ.PhaseFourGAngleMarginal
import XXZ.PhaseFourFourierPhysical

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


open Fusion

def linear (u v : ℕ) (A B : ℝ) (k : ℝ → ℝ) (x : ℝ) :=
  (1/(v:ℝ) - 1/((u:ℝ)+v))*k (x-2*B) +
  (1/(u:ℝ) - 1/(v:ℝ))*k x + (1/((u:ℝ)+v) - 1/(u:ℝ))*k (x-2*A)

lemma linear_flip (u v : ℕ) (A B : ℝ) (k : ℝ → ℝ) :
    linear v u B A k = fun t => -linear u v A B k t := by
  funext t;rw [linear,linear,add_comm (v:ℝ)];ring

lemma combo_linear (u v : ℕ) (A B x : ℝ) (k : ℝ → ℝ) :
    combo (-(v:ℤ)) u (k (x-2*B)) (k x) (k (x-2*A)) = linear u v A B k x := by
  simp only [combo,bias,Int.cast_neg, Int.cast_natCast,Int.cast_zero,sub_neg_eq_add,
    sub_zero,linear,mul_inv_rev,div_eq_mul_inv]
  ring

lemma field_score (f : ℝ →ᵇ ℝ) {θ : CircleAngle} {a x : ℝ} {i : ℤ}
    (h : score a θ i = π*|x|) : F f 0 (θ+i • turn a)=potential f 0 x := by
  have he : offset (θ+i • turn a) = |x| := by
    rw [offset,show θ+i • turn a-↑π=θ-↑π+i • turn a by abel, ←score,h,mul_div_cancel_left₀ _ pi_ne_zero]
  rw [F,he]
  rcases le_total 0 x with hh|hh
  · rw [abs_of_nonneg hh]
  · rw [abs_of_nonpos hh,potential_even]

def atRow (a : ℝ) (p : Pair) (k : ℝ → ℝ) := linear p.u p.v (p.a a) (p.b a) k
def Seen (f : ℝ →ᵇ ℝ) (a : ℝ) (μ : FiniteMeasure Cylinder) (p : Pair) :=
  ∀ t, p.larger a < t → t < p.a a + p.b a →
    signal f μ a (turnOf t) = atRow a p (potential f 0) t ∧
    signal f μ a (turnOf (-t)) = -atRow a p (potential f 0) t

theorem observed {a : ℝ} {s : Samples} {μ : FiniteMeasure Cylinder}
    {f : ℝ →ᵇ ℝ} (hf : Integrable f) (hs : s.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 μ))
    (ha : a ∈ Ioo (0:ℝ) 1) (k : ℕ) : Seen f a μ (state a k) := by
  intro t ht ht'
  have ht0 : 0 < t := lt_trans ((state_active ha k).1.1.trans_le (le_max_left _ _)) ht
  constructor
  · obtain ⟨h₁,h₂,h₃,e₁,e₀,e₂⟩ := firstEdges_plus ha ht ht'
    -- Only the value on the right is written with an absolute value.
    have e : score a (turnOf t) 0 = π*|t| := by
      rw [abs_of_pos ht0]; exact e₀
    have h := field_score f e
    rw [zero_smul,add_zero] at h
    unfold turnOf at h ⊢
    rw [evaluate hf hs hu hr ⟨h₁,h₂,h₃⟩,pieceTest,h,field_score f e₁,field_score f e₂,combo_linear]
    rfl
  · obtain ⟨h₁,h₂,h₃,e₁,e₀,e₂⟩ := firstEdges_minus ha ht ht'
    have e : score a ((π-π*t:ℝ):CircleAngle) 0 = π*|t| := by rw [abs_of_pos ht0]; exact e₀
    have h := field_score f e
    rw [zero_smul,add_zero] at h
    rw [show turnOf (-t)=((π-π*t:ℝ):CircleAngle) by rw [turnOf,mul_neg,sub_eq_add_neg],
      evaluate hf hs hu hr ⟨h₁,h₂,h₃⟩,pieceTest,h,field_score f e₁,field_score f e₂,
      combo_linear,linear_flip]
    rfl

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable (f : ℝ →ᵇ ℝ) {A B t : ℝ} {u v : ℕ}

lemma conv_neg (A : ℝ) : conv f 0 (-A) = -conv f 0 A := by
  simp only [conv,densityKernel_neg,neg_mul,integral_neg]

lemma eval_row (u v : ℕ) (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) A) :
    (∫ x, stringDensity u v A B x*f x) =
      2 * (v:ℝ) / ((u:ℝ)+v) * (conv f 0 A / u - conv f 0 (A-2*B) / ((u:ℝ)+2*v)) := by
  have ha : |A| < 1 := by rw [abs_of_pos hA.1]; exact hA.2
  have hb : |A-2*B| < 1 := abs_lt.mpr
    ⟨by linarith [hB.2,hA.2],by linarith [hB.1,hA.2]⟩
  have h (t : ℝ) (ht : |t| < 1) : Integrable (fun x => densityKernel t x*f x) := by
    simpa using conv_int f 0 ht
  simp only [stringDensity,mul_assoc _ _ (f _),sub_mul,div_mul_eq_mul_div _ _ (f _),conv,add_zero]
  rw [integral_const_mul,integral_sub ((h _ ha).div_const _) ((h _ hb).div_const _),
    integral_div,integral_div]

lemma derivative_linear (u v : ℕ) (ht : |t| < 1) (htA : |t-2*A| < 1) (htB : |t-2*B| < 1) :
    HasDerivAt (linear u v A B (potential f 0)) (π^2*linear u v A B (conv f 0) t) t := by
  have hc (b : ℝ) (hb : |t-b| < 1) :
      HasDerivAt (fun x => potential f 0 (x-b)) (π^2*conv f 0 (t-b)) t := by
    simpa only [Function.comp_def,mul_one] using
      (potential_deriv f 0 hb).comp t ((hasDerivAt_id' t).sub_const b)
  have h := (((hc _ htB).const_mul (1/(v:ℝ) - 1/((u:ℝ)+v))).add
    ((potential_deriv f 0 ht).const_mul (1/(u:ℝ) - 1/(v:ℝ)))).add
      ((hc _ htA).const_mul (1/((u:ℝ)+v) - 1/(u:ℝ)))
  convert h using 1
  · rfl
  · unfold linear; ring

lemma plus_change (hu : 0 < u) (hv : 0 < v) (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) A) :
    linear u v A B (conv f 0) A - linear (u+v) v (A-B) B (conv f 0) A =
      ∫ x, stringDensity u v A B x*f x := by
  rw [linear,linear,show A-2*A= -A by ring,show A-2*(A-B)= -(A-2*B) by ring,
    conv_neg,conv_neg,eval_row _ _ _ hA hB, Nat.cast_add,
    show (u:ℝ)+v+v=u+2*v by ring]
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  field_simp
  ring

lemma minus_change (hu : 0 < u) (hv : 0 < v) (hB : B ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) B) :
    linear u v A B (conv f 0) B - linear u (v+u) A (B-A) (conv f 0) B =
      -(∫ x, stringDensity v u B A x*f x) := by
  rw [←plus_change f hv hu hB hA,linear_flip v u B A,linear_flip (v+u) u (B-A) A]
  ring

lemma advance_change (p : Pair) {a : ℝ} (ha : p.Active a) (hi : Irrational a) :
    atRow a p (conv f 0) (p.larger a) - atRow a (p.advance a) (conv f 0) (p.larger a) =
      (if p.b a < p.a a then 1 else -1)*(∫ x, p.rowDensity a x*f x) := by
  rcases lt_or_gt_of_ne (p.no_tie hi) with h|h
  · simp only [Pair.rowDensity,Pair.larger,max_eq_right h.le,atRow,Pair.advance,
      ite_eq_right (not_lt.mpr h.le),ite_eq_left h,Pair.a_right, Pair.b_right,
      neg_one_mul]
    exact minus_change f p.hu p.hv ha.2 ⟨ha.1.1,h⟩
  · simp only [Pair.rowDensity,Pair.larger,max_eq_left h.le,atRow,Pair.advance,
      ite_eq_left h,Pair.a_left, Pair.b_left,one_mul]
    exact plus_change f p.hu p.hv ha.1 ⟨ha.2.1,h⟩

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable {μ : FiniteMeasure Cylinder} {a t : ℝ} {f : ℝ →ᵇ ℝ}

private lemma sided {U : Set ℝ} [NeBot (𝓝[U] t)] {g z : ℝ → ℝ} {d : ℝ}
    (hg : Continuous g) (hz : HasDerivAt z d t) (h : g =ᶠ[𝓝[U] t] z) :
    HasDerivWithinAt g d U t := by
  have he := tendsto_nhds_unique ((hg.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s:=U) (a:=t))) ((hz.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' h.symm)
  exact hz.hasDerivWithinAt.congr_of_eventuallyEq h he

def traceDiff (f : ℝ →ᵇ ℝ) (μ : FiniteMeasure Cylinder) (a : ℝ) (θ : CircleAngle) :=
  testMass f μ (θ+half a)-testMass f μ (θ-half a)

lemma read_plus {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ u, g u = signal f μ a (turnOf u))
    (h : Tendsto (fun x => (g (t+x)+g (t-x)-2*g t)/x) (𝓝[>] (0:ℝ)) (𝓝 (π^2*c))) :
    traceDiff f μ a (turnOf t) = c := by
  apply mul_left_cancel₀ (pow_ne_zero 2 pi_ne_zero)
  apply tendsto_nhds_unique (signal_jump f μ a (turnOf t))
  apply h.congr'
  filter_upwards with x
  simp only [diff,hg,show ∀ h : ℝ, turnOf (t-h)=turnOf t-half h by intro h; rw [sub_eq_add_neg,turn_half,half_neg,sub_eq_add_neg],turn_half]

lemma read_minus {g : ℝ → ℝ} {c : ℝ}
    (hg : ∀ u, g u = signal f μ a (turnOf (-u)))
    (h : Tendsto (fun x => (g (t+x)+g (t-x)-2*g t)/x) (𝓝[>] (0:ℝ)) (𝓝 (π^2*c))) :
    traceDiff f μ a (turnOf (-t)) = c := by
  apply mul_left_cancel₀ (pow_ne_zero 2 pi_ne_zero)
  apply tendsto_nhds_unique (signal_jump f μ a (turnOf (-t)))
  apply h.congr'
  filter_upwards with x
  simp only [diff,hg,show -(t-x)= -t+x by ring,show -(t+x)= -t+ -x by ring,
    turn_half,half_neg,sub_eq_add_neg _ (half x)]
  ring

lemma row_deriv (f : ℝ →ᵇ ℝ) (p : Pair) (hp : p.Active a)
    (ht : t ∈ Ioo (0:ℝ) 1) (hlt : p.larger a ≤ t) :
    HasDerivAt (atRow a p (potential f 0)) (π^2*atRow a p (conv f 0) t) t := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlt
  exact derivative_linear f _ _ (abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩)
    (abs_lt.mpr ⟨by linarith [ht.2],by linarith [ht.2,hp.1.1]⟩)
    (abs_lt.mpr ⟨by linarith [ht.2],by linarith [ht.2,hp.2.1]⟩)

lemma slope_change {p q : Pair} (hp : p.Active a) (hq : q.Active a)
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : p.larger a ≤ t) (hl : q.larger a ≤ t)
    (hs : Seen f a μ p) (hs' : Seen f a μ q)
    (hR : t < p.a a + p.b a) (hL : q.larger a < t) (hL' : t ≤ q.a a + q.b a) :
    let D := atRow a p (conv f 0) t-atRow a q (conv f 0) t
    traceDiff f μ a (turnOf t) = D ∧ traceDiff f μ a (turnOf (-t)) = -D := by
  have e₁ : ∀ᶠ u in 𝓝[>] t,
      signal f μ a (turnOf u) = atRow a p (potential f 0) u ∧
      signal f μ a (turnOf (-u)) = -atRow a p (potential f 0) u := by
    filter_upwards [Ioo_mem_nhdsGT hR] with u hu
    exact hs u (hr.trans_lt hu.1) hu.2
  have e₂ : ∀ᶠ u in 𝓝[<] t,
      signal f μ a (turnOf u) = atRow a q (potential f 0) u ∧
      signal f μ a (turnOf (-u)) = -atRow a q (potential f 0) u := by
    filter_upwards [Ioo_mem_nhdsLT hL] with u hu
    exact hs' u hu.1 (hu.2.trans_le hL')
  have hc := signal_cont (μ:=μ) f a
  have ht₁ := hc.comp (show Continuous turnOf by unfold turnOf;fun_prop)
  have ht₂ := ht₁.comp continuous_neg
  have h₁ := row_deriv f p hp ht hr
  have h₂ := row_deriv f q hq ht hl
  constructor
  · apply read_plus (g:=signal f μ a ∘ turnOf) (fun _ => rfl)
    rw [mul_sub]
    exact jump_of_onesided (sided ht₁ h₂ (e₂.mono fun _ h => h.1))
      (sided ht₁ h₁ (e₁.mono fun _ h => h.1))
  · apply read_minus (g:=(signal f μ a ∘ turnOf) ∘ Neg.neg) (fun _ => rfl)
    rw [mul_neg,mul_sub,neg_sub]
    have hv := jump_of_onesided (sided ht₂ h₂.neg (e₂.mono fun _ h => h.2))
      (sided ht₂ h₁.neg (e₁.mono fun _ h => h.2))
    simpa only [neg_sub_neg] using hv

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable {μ : FiniteMeasure Cylinder} {a t : ℝ} {f : ℝ →ᵇ ℝ}

lemma neg_turn (t : ℝ) : -turnOf t = turnOf (-t) := by
  rw [neg_eq_iff_add_eq_zero,turnOf,turnOf,←AddCircle.coe_add,
    show π+π*t+(π+π*(-t))=2*π by ring,AddCircle.coe_period]

lemma row_gap (p : Pair) (ha : p.Active a) : p.larger a < p.a a + p.b a :=
  max_lt (lt_add_of_pos_right _ ha.2.1) (lt_add_of_pos_left _ ha.1.1)

lemma row_split (p : Pair) (hi : Irrational a) :
    p.larger a=(p.advance a).a a+(p.advance a).b a := by
  rcases lt_or_gt_of_ne (p.no_tie hi) with h|h
  · simp only [Pair.advance,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,Pair.a_right,
      Pair.b_right,Pair.larger,max_eq_right h.le]
    ring
  · simp only [Pair.advance,ite_eq_left h,Pair.a_left,Pair.b_left,Pair.larger,max_eq_left h.le]
    ring

lemma row_jump (p : Pair) (ha : p.Active a) (hi : Irrational a)
    (hs : Seen f a μ p) (hs' : Seen f a μ (p.advance a)) :
    let z := (p.endEdge a : CircleAngle)
    let I := ∫ x, p.rowDensity a x*f x
    traceDiff f μ a z = -I ∧ traceDiff f μ a (-z) = I := by
  have ht : p.larger a ∈ Ioo (0:ℝ) 1 :=
    ⟨ha.1.1.trans_le (le_max_left _ _),max_lt ha.1.2 ha.2.2⟩
  have h := slope_change ha (p.advance_active ha) ht le_rfl
    (Pair.larger_advance ha hi).le hs hs' (row_gap p ha) (Pair.larger_advance ha hi)
      (row_split p hi).le
  dsimp only at h ⊢
  rw [advance_change _ _ ha hi] at h
  rcases lt_or_gt_of_ne (p.no_tie hi) with he|he
  · have e : (p.endEdge a : CircleAngle)=turnOf (p.larger a) := by
      rw [Pair.endEdge,Pair.phase_right _ he,turnOf,Pair.larger,max_eq_right he.le]
    rw [e,neg_turn]
    simpa only [ite_eq_right (not_lt.mpr he.le),neg_one_mul,neg_neg] using h
  · have e : (p.endEdge a : CircleAngle)=turnOf (-(p.larger a)) := by
      rw [Pair.endEdge,Pair.phase_left _ he,turnOf,Pair.larger,max_eq_left he.le,
        mul_neg,sub_eq_add_neg]
    rw [e,neg_turn,neg_neg]
    simpa only [ite_eq_left he,one_mul] using And.symm h

lemma inner_flat (p : Pair) (ha : p.Active a) (hs : Seen f a μ p)
    (ht : t ∈ Ioo (0:ℝ) 1) (hl : p.larger a < t) (hr : t < p.a a+p.b a) :
    traceDiff f μ a (turnOf t)=0 ∧ traceDiff f μ a (turnOf (-t))=0 := by
  simpa using slope_change ha ha ht hl.le hl.le hs hs hr hl hr.le

def Regular (θ : CircleAngle) : Prop := θ ≠ 0 ∧ θ ≠ (π:CircleAngle)

lemma flat {θ : CircleAngle} (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hs : ∀ j, Seen f a μ (state a j)) (hθ : Regular θ)
    (hn : ∀ j, lineEdge a j ≠ θ ∧ -lineEdge a j ≠ θ) :
    traceDiff f μ a θ=0 := by
  obtain ⟨x,hx,rfl⟩ := turn_repr θ
  have ht : |x| ∈ Ioo (0:ℝ) 1 := by
    refine ⟨abs_pos.mpr fun he => ?_,hx.lt_of_ne fun he => ?_⟩
    · exact hθ.2 (by simp [he,turnOf])
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h|h
    · exact hθ.1 (by rw [h,turn_end])
    · exact hθ.1 (by rw [h,turn_neg_end])
  rcases larger_partition ha hi ht with ⟨j,hj⟩|⟨j,hj,hj'⟩
  · have h := (state a j).endEdge_dist (state_active ha j) hi
    rw [←hj,show π*|x|=|π*x| by rw [abs_mul,abs_of_pos pi_pos]] at h
    rcases abs_eq_abs.mp h with he|he
    · exact (hn j).1 (by rw [lineEdge,turnOf,sub_eq_iff_eq_add'.mp he]) |>.elim
    · apply ((hn j).2 ?_).elim
      rw [show lineEdge a j=turnOf (-x) by rw [lineEdge,turnOf,mul_neg,sub_eq_iff_eq_add'.mp he],neg_turn,neg_neg]
  · have h := inner_flat _ (state_active ha j) (hs j) ht hj hj'
    rcases le_total 0 x with e|e
    · simpa only [abs_of_nonneg e] using h.1
    · simpa only [abs_of_nonpos e,neg_neg] using h.2

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable {μ ν : FiniteMeasure Cylinder} {a : ℝ} {f : ℝ →ᵇ ℝ}

lemma row_back (p : Pair) (a : ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (θ : CircleAngle) (hn : (p.endEdge a:CircleAngle) ≠ θ) :
    p.rowMeasure a (lineSubset S (θ + half a)) =
      p.rowMeasure a (lineSubset S (θ - half a)) +
        if -(p.endEdge a:CircleAngle) = θ then p.densityMeasure a S else 0 := by
  classical
  let g : ℕ → ℝ≥0∞ := fun i => if p.edge a i = θ then p.densityMeasure a S else 0
  have hzero : g 0 = if -(p.endEdge a:CircleAngle) = θ then p.densityMeasure a S else 0 := by
    simp only [g,p.edge_zero]
  have hend : g (p.rowLength a)=0 := by simp [g,p.edge_last,hn]
  rw [p.rowMeasure_line a S hS,p.rowMeasure_line a S hS,← hzero]
  simp only [half,eq_sub_iff_add_eq,← sub_eq_iff_eq_add,p.angle_plus,p.angle_minus]
  change (∑ i ∈ Finset.range (p.rowLength a), g i) =
    (∑ i ∈ Finset.range (p.rowLength a), g (i+1)) + g 0
  rw [← Finset.sum_range_succ',Finset.sum_range_succ,hend,add_zero]

lemma candidate_neg_add (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (j : ℕ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    candidate a (line S (-lineEdge a j+half a)) =
      candidate a (line S (-lineEdge a j-half a)) + (state a j).densityMeasure a S := by
  classical
  let g (k : ℕ) := if -lineEdge a k = -lineEdge a j then (state a k).densityMeasure a S else 0
  have hg : ∑' k, g k = (state a j).densityMeasure a S := by
    rw [tsum_eq_single j (fun k h => ite_eq_right (fun he =>
      h (lineEdge_injective ha hi (neg_injective he))))]
    simp
  rw [candidate,Measure.sum_apply _ (show MeasurableSet (line S _) from lineSubset_measurable hS _),
    Measure.sum_apply _ (show MeasurableSet (line S _) from lineSubset_measurable hS _),← hg,← tsum_add]
  exact tsum_congr (fun k => row_back _ _ _ hS _ (lineEdge_ne_neg ha hi k j))

theorem test_eq_add {A B : CircleAngle} {p : Pair} (hp : p.Active a)
    (he : ∀ S : Set ℝ, MeasurableSet S → (ν:Measure Cylinder) (line S A)=
      (ν:Measure Cylinder) (line S B)+p.densityMeasure a S) :
    testMass f ν A=testMass f ν B + ∫ x, p.rowDensity a x*f x := by
  have hv : (projection ν A:Measure ℝ) = (projection ν B:Measure ℝ) + p.densityMeasure a := by
    ext1 S hS
    rw [_root_.add_apply, projection_apply A ν hS, projection_apply B ν hS, he S hS]
  have hf : IsFiniteMeasure (p.densityMeasure a) := by
    refine ⟨lt_of_le_of_lt (b:=(projection ν A:Measure ℝ) univ) ?_ (measure_lt_top _ _)⟩
    rw [hv,_root_.add_apply]
    exact le_add_self
  rw [testMass,testMass,hv,integral_add_measure (f.integrable _) (f.integrable _),Pair.densityMeasure,
    integral_withDensity_eq_integral_toReal_smul (p.rowDensity_measurable a).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal ((p.row_data hp).2.1 _),smul_eq_mul]

theorem candidate_tests (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hv : (ν:Measure Cylinder)=candidate a) (j : ℕ) :
    let z := lineEdge a j
    let I := ∫ x, (state a j).rowDensity a x*f x
    traceDiff f ν a z = -I ∧ traceDiff f ν a (-z) = I := by
  dsimp only [traceDiff]
  have he : testMass f ν (lineEdge a j-half a)=testMass f ν (lineEdge a j+half a)+
      ∫ x, (state a j).rowDensity a x*f x :=
    test_eq_add (state_active ha j) fun S hS => by rw [hv];exact candidate_line_add ha hi j hS
  have hg : testMass f ν (-lineEdge a j+half a)=testMass f ν (-lineEdge a j-half a)+
      ∫ x, (state a j).rowDensity a x*f x :=
    test_eq_add (state_active ha j) fun S hS => by rw [hv];exact candidate_neg_add ha hi j hS
  rw [he,hg]
  constructor <;> ring

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable {μ ν : FiniteMeasure Cylinder} {a : ℝ} {f : ℝ →ᵇ ℝ} {θ : CircleAngle}

theorem candidate_flat (hv : (ν:Measure Cylinder)=candidate a)
    (hn : ∀ j, lineEdge a j ≠ θ ∧ -lineEdge a j ≠ θ) :
    traceDiff f ν a θ=0 := by
  have he (S : Set ℝ) (hS : MeasurableSet S) :
      (ν:Measure Cylinder) (line S (θ-half a))=(ν:Measure Cylinder) (line S (θ+half a)) := by
    rw [hv,candidate,Measure.sum_apply _ (show MeasurableSet (line S _) from lineSubset_measurable hS _),
      Measure.sum_apply _ (show MeasurableSet (line S _) from lineSubset_measurable hS _)]
    refine tsum_congr fun j => ?_
    have h := Pair.rowMeasure_lines _ _ _ hS θ (hn j).2
    rw [ite_eq_right (show ((state a j).endEdge a : CircleAngle) ≠ θ from (hn j).1),add_zero] at h
    exact h
  have hp : (projection ν (θ-half a):Measure ℝ) = (projection ν (θ+half a):Measure ℝ) := by
    ext1 S hS
    rw [projection_apply _ _ hS,projection_apply _ _ hS,he S hS]
  rw [traceDiff,testMass,testMass,hp,sub_self]

theorem regular_identity {s : Samples} (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hv : (ν:Measure Cylinder)=candidate a) (hf : Integrable f) (hs : s.obeys a)
    (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 μ)) (hθ : Regular θ) :
    traceDiff f μ a θ = traceDiff f ν a θ := by
  have h := observed hf hs hu hr ha
  by_cases hh : ∀ j, lineEdge a j ≠ θ ∧ -lineEdge a j ≠ θ
  · exact (flat ha hi h hθ hh).trans (candidate_flat hv hh).symm
  push Not at hh
  obtain ⟨j,hj⟩ := hh
  have h₁ := row_jump _ (state_active ha j) hi (h j) (h (j+1))
  have h₂ := candidate_tests (f:=f) ha hi hv j
  by_cases he : lineEdge a j = θ
  · rw [← he]; exact h₁.1.trans h₂.1.symm
  rw [← hj he]
  exact h₁.2.trans h₂.2.symm

lemma mass_to_zero (f : ℝ →ᵇ ℝ) (μ : FiniteMeasure Cylinder)
    {c : ℕ → CircleAngle} (hc : Function.Injective c) :
    Tendsto (fun n => testMass f μ (c n)) atTop (𝓝 0) := by
  let d n := line univ (c n)
  have hm (i : ℕ) : MeasurableSet (d i) := lineSubset_measurable MeasurableSet.univ _
  have hd : Pairwise (Function.onFun Disjoint d) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (hc ?_)
    exact (mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hy.2)
  have h := (summable_measure_toReal (μ:=(μ:Measure Cylinder)) hm hd).tendsto_atTop_zero
  apply squeeze_zero_norm' _ (by simpa using h.mul_const ‖f‖ :
    Tendsto (fun n => (μ:Measure Cylinder).real (d n)*‖f‖) atTop (𝓝 0))
  filter_upwards with n
  have hh := norm_integral_le_of_norm_le
    (f:=fun y => f y) (integrable_const (μ:=(projection μ (c n):Measure ℝ)) ‖f‖)
    (Eventually.of_forall f.norm_coe_le_norm)
  rw [integral_const,smul_eq_mul,measureReal_def,projection_apply _ _ MeasurableSet.univ] at hh
  exact hh

lemma irregular {z : CircleAngle} (hz : ¬Regular z) : z+z=0 := by
  by_cases h : z=0
  · simp [h]
  have h₁ : z=(π:CircleAngle) := by_contra fun h' => hz ⟨h,h'⟩
  rw [h₁,←AddCircle.coe_add,←two_mul,AddCircle.coe_period]

lemma good_ray (hi : Irrational a) (z : CircleAngle) :
    (∀ n : ℕ, Regular (z+n • stepRotation a + half a)) ∨
    ∀ n : ℕ, Regular (z-n • stepRotation a - half a) := by
  by_contra! h
  obtain ⟨⟨m,hm⟩,n,hn⟩ := h
  have he := (irregular hm).trans (irregular hn).symm
  have hs : stepRotation a = half a + half a := by
    rw [stepRotation,half,←AddCircle.coe_add,show 2*π*a=π*a+π*a by ring]
  have hzero : (m+m+(n+n)+2) • stepRotation a = (0:ℕ) • stepRotation a := by
    simp only [add_smul,two_smul,zero_smul]
    generalize h₁ : m • stepRotation a = u at he ⊢
    generalize h₂ : n • stepRotation a = v at he ⊢
    rw [hs]
    convert sub_eq_zero.mpr he using 1
    abel
  exact (by omega : m+m+(n+n)+2 ≠ 0) (injective_orbit hi hzero)

end XXZ.Step70.Angular
end

/-! Integrating the slope jump on a single angular line. -/
noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angular
open Angles Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 450000


variable {μ ν : FiniteMeasure Cylinder} {a : ℝ} {s : Samples} {f : ℝ →ᵇ ℝ}

lemma orbit_eq (hi : Irrational a)
    (he : ∀ θ, Regular θ → traceDiff f μ a θ = traceDiff f ν a θ) (z : CircleAngle) :
    testMass f μ z = testMass f ν z := by
  let Δ (θ : CircleAngle) := testMass f μ θ-testMass f ν θ
  have h (θ : CircleAngle) (hθ : Regular θ) : Δ (θ+half a)=Δ (θ-half a) := by
    unfold Δ
    have hh := he θ hθ
    unfold traceDiff at hh
    linarith
  have hs : stepRotation a=half a+half a := by
    rw [stepRotation,half,←AddCircle.coe_add,show 2*π*a=π*a+π*a by ring]
  suffices ∃ c : ℕ → CircleAngle, Function.Injective c ∧ ∀ n, Δ (c n)=Δ z by
    obtain ⟨c,hc,hh⟩ := this
    have hv := (mass_to_zero f μ hc).sub (mass_to_zero f ν hc)
    rw [sub_zero] at hv
    have hg : Tendsto (fun n => Δ (c n)) atTop (𝓝 (Δ z)) :=
      tendsto_const_nhds.congr (fun n => (hh n).symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hg hv)
  rcases good_ray hi z with hr|hr
  · refine ⟨fun n => z+n • stepRotation a, fun _ _ h => injective_orbit hi (add_left_cancel h),?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := h _ (hr n)
      rw [add_sub_cancel_right,add_assoc _ (half a),←hs] at hh
      dsimp only at ih ⊢
      rw [succ_nsmul,←add_assoc,hh,ih]
  · refine ⟨fun n => z-n • stepRotation a, fun _ _ h => injective_orbit hi (sub_right_inj.mp h),?_⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := h _ (hr n)
      rw [sub_add_cancel,sub_sub,←hs] at hh
      dsimp only at ih ⊢
      rw [succ_nsmul,←sub_sub,←hh,ih]

def damp (f : ℝ →ᵇ ℝ) (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => exp (-|x|/(n+1))*f x)
    (by fun_prop) ‖f‖ (fun x => by
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity)))).trans
          (f.norm_coe_le_norm x))

lemma damp_integrable (n : ℕ) : Integrable (damp f n) := by
  have hh := expAbs_integrable (b:=((n:ℝ)+1)⁻¹) (by positivity)
  apply (hh.mul_const ‖f‖).mono' (damp _ _).continuous.aestronglyMeasurable
  filter_upwards with x
  change ‖exp (-|x|/(n+1))*f x‖ ≤ exp (-((n:ℝ)+1)⁻¹*|x|)*‖f‖
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,div_eq_mul_inv,neg_mul,neg_mul,
    mul_comm |x|]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (exp_pos _).le

lemma damp_limit (f : ℝ →ᵇ ℝ) (ρ : FiniteMeasure ℝ) :
    Tendsto (fun n => ∫ y, damp f n y ∂(ρ:Measure ℝ)) atTop
      (𝓝 (∫ y, f y ∂(ρ:Measure ℝ))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (damp _ _).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n;filter_upwards with x
    exact ((damp f n).norm_coe_le_norm x).trans
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _)
  filter_upwards with x
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:= -|x|)).div_atTop ht
  change Tendsto (fun n : ℕ => exp (-|x|/(n+1))*f x) atTop (𝓝 (f x))
  simpa only [Function.comp_def,exp_zero,one_mul] using (Real.continuous_exp.continuousAt.tendsto.comp h).mul_const (f x)

theorem identify_limit (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hs : s.obeys a) (hu : Tendsto s.u atTop (𝓝 a)) (hr : Tendsto s.roots atTop (𝓝 μ))
    (hm : (μ:Measure Cylinder) univ ≤ 2) : (μ:Measure Cylinder)=candidate a := by
  let ν : FiniteMeasure Cylinder := ⟨candidate a,candidate_finite ha hi⟩
  have hp (z) : projection μ z = projection ν z := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have h (n) := orbit_eq (f:=damp f n) (ν:=ν) hi
      (fun _ => regular_identity ha hi rfl (damp_integrable n) hs hu hr) z
    exact tendsto_nhds_unique ((damp_limit f (projection μ z)).congr h)
      (damp_limit f (projection ν z))
  have hev (S : Set ℝ) (hS : MeasurableSet S) (c : CircleAngle) :
      (μ:Measure Cylinder) (line S c) = candidate a (line S c) := by
    change _ = (ν:Measure Cylinder) _
    rw [←projection_apply _ _ hS,←projection_apply _ _ hS,hp c]
  apply candidate_unique ha hi hm
  intro S hS θ
  simp only [measureReal_def,hev S hS,sub_self]

end XXZ.Step70.Angular
end

/-! No auxiliary rational approximating sequence is needed for this
part of the argument. Use the angular jump calculation on an arbitrary
limit of the actual empirical measures. -/
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
namespace XXZ.Step70.Angular
open Angles Harmonic

lemma make_reference {a : ℝ} {s : Samples} (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hc : s.Controlled) (h2 : ∀ᶠ i in atTop, (s.roots i).mass=2)
    (hs : s.obeys a) (hu : Tendsto s.u atTop (𝓝 a)) : Samples.Reference a := by
  obtain ⟨μ,hμ,φ,hφ,hg⟩ := hc.subseq h2 id tendsto_id
  let r : Samples := ⟨s.P ∘ φ,s.n ∘ φ,s.u ∘ φ,fun _ => s.monic _,fun _ => s.bound _⟩
  have hr : r.obeys a := by
    filter_upwards [hs] with x hx
    intro f hf
    obtain ⟨l,hl,hL⟩ := hx (φ ∘ f) (hφ.comp hf)
    exact ⟨l,hl,hL.mono fun θ hθ => by simpa only [Samples.eqns,r,Function.comp_def] using hθ⟩
  have hv : Tendsto r.roots atTop (𝓝 μ) := hg
  exact ⟨r,hr,hu.comp hφ,μ,identify_limit ha hi hr (hu.comp hφ) hv hμ,hv⟩

end XXZ.Step70.Angular

namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Step70 Step70.Termwise Step70.Shift Step70.Angles
open Harmonic Fusion
variable {a c : ℝ} {u : ℕ → ℝ}
  (s : ∀ n, Physical.Data n (u n)) (r : ∀ n, Word n)

theorem roots_of_orders (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a)
    (hu : Tendsto u atTop (𝓝 a)) (hm : ∀ n, u n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (u n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, admissible c n (u n))
    (h : ∀ᵐ x : ℝ, AdjacentOrders s r x a) :
    ∃ ν : FiniteMeasure Cylinder, (ν:Measure Cylinder) = candidate a ∧
      Tendsto (sample s r).roots atTop (𝓝 ν) := by
  refine roots_of_reference s r ha hi hu hm hi' hc ht h ?_
  exact Angular.make_reference ha hi (sample_tight s r ha hu hc ht) (sample_mass s r)
    (sample_relations s r hi hu hm hi' h) hu

end XXZ.Step65.Station
end
