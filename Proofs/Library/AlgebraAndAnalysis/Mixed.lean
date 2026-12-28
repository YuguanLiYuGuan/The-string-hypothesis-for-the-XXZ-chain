import XXZ.Paper93BMerged

/-! Frozen 93B, terminal cancellation in §8.6. At frequency a = sz/π,
b is the transform of the centre density. It need not equal the
transform of the model centre used in the old normalization. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Paper93B.Mixed
open Step70.Angles Step70.Angles.StringAngles Step70.Angles.ScatteringPair
open Sinh (Wij)

variable {s p i k : ℕ} {z α : ℝ} {q : ScatteringPair} {w₀ : Pair}

private def displacement (s : ℕ) (z b : ℝ) := 2*sinh z/s - sinh (s*z)*b/2

private def moved (e : ℕ → Entry) (s : ℕ) (z b : ℝ) (i : ℕ) : Entry :=
  if i < s then e i else { e i with r := (e i).r + displacement s z b }

private def entries (α : ℝ) (s : ℕ) (z b : ℝ) := moved (actualEntry α s z) s z b

private def cost (s S C Y b : ℝ) := 4*Y*S*C/s - s*C*Y^3*b^2/(4*S)

/-- Expansion of the two diagonal terms and both ordered cross terms.
Only the last two values of r change. The expression involving b depends on (x−y)². -/
private def endValue (j : EndRows) (S C L M x y : ℝ) :=
  M*((-j.u*C)*x+(-j.v*C)*y) -
  ((j.D'*(j.σ*S)+j.D*(-j.u*C))*x^2 +
    2*(j.D'*(-j.σ*S)+j.D*(-j.v*C))*x*y +
    (j.E'*(-j.σ*S)+j.E*(-j.v*C))*y^2)/2 + 2*j.σ^2*L*S*(x-y)^2

private theorem end_delta {j : EndRows} {s S C Y : ℝ} (h : j.Valid s S C Y)
    (L M x y b : ℝ) (hs₁ : 0 < S) (hm : M = 4*Y/s + x*j.D + y*j.E) :
    endValue j S C L M (x+(2*S/s-Y*b/2)) (y+(2*S/s-Y*b/2)) =
      endValue j S C L M x y - cost s S C Y b := by
  have hs : 0 < s := h.size ▸ add_pos h.hu h.hv
  have hd : j.σ*S*(j.D'+j.E') = C*(j.u*j.E-j.v*j.D) := by
    linear_combination j.σ*h.derivative - C*(j.v*j.D-j.u*j.E)*h.sign
  have key (d : ℝ) :
      endValue j S C L M (x+d) (y+d) = endValue j S C L M x y +
        (j.u+j.v)*C*d*(x*j.D + y*j.E + (j.D+j.E)*d/2 - M) := by
    unfold endValue
    linear_combination (y*d + d^2/2)*hd
  have hDE : j.D+j.E = 2*Y/S := by
    rw [eq_div_iff hs₁.ne',mul_comm,h.relation]
  rw [key,h.size,hm,hDE,cost]
  field_simp
  ring

private def Delta (e : ℕ → Entry) (s i : ℕ) (z M b : ℝ) : Prop :=
  tailT (moved e s z b) s i = tailT e s i ∧
    tailValue (moved e s z b) s i M = tailValue e s i M - cost s (sinh z) (cosh z) (sinh (s*z)) b

variable {b : ℝ}

private theorem delta_step {e : ℕ → Entry} {M : ℝ} (hi : i < s)
    (h : Delta e s (i+1) z (M-(e i).D*(e i).r) b) : Delta e s i z M b := by
  have hh : moved e s z b i = e i := ite_eq_left hi
  have hi' : i < s+2 := by omega
  constructor
  · rw [tailT_step _ hi',tailT_step e hi',hh,h.1]
  · rw [tailValue_step _ hi',tailValue_step e hi',hh,h.1,h.2,add_sub_assoc]

private theorem end_eval (e : ℕ → Entry) (x y M : ℝ)
    (hA : q.A = 1) (hB : q.B = 1)
    (hL : e s = recursionEntry q s z x) (hR : e (s+1) = recursionEntry q.flip s z y) :
    tailValue e s s M = endValue q.last (sinh z) (cosh z) (sinh (s*z-z)) M x y := by
  rw [tailValue_end,hL,hR]
  simp only [recursionEntry,ScatteringPair.flip,Entry.cross,endValue,last,hA,hB,
    Nat.cast_one,one_mul]
  ring

private theorem delta_end (m : Matches α s z w₀ q) (hz : 0 < z)
    (hw : state α s = w₀) (he : q.A = q.B) :
    Delta (actualEntry α s z) s s z (q.sums s z).M b := by
  obtain ⟨hA,hB⟩ := m.valid.tie he
  have hL := m.actual_end_left hz hw he
  have hR := m.actual_end_right hz hw he
  have hL' : entries α s z b s = recursionEntry q s z (q.last.a*sinh z + displacement s z b) := by
    simp only [entries,moved,lt_self_iff_false,ite_false,hL,recursionEntry]
  have hR' : entries α s z b (s+1) = recursionEntry q.flip s z (q.last.b*sinh z + displacement s z b) := by
    simp only [entries,moved,Nat.not_succ_lt_self,ite_false,hR,recursionEntry]
  constructor
  · change tailT (entries α s z b) s s = _
    simp only [tailT,suffix_end,Finset.sum_insert (by simp : s ∉ ({s+1}:Finset ℕ)),
      Finset.sum_singleton,hL',hR',hL,hR,recursionEntry,ScatteringPair.flip,hA,hB]
    ring
  · change tailValue (entries α s z b) s s _ = _
    rw [end_eval _ _ _ _ hA hB hL' hR',end_eval _ _ _ _ hA hB hL hR]
    unfold displacement
    apply end_delta (m.valid.last_valid he) _ _ _ _ b (sinh_pos_iff.mpr hz)
    have ht : (q.u:ℝ)+q.v = s := (m.valid.last_valid he).size
    simp only [sums,ScatteringPair.M,scatteringM,left_zero,right_zero,hA,hB,Nat.cast_one,
      one_mul,last,EndRows.a,EndRows.b,ht]
    ring

private theorem delta_suffix (hz : 0 < z) (m : Matches α s z w₀ q)
    (hw : state α i = w₀) (ht : i+k=s) (hk : q.A+q.B ≤ k+2) :
    Delta (actualEntry α s z) s i z (q.sums s z).M b := by
  induction k generalizing i w₀ q with
  | zero =>
    have ha := m.valid.ha
    have hb := m.valid.hb
    have hi : i=s := by omega
    subst i
    exact delta_end m hz hw (by omega)
  | succ k ih =>
    have hi : i<s := by omega
    have hn : state α (i+1)=w₀.advance α := by rw [state,hw]
    apply delta_step hi
    rcases lt_trichotomy q.B q.A with h|h|h
    · rw [Pair.advance,ite_eq_left (m.order.mp h)] at hn
      rw [m.actual_left hz hw hi h,← (ordinaryEntry_sums m.valid hz h).1]
      have hb := m.valid.hb
      exact ih (m.left h) hn (by omega) (by simp only [ScatteringPair.next]; omega)
    · have h₁ : ¬ w₀.b α < w₀.a α := fun t => (m.order.mpr t).ne h
      have h₂ : ¬ w₀.a α < w₀.b α := fun t => (m.order'.mpr t).ne h.symm
      rw [Pair.advance,ite_eq_right h₁,ite_eq_right h₂] at hn
      rw [m.actual_tie hw hi h.symm,mul_zero,sub_zero]
      obtain ⟨ha,hb⟩ := m.valid.tie h.symm
      exact ih m hn (by omega) (by omega)
    · rw [Pair.advance,ite_eq_right (not_lt.mpr (m.order'.mp h).le),ite_eq_left (m.order'.mp h)] at hn
      have ha := m.valid.ha
      have hu := ih (m.right h) hn (by omega)
        (by simp only [ScatteringPair.flip,ScatteringPair.next]; omega)
      rw [flip_sums,(ordinaryEntry_sums m.valid.flip hz h).1,flip_sums] at hu
      rw [m.actual_right hz hw hi h]
      exact hu

private theorem tail_correction (b : ℝ) (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    tailValue (entries ((p:ℝ)/s) s z b) s 0 (4*sinh (s*z)) =
      tailValue (actualEntry ((p:ℝ)/s) s z) s 0 (4*sinh (s*z)) -
        cost s (sinh z) (cosh z) (sinh (s*z)) b := by
  have h := (delta_suffix (b:=b) (i:=0) (k:=s) hz (matches_start hp hs hr z) rfl (by omega)
    (by simp only [ScatteringPair.start]; omega)).2
  have hM : (initialSums ((s-p:ℕ)*z) (p*z)).M = 4*sinh (s*z) := by
    simp only [initialSums,Nat.cast_sub hs.le,sub_mul,sub_add_cancel]
  rw [start_sums hs,hM] at h
  exact h

private def NoverY (p s : ℕ) (z b : ℝ) :=
  let α := (p:ℝ)/s
  let J := Finset.range (s+2)
  let R := rationalRow α s
  let r := fun i => (entries α s z b i).r
  let C := fun i => sinh (s*z)*angleFactor ((R i).endpoint α) (s/π*z)
  2*sinh (s*z)*cosh (s*z-2*p*z) -
    2*(∑ i ∈ J, (R i).len * r i * C i) +
    (∑ i ∈ J, ∑ j ∈ J, r i*r j*Wij α s z i j)/(2*sinh (s*z))

variable {j : ℕ}

private theorem shifted_cross (b : ℝ) (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) (hij : i ≤ j) :
    let α := (p:ℝ)/s
    let e := entries α s z b
    (e i).cross (e j) = (e i).r*(e j).r * Wij α s z i j := by
  let α := (p:ℝ)/s
  let R := rationalRow α s
  let a := (s:ℝ)/π*z
  have ha := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  have h := W_rational hp hs ha hi hj hij
  have hx : π*((s:ℝ)/π*z) = s*z := by field_simp
  have hd := ((D_deriv α (R i) a).fun_mul (endpointSinh_deriv α (R j) a)).deriv
  have he : endpointSinh α (R j) a 0 = sinh (residue α (R j)*a) := by simp [endpointSinh]
  dsimp only [Wij] at h ⊢
  rw [hx] at h
  rw [h]
  change deriv (fun x => StringAngles.D α (R i) a x * endpointSinh α (R j) a x) 0 = _ at hd
  unfold a R α at hd he
  rw [hd,he,Entry.cross,sub_mul π _ (s/π*z),hx]
  have hentry (l : ℕ) : entries α s z b l =
      entryFor α (R l) a (s*z) (entries α s z b l).r := by
    unfold entries moved
    split <;> rfl
  unfold a R α at hentry
  rw [hentry i,hentry j]
  simp only [entryFor]
  ring

private theorem shifted_indexed (b : ℝ) (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) :
    let α := (p:ℝ)/s
    let e := entries α s z b
    indexedCross e i j = (e i).r*(e j).r * Wij α s z i j := by
  dsimp only
  rw [indexedCross]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h,shifted_cross b hp hs hz hi hj h]
  rw [min_eq_right h,max_eq_left h,shifted_cross b hp hs hz hj hi h,Wij,Wij,W_comm,
    rowFactor_swap _ (rationalRow _ _ i) (rationalRow _ _ j),mul_comm (entries _ _ _ _ j).r]

private theorem combined_eq_row (b : ℝ) (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    NoverY p s z b = rowQuotient p s z + s*cosh z*sinh (s*z)^2*b^2/(8*sinh z) := by
  let α := (p:ℝ)/s
  let R := rationalRow α s
  let a := (s:ℝ)/π*z
  let e := entries α s z b
  let J := Finset.range (s+2)
  let Y := sinh (s*z)
  have hY : 0 < Y := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hl : (∑ i ∈ J, (R i).len*(e i).r*(Y*angleFactor ((R i).endpoint α) a)) =
      -tailLinear e s 0 := by
    rw [tailLinear,suffix_zero,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht : (e i).t' = (actualEntry α s z i).t' := by
      unfold e entries moved
      split <;> rfl
    rw [ht]
    unfold α
    rw [actual_linear hp hs hz hi]
    unfold a R α Y
    ring
  have hq : (∑ i ∈ J, ∑ j ∈ J, (e i).r*(e j).r*Wij α s z i j) =
      ∑ i ∈ J, ∑ j ∈ J, indexedCross e i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact (shifted_indexed b hp hs hz hi hj).symm
  have hS := sinh_pos_iff.mpr hz
  have ht := tail_correction b hp hs hr hz
  have hv : 2*sinh (s*z)*cosh (s*z-2*p*z) + tailValue e s 0 (4*Y)/(2*Y) =
      rowQuotient p s z + s*cosh z*sinh (s*z)^2*b^2/(8*sinh z) := by
    rw [rowQuotient_tail hp hs hz]
    change 2*Y*cosh (s*z-2*p*z) + tailValue e s 0 (4*Y)/(2*Y) =
      2*Y*cosh (s*z-2*p*z) + tailValue (actualEntry α s z) s 0 (4*Y)/(2*Y) -
        2*sinh z*cosh z/s + s*cosh z*Y^2*b^2/(8*sinh z)
    change tailValue e s 0 (4*Y) =
      tailValue (actualEntry α s z) s 0 (4*Y) - cost s (sinh z) (cosh z) Y b at ht
    rw [ht,cost]
    field_simp
    ring
  rw [← hv,tailValue,suffix_zero]
  change 2*Y*cosh (s*z-2*p*z) -
      2*(∑ i ∈ J, (R i).len*(e i).r*(Y*angleFactor ((R i).endpoint α) a)) +
      (∑ i ∈ J, ∑ j ∈ J, (e i).r*(e j).r*Wij α s z i j)/(2*Y) = _
  rw [hl,hq]
  unfold J
  change 2*Y*cosh (s*z-2*p*z) - _ + _ = 2*Y*cosh (s*z-2*p*z) + _
  field_simp
  ring


private theorem numerator_shift (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z)
    (b : ℝ) :
    NoverY p s z b - s*cosh z*sinh (s*z)^2*b^2/(8*sinh z) = Sinh.NoverY p s z := by
  rw [combined_eq_row b hp hs hr hz,add_sub_cancel_right,Sinh.combined_eq_row hp hs hr hz]

/-- The rows before adding half the centre density to each terminal row.
Only indices below s+2 are used. -/
def residual (α : ℝ) (s : ℕ) (ξ : ℝ → ℝ) (i : ℕ) : DetRow :=
  let R := Merged.row α s i
  { R with density := if i < s then R.density else fun x => R.density x - (1/2)*ξ x }

variable {ξ : ℝ → ℝ}

private theorem symmetric (hp : 0 < p) (hs : p < s) (hf : AxisDensity ξ) (i : ℕ) :
    (residual ((p:ℝ)/s) s ξ i).Symmetric := by
  have h := Merged.symmetric hp hs i
  refine ⟨?_,h.2⟩
  simp only [residual]
  split
  · exact h.1
  obtain ⟨C,hC⟩ := h.1.bound
  obtain ⟨D,hD⟩ := hf.bound
  refine ⟨h.1.integrable.sub (hf.integrable.const_mul _),
    h.1.measurable.sub (measurable_const.mul hf.measurable),
    fun x => by rw [h.1.even,hf.even],⟨C+(1/2)*D,fun x => ?_⟩⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),add_mul,mul_assoc]
  exact add_le_add (hC x) (mul_le_mul_of_nonneg_left (hD x) (by norm_num))

private theorem angle (hp : 0 < p) (hs : p < s) : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  exact ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩

private theorem weighted (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hf : AxisDensity ξ) :
    (∑ i ∈ Finset.range (s+2), (residual ((p:ℝ)/s) s ξ i).weight) = 2 - s*(∫ x, ξ x)/2 := by
  let α := (p:ℝ)/s
  let R := Merged.row α s
  have hs' := (Nat.cast_pos (α:=ℝ)).mpr (hp.trans hs)
  have hm : (∑ i ∈ Finset.range (s+2), (R i).weight) = 2 :=
    Merged.weight_sum (angle hp hs) (by omega) (div_mul_cancel₀ _ hs'.ne') hr
  have hl := rational_lengths (angle hp hs) (hp.trans hs) (div_mul_cancel₀ _ hs'.ne') hr
  have hlen : (R s).len + (R (s+1)).len = s := by
    simp only [R,α,Merged.row,rationalRow,lt_self_iff_false,Nat.not_succ_lt_self,
      Nat.succ_ne_self,ite_true,ite_false,DetRow.terminal]
    exact hl
  have h₁ : (∑ i ∈ Finset.range s, (residual α s ξ i).weight) =
      ∑ i ∈ Finset.range s, (R i).weight := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [residual,ite_eq_left (Finset.mem_range.mp hi),R]
  have h₂ (i : ℕ) (hi : ¬ i < s) :
      (residual α s ξ i).weight = (R i).weight - (R i).len * (∫ x, ξ x)/2 := by
    have hi' : Integrable (R i).density := (Merged.symmetric hp hs i).1.integrable
    simp only [residual,ite_eq_right hi,DetRow.weight,DetRow.mass]
    change (R i).len*(∫ x, (R i).density x - (1/2)*ξ x) = _
    rw [integral_sub hi' (hf.integrable.const_mul _),integral_const_mul]
    unfold R
    ring
  change (∑ i ∈ Finset.range (s+2), (residual α s ξ i).weight) = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at hm ⊢
  rw [h₁,h₂ s (by omega),h₂ (s+1) (by omega)]
  have hl' : ((R s).len:ℝ)+(R (s+1)).len = s := by exact_mod_cast hlen
  linear_combination hm - (∫ x, ξ x)/2 * hl'

private theorem profile (hα : α ∈ Ioo (0:ℝ) 1) (hs : 1 < s)
    (hξ : InvertibleProfile ξ) (i : ℕ) : InvertibleProfile (residual α s ξ i).density := by
  have h := Merged.profile hα hs i
  simp only [residual]
  split
  · exact h
  exact h.sub (hξ.const_mul _)

private def transform (α : ℝ) (s : ℕ) (ξ : ℝ → ℝ) (i : ℕ) :=
  cosineTransform (residual α s ξ i).density

private theorem scaled (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z)
    (hf : AxisDensity ξ) (hi : i ∈ Finset.range (s+2)) :
    sinh (s*z)*transform ((p:ℝ)/s) s ξ i (s/π*z) =
      (entries ((p:ℝ)/s) s z (cosineTransform ξ (s/π*z)) i).r := by
  have ht := Merged.scaled hp hs hr hz hi
  unfold Merged.transform at ht
  have hu := (Merged.symmetric hp hs i).1.integrable
  by_cases h : i < s
  · simpa only [transform,residual,Sinh.shifted,Sinh.combined,entries,moved,ite_eq_left h] using ht
  simp only [transform,residual,ite_eq_right h,cosineTransform_sub hu (hf.integrable.const_mul _),
    cosineTransform_const_mul,mul_sub,ht,Sinh.shifted,Sinh.combined,entries,moved,displacement]
  ring

/-- Logarithmic energy of the pushforward under l_s, as an integral in its two
positive coordinates. It omits no interaction at equal but distinct branches. -/
def centre (p s : ℕ) (ξ : ℝ → ℝ) :=
  ∫ z, ξ z.1 * ξ z.2 * log |centerImage p s z.1 - centerImage p s z.2| ∂positivePair

def correction (p s : ℕ) (ξ : ℝ → ℝ) :=
  Merged.energy ((p:ℝ)/s) s (residual ((p:ℝ)/s) s ξ) + (s:ℝ)/4*centre p s ξ

private theorem centre_axis (p : ℕ) (hs : 1 < s) (hf : AxisDensity ξ) :
    centre p s ξ = axisPair ξ ξ s 0 / 2 - ((∫ x, ξ x)/2)^2 * (s*log 4) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs.le
  have hp : Integrable (fun z => ξ z.1*ξ z.2) positivePair :=
    hf.integrable.restrict.mul_prod hf.integrable.restrict
  have he : (fun z => ξ z.1*ξ z.2*log |centerImage p s z.1 - centerImage p s z.2|) =ᵐ[positivePair]
      fun z => axisTerm ξ ξ s 0 z + ξ z.1*ξ z.2*cylinderLog (s*(z.1+z.2)) 0 -
        ξ z.1*ξ z.2*(s*log 4) := by
    filter_upwards [positivePair_ae] with z hz
    rw [logCenter_eq_cylinderLog p (by omega) hz.1 hz.2.1 hz.2.2,axisTerm]
    ring
  have hd := hf.diff_integrable hf hs' 0
  have hu := hf.sum_integrable hf hs' 0
  rw [centre,integral_congr_ae he]
  erw [integral_sub (hd.add hu) (hp.mul_const _),integral_add hd hu,integral_mul_const,
    integral_prod_mul,integral_even_half hf.even,hf.axisPair_fold hf hs',positiveDiff,positiveSum]
  ring

private def axis (α : ℝ) (s : ℕ) (R : ℕ → DetRow) :=
  (∑ i ∈ Finset.range (s+2), axisDetSingle α (R i)) +
    ∑ i ∈ Finset.range (s+2), ∑ j ∈ Finset.range (s+2), axisDetPair α (R i) (R j)

private theorem axis_eq (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hf : AxisDensity ξ) :
    correction p s ξ = axis ((p:ℝ)/s) s (residual ((p:ℝ)/s) s ξ) + (s:ℝ)/8*axisPair ξ ξ s 0 -
      log 4 := by
  have hm := weighted hp hs hr hf
  have h := symmetric hp hs hf
  rw [correction,centre_axis p (by omega) hf,Merged.energy,axis]
  simp only [detSingle_axis (h _),detPair_axis (h _) (h _),Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum,hm]
  ring

private def terms (α : ℝ) (s : ℕ) (ξ : ℝ → ℝ) (a : ℝ) :=
  let R := residual α s ξ
  let d := transform α s ξ
  (∑ i ∈ Finset.range (s+2), singleAmplitude α (R i) (d i) a) +
    ∑ i ∈ Finset.range (s+2), ∑ j ∈ Finset.range (s+2),
      pairAmplitude α (R i) (R j) (d i) (d j) a

private theorem axis_terms (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (hf : AxisDensity ξ) (hξ : InvertibleProfile ξ) :
    HasAmplitude (2 - (s:ℝ)^2 * (∫ x, ξ x)^2/8) (terms ((p:ℝ)/s) s ξ)
      (axis ((p:ℝ)/s) s (residual ((p:ℝ)/s) s ξ)) := by
  let α := (p:ℝ)/s
  let J := Finset.range (s+2)
  let R := residual α s ξ
  let d := transform α s ξ
  have h (i : ℕ) : (R i).Symmetric := symmetric hp hs hf i
  have hP (i : ℕ) : InvertibleProfile (R i).density := profile (angle hp hs) (by omega) hξ i
  have hd (i : ℕ) (a : ℝ) (_ : 0 < a) : cosineTransform (R i).density a = d i a := rfl
  have hm : (∑ i ∈ J, (R i).weight) = 2 - s*(∫ x, ξ x)/2 := weighted hp hs hr hf
  have ht := HasAmplitude.sum (r:=fun j => 2*(R j).weight)
    (f:=fun j => singleAmplitude α (R j) (d j)) (u:=fun j => axisDetSingle α (R j)) J
    (fun j _ => single_amplitude (h j) (hP j) (hd j) α)
  have hu (j : ℕ) := HasAmplitude.sum (r:=fun k => -((R j).weight*(R k).weight)/2)
    (f:=fun k => pairAmplitude α (R j) (R k) (d j) (d k))
    (u:=fun k => axisDetPair α (R j) (R k)) J
    (fun k _ => pair_amplitude (h j) (h k) (hP j) (hd j) (hd k) α)
  have hv := HasAmplitude.sum (r:=fun j => ∑ k ∈ J, -((R j).weight*(R k).weight)/2)
    (f:=fun j a => ∑ k ∈ J, pairAmplitude α (R j) (R k) (d j) (d k) a)
    (u:=fun j => ∑ k ∈ J, axisDetPair α (R j) (R k)) J (fun j _ => hu j)
  refine (ht.add hv).congr ?_ (fun _ _ => rfl) rfl
  simp only [← Finset.sum_div,Finset.sum_neg_distrib,← Finset.mul_sum,← Finset.sum_mul,hm]
  ring

private theorem numerator (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z)
    (hf : AxisDensity ξ) :
    NoverY p s z (cosineTransform ξ (s/π*z)) = 2*sinh (s*z)*cosh (s*z-2*p*z) +
      sinh (s*z)^2 * terms ((p:ℝ)/s) s ξ (s/π*z) := by
  let α := (p:ℝ)/s
  let Y := sinh (s*z)
  let a := (s:ℝ)/π*z
  let J := Finset.range (s+2)
  let R := residual α s ξ
  let d := transform α s ξ
  have hy : 0 < Y := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have ha : 0 < a := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  have h₁ : linearRows J R d α a Y =
      -2 * ∑ i ∈ J, (rationalRow α s i).len * (entries α s z (cosineTransform ξ a) i).r *
        (Y * angleFactor ((rationalRow α s i).endpoint α) a) := by
    rw [linearRows]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : Y*d i a = (entries α s z (cosineTransform ξ a) i).r := scaled hp hs hr hz hf hi
    rw [h]
    rfl
  have h₂ : quadraticRows J R d α a Y =
      (∑ i ∈ J, ∑ j ∈ J, (entries α s z (cosineTransform ξ a) i).r*(entries α s z (cosineTransform ξ a) j).r*
        Sinh.Wij α s z i j)/(2*Y) := by
    rw [quadraticRows]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : Y*d i a = (entries α s z (cosineTransform ξ a) i).r := scaled hp hs hr hz hf hi
    have hj' : Y*d j a = (entries α s z (cosineTransform ξ a) j).r := scaled hp hs hr hz hf hj
    rw [hi',hj']
    rfl
  have ht : Y^2 * terms α s ξ a = linearRows J R d α a Y + quadraticRows J R d α a Y := by
    rw [linearRows_eq,quadraticRows_eq (symmetric hp hs hf) ha hy,← mul_add]
    rfl
  rw [h₁,h₂] at ht
  change NoverY p s z (cosineTransform ξ (s/π*z)) = 2*Y*cosh (s*z-2*p*z) + Y^2 * terms α s ξ a
  rw [ht]
  simp only [NoverY,α,Y,a,J]
  ring


private def centreTerm (s : ℕ) (ξ : ℝ → ℝ) (a : ℝ) :=
  -(s:ℝ)*cosh (π*a/s)*(cosineTransform ξ a)^2/(8*sinh (π*a/s))

private theorem centre_terms (hs : 1 < s) (hf : AxisDensity ξ) (hξ : InvertibleProfile ξ) :
    HasAmplitude ((s:ℝ)^2 * (∫ x, ξ x)^2/8) (centreTerm s ξ) ((s:ℝ)/8*axisPair ξ ξ s 0) := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs.le
  have hu := one_pos.trans_le hs'
  refine ((axisPair_frequency hf hf hξ hs' 0).const_mul ((s:ℝ)/8)).congr ?_ rfl
  intro a ha
  have hz := sinh_pos_iff.mpr (div_pos (mul_pos pi_pos ha) hu)
  rw [kernelFrequency,centreTerm,cylinderSymbol_center (div_pos ha hu),← mul_div_assoc π a (s:ℝ)]
  field_simp
  ring

private def amplitude (p s : ℕ) (ξ : ℝ → ℝ) (a : ℝ) :=
  2*cosh ((π-2*(π*((p:ℝ)/s)))*a)/sinh (π*a) + (terms ((p:ℝ)/s) s ξ a + centreTerm s ξ a)

private theorem amplitude_eq (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (hf : AxisDensity ξ) (hξ : InvertibleProfile ξ) :
    HasAmplitude 0 (amplitude p s ξ) (-2*log (sin (π*((p:ℝ)/s))) + correction p s ξ) := by
  have hα := angle hp hs
  have hs₀ := hp.trans hs
  have ha := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hα.1) (mul_lt_of_lt_one_right pi_pos hα.2)
  have hθ : 2*(π*((p:ℝ)/s)) ∈ Ioo (0:ℝ) (2*π) :=
    ⟨by positivity,mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right pi_pos hα.2) (by norm_num)⟩
  refine ((reference_amplitude hθ).add ((axis_terms hp hs hr hf hξ).add
    (centre_terms (by omega) hf hξ))).congr (by ring) (fun _ _ => rfl) ?_
  rw [axis_eq hp hs hr hf,cylinderLog_origin ha]
  ring

private theorem integral (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (hf : AxisDensity ξ) (hξ : InvertibleProfile ξ) :
    -2*log (sin (π*((p:ℝ)/s))) + correction p s ξ =
      ∫ z in Ioi (0:ℝ), Sinh.NoverY p s z/(z*sinh (s*z)^2) := by
  let g (a : ℝ) := amplitude p s ξ a/a
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hb : 0 < (s:ℝ)/π := div_pos hs' pi_pos
  have he := (amplitude_eq hp hs hr hf hξ).integral.2
  have h : (fun z => s/π * g (s/π*z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z => Sinh.NoverY p s z/(z*sinh (s*z)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hy := sinh_pos_iff.mpr (mul_pos hs' hz)
    have hS := sinh_pos_iff.mpr hz
    unfold g
    rw [amplitude,← numerator_shift hp hs hr hz (cosineTransform ξ (s/π*z)),
      numerator hp hs hr hz hf,centreTerm,
      show (π-2*(π*((p:ℝ)/s)))*(s/π*z) = s*z-2*p*z by field_simp,
      show π*(s/π*z) = s*z by field_simp,mul_div_cancel_left₀ z hs'.ne']
    field_simp
    ring
  rw [← integral_congr_ae h,integral_const_mul]
  change _ = ((s:ℝ)/π) • ∫ x in Ioi (0:ℝ), g (s/π*x)
  rw [integral_comp_mul_left_Ioi' g 0 hb,mul_zero]
  exact he

theorem smooth (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (hf : AxisDensity ξ) (hξ : InvertibleProfile ξ) :
    correction p s ξ = Merged.energy ((p:ℝ)/s) s (Merged.row ((p:ℝ)/s) s) := by
  have h := (integral hp hs hr hf hξ).trans (Merged.integral hp hs hr).2.symm
  rw [Merged.value] at h
  exact add_left_cancel h

#print axioms XXZ.Paper93B.Mixed.smooth
end XXZ.Paper93B.Mixed
