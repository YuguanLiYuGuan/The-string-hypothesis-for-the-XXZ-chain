import XXZ.PhaseFourGAngleEntryFinal

/-! Frozen 93B, Lemma 9.3. The old calculation separated the centre.
Here the two terminal rows have the combined weights in (arith-r). -/
noncomputable section
open Real
namespace XXZ.Paper93B.Sinh
open Step70.Angles Step70.Angles.StringAngles Step70.Angles.ScatteringPair

variable {s p i k : ℕ} {z α : ℝ} {q : ScatteringPair} {w₀ : Pair}

/-- Add the same weight to each terminal row. All sums end at s+1. -/
def combined (e : ℕ → Entry) (s : ℕ) (z : ℝ) (i : ℕ) : Entry :=
  if i < s then e i else { e i with r := (e i).r + 2*sinh z/s }

def shifted (α : ℝ) (s : ℕ) (z : ℝ) := combined (actualEntry α s z) s z

/-- The ordinary coefficients of (arith-r) and the two terminal coefficients. -/
theorem ordinary (hi : i < s) (hs : 0 < s) (hz : 0 < z) (α : ℝ) :
    let t := state α i
    (shifted α s z i).r =
      if t.b α < t.a α then scatteringWeight t.u t.v (s*t.a α*z) (s*t.b α*z)
      else if t.a α < t.b α then scatteringWeight t.v t.u (s*t.b α*z) (s*t.a α*z)
      else 0 := by
  simp only [shifted,combined,ite_eq_left hi,actualEntry,entryFor,rationalTransform,
    ordinaryTransform,mul_ite,stringTransform_scaled _ _ _ _ _ _ hs hz,mul_zero]

private theorem add_last {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (S : ℝ) :
    2*v/(u*(u+v))*S + 2*S/(u+v) = 2*S/u := by
  field_simp
  ring

theorem terminal (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    let α := (p:ℝ)/s
    let w := state α s
    (shifted α s z s).r = 2*sinh z/w.u ∧
    (shifted α s z (s+1)).r = 2*sinh z/w.v := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hα : (p:ℝ)/s ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  let t := state ((p:ℝ)/s) s
  have ht : (t.u:ℝ)+t.v = s := by
    rw [← Nat.cast_add,rational_lengths hα (hp.trans hs) (div_mul_cancel₀ _ hs'.ne') hr]
  have hy := sinh_pos_iff.mpr (mul_pos hs' hz)
  simp only [shifted,combined,lt_self_iff_false,Nat.not_succ_lt_self,Nat.succ_ne_self,
    ite_false,ite_true,actualEntry,entryFor,rationalTransform,show π*(s/π*z) = s*z by field_simp,
    mul_div_cancel_left₀ z hs'.ne',mul_div_cancel₀ _ hy.ne']
  change 2*(t.v:ℝ)/(s*t.u)*sinh z + 2*sinh z/s = 2*sinh z/t.u ∧
    2*(t.u:ℝ)/(s*t.v)*sinh z + 2*sinh z/s = 2*sinh z/t.v
  constructor
  · rw [← ht,mul_comm ((t.u:ℝ)+t.v) (t.u:ℝ)]
    exact add_last (Nat.cast_pos.mpr t.hu) (Nat.cast_pos.mpr t.hv) _
  · rw [← ht,add_comm (t.u:ℝ) t.v,mul_comm ((t.v:ℝ)+t.u) (t.v:ℝ)]
    exact add_last (Nat.cast_pos.mpr t.hv) (Nat.cast_pos.mpr t.hu) _

theorem endpoint (hp : 0 < p) (hs : p < s) (hz : 0 < z) (hi : i ∈ Finset.range (s+2)) :
    let α := (p:ℝ)/s
    let t := state α (min i s)
    sinh (s*z)*angleFactor ((rationalRow α s i).endpoint α) (s/π*z) =
      cosh (s * max (t.a α) (t.b α) * z) := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hα : (p:ℝ)/s ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  have hu := selected_rational hα (hp.trans hs) (div_mul_cancel₀ _ hs'.ne') hi
  have ha := mul_pos (div_pos hs' pi_pos) hz
  have hA := (rational_support hp hs hi hi le_rfl).2.1
  have h := angleFactor_endpoint (rationalRow_symm hp hs i) ha hA
  rw [show π*(s/π*z) = s*z by field_simp] at h
  dsimp only
  rw [h,← cosh_abs,abs_mul,hu.residue_abs (state_active hα _),abs_of_pos ha]
  congr 1
  field_simp

/-- Expansion of the two diagonal terms and both ordered cross terms.
Only the last two values of r change. The expression involving b depends on (x−y)². -/
private def endValue (j : EndRows) (S C L M x y : ℝ) :=
  M*((-j.u*C)*x+(-j.v*C)*y) -
  ((j.D'*(j.σ*S)+j.D*(-j.u*C))*x^2 +
    2*(j.D'*(-j.σ*S)+j.D*(-j.v*C))*x*y +
    (j.E'*(-j.σ*S)+j.E*(-j.v*C))*y^2)/2 + 2*j.σ^2*L*S*(x-y)^2

private theorem end_delta {j : EndRows} {s S C Y : ℝ} (h : j.Valid s S C Y)
    (L M x y : ℝ) (hm : M = 4*Y/s + x*j.D + y*j.E) :
    endValue j S C L M (x+2*S/s) (y+2*S/s) =
      endValue j S C L M x y - 4*Y*S*C/s := by
  have hs : 0 < s := h.size ▸ add_pos h.hu h.hv
  have hd : j.σ*S*(j.D'+j.E') = C*(j.u*j.E-j.v*j.D) := by
    linear_combination j.σ*h.derivative - C*(j.v*j.D-j.u*j.E)*h.sign
  have key (d : ℝ) :
      endValue j S C L M (x+d) (y+d) = endValue j S C L M x y +
        (j.u+j.v)*C*d*(x*j.D + y*j.E + (j.D+j.E)*d/2 - M) := by
    unfold endValue
    linear_combination (y*d + d^2/2)*hd
  rw [key,h.size,hm,show (j.D+j.E)*(2*S/s)/2 = 2*Y/s by
    rw [← h.relation]
    ring]
  field_simp
  ring

private def Delta (e : ℕ → Entry) (s i : ℕ) (z M : ℝ) : Prop :=
  tailT (combined e s z) s i = tailT e s i ∧
    tailValue (combined e s z) s i M = tailValue e s i M - 4*sinh (s*z)*sinh z*cosh z/s

private theorem delta_step {e : ℕ → Entry} {M : ℝ} (hi : i < s)
    (h : Delta e s (i+1) z (M-(e i).D*(e i).r)) : Delta e s i z M := by
  have hh : combined e s z i = e i := ite_eq_left hi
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
    Delta (actualEntry α s z) s s z (q.sums s z).M := by
  obtain ⟨hA,hB⟩ := m.valid.tie he
  have hL := m.actual_end_left hz hw he
  have hR := m.actual_end_right hz hw he
  have hL' : shifted α s z s = recursionEntry q s z (q.last.a*sinh z + 2*sinh z/s) := by
    simp only [shifted,combined,lt_self_iff_false,ite_false,hL,recursionEntry]
  have hR' : shifted α s z (s+1) = recursionEntry q.flip s z (q.last.b*sinh z + 2*sinh z/s) := by
    simp only [shifted,combined,Nat.not_succ_lt_self,ite_false,hR,recursionEntry]
  constructor
  · change tailT (shifted α s z) s s = _
    simp only [tailT,suffix_end,Finset.sum_insert (by simp : s ∉ ({s+1}:Finset ℕ)),
      Finset.sum_singleton,hL',hR',hL,hR,recursionEntry,ScatteringPair.flip,hA,hB]
    ring
  · change tailValue (shifted α s z) s s _ = _
    rw [end_eval _ _ _ _ hA hB hL' hR',end_eval _ _ _ _ hA hB hL hR]
    apply end_delta (m.valid.last_valid he)
    have ht : (q.u:ℝ)+q.v = s := (m.valid.last_valid he).size
    simp only [sums,ScatteringPair.M,scatteringM,left_zero,right_zero,hA,hB,Nat.cast_one,
      one_mul,last,EndRows.a,EndRows.b,ht]
    ring

private theorem delta_suffix (hz : 0 < z) (m : Matches α s z w₀ q)
    (hw : state α i = w₀) (ht : i+k=s) (hk : q.A+q.B ≤ k+2) :
    Delta (actualEntry α s z) s i z (q.sums s z).M := by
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

theorem tail_correction (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    tailValue (shifted ((p:ℝ)/s) s z) s 0 (4*sinh (s*z)) =
      tailValue (actualEntry ((p:ℝ)/s) s z) s 0 (4*sinh (s*z)) -
        4*sinh (s*z)*sinh z*cosh z/s := by
  have h := (delta_suffix (i:=0) (k:=s) hz (matches_start hp hs hr z) rfl (by omega)
    (by simp only [ScatteringPair.start]; omega)).2
  have hM : (initialSums ((s-p:ℕ)*z) (p*z)).M = 4*sinh (s*z) := by
    simp only [initialSums,Nat.cast_sub hs.le,sub_mul,sub_add_cancel]
  rw [start_sums hs,hM] at h
  exact h

/-- The factor multiplying Z in the phase normalization is Y = sinh (s z). -/
theorem angle_evaluation (hs : 0 < s) (hz : 0 < z) (θ : ℝ) :
    sinh (s*z) * angleFactor θ (s/π*z) =
      cosh (((s:ℝ) - (s:ℝ)*foldedAngle θ/π)*z) := by
  have hy := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hs) hz)
  rw [angleFactor,show π*(s/π*z) = s*z by field_simp,mul_div_cancel₀ _ hy.ne',
    show (π-foldedAngle θ)*(s/π*z) = ((s:ℝ)-(s:ℝ)*foldedAngle θ/π)*z by field_simp]

/-- The two E terms each sum the two ends, and 2c²−1 evaluates the shifts by ±2. -/
theorem matrix_expansion (u v : ℕ) (F : ℝ → ℝ) :
    W u v F =
      ((u:ℝ)*members v (fun y => ends F (u+y) + ends F (-(u:ℝ)+y)) +
       (v:ℝ)*members u (fun x => ends F (v+x) + ends F (-(v:ℝ)+x)))/4 -
        members u (fun x => members v (fun y => outer F (x+y)))/2 := by
  have h₁ : members u (fun x => members v (fun y => block F x y)) =
      (u:ℝ)*members v (fun y => ends F (u+y) + ends F (-(u:ℝ)+y)) := by
    rw [members_comm u v (block F)]
    simp only [members_block,members_mul]
  have h₂ : members u (fun x => members v (fun y => block F y x)) =
      (v:ℝ)*members u (fun x => ends F (v+x) + ends F (-(v:ℝ)+x)) := by
    simp only [members_block,members_mul]
  simp only [W,interaction_blocks,members_sub,members_add,members_div]
  rw [h₁,h₂]
  simp only [members_add]

def Wij (α : ℝ) (s : ℕ) (z : ℝ) (i j : ℕ) :=
  let R := rationalRow α s
  sinh (s*z)*W (R i).len (R j).len (rowFactor α (R i) (R j) (s/π*z))

/-- Right hand side of (arith-NY), including the centres in r.
The extra slots from the first tie to index s−1 have zero weight. -/
def NoverY (p s : ℕ) (z : ℝ) :=
  let α := (p:ℝ)/s
  let J := Finset.range (s+2)
  let R := rationalRow α s
  let r := fun i => (shifted α s z i).r
  let C := fun i => sinh (s*z)*angleFactor ((R i).endpoint α) (s/π*z)
  2*sinh (s*z)*cosh (s*z-2*p*z) -
    2*(∑ i ∈ J, (R i).len * r i * C i) +
    (∑ i ∈ J, ∑ j ∈ J, r i*r j*Wij α s z i j)/(2*sinh (s*z))

variable {j : ℕ}

private theorem shifted_cross (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) (hij : i ≤ j) :
    let α := (p:ℝ)/s
    let e := shifted α s z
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
  have hentry (l : ℕ) : shifted α s z l =
      entryFor α (R l) a (s*z) (shifted α s z l).r := by
    unfold shifted combined
    split <;> rfl
  unfold a R α at hentry
  rw [hentry i,hentry j]
  simp only [entryFor]
  ring

private theorem shifted_indexed (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) :
    let α := (p:ℝ)/s
    let e := shifted α s z
    indexedCross e i j = (e i).r*(e j).r * Wij α s z i j := by
  dsimp only
  rw [indexedCross]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h,shifted_cross hp hs hz hi hj h]
  rw [min_eq_right h,max_eq_left h,shifted_cross hp hs hz hj hi h,Wij,Wij,W_comm,
    rowFactor_swap _ (rationalRow _ _ i) (rationalRow _ _ j),mul_comm (shifted _ _ _ j).r]

theorem combined_eq_row (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    NoverY p s z = rowQuotient p s z := by
  let α := (p:ℝ)/s
  let R := rationalRow α s
  let a := (s:ℝ)/π*z
  let e := shifted α s z
  let J := Finset.range (s+2)
  let Y := sinh (s*z)
  have hY : 0 < Y := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hl : (∑ i ∈ J, (R i).len*(e i).r*(Y*angleFactor ((R i).endpoint α) a)) =
      -tailLinear e s 0 := by
    rw [tailLinear,suffix_zero,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht : (e i).t' = (actualEntry α s z i).t' := by
      unfold e shifted combined
      split <;> rfl
    rw [ht]
    unfold α
    rw [actual_linear hp hs hz hi]
    unfold a R α Y
    ring
  have hq : (∑ i ∈ J, ∑ j ∈ J, (e i).r*(e j).r*Wij α s z i j) =
      ∑ i ∈ J, ∑ j ∈ J, indexedCross e i j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact (shifted_indexed hp hs hz hi hj).symm
  have ht := tail_correction hp hs hr hz
  have hv : 2*sinh (s*z)*cosh (s*z-2*p*z) + tailValue e s 0 (4*Y)/(2*Y) =
      rowQuotient p s z := by
    rw [rowQuotient_tail hp hs hz]
    change 2*Y*cosh (s*z-2*p*z) + tailValue e s 0 (4*Y)/(2*Y) =
      2*Y*cosh (s*z-2*p*z) + tailValue (actualEntry α s z) s 0 (4*Y)/(2*Y) - 2*sinh z*cosh z/s
    change tailValue e s 0 (4*Y) =
      tailValue (actualEntry α s z) s 0 (4*Y) - 4*Y*sinh z*cosh z/s at ht
    rw [ht]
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

/-- The summation in (arith-sinh), keeping the two remainders in integer units. -/
def triples (z : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,_,_,_,_ => 0
  | k+1,u,v,A,B =>
    if B < A then
      w u v * (sinh (2*(A:ℝ)*z) - sinh (2*(B:ℝ)*z) - sinh (2*((A-B:ℕ):ℝ)*z)) +
        triples z k (u+v) v (A-B) B
    else if A < B then
      w v u * (sinh (2*(B:ℝ)*z) - sinh (2*(A:ℝ)*z) - sinh (2*((B-A:ℕ):ℝ)*z)) +
        triples z k (v+u) u (B-A) A
    else 0

private theorem triples_eq (z : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (ha : A < s) (hb : B < s) (k u v : ℕ) :
    triples z k u v A B = evalCoeff (fun l => sinh (2*(l:ℝ)*z)) s k u v A B := by
  induction k generalizing u v A B with
  | zero => simp [triples,evalCoeff,coefficients]
  | succ k ih =>
    rcases lt_trichotomy B A with h|h|h
    · rw [triples,ite_eq_left h,evalCoeff_step _ ha hB h,ih (by omega) hB (by omega) hb]
    · subst B
      simp only [triples,lt_self_iff_false,ite_false,evalCoeff_tie]
    · rw [triples,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,
        evalCoeff_swap _ s (k+1) u v A B,evalCoeff_step _ hb hA h,ih (by omega) hA (by omega) ha]

theorem arith_sinh (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (hz : 0 < z) :
    NoverY p s z = triples z (s-2) 1 1 (s-p) p := by
  rw [combined_eq_row hp hs hr hz,← scatteringQuotient_eq_row hp hs hr hz,
    scatteringQuotient_eq hp hs hr hz,triples_eq z (by omega) hp (by omega) hs]
  rfl

#print axioms XXZ.Paper93B.Sinh.arith_sinh
#print axioms XXZ.Paper93B.Sinh.terminal
#print axioms XXZ.Paper93B.Sinh.ordinary
#print axioms XXZ.Paper93B.Sinh.endpoint
#print axioms XXZ.Paper93B.Sinh.angle_evaluation
#print axioms XXZ.Paper93B.Sinh.matrix_expansion
end XXZ.Paper93B.Sinh
