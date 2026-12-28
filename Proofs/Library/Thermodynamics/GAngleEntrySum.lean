import XXZ.PhaseFourGAngleNodeConnect

/-! Step 69, step69_sum_alt.md §§3–4. Collecting the ordered cross
terms from the actual symmetric double sum. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

def Entry.cross (u v : Entry) :=
  u.r*v.r*(-(u.D'*v.t+u.D*v.t')/2 + 2*u.b*v.t)

def indexedCross (e : ℕ → Entry) (i j : ℕ) :=
  (e (min i j)).cross (e (max i j))

def suffix (s i : ℕ) := (Finset.range (s+2)).filter fun j => i ≤ j

def tailT (e : ℕ → Entry) (s i : ℕ) := ∑ j ∈ suffix s i, (e j).t * (e j).r

def tailLinear (e : ℕ → Entry) (s i : ℕ) := ∑ j ∈ suffix s i, (e j).t' * (e j).r

def tailValue (e : ℕ → Entry) (s i : ℕ) (M : ℝ) :=
  M * tailLinear e s i + ∑ j ∈ suffix s i, ∑ k ∈ suffix s i, indexedCross e j k

variable {s i j p : ℕ}

theorem suffix_zero (s : ℕ) : suffix s 0 = Finset.range (s+2) := by
  simp [suffix]

theorem suffix_step (hi : i < s+2) :
    suffix s i = insert i (suffix s (i+1)) := by
  ext j
  simp only [suffix,Finset.mem_filter,Finset.mem_range,Finset.mem_insert]
  omega

theorem suffix_notMem (s i : ℕ) : i ∉ suffix s (i+1) := by simp [suffix]

theorem suffix_end (s : ℕ) : suffix s s = {s,s+1} := by
  ext j
  simp only [suffix,Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem tailT_step (e : ℕ → Entry) (hi : i < s+2) :
    tailT e s i = (e i).t*(e i).r + tailT e s (i+1) := by
  rw [tailT,tailT,suffix_step hi,Finset.sum_insert (suffix_notMem _ _)]

theorem cross_step (e : ℕ → Entry) (hi : i < s+2) :
    (∑ j ∈ suffix s i, ∑ k ∈ suffix s i, indexedCross e j k) =
      (e i).cross (e i) +
      2*(∑ j ∈ suffix s (i+1), (e i).cross (e j)) +
      ∑ j ∈ suffix s (i+1), ∑ k ∈ suffix s (i+1), indexedCross e j k := by
  have h1 : (∑ j ∈ suffix s (i+1), indexedCross e i j) =
      ∑ j ∈ suffix s (i+1), (e i).cross (e j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : i ≤ j := (Nat.le_succ i).trans (Finset.mem_filter.mp hj).2
    rw [indexedCross,min_eq_left h,max_eq_right h]
  have h2 : (∑ j ∈ suffix s (i+1), indexedCross e j i) =
      ∑ j ∈ suffix s (i+1), (e i).cross (e j) := by
    simpa only [indexedCross,min_comm _ i,max_comm _ i] using h1
  simp only [suffix_step hi,Finset.sum_insert (suffix_notMem s i),Finset.sum_add_distrib,h1,h2,
    show indexedCross e i i = (e i).cross (e i) by simp [indexedCross]]
  ring

theorem cross_tail (u : Entry) (e : ℕ → Entry) (s i : ℕ) :
    2*(∑ j ∈ suffix s i, u.cross (e j)) =
      (-u.D'*u.r + 4*u.b*u.r)*tailT e s i - u.D*u.r*tailLinear e s i := by
  rw [tailT,tailLinear,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Entry.cross]
  ring

def Entry.contribution (u : Entry) (M T : ℝ) :=
  M*u.t'*u.r - u.D'*u.r*T - (u.D'*u.t+u.D*u.t')*u.r^2/2 +
    2*u.b*u.r*(u.t*u.r + 2*T)

theorem tailValue_step (e : ℕ → Entry) (hi : i < s+2) (M : ℝ) :
    tailValue e s i M = (e i).contribution M (tailT e s (i+1)) +
      tailValue e s (i+1) (M - (e i).D*(e i).r) := by
  have hl : tailLinear e s i = (e i).t'*(e i).r + tailLinear e s (i+1) := by
    rw [tailLinear,tailLinear,suffix_step hi,Finset.sum_insert (suffix_notMem _ _)]
  rw [tailValue,hl,cross_step e hi,cross_tail,tailValue,Entry.contribution,Entry.cross]
  ring

theorem tailValue_end (e : ℕ → Entry) (s : ℕ) (M : ℝ) :
    tailValue e s s M =
      M*((e s).t'*(e s).r+(e (s+1)).t'*(e (s+1)).r) +
        ((e s).cross (e s)+2*(e s).cross (e (s+1))+(e (s+1)).cross (e (s+1))) := by
  simp only [tailValue,tailLinear,suffix_end,Finset.sum_insert (by simp : s ∉
    ({s+1} : Finset ℕ)),Finset.sum_singleton,indexedCross,min_self,max_self,
    min_eq_left (Nat.le_succ s),min_eq_right (Nat.le_succ s),
    max_eq_left (Nat.le_succ s),max_eq_right (Nat.le_succ s)]
  ring

section Rows

variable {z : ℝ}

theorem actual_cross (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) (hij : i ≤ j) :
    let α := (p:ℝ)/s
    let R := rationalRow α s
    let a := (s:ℝ)/π*z
    let e := actualEntry α s z
    (e i).cross (e j) = (e i).r*(e j).r *
      (sinh (s*z)*W (R i).len (R j).len (rowFactor α (R i) (R j) a)) := by
  let α := (p:ℝ)/s
  let R := rationalRow α s
  let a := (s:ℝ)/π*z
  have ha := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  have h := W_rational hp hs ha hi hj hij
  have hx : π*((s:ℝ)/π*z) = s*z := by field_simp
  have hd := ((D_deriv α (R i) a).fun_mul (endpointSinh_deriv α (R j) a)).deriv
  have he : endpointSinh α (R j) a 0 = sinh (residue α (R j)*a) := by simp [endpointSinh]
  dsimp only at h ⊢
  rw [hx] at h
  rw [h]
  change deriv (fun x => D α (R i) a x * endpointSinh α (R j) a x) 0 = _ at hd
  unfold a R α at hd he
  rw [hd,he,Entry.cross,sub_mul π _ (s/π*z),hx]
  simp only [actualEntry,entryFor]
  ring

theorem actual_indexedCross (hp : 0 < p) (hs : p < s) (hz : 0 < z)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) :
    let α := (p:ℝ)/s
    let R := rationalRow α s
    let a := (s:ℝ)/π*z
    let e := actualEntry α s z
    indexedCross e i j = (e i).r*(e j).r *
      (sinh (s*z)*W (R i).len (R j).len (rowFactor α (R i) (R j) a)) := by
  dsimp only
  rw [indexedCross]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h,actual_cross hp hs hz hi hj h]
  rw [min_eq_right h,max_eq_left h,actual_cross hp hs hz hj hi h,W_comm,
    rowFactor_swap _ (rationalRow _ _ i) (rationalRow _ _ j),mul_comm (actualEntry _ _ _ j).r]

theorem actual_linear (hp : 0 < p) (hs : p < s) (hz : 0 < z) (hi : i ∈ Finset.range (s+2)) :
    let α := (p:ℝ)/s
    let R := rationalRow α s
    let a := (s:ℝ)/π*z
    (actualEntry α s z i).t' = -((R i).len:ℝ)*(sinh (s*z)*angleFactor ((R i).endpoint α) a) := by
  have ha := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  have hA := (rational_support hp hs hi hi le_rfl).2.1
  have he := angleFactor_endpoint (rationalRow_symm hp hs i) ha hA
  rw [show π*((s:ℝ)/π*z) = s*z by field_simp] at he
  dsimp only
  rw [he]
  rfl

theorem rowQuotient_tail (hp : 0 < p) (hs : p < s) (hz : 0 < z) :
    rowQuotient p s z = 2*sinh (s*z)*cosh (s*z-2*p*z) +
      tailValue (actualEntry ((p:ℝ)/s) s z) s 0 (4*sinh (s*z))/(2*sinh (s*z)) -
        2*sinh z*cosh z/s := by
  let α := (p:ℝ)/s
  let R := rationalRow α s
  let a := (s:ℝ)/π*z
  let e := actualEntry α s z
  let J := Finset.range (s+2)
  let Y := sinh (s*z)
  have hY : 0 < Y := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have hl : linearRows J R (rationalTransform α s) α a Y = 4*Y*tailLinear e s 0/(2*Y) := by
    rw [linearRows,tailLinear,suffix_zero,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold e
    rw [actual_linear hp hs hz hi]
    have hr : (actualEntry α s z i).r = Y*rationalTransform α s i a := rfl
    rw [hr]
    unfold a R α Y at *
    field_simp
    ring
  have hq : quadraticRows J R (rationalTransform α s) α a Y =
      (∑ i ∈ J, ∑ j ∈ J, indexedCross e i j)/(2*Y) := by
    rw [quadraticRows]
    congr 1
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    exact (actual_indexedCross hp hs hz hi hj).symm
  change 2*Y*cosh (s*z-2*p*z)+linearRows J R (rationalTransform α s) α a Y+
      quadraticRows J R (rationalTransform α s) α a Y-2*sinh z*cosh z/s =
      2*Y*cosh (s*z-2*p*z)+tailValue e s 0 (4*Y)/(2*Y)-2*sinh z*cosh z/s
  rw [hl,hq,tailValue,suffix_zero,add_div]
  unfold J
  ring

end Rows
end XXZ.Step70.Angles.StringAngles
