import XXZ.PhaseFourGAngleWSupport

/-! Step 69, step69_sum_alt.md §3. The ordering and support bounds
for the actual Euclidean list, with both final rows included. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

variable {α : ℝ} {q : Pair} {r : DetRow} {p s i j : ℕ}

def Selected (α : ℝ) (q : Pair) (r : DetRow) : Prop :=
  (r.len = q.u ∧ r.phase = π*(1-q.m) ∧ q.b α ≤ q.a α) ∨
    (r.len = q.v ∧ r.phase = π*(1-q.n) ∧ q.a α ≤ q.b α)

theorem selected_ordinary (α : ℝ) (i : ℕ) : Selected α (state α i) (ordinaryRow α i) := by
  by_cases h : (state α i).b α < (state α i).a α
  · left
    simp only [ordinaryRow,Pair.rowLength,Pair.phase,ite_eq_left h,true_and]
    exact h.le
  · right
    simp only [ordinaryRow,Pair.rowLength,Pair.phase,ite_eq_right h,true_and]
    exact not_lt.mp h

theorem selected_rational (hα : α ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (he : α*s = p)
    (hi : i ∈ Finset.range (s+2)) :
    Selected α (state α (min i s)) (rationalRow α s i) := by
  have h := state_tie hα hs he
  by_cases hi' : i < s
  · rw [min_eq_left hi'.le,rationalRow,ite_eq_left hi']
    exact selected_ordinary α i
  rw [min_eq_right (not_lt.mp hi'),rationalRow,ite_eq_right hi']
  split
  · exact Or.inl ⟨rfl,rfl,h.ge⟩
  · have h1 : i = s+1 := by rw [Finset.mem_range] at hi; omega
    rw [ite_eq_left h1]
    exact Or.inr ⟨rfl,rfl,h.le⟩

theorem Selected.covered (hr : Selected α q r) (hq : q.Active α) (hs : PairInterior α q) :
    Covered α r := by
  rcases hr with ⟨hu,hm,_⟩|⟨hv,hn,_⟩
  · have hi : Interior α r.len r.phase (q.a α) (q.b α) := by rw [hu,hm]; exact hs.1
    exact hi.covered hq.1 hq.2.1 (Or.inl (by rw [hu,hm,Pair.a]; ring))
      (m:=1-(q.m:ℤ)) (by simp [hm])
  · have hi : Interior α r.len r.phase (q.b α) (q.a α) := by rw [hv,hn]; exact hs.2
    exact hi.covered hq.2 hq.1.1 (Or.inr (by rw [hv,hn,Pair.b]; ring))
      (m:=1-(q.n:ℤ)) (by simp [hn])

theorem Selected.residue_abs (hr : Selected α q r) (hq : q.Active α) :
    |residue α r| = π*max (q.a α) (q.b α) := by
  rcases hr with ⟨hu,hm,h⟩|⟨hv,hn,h⟩
  · have he : residue α r = π*q.a α := by rw [residue,argument,hu,hm,Pair.a]; ring
    rw [he,max_eq_left h,abs_of_pos (mul_pos pi_pos hq.1.1)]
  · have he : residue α r = -(π*q.b α) := by rw [residue,argument,hv,hn,Pair.b]; ring
    rw [he,max_eq_right h,abs_neg,abs_of_pos (mul_pos pi_pos hq.2.1)]

theorem state_max_antitone (hα : α ∈ Ioo (0:ℝ) 1) :
    Antitone (fun k => max ((state α k).a α) ((state α k).b α)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have h := state_active hα k
  rw [state,Pair.advance]
  split
  · rw [Pair.a_left,Pair.b_left]
    exact max_le_max (sub_le_self _ h.2.1.le) le_rfl
  split
  · rw [Pair.a_right,Pair.b_right]
    exact max_le_max le_rfl (sub_le_self _ h.1.1.le)
  exact le_rfl

theorem rational_support (hp : 0 < p) (hs : p < s)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) (hij : i ≤ j) :
    let α := (p:ℝ)/s
    let r := rationalRow α s i
    let t := rationalRow α s j
    Covered α r ∧ |residue α r| ≤ π ∧ |residue α t| ≤ |residue α r| := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hα : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  have hu := selected_rational hα (hp.trans hs) (div_mul_cancel₀ _ hs'.ne') hi
  have hv := selected_rational hα (hp.trans hs) (div_mul_cancel₀ _ hs'.ne') hj
  have h := state_active hα (min i s)
  refine ⟨hu.covered h (stateInterior hα _),?_⟩
  rw [hu.residue_abs h,hv.residue_abs (state_active hα _)]
  exact ⟨mul_le_of_le_one_right pi_pos.le (max_le h.1.2.le h.2.2.le),
    mul_le_mul_of_nonneg_left (state_max_antitone hα (min_le_min hij le_rfl)) pi_pos.le⟩

theorem W_rational (hp : 0 < p) (hs : p < s) {a : ℝ} (ha : 0 < a)
    (hi : i ∈ Finset.range (s+2)) (hj : j ∈ Finset.range (s+2)) (hij : i ≤ j) :
    let α := (p:ℝ)/s
    let r := rationalRow α s i
    let t := rationalRow α s j
    sinh (π*a) * W r.len t.len (rowFactor α r t a) =
      -deriv (fun h => D α r a h * endpointSinh α t a h) 0 / 2 +
        2 * orientation (residue α r) * sinh ((π-|residue α r|)*a) * sinh (residue α t*a) := by
  obtain ⟨hc,hA,hB⟩ := rational_support hp hs hi hj hij
  exact W_derivative (rationalRow_symm hp hs i) (rationalRow_symm hp hs j) ha hA hB hc

end StringAngles
end XXZ.Step70.Angles
