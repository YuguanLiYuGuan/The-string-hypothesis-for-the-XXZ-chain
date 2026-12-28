import XXZ.PhaseFourGAngleWEndpoint

/-! Step 69, step69_sum_alt.md §2. The two directed contributions to
the double sum combine into the symmetric weight W. The reflection
uses only the fact that each phase is an integer multiple of π. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles

variable {a : ℝ}

theorem angleFactor_periodic (ha : 0 < a) (θ : ℝ) (n : ℤ) :
    angleFactor (θ+n*(2*π)) a = angleFactor θ a := by
  apply mul_left_cancel₀ (mul_pos pi_pos ha).ne'
  rw [← cylinderSymbol_factor _ ha,← cylinderSymbol_factor _ ha,cylinderSymbol_periodic]

theorem angleFactor_neg (ha : 0 < a) (θ : ℝ) :
    angleFactor (-θ) a = angleFactor θ a := by
  have h : logRemainder (-θ) = logRemainder θ := by
    ext x
    simp [logRemainder,cylinderLog]
  apply mul_left_cancel₀ (mul_pos pi_pos ha).ne'
  rw [← cylinderSymbol_factor _ ha,← cylinderSymbol_factor _ ha,cylinderSymbol,h,cylinderSymbol]

namespace StringAngles

def rowFactor (α : ℝ) (r t : DetRow) (a x : ℝ) :=
  angleFactor (r.phase + t.phase + x*(π*α)) a

variable {r t : DetRow}

theorem rowFactor_swap (α : ℝ) (r t : DetRow) (a : ℝ) :
    rowFactor α t r a = rowFactor α r t a := by
  ext x
  rw [rowFactor,rowFactor,add_comm t.phase]

theorem rowFactor_even (hr : r.Symmetric) (ht : t.Symmetric) (ha : 0 < a) (α x : ℝ) :
    rowFactor α r t a (-x) = rowFactor α r t a x := by
  obtain ⟨m,hm⟩ := hr.2
  obtain ⟨n,hn⟩ := ht.2
  rw [rowFactor,rowFactor,show r.phase+t.phase + -x*(π*α) =
    -(r.phase+t.phase+x*(π*α)) + ((m+n:ℤ):ℝ)*(2*π) by
      rw [hm,hn,Int.cast_add]; ring,angleFactor_periodic ha,angleFactor_neg ha]

def atMember (v : ℕ) (F : ℝ → ℝ) (q : ℝ) :=
  members v (fun y => F (q+y))

theorem membersAmplitude_eq (ht : t.Symmetric) (ha : 0 < a) (α : ℝ)
    (r : DetRow) (d e : ℝ → ℝ) (q : ℝ) :
    membersAmplitude α t d e (r.phase+q*(π*α)) a =
      (-(d a*e a)/2) * atMember t.len (rowFactor α r t a) q := by
  obtain ⟨n,hn⟩ := ht.2
  rw [atMember,← members_reflect]
  unfold membersAmplitude members
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : r.phase+q*(π*α) - t.member α j =
      r.phase+t.phase+(q + -index t.len j)*(π*α) + ((-n:ℤ):ℝ)*(2*π) := by
    rw [DetRow.member,hn,Int.cast_neg,index]
    ring
  simp only [h,angleFactor_periodic ha,rowFactor]
  ring

theorem atMember_ends (v : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    atMember v F (x+1) + atMember v F (x-1) =
      members v (fun y => ends F (x+y)) := by
  rw [atMember,atMember,← members_add]
  have h (y : ℝ) : F (x+1+y) + F (x-1+y) = ends F (x+y) := by
    rw [ends,show x+1+y = x+y+1 by ring,show x-1+y = x+y-1 by ring]
  simp only [h]

theorem atMember_outer (v : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    atMember v F (x+2) + atMember v F (x-2) =
      members v (fun y => outer F (x+y)) := by
  rw [atMember,atMember,← members_add]
  have h (y : ℝ) : F (x+2+y) + F (x-2+y) = outer F (x+y) := by
    rw [outer,show x+2+y = x+y+2 by ring,show x-2+y = x+y-2 by ring]
  simp only [h]

theorem pairAmplitude_directed (ht : t.Symmetric) (ha : 0 < a) (α : ℝ)
    (r : DetRow) (d e : ℝ → ℝ) :
    pairAmplitude α r t d e a =
      d a * e a/2 * directed r.len t.len (rowFactor α r t a) := by
  let F := rowFactor α r t a
  let M := fun x => membersAmplitude α t d e x a
  have h (i : ℕ) :
      (M (r.member α i + 2*(π*α)) + M (r.member α i - 2*(π*α)))/2 -
        M (r.endpoint α + π*α) - M (r.endpoint α - π*α) =
      d a * e a/2 * (members t.len (fun y => ends F (-(r.len:ℝ)+y)) -
        members t.len (fun y => outer F (index r.len i+y))/2) := by
    have h1 : r.member α i + 2*(π*α) = r.phase+(index r.len i+2)*(π*α) := by
      rw [DetRow.member,index]; ring
    have h2 : r.member α i - 2*(π*α) = r.phase+(index r.len i-2)*(π*α) := by
      rw [DetRow.member,index]; ring
    have h3 : r.endpoint α + π*α = r.phase+(-(r.len:ℝ)+1)*(π*α) := by
      rw [DetRow.endpoint]; ring
    have h4 : r.endpoint α - π*α = r.phase+(-(r.len:ℝ)-1)*(π*α) := by
      rw [DetRow.endpoint]; ring
    rw [h1,h2,h3,h4,← atMember_ends,← atMember_outer]
    unfold M F
    simp only [membersAmplitude_eq ht ha]
    ring
  change (∑ i ∈ Finset.range r.len,
    ((M (r.member α i + 2*(π*α)) + M (r.member α i - 2*(π*α)))/2 -
        M (r.endpoint α + π*α) - M (r.endpoint α - π*α))) = _
  simp only [h,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,directed,F,members]

theorem pairAmplitude_symmetric (hr : r.Symmetric) (ht : t.Symmetric) (ha : 0 < a)
    (α : ℝ) (d e : ℝ → ℝ) :
    pairAmplitude α r t d e a + pairAmplitude α t r e d a =
      d a * e a * W r.len t.len (rowFactor α r t a) := by
  rw [pairAmplitude_directed ht ha,pairAmplitude_directed hr ha,rowFactor_swap α r t,
    W_eq_directed (rowFactor_even hr ht ha α)]
  ring

theorem pairAmplitude_endpoints (hr : r.Symmetric) (ht : t.Symmetric) (ha : 0 < a)
    (α : ℝ) (d e : ℝ → ℝ) :
    let F := rowFactor α r t a
    pairAmplitude α r t d e a + pairAmplitude α t r e d a =
      d a * e a * (members r.len (fun x => ends (moment F) (x+t.len))/2 -
      (F (r.len + (t.len:ℝ)) - F (r.len - (t.len:ℝ)))) := by
  dsimp only
  rw [pairAmplitude_symmetric hr ht ha,W_eq_endpoints (rowFactor_even hr ht ha α)]

end StringAngles
end XXZ.Step70.Angles
