import StringsIX.ReturnIXOperator

/-! Conservation of the down spin number for the segment operators.
A single site conserves the sum of height and down spin. The same
identity holds for the derivative because forbidden entries vanish
at every angle. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

def down (x : Bool) := if x then 1 else 0
def count (d : Letter → Bool) (w : List Letter) := (w.map (fun x => down (d x))).sum

theorem count_letters (d : Letter → Bool) (π : Equiv.Perm (Fin n)) (x y : Bits n) :
    count d (letters π x y) = Bethe.numberDown (fun i => d (x i,y i)) := by
  rw [count,letters,List.map_reverse,List.sum_reverse,List.map_ofFn,Fin.sum_ofFn]
  exact Equiv.sum_comp π (fun i => down (d (x i,y i)))

theorem opposite_down (i : c.Height) (x : Bool) (h : Spin.depth (M:=c.s) (i,x) ≠ 0) :
    i.val + down x = (Spin.opposite (M:=c.s) (i,x)).1.val +
      down (Spin.opposite (M:=c.s) (i,x)).2 := by
  obtain ⟨k,hk⟩ := i
  cases x <;> simp only [down,Spin.depth,Spin.opposite,Bool.false_eq_true,ite_false,ite_true]
    at h ⊢ <;> omega

theorem site_number (xy : Letter) (i j : c.Height)
    (h : i.val + down xy.1 ≠ j.val + down xy.2) (κ : ℂ) : c.localBlock xy κ i j = 0 := by
  obtain ⟨x,y⟩ := xy
  have hd : (i,x) ≠ (j,y) := fun he => h (congrArg
    (fun z : c.Height × Bool => z.1.val + down z.2) he)
  have ho : Spin.p (c.eta κ) (Spin.depth (M:=c.s) (i,x)) *
      (if Spin.opposite (M:=c.s) (i,x) = (j,y) then 1 else 0) = 0 := by
    by_cases hh : Spin.depth (M:=c.s) (i,x) = 0
    · simp [hh,Spin.p]
    have he : Spin.opposite (M:=c.s) (i,x) ≠ (j,y) := by
      intro he
      have hn := c.opposite_down i x hh
      rw [he] at hn
      exact h hn
    simp [he]
  simp only [localBlock,Matrix.smul_apply,block,Spin.L,Matrix.of_apply,ite_eq_right hd,
    mul_zero,ho,zero_add,smul_zero]

theorem dot_number (xy : Letter) (i j : c.Height)
    (h : i.val + down xy.1 ≠ j.val + down xy.2) :
    derivM (c.localBlock xy) i j = 0 := by
  simp [derivM,c.site_number xy i j h]

theorem step_number (xy : Letter) (w : List Letter) (A T : EndSpace c.s)
    (ha : ∀ i j : c.Height, i.val + down xy.1 ≠ j.val + down xy.2 → A i j = 0)
    (ht : ∀ i j : c.Height, i.val + count Prod.fst w ≠ j.val + count Prod.snd w → T i j = 0)
    (i j : c.Height) (h : i.val + count Prod.fst (xy::w) ≠ j.val + count Prod.snd (xy::w)) :
    (A*T) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val + down xy.1 = k.val + down xy.2
  · have hh : k.val + count Prod.fst w ≠ j.val + count Prod.snd w := by
      simp only [count,List.map_cons,List.sum_cons] at h ⊢
      omega
    rw [ht _ _ hh,mul_zero]
  rw [ha _ _ hk,zero_mul]

theorem inside_number (a b : c.Height) (w : List Letter) (i j : c.Height)
    (h : i.val + count Prod.fst w ≠ j.val + count Prod.snd w) :
    run (inside a b (origin c.localBlock)) w i j = 0 := by
  induction w generalizing i j with
  | nil =>
    simp only [count,List.map_nil,List.sum_nil,add_zero] at h
    exact Matrix.one_apply_ne (fun he => h (congrArg Fin.val he))
  | cons xy w ih =>
    rw [run_cons]
    apply c.step_number xy w _ _ _ ih i j h
    intro l m hl
    simp [inside,origin,c.site_number xy l m hl]

theorem E_number (a : Bool) (w : List Letter) (h : count Prod.fst w ≠ count Prod.snd w) :
    c.Eword a w = 0 := by
  cases w with
  | nil => rfl
  | cons xy w =>
    exact c.step_number xy w _ _ (c.dot_number xy)
      (c.inside_number (c.terminal a) (c.terminal (!a)) w) (c.terminal a) (c.terminal a)
      (fun he => h (Nat.add_left_cancel he))

theorem O_number (a : Bool) (x y : Bits n) (h : Bethe.numberDown x ≠ Bethe.numberDown y) :
    c.O a n x y = 0 := by
  have hw : count Prod.fst (letters 1 x y) ≠ count Prod.snd (letters 1 x y) := by
    rw [count_letters,count_letters]
    exact h
  rw [O,Matrix.of_apply,Oword,c.E_number a _ hw,zero_mul]

#print axioms XXZ.StringsIX.Resonance.Model.site_number
#print axioms XXZ.StringsIX.Resonance.Model.dot_number
#print axioms XXZ.StringsIX.Resonance.Model.inside_number
#print axioms XXZ.StringsIX.Resonance.Model.E_number
#print axioms XXZ.StringsIX.Resonance.Model.O_number
end XXZ.StringsIX.Resonance.Model
end
