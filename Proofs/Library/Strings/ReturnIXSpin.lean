import StringsIX.ReturnIXOperator

/-! Spin reversal interchanges the two returns, at every length
and before taking any expectation. Reverse the auxiliary heights
at the same time to keep each nonzero matrix entry unchanged. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns

def invertLetter (xy : Letter) : Letter := (!xy.1,!xy.2)
def invertState (q : Spin.State c.s) : Spin.State c.s := (q.1.rev,!q.2)

theorem invertState_inj : Function.Injective c.invertState := by
  have h : Function.Involutive c.invertState := by
    intro q
    simp [invertState]
  exact h.injective

theorem depth_invert (q : Spin.State c.s) : Spin.depth (c.invertState q) = Spin.depth q := by
  obtain ⟨⟨i,hi⟩,x⟩ := q
  cases x <;> simp only [Spin.depth,invertState,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true,Fin.val_rev] <;> omega

theorem opposite_invert (q : Spin.State c.s) :
    Spin.opposite (c.invertState q) = c.invertState (Spin.opposite q) := by
  obtain ⟨⟨i,hi⟩,x⟩ := q
  apply Prod.ext
  · apply Fin.ext
    cases x <;> simp only [Spin.opposite,invertState,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,Fin.val_rev] <;> omega
  cases x <;> rfl

theorem L_invert (η v : ℂ) (q r : Spin.State c.s) :
    Spin.L c.s η v (c.invertState q) (c.invertState r) = Spin.L c.s η v q r := by
  simp only [Spin.L,Matrix.of_apply,c.depth_invert,c.opposite_invert,c.invertState_inj.eq_iff]

theorem local_invert (x : Letter) (κ : ℂ) (i j : c.Height) :
    c.localBlock (invertLetter x) κ i.rev j.rev = c.localBlock x κ i j := by
  rw [localBlock,localBlock,Matrix.smul_apply,Matrix.smul_apply]
  exact congrArg (fun z : ℂ => (c.scale κ)⁻¹ • z)
    (c.L_invert (c.eta κ) ((c.w-κ)/2) (i,x.1) (j,x.2))

theorem dot_invert (x : Letter) (i j : c.Height) :
    derivM (c.localBlock (invertLetter x)) i.rev j.rev = derivM (c.localBlock x) i j := by
  simp only [derivM,c.local_invert]

theorem terminal_invert (a : Bool) : c.terminal (!a) = (c.terminal a).rev := by
  cases a <;> simp [terminal]

theorem mul_invert {A B C D : EndSpace c.s}
    (ha : ∀ i j : c.Height, A i.rev j.rev = C i j)
    (hb : ∀ i j : c.Height, B i.rev j.rev = D i j) (i j : c.Height) :
    (A*B) i.rev j.rev = (C*D) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (Fin.revPerm (n:=c.s+1))]
  simp only [Fin.revPerm_apply,ha,hb]

def restrictedBlock (a : Bool) :=
  inside (c.terminal a) (c.terminal (!a)) (origin c.localBlock)

theorem restricted_invert (a : Bool) (x : Letter) (i j : c.Height) :
    c.restrictedBlock (!a) (invertLetter x) i.rev j.rev = c.restrictedBlock a x i j := by
  have h1 : i.rev = c.terminal (!a) ↔ i = c.terminal a := by
    rw [c.terminal_invert,Fin.rev_inj]
  have h2 : i.rev = c.terminal (!(!a)) ↔ i = c.terminal (!a) := by
    rw [c.terminal_invert (!a),Fin.rev_inj]
  simp only [restrictedBlock,inside,Matrix.of_apply,h1,h2,origin,c.local_invert]

theorem run_invert (a : Bool) (w : List Letter) (i j : c.Height) :
    run (c.restrictedBlock (!a)) (w.map invertLetter) i.rev j.rev =
      run (c.restrictedBlock a) w i j := by
  induction w generalizing i j with
  | nil => simp only [List.map_nil,run_nil,Matrix.one_apply,Fin.rev_inj]
  | cons x w ih =>
    rw [List.map_cons,run_cons,run_cons]
    exact c.mul_invert (c.restricted_invert a x) ih i j

theorem Eword_invert (a : Bool) (w : List Letter) :
    c.Eword (!a) (w.map invertLetter) = c.Eword a w := by
  cases w with
  | nil => rfl
  | cons x w =>
    change (derivM (c.localBlock (invertLetter x)) *
        run (c.restrictedBlock (!a)) (w.map invertLetter)) (c.terminal (!a)) (c.terminal (!a)) =
      (derivM (c.localBlock x) * run (c.restrictedBlock a) w) (c.terminal a) (c.terminal a)
    rw [c.terminal_invert]
    exact c.mul_invert (c.dot_invert x) (c.run_invert a w) _ _

theorem Oword_invert (a : Bool) (w : List Letter) :
    c.Oword (!a) (w.map invertLetter) = c.Oword a w := by
  have hd : c.inputD (!a) ∘ invertLetter = c.inputD a := by
    funext x
    simp [inputD,spinSign,invertLetter]
  rw [Oword,Oword,c.Eword_invert,Returns.scalar,Returns.scalar,List.map_map,hd]

def invertBits {n : ℕ} (x : Bits n) : Bits n := fun i => !x i

theorem O_invert {n : ℕ} (a : Bool) (x y : Bits n) :
    c.O (!a) n (invertBits x) (invertBits y) = c.O a n x y := by
  have hw : letters 1 (invertBits x) (invertBits y) = (letters 1 x y).map invertLetter := by
    rw [letters,letters,List.map_reverse,List.map_ofFn]
    rfl
  rw [O,O,Matrix.of_apply,Matrix.of_apply,hw,c.Oword_invert]

#print axioms XXZ.StringsIX.Resonance.Model.L_invert
#print axioms XXZ.StringsIX.Resonance.Model.Eword_invert
#print axioms XXZ.StringsIX.Resonance.Model.O_invert
end XXZ.StringsIX.Resonance.Model
end
