import StringsIX.CoreOriginal

/-! Expand an excursion into its two endpoint letters and exactly n
interior sites. No free-end estimate is used in this identity. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}


theorem zero_end (c : Model) (a d : Bool) :
    c.terminal d = c.terminal a ∨ c.terminal d = c.terminal (!a) := by
  cases a <;> cases d <;> simp

theorem middle_product (c : Model) (a : Bool) (w : List Letter) (i j : c.Core) :
    run (interior (c.terminal a) (c.terminal (!a)) (origin c.localBlock)) w
      (c.enter i) (c.enter j) = run c.midBlock w i j := by
  induction w generalizing i with
  | nil => simp only [run_nil,Matrix.one_apply,c.enter_eq]
  | cons x w ih =>
    rw [run_cons,run_cons,Matrix.mul_apply,Matrix.mul_apply,sum_inside (c:=c)]
    · apply Finset.sum_congr rfl
      intro k _
      rw [ih]
      simp only [Returns.interior,cols,Returns.inside,Matrix.of_apply,c.interior_enter k a,
        c.interior_enter k (!a),c.interior_enter i a,c.interior_enter i (!a),or_false,ite_false]
      rfl
    intro d
    simp [Returns.interior,cols,zero_end c a d]

theorem expand_E (c : Model) (a : Bool) (x y : Letter) (w : List Letter) :
    c.Eword a (x::(w++[y])) =
      ∑ j : c.Core, (∑ i : c.Core, derivM (c.localBlock x) (c.terminal a) (c.enter i) *
        run c.midBlock w i j) * c.localBlock y 0 (c.enter j) (c.terminal a) := by
  rw [Eword,E_many,Matrix.mul_apply,sum_inside (c:=c)]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply,sum_inside (c:=c)]
    · congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp only [cols,Matrix.of_apply,c.interior_enter i a,c.interior_enter i (!a),
          or_false,ite_false,c.middle_product]
      simp only [Returns.inside,Matrix.of_apply,c.interior_enter j a,c.interior_enter j (!a),
        or_false,ite_false,origin]
    intro d
    simp [cols,zero_end c a d]
  intro d
  simp [Returns.inside,zero_end c a d]

theorem letters_split (r : Bool) (x y : Bits (n+m)) :
    letters (order r _) x y =
    letters (order r _) (Product.last r n m x) (Product.last r n m y) ++
      letters (order r _) (Product.first r n m x) (Product.first r n m y) := by
  unfold letters
  rw [List.ofFn_add,List.reverse_append]
  have h₁ (x : Bits (n+m)) (i : Fin n) :
      (Product.first r n m x) (order r n i) = x (order r _ (i.castAdd m)) := by
    exact congrFun ((words (order r n)).apply_symm_apply
      (fun i => words (order r _) x (i.castAdd m))) i
  have h₂ (x : Bits (n+m)) (i : Fin m) :
      (Product.last r n m x) (order r m i) = x (order r _ (i.natAdd n)) := by
    exact congrFun ((words (order r m)).apply_symm_apply
      (fun i => words (order r _) x (i.natAdd n))) i
  simp only [h₁,h₂]
  rfl

def atOne (r : Bool) (x y : Bits 1) : Letter := (x (order r 1 0), y (order r 1 0))

theorem letters_singleton (r : Bool) (x y : Bits 1) :
    letters (order r 1) x y = [atOne r x y] := by
  simp [letters,List.ofFn_succ,atOne]

def depart (c : Model) (a r : Bool) (i : c.Core) : Physical 1 :=
  Matrix.of fun x y => derivM (c.localBlock (atOne r x y)) (c.terminal a) (c.enter i)

def arrive (c : Model) (a r : Bool) (j : c.Core) : Physical 1 :=
  Matrix.of fun x y => c.localBlock (atOne r x y) 0 (c.enter j) (c.terminal a)

theorem split_E (c : Model) (a r : Bool) (n : ℕ) :
    orient r (c.Eop a (1+n+1)) =
      ∑ j : c.Core, ∑ i : c.Core, join r
        (join r (c.arrive a r j) (c.coreRow (order r n) i j)) (c.depart a r i) := by
  ext x y
  change c.Eword a (letters (order r _) x y) = _
  rw [letters_split,letters_split (n:=1) (m:=n),letters_singleton,letters_singleton,
    List.singleton_append,c.expand_E]
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [join,arrive,depart,Matrix.of_apply]
  rw [mul_comm _ (c.localBlock _ _ _ _),mul_comm (derivM _ _ _),← mul_assoc]
  rfl

#print axioms split_E
end XXZ.StringsIX.Resonance.Model
end
