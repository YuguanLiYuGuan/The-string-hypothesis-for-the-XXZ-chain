import StringsIX.AxisCycle

/-! Read each pass in matrix multiplication order. The last step
in physical time is then the first letter. The two endpoints are
kept distinct, and the interior may consist of a single index. -/
noncomputable section
namespace XXZ.StringsIX.Returns
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 410000

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι ℂ

def run (A : X → Sq ι) (w : List X) := (w.map A).prod
def scalar (d : X → ℂ) (w : List X) := (w.map d).prod
def inside (a b : ι) (A : X → Sq ι) (x : X) : Sq ι :=
  Matrix.of fun i j => if i = a ∨ i = b then 0 else A x i j

theorem run_nil (A : X → Sq ι) : run A [] = 1 := rfl
theorem run_cons (A : X → Sq ι) (x : X) (w : List X) :
    run A (x::w) = A x * run A w := rfl
theorem scalar_nil (d : X → ℂ) : scalar d [] = 1 := rfl
theorem scalar_cons (d : X → ℂ) (x : X) (w : List X) :
    scalar d (x::w) = d x * scalar d w := rfl
theorem scalar_append (d : X → ℂ) (w v : List X) :
    scalar d (w++v) = scalar d w * scalar d v := by simp [scalar]

def EndRow (A : X → Sq ι) (a : ι) (d : X → ℂ) : Prop :=
  ∀ x j, A x a j = d x * (1 : Sq ι) a j

variable {A : X → Sq ι} {a b : ι} {d e : X → ℂ}

theorem EndRow.mul (h : EndRow A a d) (x : X) (T : Sq ι) (j : ι) :
    (A x * T) a j = d x * T a j := by
  rw [Matrix.mul_apply]
  simp only [h x,mul_assoc,← Finset.mul_sum,← Matrix.mul_apply,Matrix.one_mul]

theorem EndRow.run (h : EndRow A a d) (w : List X) (j : ι) :
    Returns.run A w a j = scalar d w * (1 : Sq ι) a j := by
  induction w with
  | nil => rw [run_nil,scalar_nil,one_mul]
  | cons x w ih => rw [run_cons,scalar_cons,h.mul,ih,mul_assoc]

/-- If the next site has output in the interior, retain it. Output b
cannot be reached from input a. Output a forces the rest of the
sites to stay there. -/
theorem detach (ha : EndRow A a d) (hb : EndRow A b e) (hab : b ≠ a)
    (T : Sq ι) (x : X) (w : List X) :
    (T * run A (x::w)) a a =
      (T * inside a b A x * run A w) a a + T a a * scalar d (x::w) := by
  have hsum : T a a * scalar d (x::w) =
      ∑ j : ι, if j = a then T a a * scalar d (x::w) else 0 := by simp
  rw [mul_assoc,Matrix.mul_apply,Matrix.mul_apply,hsum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hja : j = a
  · subst j
    rw [ha.run]
    simp [Matrix.mul_apply,inside]
  by_cases hjb : j = b
  · subst j
    rw [hb.run,Matrix.one_apply,ite_eq_right hab,mul_zero,mul_zero]
    simp [Matrix.mul_apply,inside,hab]
  simp only [add_zero,run_cons,Matrix.mul_apply,inside,Matrix.of_apply,
    hja,hjb,or_self,ite_false]

theorem expand_prefix (ha : EndRow A a d) (hb : EndRow A b e) (hab : b ≠ a)
    (T : Sq ι) (w : List X) :
    (T * run A w) a a =
      ∑ k ∈ Finset.range (w.length+1),
        (T * run (inside a b A) (w.take k)) a a * scalar d (w.drop k) := by
  induction w generalizing T with
  | nil => simp [run,scalar]
  | cons x w ih =>
    rw [detach ha hb hab, List.length_cons,Finset.sum_range_succ']
    simp only [List.take_succ_cons,List.drop_succ_cons,List.take_zero,List.drop_zero,
      run_cons,run_nil,Matrix.mul_one,← mul_assoc]
    exact congrArg (fun r : ℂ => r + T a a * scalar d (x::w)) (ih _)

#print axioms XXZ.StringsIX.Returns.EndRow.run
#print axioms XXZ.StringsIX.Returns.detach
#print axioms XXZ.StringsIX.Returns.expand_prefix
end XXZ.StringsIX.Returns
end
