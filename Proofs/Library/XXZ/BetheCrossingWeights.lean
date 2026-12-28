import XXZ.FcReflectRow

/-! Auxiliary crossing matrix and the two-vertex identity for the folded row. -/

noncomputable section
open Complex Function Finset
namespace XXZ.Bethe.Crossing

def crossingMatrix (η u : ℂ) (a b : Pair) : ℂ :=
  if a=b then (if a.1=a.2 then sinh η else sinh (2*u+2*η))
  else if a.1=a.2 ∧ b.1=b.2 then -sinh (2*u+η) else 0

private def bareWeight (a b : ℂ) (s x r p : Bool) : ℂ :=
  (if s=r ∧ x=p then if s=x then a else b else 0) +
  (if s≠x ∧ s=p ∧ x=r then 1 else 0)

private def J (c C D : ℂ) (a b : Pair) : ℂ :=
  if a=b then (if a.1=a.2 then c else D)
  else if a.1=a.2 ∧ b.1=b.2 then -C else 0

private def W (a b A B : ℂ) (x y : Bool) (i j : Pair) : ℂ :=
  ∑ p : Bool, bareWeight a b i.1 x j.1 p * bareWeight A B j.2 p i.2 y

set_option maxHeartbeats 2000000 in
private theorem local_identity (a b A B c C D : ℂ)
    (one : A*C=B*D+a*c) (two : A*a*c=B*b*c+C) (three : a*C=b*D+A*c)
    (x y : Bool) (i j : Pair) :
    (∑ k : Pair, J c C D i k * W a b A B x y k j) =
      ∑ k : Pair, W (-B) (-A) (-b) (-a) x y i k * J c C D k j := by
  obtain ⟨i,t⟩ := i
  obtain ⟨j,r⟩ := j
  cases i <;> cases t <;> cases j <;> cases r <;> cases x <;> cases y <;>
    simp [Fintype.sum_prod_type,J,W,bareWeight] <;>
    first | (ring_nf; done) | linear_combination one | linear_combination -one |
      linear_combination two | linear_combination -two |
      linear_combination three | linear_combination -three

private theorem differences (x y e : ℂ) :
    sinh (y+e)*sinh (x+y+e)=sinh y*sinh (x+y+2*e)+sinh (x+e)*sinh e ∧
    sinh (y+e)*sinh (x+e)=sinh y*sinh x+sinh (x+y+e)*sinh e := by
  have pp (v w : ℂ) : 2*sinh v*sinh w=cosh (v+w)-cosh (v-w) := by
    rw [cosh_add,cosh_sub]; ring
  constructor
  · have h₁ := pp (y+e) (x+y+e)
    have h₂ := pp y (x+y+2*e)
    have h₃ := pp (x+e) e
    rw [show y+e+(x+y+e)=y+(x+y+2*e) by ring, show y+e-(x+y+e)= -x by ring, cosh_neg] at h₁
    rw [show y-(x+y+2*e)= -(x+e+e) by ring,cosh_neg] at h₂
    rw [add_sub_cancel_right] at h₃
    linear_combination (h₁-h₂-h₃)/2
  · have h₁ := pp (y+e) (x+e)
    have h₂ := pp y x
    have h₃ := pp (x+y+e) e
    rw [show y+e+(x+e)=x+y+e+e by ring,show y+e-(x+e)=y-x by ring] at h₁
    rw [add_sub_cancel_right] at h₃
    rw [add_comm y x] at h₂
    linear_combination (h₁-h₂-h₃)/2

/-- Crossing intertwines the two local vertices after summing over the site's
intermediate spin. The weight identities reduce to products of two hyperbolic sines. -/
theorem crossing_folded (η u d : ℂ) (hη : sinh η≠0) (x y : Bool) (a b : Pair) :
    (∑ k : Pair, crossingMatrix η u a k * foldedWeight η u d x y k b) =
     ∑ k : Pair, foldedWeight η (-u-η) d x y a k * crossingMatrix η u k b := by
  let v := u-d
  let w := u+d
  have eq₁ := (differences v w η).1
  have eq₂ := (differences v w η).2
  have eq₃ := (differences w v η).1
  have S : v+w=2*u := by dsimp [v,w]; ring
  rw [S] at eq₁ eq₂
  rw [add_comm w v,S] at eq₃
  rw [← mul_add (2 : ℂ) u η] at eq₁ eq₃
  let c := sinh η
  let A := sinh (w+η)/c
  let B := sinh w/c
  let a' := sinh (v+η)/c
  let b' := sinh v/c
  let C := sinh (2*u+η)
  let D := sinh (2*u+2*η)
  have l₁ : A*C=B*D+a'*c := by dsimp [A,B,C,D,a',c]; field_simp [hη]; linear_combination eq₁
  have l₂ : A*a'*c=B*b'*c+C := by
    dsimp [A,B,C,a',b',c]; field_simp [hη]; linear_combination eq₂
  have l₃ : a'*C=b'*D+A*c := by dsimp [A,C,D,a',b',c]; field_simp [hη]; linear_combination eq₃
  have folds (k j : Pair) : foldedWeight η (-u-η) d x y k j=W (-B) (-A) (-b') (-a') x y k j := by
    simp only [foldedWeight,W,weight,bareWeight,A,B,a',b',c,v,w]
    rw [show -u-η-d+η= -(u+d) by ring, show -u-η-d= -(u+d+η) by ring,
      show -u-η+d+η= -(u-d) by ring, show -u-η+d= -(u-d+η) by ring]
    simp only [sinh_neg,neg_div]
  simp_rw [folds]
  exact local_identity a' b' A B c C D l₁ l₂ l₃ x y a b

end XXZ.Bethe.Crossing
