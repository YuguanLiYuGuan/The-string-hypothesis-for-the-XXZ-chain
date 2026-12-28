import ReadCycBlock
import StringsIX.CoreOriginal

/-! Restrict the exchange relation to the interior auxiliary heights.
Conjugating the two ordered L products changes w to w + η. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

theorem core_mul (A B : Blocks c c.s) (h : B.submatrix c.terminal c.enter = 0) :
    (A * B).submatrix c.enter c.enter =
      A.submatrix c.enter c.enter * B.submatrix c.enter c.enter := by
  ext i j k l
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.sum_apply]
  apply Resonance.Model.sum_inside (c:=c)
  intro a
  have hb : B (c.terminal a) (c.enter j) = 0 :=
    congrArg (fun M : Matrix Bool c.Core (Mat c.s) => M a j) h
  simp [hb]

theorem first_preserves (e r w : ℂ) (x y : Bool) :
    (first c c.s e r w x y).submatrix c.terminal c.enter = 0 := by
  apply Matrix.ext
  intro a j
  have hj := (c.interior_enter j a).symm
  simp [first,c.block_terminal,hj]

theorem scale_block (hp : c.p.Coprime c.s) (w : ℂ) (x y : Bool) (i j : c.Core) :
    Spin.p (c.eta 0) 1 / c.midWeight i *
      Spin.Pass.block c.s (c.eta 0) w x y (c.enter i) (c.enter j) =
    Spin.Pass.block (c.s-2) (c.eta 0) (w+c.eta 0) x y i j *
      (Spin.p (c.eta 0) 1 / c.midWeight j) := by
  have hi := c.midWeight_ne hp i
  have hj := c.midWeight_ne hp j
  field_simp
  linear_combination Spin.p (c.eta 0) 1 * c.block_core w x y i j

theorem first_J (hp : c.p.Coprime c.s) (e r w : ℂ) (x y : Bool) :
    J c * (first c c.s e r w x y).submatrix c.enter c.enter =
      first c (c.s-2) e r (w+c.eta 0) x y * J c := by
  apply Matrix.ext
  intro i j
  rw [J,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one]
  simp only [Matrix.submatrix_apply,first,Matrix.of_apply,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scale_block c hp,mul_comm]

theorem second_J (hp : c.p.Coprime c.s) (e r w : ℂ) (x y : Bool) :
    J c * (second c c.s e r w x y).submatrix c.enter c.enter =
      second c (c.s-2) e r (w+c.eta 0) x y * J c := by
  apply Matrix.ext
  intro i j
  rw [J,Matrix.diagonal_mul,Matrix.mul_diagonal,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one]
  simp only [Matrix.submatrix_apply,second,Matrix.of_apply,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [scale_block c hp,mul_comm]

theorem restrict_exchange (hp : c.p.Coprime c.s) (e v r w : ℂ) (x y : Bool)
    (h : R c e v c.s * first c c.s e r w x y =
      second c c.s e r w x y * R c e v c.s) :
    let M := J c * (R c e v c.s).submatrix c.enter c.enter * invJ c
    M * first c (c.s-2) e r (w+c.eta 0) x y =
      second c (c.s-2) e r (w+c.eta 0) x y * M := by
  have he := congrArg (fun A : Blocks c c.s => A.submatrix c.enter c.enter) h
  rw [core_mul c _ _ (first_preserves c e r w x y),
    core_mul c _ _ (preserves c hp e v)] at he
  have hi :
      invJ c * first c (c.s-2) e r (w+c.eta 0) x y =
        (first c c.s e r w x y).submatrix c.enter c.enter * invJ c := by
    have ht := congrArg (fun A => invJ c * A * invJ c) (first_J c hp e r w x y)
    simp only [← Matrix.mul_assoc,(inverse c hp).2,one_mul] at ht
    rw [Matrix.mul_assoc _ (J c) (invJ c),(inverse c hp).1,mul_one] at ht
    exact ht.symm
  dsimp only
  rw [Matrix.mul_assoc _ (invJ c),hi,← Matrix.mul_assoc _ _ (invJ c),
    Matrix.mul_assoc (J c) _ _,he,← Matrix.mul_assoc (J c),second_J c hp]
  simp only [Matrix.mul_assoc]

#print axioms first_J
#print axioms second_J
#print axioms restrict_exchange
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
