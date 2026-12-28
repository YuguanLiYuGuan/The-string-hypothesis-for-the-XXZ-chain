import StringsIX.ReturnIXOperator

/-! Proposition 5.6, variation of the auxiliary highest weight, with
truncation at height s. Only the row at height zero contributes at
first order. The physical sites may be read in any fixed order. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 490000
variable (c : Model)
open XXZ.StringsIX.Returns

/-- At input up the diagonal and off-diagonal coefficients contain the
varying highest weight. The last row is auxiliary to the calculation;
we restrict to heights 0,...,s-1 in the returned product. -/
def highestRaw (xy : Letter) (e : ℂ) (i j : c.Height) : ℂ :=
  let v := (c.w-e)/2
  let d := i.val*c.eta 0
  let a := if xy.1 then sinh (v+d) else sinh (v+e/2-d)
  let b := if xy.1 then sinh (e/2-d) else sinh d
  a * (if (i,xy.1) = (j,xy.2) then 1 else 0) +
  b * (if Spin.opposite (M:=c.s) (i,xy.1) = (j,xy.2) then 1 else 0)

def highestSigned (xy : Letter) (e : ℂ) : EndSpace c.s :=
  Matrix.of fun i j => (c.scale e)⁻¹ * (c.highestRaw xy e i j * c.inputD false xy)

theorem highest_smooth : Smooth c.highestSigned := by
  intro xy i j
  apply DifferentiableAt.mul
    (c.a_scale.inv (by rw [scale_zero]; exact c.bulk_ne)).differentiableAt
  change DifferentiableAt ℂ (fun e => c.highestRaw xy e i j * c.inputD false xy) 0
  rcases xy with ⟨x,y⟩
  cases x <;> simp only [highestRaw, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem highest_shift (e x : ℂ) (i : c.Height) (hi : i.val*c.eta e = i.val*c.eta 0) :
    sinh (x+((c.s-i.val:ℕ):ℂ)*c.eta e) =
      sinh (x+e/2-i.val*c.eta 0) * c.phase := by
  rw [Nat.cast_sub (by omega : i.val ≤ c.s), sub_mul,c.shift,hi,
    show x+(c.p*(Real.pi:ℂ)*I+e/2-i.val*c.eta 0) =
      x+e/2-i.val*c.eta 0+c.p*(Real.pi:ℂ)*I by ring,
    Ends.sinh_period,phase,mul_comm]

theorem highest_eq (e : ℂ) (xy : Letter) (i j : c.Height)
    (hi : i.val*c.eta e = i.val*c.eta 0) :
    c.highestSigned xy e i j = c.localBlock xy e i j := by
  have h := c.highest_shift e ((c.w-e)/2) i hi
  have h' := c.highest_shift e 0 i hi
  simp only [zero_add] at h'
  rcases xy with ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [highestSigned,highestRaw,inputD,spinSign,localBlock,block,Spin.L,
      Spin.depth,Spin.opposite,Spin.S,Spin.p,Matrix.smul_apply,Matrix.of_apply,
      Bool.false_eq_true,↓reduceIte,show c.s-(c.s-i.val)=i.val by omega,h,h',hi] <;>
    simp

theorem highest_origin : origin c.highestSigned = origin c.localBlock := by
  funext x
  ext i j
  exact c.highest_eq 0 x i j rfl

theorem highest_end (x : Letter) (j : c.Height) :
    derivM (c.highestSigned x) (c.terminal false) j =
      derivM (c.localBlock x) (c.terminal false) j := by
  exact congrArg (fun f : ℂ → ℂ => deriv f 0)
    (funext fun e => c.highest_eq e x (c.terminal false) j (by simp [terminal]))
#print axioms highest_smooth
#print axioms highest_eq
#print axioms highest_origin
#print axioms highest_end

theorem highest_product (w : List Letter) :
    derivM (Returns.product c.highestSigned w) (c.terminal false) (c.terminal false) =
    derivM (Returns.product c.localBlock w) (c.terminal false) (c.terminal false) := by
  have ha : EndRow (origin c.localBlock) (c.terminal false) (c.stay false) := c.end_row false
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [c.highest_smooth.derivative,c.smoothBlock.derivative,c.highest_origin,
      Matrix.add_apply,Matrix.add_apply,ha.mul,ha.mul,ih]
    simp only [Matrix.mul_apply,c.highest_end]

def highestFull (xy : Letter) (e : ℂ) : EndSpace c.s :=
  Matrix.of fun i j => (c.scale e)⁻¹ * c.highestRaw xy e i j

theorem highest_signed_run (w : List Letter) (e : ℂ) :
    Returns.product c.highestFull w e =
      scalar (c.inputD false) w • Returns.product c.highestSigned w e := by
  induction w with
  | nil => simp [Returns.product,run_nil,scalar_nil]
  | cons x w ih =>
    have he : c.highestFull x e = c.inputD false x • c.highestSigned x e := by
      ext i j
      simp only [highestFull,highestSigned,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
        inputD]
      rw [mul_left_comm,← mul_assoc (c.spinSign false x.2),mul_comm (c.spinSign false x.2),
        mul_assoc,c.spinSign_sq,mul_one]
    change c.highestFull x e * Returns.product c.highestFull w e =
      _ • (c.highestSigned x e * Returns.product c.highestSigned w e)
    rw [he,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,scalar_cons]

theorem highest_return (w : List Letter) :
    HasDerivAt (fun e => Returns.product c.highestFull w e (c.terminal false) (c.terminal false))
      (c.returnSum false w) 0 := by
  have ha : EndRow (origin c.localBlock) (c.terminal false) (c.stay false) := c.end_row false
  have hb : EndRow (origin c.localBlock) (c.terminal (!false)) (c.stay (!false)) :=
    c.end_row (!false)
  have h := (c.highest_smooth.diff_product w (c.terminal false)
    (c.terminal false)).hasDerivAt.const_mul (scalar (c.inputD false) w)
  simp only [c.highest_signed_run, Matrix.smul_apply,smul_eq_mul]
  rw [← c.translated_sign,← derivative_returns c.smoothBlock ha hb (c.terminal_ne false),
    ← c.highest_product,mul_comm]
  exact h

#print axioms highest_product
#print axioms highest_signed_run
#print axioms highest_return

def highest (xy : Letter) (e : ℂ) : Sq (Fin c.s) :=
  (c.highestFull xy e).submatrix Fin.castSucc Fin.castSucc

theorem highest_last (xy : Letter) (e : ℂ) (j : Fin c.s) :
    c.highestFull xy e (Fin.last c.s) j.castSucc = 0 := by
  rcases xy with ⟨x,y⟩
  cases x <;> cases y <;>
    simp [highestFull,highestRaw,Spin.opposite,c.last_zero,
      Fin.ext_iff,show c.s ≠ j.val by omega]

theorem highest_column (w : List Letter) (e : ℂ) (j : Fin c.s) :
    Returns.product c.highestFull w e (Fin.last c.s) j.castSucc = 0 := by
  induction w with
  | nil =>
    rw [Returns.product,run_nil,Matrix.one_apply_ne]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_last,Fin.val_castSucc] at this
    omega
  | cons x w ih =>
    change (c.highestFull x e * Returns.product c.highestFull w e) _ _ = _
    rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
    simp [highest_last,ih]

theorem highest_restrict (w : List Letter) (e : ℂ) (i j : Fin c.s) :
    Returns.product c.highest w e i j =
      Returns.product c.highestFull w e i.castSucc j.castSucc := by
  induction w generalizing i with
  | nil => simp [Returns.product,run_nil,Matrix.one_apply]
  | cons x w ih =>
    change (c.highest x e * Returns.product c.highest w e) _ _ =
      (c.highestFull x e * Returns.product c.highestFull w e) _ _
    rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_castSucc (n:=c.s),c.highest_column,
      mul_zero,add_zero]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun z => c.highest x e i k * z) (ih k)

def topHeight : Fin c.s := ⟨0,c.hs⟩
def highestPass {n : ℕ} (π : Equiv.Perm (Fin n)) (e : ℂ) : Product.Physical n :=
  Matrix.of fun x y => Returns.product c.highest (letters π x y) e c.topHeight c.topHeight

theorem highestPass_deriv {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Bits n) :
    HasDerivAt (fun e => c.highestPass π e x y) (c.returnOp false π x y) 0 := by
  simp only [highestPass,Matrix.of_apply,c.highest_restrict]
  exact c.highest_return (letters π x y)

theorem highestPass_start {n : ℕ} (π : Equiv.Perm (Fin n)) :
    c.highestPass π 0 = 1 := by
  ext x y
  have he := congrArg (fun M : Product.Physical n => M x y)
    (c.endpoint_pass π false)
  change c.normPass π (c.terminal false) (c.terminal false) 0 x y = _ at he
  rw [c.pass_entry] at he
  have hd := congrArg (fun M : Product.Physical n => M x y) (c.diagonalD_sq false n)
  change (c.diagonalD false n * c.diagonalD false n) x y = _ at hd
  rw [show c.diagonalD false n = Matrix.diagonal (c.bitSign false) from rfl,
    Matrix.mul_diagonal] at hd
  rw [highestPass,Matrix.of_apply,c.highest_restrict,c.highest_signed_run,
    Matrix.smul_apply,smul_eq_mul,scalar_letters,mul_comm]
  change run (origin c.highestSigned) (letters π x y) (c.terminal false)
    (c.terminal false) * c.bitSign false y = _
  rw [c.highest_origin]
  exact (congrArg (fun t => t * c.bitSign false y) he).trans hd

#print axioms highest_last
#print axioms highest_column
#print axioms highest_restrict
#print axioms highestPass_deriv
#print axioms highestPass_start

end XXZ.StringsIX.Resonance.Model
end
