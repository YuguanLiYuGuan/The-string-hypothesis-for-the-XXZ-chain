import XXZ.BetheInhomogeneousTransfer

/-! The three-spin Yang–Baxter equation and the reflection equation for the double row. -/

namespace XXZ.BetheFusion

noncomputable section

/-- Coordinate amplitudes on an auxiliary spin and two adjacent physical spins.
The value true denotes a down spin. -/
abbrev Amplitude := Bool → Bool → Bool → ℂ

/-- The six-vertex R matrix on the auxiliary spin and the first site. -/
def first (a b c : ℂ) (v : Amplitude) : Amplitude :=
  fun s x y => if s = x then a * v s x y else b * v s x y + c * v x s y

/-- The six-vertex R matrix on the auxiliary spin and the second site. -/
def second (a b c : ℂ) (v : Amplitude) : Amplitude :=
  fun s x y => if s = y then a * v s x y else b * v s x y + c * v y x s

def physical (a b c : ℂ) (v : Amplitude) : Amplitude :=
  fun s x y => if x = y then a*v s x y else b*v s x y + c*v s y x

set_option maxHeartbeats 2000000 in
/-- Yang--Baxter equation for the unnormalised trigonometric six-vertex
matrix, on three spins and with arbitrary complex spectral parameters. -/
theorem yangBaxter (u v η : ℂ) (w : Amplitude) :
    first (Complex.sinh (u-v+η)) (Complex.sinh (u-v)) (Complex.sinh η)
      (second (Complex.sinh (u+η)) (Complex.sinh u) (Complex.sinh η)
        (physical (Complex.sinh (v+η)) (Complex.sinh v) (Complex.sinh η) w)) =
    physical (Complex.sinh (v+η)) (Complex.sinh v) (Complex.sinh η)
      (second (Complex.sinh (u+η)) (Complex.sinh u) (Complex.sinh η)
        (first (Complex.sinh (u-v+η)) (Complex.sinh (u-v)) (Complex.sinh η) w)) := by
  funext s x y
  cases s <;> cases x <;> cases y <;>
    simp [first, second, physical, Complex.sinh_add, Complex.sinh_sub,
      Complex.cosh_sub] <;> ring_nf <;> simp only [Complex.cosh_sq] <;> ring

theorem weight_identity (u η : ℂ) :
    Complex.sinh u ^ 2 - Complex.sinh η ^ 2 =
      Complex.sinh (u+η) * Complex.sinh (u-η) := by
  rw [Complex.sinh_add, Complex.sinh_sub]
  linear_combination -(Complex.sinh u)^2 * Complex.cosh_sq_sub_sinh_sq η +
    (Complex.sinh η)^2 * Complex.cosh_sq_sub_sinh_sq u

def RespectsScale (row : Amplitude → Amplitude) : Prop :=
  ∀ (v : Amplitude) (k : ℂ),
    row (fun s x y => v s x y * k) = fun s x y => row v s x y * k

theorem first_respectsScale (a b c : ℂ) : RespectsScale (first a b c) := by
  intro v k
  funext s x y
  by_cases h : s = x <;> simp [first, h] <;> ring

theorem second_respectsScale (a b c : ℂ) : RespectsScale (second a b c) := by
  intro v k
  funext s x y
  by_cases h : s = y <;> simp [second, h] <;> ring

end
end XXZ.BetheFusion

noncomputable section
open Complex
namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

private def splice (x : I → Bool) (a b c : I) (s t r : Bool) (i : I) : Bool :=
  if i=a then s else if i=b then t else if i=c then r else x i

private def restrict3 (x : I → Bool) (a b c : I) (w : SpinAmplitudes I) :
    BetheFusion.Amplitude := fun s t r => w (splice x a b c s t r)

private theorem splice_initial (x : I → Bool) (a b c : I) :
    splice x a b c (x a) (x b) (x c) = x := by
  funext i
  simp only [splice]
  split_ifs <;> subst_vars <;> rfl

private theorem splice_swap (x : I → Bool) {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s t r : Bool) :
    (splice x a b c s t r ∘ Equiv.swap a b = splice x a b c t s r) ∧
    (splice x a b c s t r ∘ Equiv.swap a c = splice x a b c r t s) ∧
    (splice x a b c s t r ∘ Equiv.swap b c = splice x a b c s r t) := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;>
    by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;>
    simp_all [Function.comp_def,splice,Equiv.swap_apply_def,Ne.symm ab,Ne.symm ac,Ne.symm bc]

private theorem restriction (x : I → Bool) {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {η : ℂ} (hη : sinh η ≠ 0)
    (u : ℂ) (w : SpinAmplitudes I) :
    let f := restrict3 x a b c
    let A := sinh (u+η)
    let B := sinh u
    let C := sinh η
    f (spinR a b η u w) = (fun s t r => BetheFusion.first A B C (f w) s t r * C⁻¹) ∧
    f (spinR a c η u w) = (fun s t r => BetheFusion.second A B C (f w) s t r * C⁻¹) ∧
    f (spinR b c η u w) = (fun s t r => BetheFusion.physical A B C (f w) s t r * C⁻¹) := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> funext s t r
  all_goals
    obtain ⟨h₁,h₂,h₃⟩ := splice_swap x ab ac bc s t r
    simp only [restrict3,spinR,localR,swapSpin,BetheFusion.first,BetheFusion.second,BetheFusion.physical,h₁,h₂,h₃]
    simp only [splice,ite_eq_left rfl,ite_eq_right ab.symm,ite_eq_right ac.symm,ite_eq_right bc.symm]
    split_ifs <;> field_simp [hη] <;> ring

private theorem physical_scale (a b c : ℂ) : BetheFusion.RespectsScale (BetheFusion.physical a b c) := by
  intro v k
  funext s x y
  by_cases h : x=y <;> simp [BetheFusion.physical,h] <;> ring

/-- Yang--Baxter equation on arbitrary physical spin configurations.
The remaining spin coordinates may be entangled with the three displayed sites. -/
theorem spinR_yangBaxter {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {η : ℂ} (hη : sinh η ≠ 0) (u v : ℂ) :
    spinR a b η (u-v) * (spinR a c η u * spinR b c η v) =
      spinR b c η v * (spinR a c η u * spinR a b η (u-v)) := by
  funext w x
  let f := restrict3 x a b c
  have lift (p q : SpinAmplitudes I) (h : f p = f q) : p x = q x := by
    simpa [f,restrict3,splice_initial] using congrFun (congrFun (congrFun h (x a)) (x b)) (x c)
  apply lift
  change restrict3 x a b c (spinR a b η (u-v) (spinR a c η u (spinR b c η v w))) =
    restrict3 x a b c (spinR b c η v (spinR a c η u (spinR a b η (u-v) w)))
  rw [(restriction x ab ac bc hη (u-v) _).1,(restriction x ab ac bc hη v _).2.2]
  rw [(restriction x ab ac bc hη u _).2.1,(restriction x ab ac bc hη u _).2.1]
  rw [(restriction x ab ac bc hη v w).2.2,(restriction x ab ac bc hη (u-v) w).1]
  have fscale (a b c t : ℂ) (v : BetheFusion.Amplitude) :
      BetheFusion.first a b c (fun i j k => v i j k*t) =
      (fun i j k => BetheFusion.first a b c v i j k*t) :=
    BetheFusion.first_respectsScale a b c v t
  have sscale (a b c t : ℂ) (v : BetheFusion.Amplitude) :
      BetheFusion.second a b c (fun i j k => v i j k*t) =
      (fun i j k => BetheFusion.second a b c v i j k*t) :=
    BetheFusion.second_respectsScale a b c v t
  have pscale (a b c t : ℂ) (v : BetheFusion.Amplitude) :
      BetheFusion.physical a b c (fun i j k => v i j k*t) =
      (fun i j k => BetheFusion.physical a b c v i j k*t) :=
    physical_scale a b c v t
  simp only [sscale,fscale,pscale,BetheFusion.yangBaxter]

/-- Matrices acting on disjoint pairs of spins commute on the full chain. -/
theorem spinR_disjoint {a b c d : I} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (η u v : ℂ) :
    Commute (spinR a b η u) (spinR c d η v) := by
  change _ * _ = _ * _
  funext w x
  have cross : (x ∘ Equiv.swap a b) ∘ Equiv.swap c d =
      (x ∘ Equiv.swap c d) ∘ Equiv.swap a b := by
    funext i
    by_cases ha : i=a <;> by_cases hb : i=b <;> by_cases hc : i=c <;> by_cases hd : i=d <;>
      simp_all [Function.comp_def,Equiv.swap_apply_def,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd]
  change localR a b η u (localR c d η v w) x = localR c d η v (localR a b η u w) x
  simp only [localR,swapSpin,cross]
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ac ad,
    Equiv.swap_apply_of_ne_of_ne bc bd,Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm,
    Equiv.swap_apply_of_ne_of_ne ad.symm bd.symm]
  split_ifs <;> ring

theorem spinR_commute (a b : I) (η u v : ℂ) : Commute (spinR a b η u) (spinR a b η v) := by
  change _ * _ = _ * _
  funext w x
  change localR a b η u (localR a b η v w) x = localR a b η v (localR a b η u w) x
  by_cases eq : x a=x b
  · simp [localR,eq,mul_left_comm]
  · simp only [localR,eq,ite_false,swapSpin,Function.comp_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right,Ne.symm eq,ite_false]
    ring

/-- The physical inhomogeneous double row before tracing the auxiliary spin. -/
def doubleRowOp (a : I) (η : ℂ) (δ : I → ℂ) (sites : List I) (u : ℂ) :
    Function.End (SpinAmplitudes I) := inhomogeneousSpinRow a η δ sites u

private theorem row_cons (a c : I) (η u : ℂ) (δ : I → ℂ) (sites : List I) :
    doubleRowOp a η δ (c::sites) u =
      spinR a c η (u-δ c) * (doubleRowOp a η δ sites u * spinR a c η (u+δ c)) := rfl

theorem doubleRowOp_disjoint {a b c : I} (ab : a≠b) (ac : a≠c)
    (sites : List I) (bn : b ∉ sites) (cn : c ∉ sites)
    (δ : I → ℂ) (η u v : ℂ) : Commute (doubleRowOp a η δ sites u) (spinR b c η v) := by
  induction sites with
  | nil => exact Commute.one_left _
  | cons j js ih =>
    obtain ⟨bj,bn'⟩ : b≠j ∧ b ∉ js := by simpa using bn
    obtain ⟨cj,cn'⟩ : c≠j ∧ c ∉ js := by simpa using cn
    rw [row_cons]
    exact (spinR_disjoint ab ac bj.symm cj.symm _ _ _).mul_left
      ((ih bn' cn').mul_left (spinR_disjoint ab ac bj.symm cj.symm _ _ _))

private theorem dress {G : Type*} [Monoid G] (r s A B C D U V : G)
    (rAB : r*(A*B)=B*(A*r)) (rCD : r*(C*D)=D*(C*r))
    (sCB : C*(s*B)=B*(s*C)) (sAD : A*(s*D)=D*(s*A))
    (UB : Commute U B) (UD : Commute U D) (VA : Commute V A) (VC : Commute V C)
    (uv : r*(U*(s*V))=V*(s*(U*r))) :
    r*((A*(U*C))*(s*(B*(V*D)))) = (B*(V*D))*(s*((A*(U*C))*r)) := by
  have two {i j k l : G} (h : i*j=k*l) (x : G) : i*(j*x)=k*(l*x) := by
    simpa only [mul_assoc] using congrArg (· * x) h
  have three {i j k l m n : G} (h : i*(j*k)=l*(m*n)) (x : G) :
      i*(j*(k*x))=l*(m*(n*x)) := by simpa only [mul_assoc] using congrArg (· * x) h
  simp only [mul_assoc]
  rw [three sCB, two UB.eq, two VC.symm.eq, three rAB]
  have huv (x : G) : r*(U*(s*(V*x)))=V*(s*(U*(r*x))) := by
    simpa only [mul_assoc] using congrArg (· * x) uv
  rw [huv, rCD, two VA.symm.eq, two UD.eq, three sAD]

/-- Reflection equation for two auxiliary spins and the complete physical
double row, for arbitrary chain length, complex shifts, and complex spectral parameters. -/
theorem physical_reflection_equation {a b : I} (ab : a≠b) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (sites : List I) (distinct : sites.Nodup) (an : a ∉ sites) (bn : b ∉ sites)
    (u v : ℂ) :
    spinR a b η (u-v)*(doubleRowOp a η δ sites u*(spinR a b η (u+v)*doubleRowOp b η δ sites v)) =
    doubleRowOp b η δ sites v*(spinR a b η (u+v)*(doubleRowOp a η δ sites u*spinR a b η (u-v))) := by
  induction sites with
  | nil =>
    change _ * (1 * (_ * 1)) = 1 * (_ * (1 * _))
    simpa only [mul_one,one_mul] using (spinR_commute a b η (u-v) (u+v)).eq
  | cons c cs ih =>
    obtain ⟨ac,an'⟩ : a≠c ∧ a ∉ cs := by simpa using an
    obtain ⟨bc,bn'⟩ : b≠c ∧ b ∉ cs := by simpa using bn
    obtain ⟨cn,ds⟩ := List.nodup_cons.mp distinct
    rw [row_cons,row_cons]
    apply dress
    · simpa only [sub_sub_sub_cancel_right] using spinR_yangBaxter ab ac bc hη (u-δ c) (v-δ c)
    · simpa only [add_sub_add_right_eq_sub] using spinR_yangBaxter ab ac bc hη (u+δ c) (v+δ c)
    · have eq := spinR_yangBaxter ac ab bc.symm hη (u+v) (v-δ c)
      rw [spinR_symm c b] at eq
      simpa only [show u+v-(v-δ c)=u+δ c by ring] using eq
    · have eq := spinR_yangBaxter ac ab bc.symm hη (u+v) (v+δ c)
      rw [spinR_symm c b] at eq
      simpa only [show u+v-(v+δ c)=u-δ c by ring] using eq
    · exact doubleRowOp_disjoint ab ac cs bn' cn _ _ _ _
    · exact doubleRowOp_disjoint ab ac cs bn' cn _ _ _ _
    · exact doubleRowOp_disjoint ab.symm bc cs an' cn _ _ _ _
    · exact doubleRowOp_disjoint ab.symm bc cs an' cn _ _ _ _
    · exact ih ds an' bn'

end XXZ.Bethe
