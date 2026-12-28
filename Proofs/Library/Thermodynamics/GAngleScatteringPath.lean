import XXZ.PhaseFourGAngleGroupedSum

/-! Step 69, step69_sum_alt.md §§4–5. Use the concatenation formula to
generate the actual functions of the auxiliary variable x along the
subtraction algorithm. No assumption on their first derivatives is needed. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

structure ScatteringPair where
  u : ℕ
  v : ℕ
  A : ℕ
  B : ℕ
  σ : ℝ
  D : ℝ → ℝ
  E : ℝ → ℝ

namespace ScatteringPair

variable (q : ScatteringPair) (s : ℕ) (z : ℝ)

def left (x : ℝ) := q.A*z - q.σ*q.u*x
def right (x : ℝ) := q.B*z + q.σ*q.v*x

def start (p : ℕ) : ScatteringPair :=
  ⟨1,1,s-p,p,1,fun x => 2*cosh (p*z+x),fun x => 2*cosh ((s-p:ℕ)*z-x)⟩

def flip : ScatteringPair := ⟨q.v,q.u,q.B,q.A,-q.σ,q.E,q.D⟩

def next : ScatteringPair := ⟨q.u+q.v,q.v,q.A-q.B,q.B,q.σ,
  fun x => scatteringD (q.left z x) (q.right z x) (sinh (s*z)) (q.D x) (q.E x) q.σ,q.E⟩

def M (x : ℝ) := scatteringM q.u q.v (q.left z x) (q.right z x) (sinh (s*z)) (q.D x) (q.E x)
def T (x : ℝ) := scatteringT q.u q.v (q.left z x) (q.right z x) q.σ
def t (x : ℝ) := q.σ*sinh (q.left z x)
def r (x : ℝ) := scatteringWeight q.u q.v (q.left z x) (q.right z x)

def sums : PartialSums := ⟨q.M s z 0,deriv (q.M s z) 0,q.T z 0,deriv (q.T z) 0⟩

def row : ScatteringRow := ⟨q.D 0,deriv q.D 0,q.t z 0,deriv (q.t z) 0,
  q.r z 0,deriv (q.r z) 0⟩

structure Valid : Prop where
  hu : 0 < q.u
  hv : 0 < q.v
  ha : 0 < q.A
  hb : 0 < q.B
  coprime : Nat.Coprime q.A q.B
  sum : q.u*q.B+q.v*q.A = s
  sign : q.σ^2 = 1
  dD : DifferentiableAt ℝ q.D 0
  dE : DifferentiableAt ℝ q.E 0
  relation : ∀ x : ℝ, q.D x*sinh (q.right z x)+q.E x*sinh (q.left z x) =
    2*sinh (s*z)*cosh (q.left z x-q.right z x)

theorem left_zero : q.left z 0 = q.A*z := by simp [left]
theorem right_zero : q.right z 0 = q.B*z := by simp [right]

theorem flip_left (x : ℝ) : q.flip.left z x = q.right z x := by
  simp only [flip,left,right]
  ring

theorem flip_right (x : ℝ) : q.flip.right z x = q.left z x := by
  simp only [flip,left,right]
  ring

theorem next_left (h : q.B < q.A) (x : ℝ) :
    (q.next s z).left z x = q.left z x - q.right z x := by
  simp only [left,right,next,Nat.cast_sub h.le,Nat.cast_add]
  ring

theorem next_right (x : ℝ) : (q.next s z).right z x = q.right z x := rfl

theorem left_deriv : HasDerivAt (q.left z) (-q.σ*q.u) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (q.σ*q.u)).const_sub (q.A*z)
  rw [mul_one] at h
  rw [neg_mul]
  exact h

theorem right_deriv : HasDerivAt (q.right z) (q.σ*q.v) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (q.σ*q.v)).const_add (q.B*z)
  rw [mul_one] at h
  exact h

variable {q s z}

theorem start_valid {p : ℕ} (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s) (z : ℝ) :
    (start s z p).Valid s z := by
  refine ⟨by simp [start],by simp [start],Nat.sub_pos_of_lt hs,hp,
    (Nat.coprime_sub_self_left hs.le).mpr hr.symm,?_,by norm_num [start],?_,?_,?_⟩
  · simp [start,Nat.add_sub_of_le hs.le]
  · unfold start
    dsimp
    fun_prop
  · unfold start
    dsimp
    fun_prop
  intro x
  have h : ((s-p:ℕ):ℝ)*z - x + (p*z+x) = s*z := by rw [Nat.cast_sub hs.le]; ring
  have he := scattering_concat_initial (((s-p:ℕ):ℝ)*z-x) (p*z+x)
  rw [h] at he
  simpa only [start,left,right,Nat.cast_one,one_mul] using he

theorem Valid.flip (h : q.Valid s z) : q.flip.Valid s z := by
  refine ⟨h.hv,h.hu,h.hb,h.ha,h.coprime.symm,?_,?_,h.dE,h.dD,?_⟩
  · exact (add_comm _ _).trans h.sum
  · simp only [ScatteringPair.flip,neg_sq,h.sign]
  intro x
  rw [flip_left,flip_right,← neg_sub (q.left z x) (q.right z x),cosh_neg,add_comm]
  exact h.relation x

theorem Valid.next (h : q.Valid s z) (hlt : q.B < q.A) : (q.next s z).Valid s z := by
  refine ⟨Nat.add_pos_left h.hu _,h.hv,Nat.sub_pos_of_lt hlt,h.hb,
    (Nat.coprime_sub_self_left hlt.le).mpr h.coprime,?_,h.sign,?_,h.dE,?_⟩
  · simp only [ScatteringPair.next,Nat.add_mul,add_assoc,← Nat.mul_add,Nat.add_sub_of_le hlt.le]
    exact h.sum
  · have hd := h.dD
    have he := h.dE
    simp only [ScatteringPair.next,scatteringD,left,right]
    fun_prop
  intro x
  rw [next_left _ _ _ hlt,next_right]
  exact scattering_concat_next h.sign (h.relation x)

theorem Valid.dM (h : q.Valid s z) : DifferentiableAt ℝ (q.M s z) 0 := by
  have hd := h.dD
  have he := h.dE
  unfold M scatteringM left right
  fun_prop

theorem dT (q : ScatteringPair) (z : ℝ) : DifferentiableAt ℝ (q.T z) 0 := by
  unfold T scatteringT left right
  fun_prop

theorem dt (q : ScatteringPair) (z : ℝ) : DifferentiableAt ℝ (q.t z) 0 := by
  unfold t left
  fun_prop

theorem dr (q : ScatteringPair) (z : ℝ) : DifferentiableAt ℝ (q.r z) 0 := by
  unfold r scatteringWeight left right
  simp only [div_eq_mul_inv]
  fun_prop

theorem Valid.balanced (h : q.Valid s z) : (q.row z).Balanced (q.sums s z) :=
  ScatteringRow.balanced_of_identity (q:=scatteringQ q.u q.v q.σ (sinh (s*z))) h.dM.hasDerivAt
    (q.dT z).hasDerivAt h.dD.hasDerivAt (q.dt z).hasDerivAt (q.dr z).hasDerivAt
    (Eventually.of_forall fun x => scattering_balance (Nat.cast_pos.mpr h.hu)
      (Nat.cast_pos.mpr h.hv) _ _ _ _ _ _ (h.relation x))

end ScatteringPair
end XXZ.Step70.Angles
