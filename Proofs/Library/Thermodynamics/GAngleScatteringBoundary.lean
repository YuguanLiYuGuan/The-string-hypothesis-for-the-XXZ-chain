import XXZ.PhaseFourGAngleScatteringPath

/-! Step 69, step69_sum_alt.md (6)–(9). Differentiate the two partial-sum
recurrences and check both endpoints, including the derivative of (7). -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Angles.ScatteringPair

variable {q : ScatteringPair} {z : ℝ} {s : ℕ}

private theorem subtract_remainder {a b c : ℝ} (h : a-b = c) : b = a-c := by linarith

theorem Valid.M_next (h : q.Valid s z) (hlt : q.B < q.A) (hz : 0 < z) :
    (q.next s z).M s z =ᶠ[𝓝 0] fun x => q.M s z x - q.D x*q.r z x := by
  have hp : 0 < q.right z 0 := by
    rw [right_zero]
    exact mul_pos (Nat.cast_pos.mpr h.hb) hz
  filter_upwards [(q.right_deriv z).continuousAt.eventually (lt_mem_nhds hp)] with x hx
  have hW := (h.next hlt).relation x
  rw [next_left _ _ _ hlt,next_right,show q.left z x - q.right z x - q.right z x =
    q.left z x - 2*q.right z x by ring] at hW
  have h7 := scattering_concat hx (h.relation x) hW
  have he := scatteringM_sub (Nat.cast_pos.mpr h.hu) (Nat.cast_pos.mpr h.hv) h7
  rw [M,next_left _ _ _ hlt,next_right]
  simp only [ScatteringPair.next,Nat.cast_add]
  exact subtract_remainder he

theorem Valid.T_next (h : q.Valid s z) (hlt : q.B < q.A) :
    (q.next s z).T z = fun x => q.T z x - q.t z x*q.r z x := by
  ext x
  have he := scatteringT_sub (Nat.cast_pos.mpr h.hu) (Nat.cast_pos.mpr h.hv)
    (q.left z x) (q.right z x) q.σ
  rw [T,next_left _ _ _ hlt,next_right]
  simp only [ScatteringPair.next,Nat.cast_add]
  exact subtract_remainder he

theorem Valid.sums_next (h : q.Valid s z) (hlt : q.B < q.A) (hz : 0 < z) :
    (q.next s z).sums s z = (q.row z).next (q.sums s z) := by
  have hM := h.M_next hlt hz
  have hT := h.T_next hlt
  have dm := h.dM.hasDerivAt.sub (h.dD.hasDerivAt.mul (q.dr z).hasDerivAt)
  have dt' := (q.dT z).hasDerivAt.sub ((q.dt z).hasDerivAt.mul (q.dr z).hasDerivAt)
  simp only [sums,row,ScatteringRow.next,PartialSums.mk.injEq]
  refine ⟨hM.self_of_nhds,?_,?_,?_⟩
  · exact (dm.congr_of_eventuallyEq hM).deriv
  · rw [hT]
  · rw [hT]
    exact dt'.deriv

theorem flip_sums (q : ScatteringPair) (s : ℕ) (z : ℝ) :
    q.flip.sums s z = q.sums s z := by
  have hM : q.flip.M s z = q.M s z := by
    ext x
    rw [M,flip_left,flip_right,M]
    simp only [scatteringM,flip,add_comm (q.v:ℝ) q.u]
    ring
  have hT : q.flip.T z = q.T z := by
    ext x
    rw [T,flip_left,flip_right,T]
    simp only [scatteringT,flip,add_comm (q.v:ℝ) q.u]
    ring
  rw [sums,hM,hT,sums]

def last (q : ScatteringPair) : EndRows :=
  ⟨q.u,q.v,q.σ,q.D 0,q.E 0,deriv q.D 0,deriv q.E 0⟩

theorem T_deriv (q : ScatteringPair) (z : ℝ) :
    deriv (q.T z) 0 = q.σ * (
      q.last.a * (2*sinh (q.A*z)*(cosh (q.A*z)*(-q.σ*q.u))) -
      q.last.b * (2*sinh (q.B*z)*(cosh (q.B*z)*(q.σ*q.v)))) := by
  have h := ((((q.left_deriv z).sinh.pow 2).const_mul q.last.a).sub
    (((q.right_deriv z).sinh.pow 2).const_mul q.last.b)).const_mul q.σ
  simp only [left_zero,right_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at h
  exact h.deriv

theorem Valid.M_deriv (h : q.Valid s z) :
    deriv (q.M s z) 0 =
      (q.last.a * deriv q.D 0 * sinh (q.A*z) + q.last.a * q.D 0 * (cosh (q.A*z)*(-q.σ*q.u))) +
      (q.last.b * deriv q.E 0 * sinh (q.B*z) + q.last.b * q.E 0 * (cosh (q.B*z)*(q.σ*q.v))) := by
  have hm := ((hasDerivAt_const (0:ℝ) (4*sinh (s*z)/((q.u:ℝ)+q.v))).add
    ((h.dD.hasDerivAt.const_mul q.last.a).mul (q.left_deriv z).sinh)).add
      ((h.dE.hasDerivAt.const_mul q.last.b).mul (q.right_deriv z).sinh)
  simp only [left_zero,right_zero,zero_add] at hm
  exact hm.deriv

theorem start_sums {p : ℕ} (hs : p < s) (z : ℝ) :
    (start s z p).sums s z = initialSums ((s-p:ℕ)*z) (p*z) := by
  have hm : (start s z p).M s z = fun _ => 4*sinh (s*z) := by
    ext x
    have h := scatteringM_initial (((s-p:ℕ):ℝ)*z-x) (p*z+x)
    have h0 : ((s-p:ℕ):ℝ)*z - x + (p*z+x) = s*z := by rw [Nat.cast_sub hs.le]; ring
    rw [h0] at h
    simpa only [M,start,left,right,Nat.cast_one,one_mul] using h
  have h0 : ((s-p:ℕ):ℝ)*z + p*z = s*z := by rw [Nat.cast_sub hs.le]; ring
  simp only [sums,initialSums,PartialSums.mk.injEq,hm,deriv_const,T_deriv,h0]
  refine ⟨trivial,trivial,?_,?_⟩
  · simp only [T,left_zero,right_zero,start,Nat.cast_one,scatteringT_initial]
  · simp only [last,start,EndRows.a,EndRows.b,Nat.cast_one,sinh_two_mul]
    ring

theorem Valid.tie (h : q.Valid s z) (he : q.A = q.B) : q.A = 1 ∧ q.B = 1 := by
  have hc := h.coprime
  rw [he] at hc
  have hb : q.B = 1 := by simpa using hc
  exact ⟨he.trans hb,hb⟩

theorem Valid.last_valid (h : q.Valid s z) (he : q.A = q.B) :
    q.last.Valid s (sinh z) (cosh z) (sinh (s*z)) := by
  obtain ⟨ha,hb⟩ := h.tie he
  refine ⟨Nat.cast_pos.mpr h.hu,Nat.cast_pos.mpr h.hv,?_,h.sign,?_,?_⟩
  · have hs := h.sum
    rw [ha,hb,mul_one,mul_one] at hs
    simp only [last,← Nat.cast_add,hs]
  · have hr := h.relation 0
    simp only [left_zero,right_zero,ha,hb,Nat.cast_one,one_mul,sub_self,cosh_zero,mul_one] at hr
    simp only [last]
    linarith
  · have hd := (h.dD.hasDerivAt.mul (q.right_deriv z).sinh).add
      (h.dE.hasDerivAt.mul (q.left_deriv z).sinh)
    have ht := (((q.left_deriv z).sub (q.right_deriv z)).cosh).const_mul (2*sinh (s*z))
    have heq : (fun x => q.D x*sinh (q.right z x)+q.E x*sinh (q.left z x)) =ᶠ[𝓝 0]
        fun x => 2*sinh (s*z)*cosh (q.left z x-q.right z x) := Eventually.of_forall h.relation
    have hu := hd.unique (ht.congr_of_eventuallyEq heq)
    simp only [Pi.sub_apply,left_zero,right_zero,ha,hb,Nat.cast_one,one_mul,sub_self,sinh_zero,
      zero_mul,mul_zero] at hu
    simp only [last]
    linarith

theorem Valid.last_sums (h : q.Valid s z) (he : q.A = q.B) :
    q.sums s z = q.last.sums (q.M s z 0) (sinh z) (cosh z) := by
  obtain ⟨ha,hb⟩ := h.tie he
  simp only [sums,EndRows.sums,PartialSums.mk.injEq,h.M_deriv,T_deriv,T,
    scatteringT,left_zero,right_zero,last,EndRows.a,EndRows.b,ha,hb,Nat.cast_one,one_mul]
  refine ⟨trivial,?_,?_,?_⟩
  · ring
  · ring
  · linear_combination -2*((2*(q.v:ℝ)/(q.u*((q.u:ℝ)+q.v)))*q.u+
      (2*(q.u:ℝ)/(q.v*((q.u:ℝ)+q.v)))*q.v)*sinh z*cosh z*h.sign

end XXZ.Step70.Angles.ScatteringPair
