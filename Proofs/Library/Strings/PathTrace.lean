import StringsIX.PathTable

/-! Normalized trace of the local insertion at the infinite
temperature origin in Lemma 5.1. The variable of differentiation
is ζ, hence the factor 1/2 in the one-site derivative.
The computation uses the inverse of the actual L matrix. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Step61.Site.Fusion.Spin Finset Matrix Complex
set_option maxHeartbeats 560000

variable (M : ℕ) (η v : ℂ)

def endpoint := v + ((M+1:ℕ):ℂ)*η
def g := sinh (endpoint M η v) * sinh v

def slope : Matrix (State M) (State M) ℂ :=
  diagonal fun q => cosh (v+η+((M-depth q:ℕ):ℂ)*η)/2

theorem slope_entry (q r : State M) :
    HasDerivAt (fun w : ℂ => L M η (v+w/2+η) q r) (slope M η v q r) 0 := by
  have hd := ((((hasDerivAt_id' (0:ℂ)).div_const 2).const_add v).add_const η).add_const
    (((M-depth q:ℕ):ℂ)*η)
  have he := (hd.csinh.mul_const (if q = r then (1:ℂ) else 0)).add_const
    (Step61.Site.Fusion.Spin.p η (depth q) * (if opposite q = r then (1:ℂ) else 0))
  unfold slope
  rw [diagonal_apply]
  convert he using 1
  · rfl
  · by_cases h : q = r <;> simp [h]; ring

theorem g_derivative :
    HasDerivAt (fun w : ℂ => g M η (v+w/2)) (sinh (endpoint M η v + v)/2) 0 := by
  have hd := ((hasDerivAt_id' (0:ℂ)).div_const 2).const_add v
  convert ((hd.add_const (((M+1:ℕ):ℂ)*η)).csinh.mul hd.csinh) using 1
  · rfl
  · simp [endpoint,Complex.sinh_add]; ring

theorem inv_entry (hg : g M η v ≠ 0) (q : State M) :
    (L M η (v+η))⁻¹ q q = sinh (v+depth q*η) / g M η v := by
  have hg' : S η (v+η) M * sinh (v+η-η) = g M η v := by
    rw [S,add_sub_cancel_right,g,endpoint,show v+η+M*η = v+((M+1:ℕ):ℂ)*η by push_cast; ring]
  have he : (L M η (v+η))⁻¹ =
      (-g M η v)⁻¹ • L M η (reflected M η (v+η)) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,L_inverse,hg',smul_smul,inv_mul_cancel₀ (neg_ne_zero.mpr hg),one_smul]
  have hn : opposite q ≠ q := by
    obtain ⟨k,b⟩ := q
    cases b <;> simp [opposite]
  rw [he,Matrix.smul_apply,L,Matrix.of_apply,ite_eq_left rfl,ite_eq_right hn,
    S_reflected _ _ (depth_le q),add_sub_cancel_right,smul_eq_mul,inv_neg]
  ring

def term (k : ℕ) := cosh (v+η+((M-k:ℕ):ℂ)*η) * sinh (v+k*η)

theorem term_pair (k : ℕ) (hk : k < M) :
    term M η v (k+1) + term M η v (M-1-k+1) = sinh (endpoint M η v + v) := by
  have hu : M-1-k+1=M-k := by omega
  have hv : M-(M-k)=k := by omega
  rw [hu,term,term,hv,
    show v+η+((M-(k+1):ℕ):ℂ)*η = v+((M-k:ℕ):ℂ)*η by
      rw [Nat.cast_sub (by omega : k+1 ≤ M),Nat.cast_sub hk.le]; push_cast; ring,
    show v+η+k*η = v+((k+1:ℕ):ℂ)*η by push_cast; ring,
    show endpoint M η v + v = v+((k+1:ℕ):ℂ)*η + (v+((M-k:ℕ):ℂ)*η) by
      rw [endpoint,Nat.cast_sub hk.le]; push_cast; ring,
    Complex.sinh_add (v+((k+1:ℕ):ℂ)*η) (v+((M-k:ℕ):ℂ)*η)]
  ring

theorem term_sum :
    2*(∑ k ∈ range (M+1),term M η v k) =
      2*cosh (endpoint M η v)*sinh v + M*sinh (endpoint M η v + v) := by
  have hh := sum_range_reflect (fun k => term M η v (k+1)) M
  have hp : 2*(∑ k ∈ range M,term M η v (k+1)) = M*sinh (endpoint M η v + v) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← hh]
    rw [← sum_add_distrib]
    refine (sum_congr rfl (fun k hk => term_pair M η v k (mem_range.mp hk))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [sum_range_succ',mul_add,hp,
    show term M η v 0 = cosh (endpoint M η v)*sinh v by
      rw [term,Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,endpoint,
        show v+η+M*η=v+((M+1:ℕ):ℂ)*η by push_cast; ring]]
  ring

theorem depth_sum (F : ℕ → ℂ) :
    ∑ q : State M, F (depth q) = 2*∑ k ∈ range (M+1),F k := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,depth,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib,
    Fin.sum_univ_eq_sum_range]
  have hs := sum_range_reflect F (M+1)
  rw [Nat.add_sub_cancel] at hs
  rw [Fin.sum_univ_eq_sum_range (fun i => F (M-i)) (M+1),hs,two_mul]

theorem local_trace (hg : g M η v ≠ 0) :
    trace (slope M η v * (L M η (v+η))⁻¹) =
      (∑ k ∈ range (M+1),term M η v k) / g M η v := by
  rw [Matrix.trace]
  have he (q : State M) :
      (slope M η v * (L M η (v+η))⁻¹).diag q = term M η v (depth q) / (2*g M η v) := by
    rw [diag_apply,slope,diagonal_mul,inv_entry M η v hg,term]
    ring
  simp only [he,← Finset.sum_div,depth_sum]
  ring

def insertion :=
  trace (slope M η v * (L M η (v+η))⁻¹) / (2*((M+1:ℕ):ℂ)) -
    (sinh (endpoint M η v + v)/2) / (2*g M η v)

theorem insertion_eq (hg : g M η v ≠ 0) :
    insertion M η v =
      (cosh (endpoint M η v)/sinh (endpoint M η v) - cosh v/sinh v) /
        (4*((M+1:ℕ):ℂ)) := by
  have h := term_sum M η v
  rw [Complex.sinh_add] at h
  have hd : ((M+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  rw [insertion,local_trace M η v hg,Complex.sinh_add]
  unfold g at *
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hg
  field_simp
  push_cast
  linear_combination 4*h

#print axioms XXZ.StringsIX.Segment.Plane.Origin.slope_entry
#print axioms XXZ.StringsIX.Segment.Plane.Origin.g_derivative
#print axioms XXZ.StringsIX.Segment.Plane.Origin.local_trace
#print axioms XXZ.StringsIX.Segment.Plane.Origin.insertion_eq
end XXZ.StringsIX.Segment.Plane.Origin
end
