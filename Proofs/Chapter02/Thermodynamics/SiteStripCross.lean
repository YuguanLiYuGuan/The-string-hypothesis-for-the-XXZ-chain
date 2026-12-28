import XXZ.PhaseFourSiteStripField

/-! Step 69, (1). Use two-by-two determinants to derive the
finite product identity on every actual column, without any
nonvanishing assumptions on shifted Baxter values. -/
noncomputable section
open Complex Polynomial Matrix Finset
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian
variable {n : ℕ} {η u : ℂ} {w : Index n → ℂ}

def pair (η u : ℂ) (w : Index n → ℂ) (i j : ℕ) :=
  (total η u j - total η u i)*q η u w j*q η u w i +
    t η u w j*q η u w i - q η u w j*t η u w i

theorem shift_add (η u : ℂ) (i j : ℕ) :
    shift η (shift η u i) j = shift η u (i+j) := by
  unfold shift
  push_cast
  ring

theorem rhs_pair (η u : ℂ) (w : Index n → ℂ) (i j : ℕ) :
    rhs η (shift η u i) w j = pair η u w i (i+j) := by
  simp only [rhs,pair,q,t,xi,shift_add,add_zero,total,Finset.sum_range_add,
    add_sub_cancel_left]

theorem pair_source (hs : sinh η ≠ 0) (hi : η.re = 0) (hu : u.re ≠ 0)
    (hw : site n (cosh η) w = X^(2*n)) (i : ℕ) :
    pair η u w i (i+1) = 2*sinh η*(tanh (shift η u i)*s (shift η u i)^(2*n)) := by
  simp only [pair,total,q,t,sum_range_succ,add_sub_cancel_left,xi_succ]
  exact source_equation hs (shift_off hi hu i) hw

theorem pair_identity (η u : ℂ) (w : Index n → ℂ) (i j k l : ℕ) :
    pair η u w i k * pair η u w j l - pair η u w i j * pair η u w k l =
      pair η u w i l * pair η u w j k := by
  unfold pair
  ring

theorem rhs_product (hs : sinh η ≠ 0) (hi : η.re = 0) (hu : u.re ≠ 0)
    (hw : site n (cosh η) w = X^(2*n)) (M : ℕ) :
    rhs η u w (M+2)/(2*sinh η) * (rhs η (u+η) w (M+2)/(2*sinh η)) -
      (tanh u*s u^(2*n)) * (tanh (shift η u (M+2))*s (shift η u (M+2))^(2*n)) =
      rhs η u w (M+3)/(2*sinh η) * (rhs η (u+η) w (M+1)/(2*sinh η)) := by
  have h₀ (k : ℕ) : rhs η u w k = pair η u w 0 k := by simpa [shift_zero] using rhs_pair η u w 0 k
  have h₁ (k : ℕ) : rhs η (u+η) w k = pair η u w 1 (k+1) := by
    simpa [shift,Nat.add_comm 1] using rhs_pair η u w 1 k
  have he := pair_identity η u w 0 1 (M+2) (M+3)
  rw [pair_source hs hi hu hw 0,pair_source hs hi hu hw (M+2),shift_zero] at he
  rw [h₀,h₁,h₀,h₁]
  field_simp
  linear_combination he

end XXZ.Step61.Site.Fusion
end
/-! The two products use the very same column of the real frame
and the same starting point of the longer row. -/
noncomputable section
open Complex Filter Polynomial Matrix
open scoped Topology
namespace XXZ.Step70.Fusion
open Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site
variable {u : ℕ → ℝ} {a x : ℝ}

theorem line_product (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n)
    (x t : ℝ) (i : ℤ) (M n : ℕ) (hx : x ≠ 0) (hm : u n ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational (u n)) :
    line d r x t i (M+1) n * line d r x t (i+1) (M+1) n -
      scale x (u n) t i n * scale x (u n) t (i+M+2) n =
    line d r x t i (M+2) n * line d r x t (i+1) M n := by
  have hw : site n (cosh (atAngle (u n))) ((d n).w (r n)) = X^(2*n) :=
    Step65.Det.EvalAt.homogeneous ((d n).coordinates (r n))
      ((Step65.Det.real_frame (d n).frame (parameter (u n)).symm).2 (r n)).ne
  have e₁ : initial x (u n) t (i+1) = initial x (u n) t i + atAngle (u n) := by
    unfold initial
    push_cast
    ring
  have e₂ : initial x (u n) t (i+M+2) =
      Step61.Site.Fusion.shift (atAngle (u n)) (initial x (u n) t i) (M+2) := by
    rw [←initial_shift,show i+((M+2:ℕ):ℤ)=i+M+2 by omega]
  have he (k : ℕ) (j : ℤ) : line d r x t j k n =
      Step61.Site.Fusion.rhs (atAngle (u n)) (initial x (u n) t j)
        ((d n).w (r n)) (k+1)/(2*sinh (atAngle (u n))) :=
    probe_eval (d n) hm hi (r n) k (initial_off hx _ _ _)
  rw [he,he,he,he,scale,scale,e₁,e₂]
  exact Step61.Site.Fusion.rhs_product (pivots n hm hi).sinh_ne (Step65.Ray.pure _)
    (initial_off hx (u n) t i) hw M

def AdjacentOrders (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n) (x a : ℝ) : Prop :=
  ∀ t : ℝ, Geometry (score a t) → ∀ (i : ℤ) (M : ℕ),
    Allowed (score a t) i (i+M+2) →
    Tendsto (fun n => line d r x t i (M+2) n * line d r x t (i+1) M n /
      (scale x (u n) t i n * scale x (u n) t (i+M+2) n)) atTop (𝓝 0) ∧
    Tendsto (fun n => rlog n (line d r x t i (M+1) n)) atTop (𝓝 (mainA (field x a t) i (i+M+2)))

theorem AdjacentOrders.strips {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}
    (hx : x ≠ 0) (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n))
    (h : AdjacentOrders d r x a) : Strips d r x a := by
  rintro t hg i (_|M) hM hA
  · omega
  rw [show i+((M+1:ℕ):ℤ)+1=i+M+2 by omega] at hA ⊢
  obtain ⟨hp,hL⟩ := h t hg i M hA
  refine ⟨?_,hL⟩
  have he := hp.add_const 1
  rw [zero_add] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have hn (j : ℤ) : scale x (u n) t j n ≠ 0 := by
    rw [scale,←physical_h_coe n 0]
    exact source_ne hx n _
  have hh := line_product d r x t i M n hx (hm n) (hi n)
  rw [←hh,sub_div,div_self (mul_ne_zero (hn _) (hn _)),sub_add_cancel]

theorem AdjacentOrders.realizes {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}
    (hx : x ≠ 0) (ha : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n))
    (h : AdjacentOrders d r x a) :
    Realizes (fun n => physical n (Q n ((d n).w (r n))) x (u n)) x a :=
  Strips.realizes hx ha hu hm hi (h.strips hx hm hi)

end XXZ.Step70.Fusion
end

/-! Step 69, §2 (5). The two one-dimensional end blocks
have vanishing off-diagonal weight. The other states are paired
into two-dimensional blocks. -/
noncomputable section
open Complex Matrix Function
namespace XXZ.Step61.Site.Fusion.Spin
open Bethe
variable {M k : ℕ} {η v : ℂ}

abbrev State (M : ℕ) := Fin (M+1) × Bool

def depth (q : State M) : ℕ := if q.2 then M-q.1.val else q.1.val

def opposite (q : State M) : State M :=
  if q.2 then (⟨min (q.1.val+1) M,by omega⟩,false)
  else (⟨q.1.val-1,by omega⟩,true)

theorem depth_le (q : State M) : depth q ≤ M := by
  unfold depth
  split <;> omega

theorem opposite_spec (q : State M) (h : depth q ≠ 0) :
    depth (opposite q) = M+1-depth q ∧ opposite (opposite q)=q := by
  obtain ⟨⟨k,hk⟩,b⟩ := q
  cases b <;> simp [depth,opposite] at h ⊢ <;> omega

def L (M : ℕ) (η v : ℂ) : Matrix (State M) (State M) ℂ :=
  Matrix.of fun q r =>
    S η v (M-depth q) * (if q=r then 1 else 0) +
    p η (depth q) * (if opposite q=r then 1 else 0)

theorem L_apply (η v : ℂ) (f : State M → ℂ) (q : State M) :
    (L M η v *ᵥ f) q = S η v (M-depth q) * f q + p η (depth q) * f (opposite q) := by
  simp [Matrix.mulVec,dotProduct,L,add_mul,Finset.sum_add_distrib]

theorem L_gate {I : Type} [DecidableEq I] (M : ℕ) (η v : ℂ) (i : I) (x : I → Bool)
    (f : Aux I) (q : State M) :
    (L M η v *ᵥ fun r => f r.1.val (update x i r.2)) q =
      gate M η v i f q.1.val (update x i q.2) := by
  rw [L_apply]
  obtain ⟨⟨k,hk⟩,b⟩ := q
  have h : k ≤ M := by omega
  cases b
  · simp [depth,opposite,gate_up η v i f h (update_self i false x)]
  rw [gate_down η v i f h (update_self i true x)]
  simp only [depth,opposite,ite_true,update_idem,show M-(M-k)=k by omega]
  rcases h.eq_or_lt with he|he
  · simp [he,p_zero]
  rw [min_eq_left (by omega : k+1 ≤ M)]

/-- Spectral argument of the inverse before removing the scalar. -/
def reflected (M : ℕ) (η v : ℂ) := -v-M*η+η

theorem S_reflected (η v : ℂ) (hk : k ≤ M) :
    S η (reflected M η v) (M-k) = -sinh (v-η+k*η) := by
  rw [S,reflected,Nat.cast_sub hk,←sinh_neg]
  congr 1
  ring

theorem determinant (η v : ℂ) (hk : k ≤ M) :
    sinh (v-η+k*η) * S η v (M-k) - p η k * p η (M+1-k) =
      S η v M * sinh (v-η) := by
  have h := difference (v+((M-k:ℕ):ℂ)*η) (v-η) (k*η)
  rw [show v+((M-k:ℕ):ℂ)*η+k*η=v+M*η by rw [Nat.cast_sub hk];ring,
    show v+((M-k:ℕ):ℂ)*η-(v-η)=((M+1-k:ℕ):ℂ)*η by
      rw [Nat.cast_sub hk,Nat.cast_sub (by omega : k ≤ M+1),Nat.cast_add,Nat.cast_one];ring] at h
  unfold S p
  linear_combination h

theorem L_inverse (M : ℕ) (η v : ℂ) :
    L M η (reflected M η v) * L M η v = (-(S η v M*sinh (v-η))) • 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro f
  rw [←mulVec_mulVec,smul_mulVec,one_mulVec]
  funext q
  rw [L_apply,L_apply,S_reflected η v (depth_le q),Pi.smul_apply,smul_eq_mul]
  by_cases h : depth q = 0
  · simp only [h,p_zero,zero_mul,add_zero,Nat.cast_zero,Nat.sub_zero]
    ring
  have hq := depth_le q
  obtain ⟨hp,he⟩ := opposite_spec q h
  rw [L_apply,hp,he,show M-(M+1-depth q)=depth q-1 by omega,
    show S η v (depth q-1)=sinh (v-η+depth q*η) by
      rw [S,Nat.cast_sub (by omega : 1 ≤ depth q),Nat.cast_one];congr 1;ring]
  linear_combination -(f q) * determinant η v (depth_le q)

theorem L_unit (h₁ : S η v M ≠ 0) (h₂ : sinh (v-η) ≠ 0) : IsUnit (L M η v) := by
  apply isUnit_of_mul_isUnit_right (x:=L M η (reflected M η v))
  rw [L_inverse]
  let z := -(S η v M*sinh (v-η))
  have h : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h₁ h₂)
  exact ⟨⟨z • 1,z⁻¹ • 1,by rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ h,one_smul],
    by rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ h,one_smul]⟩,rfl⟩

def transposeSpin (A : Matrix (State M) (State M) ℂ) : Matrix (State M) (State M) ℂ :=
  Matrix.of fun q r => A (q.1,r.2) (r.1,q.2)

def flip (M : ℕ) : Equiv.Perm (State M) where
  toFun q := (q.1,!q.2)
  invFun q := (q.1,!q.2)
  left_inv q := by simp
  right_inv q := by simp

def sign (b : Bool) : ℂ := if b then -1 else 1

def swing (f : State M → ℂ) : State M → ℂ := fun q => sign q.2 * f (flip M q)

theorem swing_sq (f : State M → ℂ) : swing (swing f) = -f := by
  funext q
  obtain ⟨l,b⟩ := q
  cases b <;> simp [swing,sign,flip]

theorem spin_cross (η v : ℂ) (q r : State M) :
    transposeSpin (L M η v) q r =
      sign q.2 * L M η (-v-M*η) (flip M q) (flip M r) * sign (!r.2) := by
  obtain ⟨⟨k,hk⟩,b⟩ := q
  obtain ⟨⟨l,hl⟩,c⟩ := r
  have he₁ : S η (-v-M*η) k = -S η v (M-k) := by
    rw [S,S,Nat.cast_sub (by omega : k ≤ M),←sinh_neg];congr 1;ring
  have he₂ : S η (-v-M*η) (M-k) = -S η v k := by
    rw [S,S,Nat.cast_sub (by omega : k ≤ M),←sinh_neg];congr 1;ring
  cases b <;> cases c <;>
    simp [transposeSpin,L,sign,flip,depth,opposite,show M-(M-k)=k by omega,he₁,he₂] <;> split <;> simp

theorem transpose_action (η v : ℂ) (f : State M → ℂ) :
    transposeSpin (L M η v) *ᵥ f = swing (L M η (-v-M*η) *ᵥ swing f) := by
  funext q
  simp only [swing,Matrix.mulVec,dotProduct,Finset.mul_sum]
  refine Fintype.sum_equiv (flip M) _ _ ?_
  intro r
  rw [spin_cross]
  simp only [flip,Equiv.coe_fn_mk,Bool.not_not,Prod.mk.eta]
  ring

theorem transpose_unit (M : ℕ) (η v : ℂ) (hi : η.re=0) (hv : v.re ≠ 0) :
    IsUnit (transposeSpin (L M η v)) := by
  have hu : IsUnit (L M η (-v-M*η)) := L_unit
    (sinh_off (by simp [hv])) (sinh_off (by simp [hi,hv]))
  have hs : Function.Injective (swing (M:=M)) := by
    intro f g h
    have hh := congrArg swing h
    rwa [swing_sq,swing_sq,neg_inj] at hh
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  rw [transpose_action,transpose_action] at h
  exact hs (Matrix.mulVec_injective_iff_isUnit.mpr hu (hs h))

end XXZ.Step61.Site.Fusion.Spin
end


