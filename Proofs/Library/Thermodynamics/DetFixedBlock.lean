import XXZ.PhaseFourDetFixedActual

/-! Step68_jacobian (1). Two coefficient changes and the resulting
block triangle. The coefficient extraction maps are allowed to
reorder the slots independently. -/
noncomputable section
open Matrix Finset
namespace XXZ.Step65.Orbits.Rational
variable {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] {b : ℕ}

def cols (v : I → J → ℂ) : Matrix J I ℂ := Matrix.of fun i j => v j i

theorem norm_reorder (e f : I ≃ J) (M : Matrix J J ℂ) :
    ‖(M.submatrix e f).det‖ = ‖M.det‖ := by
  have h (u : ℤˣ) : ((u:ℤ):ℂ)^2 = 1 := by
    exact_mod_cast (by rw [pow_two,Int.units_coe_mul_self] : (u:ℤ)^2 = 1)
  have he : (M.submatrix e f).det^2 = M.det^2 := by
    change (Matrix.reindex e.symm f.symm M).det^2 = _
    rw [Matrix.det_reindex,mul_pow,h,one_mul]
  have ht := congrArg (‖·‖) he
  rw [norm_pow,norm_pow] at ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht

theorem change_det {e f : I → J} (hd : Fintype.card I=Fintype.card J)
    (O : Matrix I J ℂ) (M : Matrix J J ℂ) (T : Matrix J I ℂ)
    (ho : (O.submatrix id e).det=1) (ht : (T.submatrix f id).det=1) :
    ‖(O*(M*T)).det‖=‖M.det‖ := by
  have he : Function.Injective e := by
    intro i j h
    by_contra hij
    have hz : (O.submatrix id e).det=0 :=
      det_zero_of_column_eq hij fun k => by simp [h]
    exact one_ne_zero (ho.symm.trans hz)
  have hf : Function.Injective f := by
    intro i j h
    by_contra hij
    have hz : (T.submatrix f id).det=0 :=
      det_zero_of_row_eq hij (funext fun k => by simp [h])
    exact one_ne_zero (ht.symm.trans hz)
  let u := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr ⟨he,hd⟩)
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,hd⟩)
  have hh : O*(M*T)=O.submatrix id e*(M.submatrix u v*T.submatrix f id) := by
    change _=O.submatrix id u*(M.submatrix u v*T.submatrix v id)
    rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]
  rw [hh,det_mul,det_mul,ho,ht,mul_one,one_mul]
  exact norm_reorder u v M

omit [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype A] [DecidableEq A] in
theorem mul_cols (M : Matrix A J ℂ) (v : I → J → ℂ) :
    M*cols v = cols (fun j => M *ᵥ v j) := by
  ext
  rfl

theorem transformed {e f : I → J} (hd : Fintype.card I=Fintype.card J)
    (L : (J → ℂ) →ₗ[ℂ] (I → ℂ)) (M : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (v : I → J → ℂ)
    (ho : (cols (fun j => L (Pi.single (e j) 1))).det=1)
    (ht : (cols (fun j i => v j (f i))).det=1) :
    ‖(cols (fun j => L (M (v j)))).det‖=‖(LinearMap.toMatrix' M).det‖ := by
  have ho' : ((LinearMap.toMatrix' L).submatrix id e).det=1 := by
    simpa only [show (LinearMap.toMatrix' L).submatrix id e =
       cols (fun j => L (Pi.single (e j) 1)) by ext;simp [cols,LinearMap.toMatrix'_apply]] using ho
  have he := change_det (e:=e) (f:=f) hd (LinearMap.toMatrix' L) (LinearMap.toMatrix' M)
    (cols v) ho' ht
  simp only [mul_cols,LinearMap.toMatrix'_mulVec] at he
  exact he

theorem triangle (M : Matrix (A ⊕ Fin b) (A ⊕ Fin b) ℂ) (D : Matrix A A ℂ)
    (hh : ∀ i j, M (.inl i) (.inl j)=D i j)
    (hl : ∀ i j, M (.inl i) (.inr j)=0)
    (ht : ∀ i j : Fin b, j < i → M (.inr i) (.inr j)=0) :
    M.det=D.det*∏ j : Fin b, M (.inr j) (.inr j) := by
  let T : Matrix (Fin b) (Fin b) ℂ := M.submatrix Sum.inr Sum.inr
  have he : M=Matrix.fromBlocks D 0 (M.submatrix Sum.inr Sum.inl) T := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [hh,hl,T]
  have h : T.IsUpperTriangular := fun i j hij => ht i j hij
  conv_lhs => rw [he,det_fromBlocks_zero₁₂,det_of_isUpperTriangular h]
  rfl

theorem det_unit (M : Matrix (A ⊕ Fin b) (A ⊕ Fin b) ℂ)
    (hh : ∀ i j, M (.inl i) (.inl j)=(1:Matrix A A ℂ) i j)
    (hl : ∀ i j, M (.inr i) (.inl j)=0)
    (ht : ∀ i j : Fin b, j ≤ i → M (.inr i) (.inr j)=if i=j then 1 else 0) :
    M.det=1 := by
  let T : Matrix (Fin b) (Fin b) ℂ := M.submatrix Sum.inr Sum.inr
  have he : M=Matrix.fromBlocks (1:Matrix A A ℂ) (M.submatrix Sum.inl Sum.inr) 0 T := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [hh,hl,T]
  have h : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    exact (ht _ _ hij.le).trans (ite_eq_right hij.ne')
  have hd (i) : T i i=1 := (ht _ _ le_rfl).trans (ite_eq_left rfl)
  rw [he,det_fromBlocks_zero₂₁,det_one,det_of_isUpperTriangular h]
  simp [hd]

end XXZ.Step65.Orbits.Rational

end

noncomputable section
open Polynomial Matrix
namespace XXZ.Step65.Orbits.Rational
open Step61.Chart Step61.Auxiliary Nodes Step61.Limit
variable {M b n : ℕ} {P : ℂ[X]}

abbrev Split (M b : ℕ) := Var M 0 ⊕ Fin b

theorem length (h : 2*M+b=2*n) : Fintype.card (Split M b)=Fintype.card (Step61.Limit.Id n) := by
  simp [Split,Var,Idx,Step61.Limit.Id]
  omega

def outIndex (h : 2*M+b=2*n) : Split M b → Step61.Limit.Id n
  | .inl i => ⟨(baseIndex M i).val,by have := (baseIndex M i).isLt;omega⟩
  | .inr j => ⟨2*M+j.val,by omega⟩

def outputRead (P : ℂ[X]) (n M b : ℕ) : Point n →ₗ[ℂ] (Split M b → ℂ) where
  toFun y := Sum.elim (trim M (lower y %ₘ P)) (fun i => (lower y).coeff (2*M+i.val))
  map_add' := by
    intro x y
    have h : lower (x+y)=lower x+lower y := by
      simpa using lower_shift x y 1
    funext i
    rcases i with i|i <;> simp [h,trim,add_modByMonic]
  map_smul' := by
    intro a y
    have h : lower (a • y)=a • lower y := by
      ext j
      rw [smul_eq_C_mul,coeff_C_mul,lower_coeff,lower_coeff]
      split <;> simp
    funext i
    rcases i with i|i <;> simp [h,trim,smul_modByMonic]

theorem lower_basis (i : Fin n) : lower (Pi.single i 1) = X^i.val := by
  ext j
  rw [lower_coeff,coeff_X_pow]
  split
  · simp [Pi.single_apply,Fin.ext_iff,eq_comm]
  rename_i h
  rw [ite_eq_right (by have := i.isLt;omega)]

theorem output_det (h : 2*M+b=2*n) (hp : P.IsMonicOfDegree (2*M)) :
    (cols (fun j => outputRead P n M b (Pi.single (outIndex h j) 1))).det=1 := by
  apply det_unit
  · intro i j
    have hd : (X^(baseIndex M j).val : ℂ[X]).degree < P.degree := by
      rw [degree_eq_natDegree hp.2.ne_zero,hp.1,degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (baseIndex M j).isLt
    simp only [cols,Matrix.of_apply,outputRead,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,
      lower_basis,outIndex,trim,(modByMonic_eq_self_iff hp.2).mpr hd,coeff_X_pow,Matrix.one_apply]
    simp [Fin.val_inj]
  · intro i j
    simp only [cols,Matrix.of_apply,outputRead,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inr,
      lower_basis,outIndex,coeff_X_pow]
    exact ite_eq_right (by have := (baseIndex M j).isLt;omega)
  intro i j _
  simp [cols,outputRead,lower_basis,outIndex,Fin.val_inj,eq_comm]

end XXZ.Step65.Orbits.Rational

end

/-! Row positions in the original list f,R,H. High slots that are
missing from H are filled by the corresponding coefficients of f. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational
open Step61.Chart Step61.Orbit Step61.Auxiliary Step60.Fusion Nodes
structure Shape where
  n : ℕ
  m : ℕ
  k : ℕ
  d : ℕ
  hm : 2 ≤ m
  hd : d.Coprime m
  hk : k*m ≤ n

namespace Shape
open Step61.Limit
variable (s : Shape)

def M := s.n-s.k*s.m
def b := 2*s.k*s.m
def η := angle s.d s.m
def L := orbitEll s.m s.d
def R (x : Point s.n) := monicValue (2*s.k) s.M x
def F (x : Point s.n) := monicValue 0 (2*s.k) x
def H (x : Point s.n) := hValue s.m s.k x
def Φ := siteMap s.n s.m s.k s.d

theorem len : 2*s.M+s.b=2*s.n := by
  have h := s.hk
  rw [b,M,Nat.mul_assoc]
  omega

theorem pos : 0 < s.m := by have := s.hm;omega
theorem angle_ne : sinh s.η ≠ 0 := xi_sinh s.hm s.hd
theorem R_monic (x : Point s.n) : (s.R x).Monic := (monic_deg _ _ _).1
theorem R_degree (x : Point s.n) : (s.R x).natDegree=s.M := (monic_deg _ _ _).2
theorem R_exact (x : Point s.n) : (s.R x).IsMonicOfDegree s.M := ⟨s.R_degree x,s.R_monic x⟩

theorem count : 2*s.k+s.M+(slots s.n s.m s.k).card=2*s.n := slots_card s.pos s.hk

theorem low_slot (i : Fin s.M) : i.val ∈ slots s.n s.m s.k := by
  have h := s.len
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr ?_,?_⟩
  · change i.val < 2*s.n-s.M
    omega
  intro he
  obtain ⟨j,_,hj⟩ := mem_image.mp he
  change s.M+s.m*j=i.val at hj
  omega

theorem high_slot (j : Fin s.b) (hj : ¬ s.m ∣ j.val) :
    s.M+j.val ∈ slots s.n s.m s.k := by
  apply mem_sdiff.mpr
  refine ⟨mem_range.mpr ?_,?_⟩
  · change s.M+j.val < 2*s.n-s.M
    have := s.len
    omega
  intro he
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  exact hj ⟨i,(Nat.add_left_cancel hi).symm⟩

theorem gap_lt (j : Fin s.b) : j.val/s.m < 2*s.k :=
  (Nat.div_lt_iff_lt_mul s.pos).mpr j.isLt

def fSlot (i : Fin (2*s.k)) : Step61.Limit.Id s.n := ⟨i.val,by have := s.count;omega⟩
def rSlot (i : Fin s.M) : Step61.Limit.Id s.n := ⟨2*s.k+i.val,by have := s.count;omega⟩
def hSlot {a : ℕ} (ha : a ∈ slots s.n s.m s.k) : Step61.Limit.Id s.n :=
  let j := ((slots s.n s.m s.k).orderIsoOfFin rfl).symm ⟨a,ha⟩
  ⟨2*s.k+s.M+j.val,by have := s.count; have := j.isLt;omega⟩

def inIndex : Split s.M s.b → Step61.Limit.Id s.n
  | .inl (.inl i) => s.rSlot i
  | .inl (.inr i) => s.hSlot (s.low_slot i)
  | .inr j => if h : s.m ∣ j.val then s.fSlot ⟨_,s.gap_lt j⟩ else s.hSlot (s.high_slot j h)

def input (R F H : ℂ[X]) := encode s.n s.m s.k R F H

theorem f_read (A B U : ℂ[X]) (i : Fin (2*s.k)) :
    s.input A B U (s.fSlot i)=B.coeff i.val := by
  simp [input,fSlot,encode,i.isLt]

theorem r_read (A B U : ℂ[X]) (i : Fin s.M) :
    s.input A B U (s.rSlot i)=A.coeff i.val := by
  have hi := i.isLt
  unfold M at hi
  simp [input,rSlot,encode,hi]

theorem h_read (A B U : ℂ[X]) {a : ℕ} (ha : a ∈ slots s.n s.m s.k) :
    s.input A B U (s.hSlot ha)=U.coeff a := by
  let e := (slots s.n s.m s.k).orderIsoOfFin rfl
  let j := e.symm ⟨a,ha⟩
  change (if 2*s.k+s.M+j.val < 2*s.k then B.coeff (2*s.k+s.M+j.val) else
      if 2*s.k+s.M+j.val < 2*s.k+s.M then A.coeff (2*s.k+s.M+j.val-2*s.k)
      else if h : 2*s.k+s.M+j.val-(2*s.k+s.M)<(slots s.n s.m s.k).card then
        U.coeff (e ⟨_,h⟩).val else 0)=_
  rw [ite_eq_right (by omega),ite_eq_right (by omega),dite_eq_left (show
    2*s.k+s.M+j.val-(2*s.k+s.M)<(slots s.n s.m s.k).card by have := j.isLt;omega)]
  have he : (⟨2*s.k+s.M+j.val-(2*s.k+s.M),by have := j.isLt;omega⟩ :
      Fin (slots s.n s.m s.k).card)=j := Fin.ext (by simp)
  rw [he]
  exact congrArg (fun i : Step61.Chart.Index s.n s.m s.k => U.coeff i.val)
    (e.apply_symm_apply ⟨a,ha⟩)

end Shape
end XXZ.Step65.Orbits.Rational

end

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step65.Orbits.Rational.Shape
open Step61.Chart Step61.Orbit Step61.Auxiliary Step61.Limit
variable (s : Shape) (x : Point s.n)

def liftH (j : Fin s.b) := reduce s.M s.m s.d (2*s.k) (s.R x) (s.R x*X^j.val)

theorem high_kept (j : Fin s.b) (hj : ¬ s.m ∣ j.val) (i : ℕ) (hi : j.val ≤ i) :
    (s.liftH x j).coeff (s.M+i) = if i=j.val then 1 else 0 := by
  let U := s.R x * X^j.val
  have hh (r : ℕ) (hr : j.val ≤ r) : U.coeff (s.M+r)=if r=j.val then 1 else 0 := by
    have hm : U.Monic := (s.R_monic x).mul (monic_X_pow _)
    have hd : U.natDegree=s.M+j.val := by
      rw [show U=s.R x*X^j.val from rfl,natDegree_mul_X_pow _ (s.R_monic x).ne_zero,s.R_degree]
    rcases hr.eq_or_lt with hr|hr
    · rw [←hr,←hd,coeff_natDegree,hm.leadingCoeff,ite_eq_left rfl]
    rw [ite_eq_right hr.ne',coeff_eq_zero_of_natDegree_lt (by omega)]
  have keep (N : ℕ) (V : ℂ[X]) (he : ∀ r, j.val ≤ r →
      V.coeff (s.M+r)=if r=j.val then 1 else 0) :
      (reduce s.M s.m s.d N (s.R x) V).coeff (s.M+i) = if i=j.val then 1 else 0 := by
    induction N generalizing V with
    | zero => exact he i hi
    | succ N ih =>
      rw [reduce]
      apply ih
      intro r hr
      by_cases hN : j.val < N*s.m
      · rw [dropAt,he _ hN.le,ite_eq_right hN.ne',map_zero,zero_mul,sub_zero,he _ hr]
      have hn : N*s.m < j.val :=
        lt_of_le_of_ne (not_lt.mp hN) (fun e => hj ⟨N,e.symm.trans (Nat.mul_comm _ _)⟩)
      rw [drop_coeff s.pos (s.R_monic x) (s.R_degree x) _ _ (by omega),
        ite_eq_right (by omega),he _ hr]
  exact keep _ U hh

def direction : Split s.M s.b → Point s.n
  | .inl (.inl i) => s.input (X^i.val) 0 0
  | .inl (.inr i) => s.input 0 0 (X^i.val)
  | .inr j => if s.m ∣ j.val then s.input 0 (X^(j.val/s.m)) 0
      else s.input 0 0 (s.liftH x j)

theorem direction_low (i j : Var s.M 0) :
    s.direction x (.inl j) (s.inIndex (.inl i)) =
      (1:Matrix (Var s.M 0) (Var s.M 0) ℂ) i j := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [direction,inIndex,r_read,h_read,Matrix.one_apply,coeff_X_pow,Fin.val_inj,eq_comm]

theorem direction_zero (i : Fin s.b) (j : Var s.M 0) :
    s.direction x (.inl j) (s.inIndex (.inr i)) = 0 := by
  rw [inIndex]
  split
  · rcases j with j|j <;> simp [direction,f_read]
  rcases j with j|j
  · simp [direction,h_read]
  rw [direction,h_read,coeff_X_pow,ite_eq_right (by omega)]

theorem direction_high (i j : Fin s.b) (hi : j ≤ i) :
    s.direction x (.inr j) (s.inIndex (.inr i)) = if i=j then 1 else 0 := by
  rw [inIndex,direction]
  by_cases ha : s.m ∣ i.val
  · rw [dite_eq_left ha]
    by_cases hb : s.m ∣ j.val
    · have he : i.val/s.m=j.val/s.m ↔ i=j := by
        constructor
        · intro h
          exact Fin.ext ((Nat.div_mul_cancel ha).symm.trans
            ((congrArg (·*s.m) h).trans (Nat.div_mul_cancel hb)))
        rintro rfl
        rfl
      rw [ite_eq_left hb,f_read,coeff_X_pow]
      simp [he]
    rw [ite_eq_right hb,f_read,coeff_zero,ite_eq_right (show i≠j from fun h => hb (h ▸ ha))]
  rw [dite_eq_right ha]
  by_cases hb : s.m ∣ j.val
  · rw [ite_eq_left hb,h_read,coeff_zero,ite_eq_right (show i≠j from fun h => ha (h.symm ▸ hb))]
  rw [ite_eq_right hb,h_read,s.high_kept x j hb i.val hi]
  simp only [Fin.val_inj]

theorem det_direction :
    (cols (fun j i => s.direction x j (s.inIndex i))).det=1 :=
  det_unit _ (s.direction_low x) (s.direction_zero x) (s.direction_high x)

end XXZ.Step65.Orbits.Rational.Shape
