import StringsIX.ImpRank

/-! Conservation of the sum of down spins and the auxiliary index
for each gate. The statement allows arbitrary shifts. In particular
it applies before taking the trace of a two-site product at an
extra site and, after taking traces, to all thermal columns. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
namespace Charge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def count (x : ι → Bool) : ℕ := ∑ i, (x i).toNat

theorem update (i : ι) (x : ι → Bool) (b : Bool) :
    count (Function.update x i b) + (x i).toNat = b.toNat + count x := by
  have h : (∑ j ∈ univ.erase i, (Function.update x i b j).toNat) =
      ∑ j ∈ univ.erase i, (x j).toNat := sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [count,count,←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ _ (mem_univ i),
    Function.update_self,h]
  omega

theorem step (f : ℂ → ℂ) (m : ℕ) (η u : ℂ) (i : ι)
    {p q : Aux ι} {r : ℕ → ℂ}
    (h : ∀ k x, p k x = r (k+count x) * q k x) (k : ℕ) (x : ι → Bool) :
    localAction f m η u i p k x = r (k+count x) * localAction f m η u i q k x := by
  simp only [localAction,h]
  cases hx : x i
  · have h' := update i x true
    rw [hx,show true.toNat = 1 by rfl,show false.toNat = 0 by rfl] at h'
    simp only [show (false = true) = False by simp,↓reduceIte]
    by_cases hk : 0 < k
    · simp only [ite_eq_left hk,show k-1 + count (Function.update x i true) = k + count x by omega]
      ring
    simp only [ite_eq_right hk]
    ring
  · have h' := update i x false
    rw [hx,show true.toNat = 1 by rfl,show false.toNat = 0 by rfl] at h'
    simp only [↓reduceIte,show k+1 + count (Function.update x i false) = k + count x by omega]
    split_ifs <;> ring

theorem product (f : ℂ → ℂ) (m : ℕ) (η : ℂ) (v : ι → ℂ) (l : List ι)
    {p q : Aux ι} {r : ℕ → ℂ}
    (h : ∀ k x, p k x = r (k+count x) * q k x) (k : ℕ) (x : ι → Bool) :
    ordered f m η v l p k x = r (k+count x) * ordered f m η v l q k x := by
  induction l generalizing k x with
  | nil => exact h k x
  | cons i l ih => exact step f m η (v i) i ih k x

theorem traced (f : ℂ → ℂ) (m : ℕ) (η t : ℂ) (v : ι → ℂ) (l : List ι)
    (p : SpinAmplitudes ι) (r : ℕ → ℂ) (x : ι → Bool) :
    action f m η t v l (fun y => r (count y) * p y) x =
      r (count x) * action f m η t v l p x := by
  rw [action,action,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he (j : ℕ) (u : ι → Bool) :
      slot k (fun y => r (count y) * p y) j u =
      (fun b => r (b-k)) (j+count u) * slot k p j u := by
    by_cases hh : j=k <;> simp [slot,hh]
  rw [product f m η v l (r:=fun b => r (b-k)) he k x]
  simp only [Nat.add_sub_cancel_left]
  ring

theorem column_commutes (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (l : List ι)
    (m : ℕ) (y : ℂ) (p : SpinAmplitudes ι) (r : ℕ → ℂ) (x : ι → Bool) :
    column W z ξ l m y (fun u => r (count u) * p u) x =
      r (count x) * column W z ξ l m y p x := by
  rw [column,column,traced]
  ring

theorem vanishing (W : Q.Weights) (z : ℝ) (ξ : ι → ℂ) (l : List ι)
    (m : ℕ) (y : ℂ) (x u : ι → Bool) (hne : count x ≠ count u) :
    column W z ξ l m y (Pi.single u 1) x = 0 := by
  let r := fun k => if k = count u then (1:ℂ) else 0
  have he : (fun a => r (count a) * (Pi.single u 1 : SpinAmplitudes ι) a) = Pi.single u 1 := by
    funext a
    by_cases h : a=u <;> simp [h,r]
  have hh := column_commutes W z ξ l m y (Pi.single u 1) r x
  rw [he,show r (count x) = 0 by simp [r,hne],zero_mul] at hh
  exact hh

theorem derivative (W : Q.Weights) (z : ℝ) (ξ : ℂ → ι → ℂ) (l : List ι)
    (m : ℕ) (y : ℂ) (x u : ι → Bool) (hne : count x ≠ count u) :
    deriv (fun t => column W z (ξ t) l m y (Pi.single u 1) x) 0 = 0 := by
  simp only [fun t => vanishing W z (ξ t) l m y x u hne,deriv_const]

/-- Before taking a trace, the sum of the charge of the two spins
and the index of the additional site is conserved by B_d(y,λ).
Both boundary values k=0 and k=m are included. -/
def B (W : Q.Weights) (m : ℕ) (y : ℂ) (j k : ℕ) (x u : Bool → Bool) (a : ℂ) :=
  let v := (-y-(m+1:ℕ)*W.η)/2
  let s := fun i : Bool => if i then v-a/4 else v+W.η+a/4
  ordered W.s m W.η s [false,true] (slot k (Pi.single u 1)) j x / gFactor W (m+1) y

theorem selection (W : Q.Weights) (m : ℕ) (y : ℂ) (j k : ℕ) (x u : Bool → Bool)
    (hne : j + count x ≠ k + count u) : B W m y j k x u = 0 := by
  let r := fun q => if q = k + count u then (1:ℂ) else 0
  let p : Aux Bool := slot k (Pi.single u 1)
  have hp (l : ℕ) (w : Bool → Bool) : p l w = r (l+count w) * p l w := by
    by_cases h : l=k
    · by_cases hw : w=u <;> simp [slot,p,h,hw,r]
    simp [slot,p,h]
  funext a
  let v := (-y-(m+1:ℕ)*W.η)/2
  let s := fun i : Bool => if i then v-a/4 else v+W.η+a/4
  have he := product W.s m W.η s [false,true] (r:=r) hp j x
  rw [show r (j+count x)=0 by simp [r,hne],zero_mul] at he
  change ordered W.s m W.η s [false,true] p j x / gFactor W (m+1) y = 0
  rw [he,zero_div]

theorem derivative_B (W : Q.Weights) (m : ℕ) (y : ℂ) (j k : ℕ) (x u : Bool → Bool)
    (hne : j + count x ≠ k + count u) : deriv (B W m y j k x u) 0 = 0 := by
  rw [selection W m y j k x u hne]
  simp


/- The physical product P_R^d in the other direction. Rows and columns
include an extra site of dimension d and two auxiliary spins. -/
abbrev Basis (R d : ℕ) := (Fin R → Bool) × Fin d
abbrev Index (R d : ℕ) := Basis R d × (Bool → Bool)
abbrev Op (R d : ℕ) := Matrix (Index R d) (Index R d) ℂ
variable {R d : ℕ}

def total (x : Index R d) : ℕ := count x.1.1 + x.1.2.val + count x.2
def Preserves (A : Op R d) : Prop := ∀ x u, total x ≠ total u → A x u = 0

theorem Preserves.mul {A D : Op R d} (ha : Preserves A) (hd : Preserves D) :
    Preserves (A*D) := by
  intro x u h
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : total x = total i
  · rw [hd i u (hi ▸ h),mul_zero]
  rw [ha x i hi,zero_mul]

def ordinary (W : Q.Weights) (a : ℂ) (i : Fin R) : Op R d :=
  Matrix.of fun x u =>
    if x.1.2 = u.1.2 ∧ x.1.1 = Function.update u.1.1 i (x.1.1 i) then
      B W 1 0 (x.1.1 i).toNat (u.1.1 i).toNat x.2 u.2 a
    else 0

def extra (W : Q.Weights) (y a : ℂ) : Op R d :=
  Matrix.of fun x u =>
    if x.1.1 = u.1.1 then B W (d-1) y x.1.2.val u.1.2.val x.2 u.2 a else 0

theorem ordinary_preserves (W : Q.Weights) (a : ℂ) (i : Fin R) :
    Preserves (ordinary (d:=d) W a i) := by
  intro x u hx
  rw [ordinary,Matrix.of_apply]
  split
  · rename_i h
    have e := update i u.1.1 (x.1.1 i)
    rw [←h.2] at e
    unfold total at hx
    rw [h.1] at hx
    exact congrFun (selection W 1 0 (x.1.1 i).toNat (u.1.1 i).toNat x.2 u.2 (by omega)) a
  rfl

theorem extra_preserves (W : Q.Weights) (y a : ℂ) :
    Preserves (extra (R:=R) (d:=d) W y a) := by
  intro x u hx
  rw [extra,Matrix.of_apply]
  split
  · rename_i h
    unfold total at hx
    rw [h] at hx
    exact congrFun (selection W (d-1) y x.1.2.val u.1.2.val x.2 u.2 (by omega)) a
  rfl

def full (W : Q.Weights) (y a : ℂ) : Op R d :=
  extra W y a * (((List.finRange R).reverse).map (ordinary W a)).prod

theorem full_preserves (W : Q.Weights) (y a : ℂ) :
    Preserves (full (R:=R) (d:=d) W y a) := by
  unfold full
  apply (extra_preserves (R:=R) (d:=d) W y a).mul
  generalize (List.finRange R).reverse = l
  induction l with
  | nil =>
    intro x u h
    have hn : x ≠ u := fun he => h (congrArg total he)
    change (1:Op R d) x u = 0
    exact Matrix.one_apply_ne hn
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (ordinary_preserves W a i).mul ih

def transfer (W : Q.Weights) (y a : ℂ) (x u : Basis R d) :=
  ∑ b : Bool → Bool, full W y a (x,b) (u,b)

def J (W : Q.Weights) (y : ℂ) : Matrix (Basis R d) (Basis R d) ℂ :=
  Matrix.of fun x u => 2*W.s W.η * deriv (fun a => transfer W y a x u) 0

theorem J_preserves (W : Q.Weights) (y : ℂ) (x u : Basis R d)
    (h : count x.1 + x.2.val ≠ count u.1 + u.2.val) : J W y x u = 0 := by
  have ht (a : ℂ) : transfer W y a x u = 0 := by
    exact sum_eq_zero fun b _ => full_preserves W y a (x,b) (u,b) (by simpa [total] using h)
  simp [J,ht]



/-- The diagonal charge Q_R + D_d. -/
def diagonalCharge (x : Basis R d) : ℂ :=
  ((count x.1 + x.2.val : ℕ):ℂ) - (R:ℂ)/2 - ((d:ℂ)-1)/2

theorem J_commutes (W : Q.Weights) (y : ℂ) :
    Commute (J (R:=R) (d:=d) W y) (Matrix.diagonal diagonalCharge) := by
  show J (R:=R) (d:=d) W y * Matrix.diagonal diagonalCharge =
    Matrix.diagonal diagonalCharge * J W y
  ext x u
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : count x.1 + x.2.val = count u.1 + u.2.val
  · unfold diagonalCharge
    rw [h,mul_comm]
  rw [J_preserves W y x u h,mul_zero,zero_mul]

end Charge

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.J_commutes

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.ordinary_preserves
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.extra_preserves
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.full_preserves
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.J_preserves

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.selection
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.derivative_B

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.update
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.step
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.product
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.traced
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.column_commutes
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.vanishing
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.derivative
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
