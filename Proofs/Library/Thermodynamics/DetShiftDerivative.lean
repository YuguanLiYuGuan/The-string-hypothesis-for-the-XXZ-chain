import XXZ.PhaseFourDetShiftLift

/-! Step 60 isotropic §§2–4. First derivatives of the two residuals.
A bounded-degree family is differentiated coefficient by coefficient.
The use of polynomials keeps track of every high coefficient. -/
noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step61.Chart
variable {n : ℕ} {P Q : ℂ → ℂ[X]} {p q : ℂ[X]}

def DPoly (P : ℂ → ℂ[X]) (p : ℂ[X]) :=
  ∀ i, HasDerivAt (fun t => (P t).coeff i) (p.coeff i) 0

theorem differential (h : Family P 0) : ∃ p, DPoly P p := by
  obtain ⟨n,hn⟩ := h.bounded
  let f (i : ℕ) := deriv (fun t => (P t).coeff i) 0
  have he (i) (hi : n < i) : f i = 0 := by
    have hx : (fun t => (P t).coeff i) = fun _ : ℂ => 0 :=
      funext fun t => coeff_eq_zero_of_natDegree_lt ((hn t).trans_lt hi)
    rw [show f i = deriv (fun t => (P t).coeff i) 0 from rfl,hx,deriv_const]
  refine ⟨Step61.Auxiliary.pack n f,?_⟩
  intro i
  rw [Step61.Auxiliary.coeff_pack _ _ he]
  exact (h.coeff i).differentiableAt.hasDerivAt

namespace DPoly

theorem unique (hp : DPoly P p) (hq : DPoly P q) : p = q :=
  by ext i;exact (hp i).unique (hq i)

theorem const (p : ℂ[X]) : DPoly (fun _ => p) 0 := by
  intro i
  rw [coeff_zero]
  exact hasDerivAt_const _ _

theorem add (hp : DPoly P p) (hq : DPoly Q q) : DPoly (fun z => P z + Q z) (p+q) := by
  intro i
  simp only [coeff_add]
  exact (hp i).add (hq i)

theorem sub (hp : DPoly P p) (hq : DPoly Q q) : DPoly (fun z => P z - Q z) (p-q) := by
  intro i
  simp only [coeff_sub]
  exact (hp i).sub (hq i)

theorem mul (hp : DPoly P p) (hq : DPoly Q q) :
    DPoly (fun z => P z * Q z) (p*Q 0+P 0*q) := by
  intro i
  simp only [coeff_add,coeff_mul,←sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hp j.1).mul (hq j.2)

theorem smul (hp : DPoly P p) (a : ℂ) :
    DPoly (fun z => C a * P z) (C a*p) := by
  intro i
  simp only [coeff_C_mul]
  exact (hp i).const_mul a

theorem congr (hp : DPoly P p) (he : ∀ z, P z = Q z) : DPoly Q p :=
  funext he ▸ hp

theorem high (hp : DPoly P p) {i : ℕ} {r : ℂ}
    (he : ∀ z, (P z).coeff i = r) : p.coeff i = 0 := by
  exact (hp i).unique ((hasDerivAt_const 0 r).congr_of_eventuallyEq
    (Eventually.of_forall he))

theorem small (hp : DPoly P p) (hd : ∀ y, (P y).degree < n) : p.degree < n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  exact hp.high fun y => (degree_lt_iff_coeff_zero _ _).mp (hd y) i hi

theorem monic (hp : DPoly P p) (hd : ∀ y, (P y).IsMonicOfDegree n) : p.degree < n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · exact hp.high fun y => ((isMonicOfDegree_iff ..).mp (hd y)).2
  exact hp.high fun y => coeff_eq_zero_of_natDegree_lt ((hd y).1.trans_lt hi)

theorem bound (hp : DPoly P p) (hd : ∀ y, (P y).natDegree ≤ n) : p.natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hi =>
    hp.high fun y => coeff_eq_zero_of_natDegree_lt ((hd y).trans_lt hi)

theorem value (hp : DPoly P p) (h : ∃ N : ℕ, ∀ y, (P y).natDegree ≤ N) (u : ℂ) :
    HasDerivAt (fun y => (P y).eval u) (p.eval u) 0 := by
  obtain ⟨N,hN⟩ := h
  simp only [fun y => eval_eq_sum_range' (Nat.lt_succ_of_le (hN y)) (x:=u),
    eval_eq_sum_range' (Nat.lt_succ_of_le (hp.bound hN)) (x:=u)]
  exact HasDerivAt.fun_sum fun i _ => (hp i).mul_const _

theorem down_coeff (e : ℂ) (p : ℂ[X]) (i : ℕ) :
    (p.comp (Shift.down e)).coeff i = p.coeff i * e^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial j c =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,Shift.down,mul_pow,
      ←map_pow,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    split <;> simp_all

theorem down (hp : DPoly P p) (e : ℂ) :
    DPoly (fun z => (P z).comp (Shift.down e)) (p.comp (Shift.down e)) := by
  intro i
  simp only [down_coeff]
  exact (hp i).mul_const _

end DPoly

theorem companion_coeff (p : ℂ[X]) (hd : p.natDegree ≤ n) (e : ℂ) (i : ℕ) :
    (companion p n e).coeff i = p.coeff i * e^(n-i) := by
  rw [companion,coeff_C_mul,coeff_scaleRoots]
  by_cases h : i ≤ p.natDegree
  · rw [mul_left_comm,←pow_add,show n-p.natDegree+(p.natDegree-i) = n-i by omega]
  simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]

theorem DPoly.companion (hp : DPoly P p) (hd : ∀ y, (P y).natDegree ≤ n) (e : ℂ) :
    DPoly (fun z => Isotropic.companion (P z) n e) (Isotropic.companion p n e) := by
  intro i
  simp only [fun y => companion_coeff _ (hd y) e i,companion_coeff _ (hp.bound hd) e i]
  exact (hp i).mul_const _

theorem DPoly.scale (hp : DPoly P p) (hd : ∀ y, (P y).IsMonicOfDegree n) (e : ℂ) :
    DPoly (fun z => (P z).scaleRoots e) (Isotropic.companion p n e) := by
  apply (hp.companion (fun y => (hd y).1.le) e).congr
  intro z
  simp [Isotropic.companion,(hd z).1]

theorem down_inj {e : ℂ} (he : e ≠ 0) (h : p.comp (Shift.down e) = q.comp (Shift.down e)) :
    p = q := by
  apply Polynomial.funext
  intro y
  have hh := congrArg (fun f : ℂ[X] => f.eval (y/e)) h
  simpa only [eval_comp,Shift.down,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ he] using hh

end XXZ.Step65.Det.Isotropic

end

/-! Step 60 isotropic §§1,2,4. Action of the two matrices in
PhaseFourDetEndpointJacobian on coefficient vectors. The low
component comes first in both matrices. -/
noncomputable section
open Polynomial Finset Matrix
namespace XXZ.Step65.Det.Isotropic
open Step37.FcWronskian
variable {n m d : ℕ} {U V P R u v p r G : ℂ[X]}

abbrev Vec (n : ℕ) := Fin (n+n) → ℂ

def glue (n m : ℕ) (U V : ℂ[X]) (i : Fin n) :=
  if i.val < m then U.coeff i.val else V.coeff (i.val-m)

def vector (n : ℕ) (x : Index n → ℂ) : Vec n := x ∘ finSumFinEquiv.symm

def joined (n m : ℕ) (u v p r : ℂ[X]) : Vec n :=
  vector n (Sum.elim (glue n m u v) (glue n m p r))

theorem reindex_mul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    Matrix.reindex e e A *ᵥ (x ∘ e.symm) = (A *ᵥ x) ∘ e.symm := by
  funext i
  simp only [reindex_apply,mulVec,dotProduct,Function.comp_apply,submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j => A (e.symm i) j*x j)

theorem glue_zero (h : m ≤ n) (hu : U.degree < m) (hv : V.degree < n-m)
    (hz : glue n m U V = 0) : U = 0 ∧ V = 0 := by
  constructor
  · ext i
    rw [coeff_zero]
    rcases lt_or_ge i m with hi|hi
    · simpa [glue,hi] using congrFun hz ⟨i,by omega⟩
    exact (degree_lt_iff_coeff_zero _ _).mp hu i hi
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i (n-m) with hi|hi
  · simpa [glue,show ¬i+m < m by omega] using congrFun hz ⟨i+m,by omega⟩
  exact (degree_lt_iff_coeff_zero _ _).mp hv i hi

theorem joined_zero (h : m ≤ n)
    (hu : u.degree < m) (hv : v.degree < n-m) (hp : p.degree < m) (hr : r.degree < n-m)
    (hz : joined n m u v p r = 0) : u=0 ∧ v=0 ∧ p=0 ∧ r=0 := by
  have he : Sum.elim (glue n m u v) (glue n m p r) = 0 := by
    funext i
    simpa only [joined,vector,Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply]
      using congrFun hz (finSumFinEquiv i)
  obtain ⟨h₁,h₂⟩ := glue_zero h hu hv (funext fun i => congrFun he (Sum.inl i))
  exact ⟨h₁,h₂,glue_zero h hp hr (funext fun i => congrFun he (Sum.inr i))⟩

def columns (n m : ℕ) (L R : ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j.val < m then (L*X^j.val).coeff i.val
    else (R*X^(j.val-m)).coeff i.val

theorem product_sum (L : ℂ[X]) (h : U.degree < m) (i : ℕ) :
    ∑ j : Fin m, (L*X^j.val).coeff i * U.coeff j.val = (L*U).coeff i := by
  by_cases hz : U = 0
  · simp [hz]
  have hd := (natDegree_lt_iff_degree_lt hz).mpr h
  conv_rhs => rw [U.as_sum_range_C_mul_X_pow' hd,Finset.mul_sum,Polynomial.finsetSum_coeff]
  refine (Fin.sum_univ_eq_sum_range (fun j : ℕ => (L * X^j : ℂ[X]).coeff i * U.coeff j) m).trans ?_
  exact sum_congr rfl fun j _ => by rw [mul_left_comm L,coeff_C_mul,mul_comm]

theorem columns_apply (h : m ≤ n) (L R : ℂ[X]) (hu : u.degree < m)
    (hv : v.degree < n-m) (i : Fin n) :
    (columns n m L R *ᵥ glue n m u v) i = (L*u+R*v).coeff i.val := by
  let e : Fin (m+(n-m)) ≃ Fin n := finCongr (Nat.add_sub_of_le h)
  rw [mulVec,dotProduct,←Equiv.sum_comp e,Fin.sum_univ_add,coeff_add]
  apply congrArg₂ (· + ·)
  · convert product_sum L hu i.val using 1
    apply sum_congr rfl
    intro j _
    simp [e,columns,glue,j.isLt]
  convert product_sum R hv i.val using 1
  apply sum_congr rfl
  intro j _
  simp [e,columns,glue]

theorem sylvester_entry (P : ℂ[X]) (h : P.natDegree ≤ n) (i j : ℕ) :
    (if i ∈ Set.Icc j (j+n) then P.coeff (i-j) else 0) = (P*X^j).coeff i := by
  simp only [coeff_mul_X_pow',Set.mem_Icc]
  split_ifs with h₀ h₁ h₂
  · rfl
  · omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl

theorem factor_columns (h : m ≤ n) (hU : U.natDegree ≤ m) (hV : V.natDegree ≤ n-m) :
    factorMatrix h U V = columns n m V U := by
  let e : Fin (m+(n-m)) ≃ Fin n := finCongr (Nat.add_sub_of_le h)
  apply Matrix.ext
  intro i j
  obtain ⟨j,rfl⟩ := e.surjective j
  change Matrix.reindex e e _ i (e j) = _
  rw [Matrix.reindex_apply,submatrix_apply,Equiv.symm_apply_apply]
  induction j using Fin.addCases with
  | left j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_left,columns,Matrix.of_apply,
      ite_eq_left (show (e (Fin.castAdd (n-m) j)).val < m from j.isLt)]
    exact sylvester_entry V hV _ _
  | right j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_right,columns,Matrix.of_apply]
    change _ = if m+j.val < m then _ else (U*X^(m+j.val-m)).coeff i.val
    rw [ite_eq_right (by omega : ¬m+j.val < m),Nat.add_sub_cancel_left]
    exact sylvester_entry U hU _ _

theorem scaling_apply (hu : u.natDegree ≤ d) (e : ℂ) :
    scaling n m d e *ᵥ glue n m u v = glue n m (companion u d e) v := by
  funext i
  rw [scaling,mulVec_diagonal,glue,glue,exponent]
  split <;> simp only [companion_coeff _ hu,pow_zero,one_mul,mul_comm]

theorem companion_small (hu : u.degree < m) (d : ℕ) (e : ℂ) :
    (companion u d e).degree < m := by
  rw [companion,degree_mul,degree_scaleRoots]
  exact (add_le_add_left degree_C_le _).trans_lt (by rwa [zero_add])

theorem factor_scaled (h : m ≤ n) (hU : U.natDegree ≤ m) (hV : V.natDegree ≤ n-m)
    (hu : u.degree < m) (hv : v.degree < n-m) (hd : m ≤ d) (e : ℂ) (i : Fin n) :
    ((factorMatrix h U V * scaling n m d e) *ᵥ glue n m u v) i =
      (V*companion u d e + U*v).coeff i.val := by
  rw [←mulVec_mulVec,scaling_apply ((natDegree_le_of_degree_le hu.le).trans hd),
    factor_columns h hU hV]
  exact columns_apply h _ _ (companion_small hu _ _) hv i

theorem input_action (h : m ≤ n) (hU : U.natDegree ≤ m) (hV : V.natDegree ≤ n-m)
    (hP : P.natDegree ≤ m) (hR : R.natDegree ≤ n-m)
    (hu : u.degree < m) (hv : v.degree < n-m) (hp : p.degree < m) (hr : r.degree < n-m)
    (e : ℂ) :
    inputBasis h U V P R e *ᵥ joined n m u v p r =
      vector n (pack n (V*companion u m e+U*v)
        (R*companion u m e+P*v+(V*companion p (2*n-m+1) e + U*r))) := by
  unfold inputBasis joined vector
  dsimp only
  rw [reindex_mul,fromBlocks_mulVec,zero_mulVec,add_zero]
  apply congrArg (fun f : Index n → ℂ => f ∘ finSumFinEquiv.symm)
  funext i
  cases i with
  | inl i => exact factor_scaled h hU hV hu hv le_rfl e i
  | inr i =>
    change (_ + _) = (R*companion u m e+P*v+(V*companion p (2*n-m+1) e + U*r)).coeff i.val
    rw [coeff_add]
    exact congrArg₂ (· + ·) (factor_scaled h hP hR hu hv le_rfl e i)
      (factor_scaled h hU hV hp hr (show m ≤ 2*n-m+1 by omega) e i)

theorem output_columns (n m : ℕ) (G : ℂ[X]) (e : ℂ) :
    outputBasis n m G e =
      columns (n+n) (2*m) 1 G * scaling (n+n) (2*m) (2*n) e := by
  apply Matrix.ext
  intro i j
  rw [scaling,mul_diagonal,outputBasis,columns,Matrix.of_apply,Matrix.of_apply,exponent]
  split
  · rw [one_mul,coeff_X_pow]
    by_cases h : i = j
    · simp [h]
    simp [h,mt Fin.ext h]
  simp

theorem output_action (h : m ≤ n) (G : ℂ[X]) (e : ℂ)
    (hu : u.degree < ((2*m:ℕ):WithBot ℕ)) (hv : v.degree < ((2*(n-m):ℕ):WithBot ℕ)) (i : Fin (n+n)) :
    (outputBasis n m G e *ᵥ glue (n+n) (2*m) u v) i =
      (companion u (2*n) e + G*v).coeff i.val := by
  have hh : (n+n)-2*m = 2*(n-m) := by omega
  rw [output_columns,←mulVec_mulVec,
    scaling_apply ((natDegree_le_of_degree_le hu.le).trans (by omega : 2*m ≤ 2*n)),
    columns_apply (by omega : 2*m ≤ n+n) _ _ (companion_small hu _ _) (by rwa [hh]),one_mul]

end XXZ.Step65.Det.Isotropic
