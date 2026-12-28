import XXZ.PhaseFourDetGramBalance
import XXZ.PhaseFourDetShiftAction
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Step 70, determinant §4.1. Differentiate a family through the
selected roots, keeping the omitted factor fixed. Both halves of the
input vector use exactly the coefficient order of Step65.Det.J. -/
noncomputable section
open Polynomial Complex Matrix Finset
namespace XXZ.Step70.Volume.Window
open Step37.FcWronskian Step68.Shift Step65.Det Step65.Det.Isotropic
variable {n q b p a : ℕ}

def positions (c : Fin (2*q) → ℂ) := (c ∘ (uj q).symm) ∘ Sum.inl
def transfers (c : Fin (2*q) → ℂ) := (c ∘ (uj q).symm) ∘ Sum.inr

def selectedInput (w : Window n q b p a) (c : Fin (2*q) → ℂ) :=
  inputMap b w.Q₀ w.root w.speed w.t w.t' *ᵥ (c ∘ (uj q).symm)

def increment (w : Window n q b p a) (c : Fin (2*q) → ℂ) : Step37.FcWronskian.Index n → ℂ :=
  (w.sourceMatrix *ᵥ c) ∘ finSumFinEquiv

theorem increment_eq (w : Window n q b p a) (c : Fin (2*q) → ℂ) :
    w.increment c = ((w.selectedInput c ∘ w.ui) ∘ finSumFinEquiv) := by
  rw [increment,sourceMatrix,submatrix_mulVec_equiv]
  rfl

theorem vector_increment (w : Window n q b p a) (c : Fin (2*q) → ℂ) :
    vector n (w.increment c) = w.sourceMatrix *ᵥ c := by
  funext i
  simp [vector,increment]

theorem powers_eval {N k l : ℕ} (h : N=k+l) (x : Fin k ⊕ Fin l → ℂ) (r : ℂ) :
    ∑ j : Fin N, x (((finCongr h).trans finSumFinEquiv.symm) j)*r^j.val =
      ∑ j, x j * powers k l r j := by
  subst N
  rw [←finSumFinEquiv.sum_comp]
  refine sum_congr rfl fun j _ => ?_
  rcases j with i|i <;> simp [powers]

theorem evaluate_low (u : Fin n → ℂ) (r : ℂ) :
    (Step37.FcWronskian.input n 0 u).eval r = ∑ i, u i * r^i.val :=
  (eval_vector (T_degree_lt n (Sum.elim u u)) u (input_low n 0 u) r).symm

theorem first_input {w : Window n q b p a} (hr : Function.Injective w.root)
    (c : Fin (2*q) → ℂ) (r : ℂ) :
    (dQ (w.increment c)).eval r =
      w.Q₀.eval r * ∑ j, (∏ i ∈ univ.erase j, (r-w.root i)) * (-(w.speed j*positions c j)) := by
  rw [dQ,evaluate_low,increment_eq]
  let e := w.count.trans (Nat.add_comm _ _)
  change (∑ i : Fin n,
    w.selectedInput c (w.ui (finSumFinEquiv (.inl i))) * r^i.val) = _
  have hu (i : Fin n) : w.ui (finSumFinEquiv (.inl i)) =
      .inl (((finCongr e).trans finSumFinEquiv.symm) i) := by simp [ui]
  simp only [hu]
  have h := powers_eval e (w.selectedInput c ∘ Sum.inl) r
  simp only [Function.comp_apply] at h
  rw [h]
  have he : w.selectedInput c ∘ Sum.inl =
      multiply b q w.Q₀ *ᵥ (Volume.differential w.root w.speed *ᵥ positions c) :=
    (input_variation b w.Q₀ hr w.speed w.t w.t' (c ∘ (uj q).symm)).1
  change (∑ j, (w.selectedInput c ∘ Sum.inl) j * powers b q r j) = _
  rw [he,eval_multiply (show w.Q₀.natDegree ≤ b from (monic_product w.r).1.le)]
  apply congrArg (w.Q₀.eval r * ·)
  simp only [mulVec,dotProduct,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_right_comm _ (positions c j),←Finset.sum_mul,Volume.differential,Matrix.of_apply]
  rw [eval_vector (column_degree w.root w.speed j) (fun i => (columnPoly w.root w.speed j).coeff i.val) (fun _ => rfl) r,columnPoly,leave,
    eval_mul,eval_C,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  ring

theorem second_input {w : Window n q b p a} (hr : Function.Injective w.root)
    (c : Fin (2*q) → ℂ) (j : Fin q) :
    (dT (w.increment c)).eval (w.root j)=
      w.t j * transfers c j - w.t' j * w.speed j * positions c j := by
  rw [dT,evaluate_low,increment_eq]
  change (∑ i : Fin n,
    w.selectedInput c (w.ui (finSumFinEquiv (.inr i))) * w.root j^i.val) = _
  have hu (i : Fin n) : w.ui (finSumFinEquiv (.inr i)) =
      .inr (((finCongr w.count).trans finSumFinEquiv.symm) i) := by
        simp only [ui,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]
  simp only [hu]
  have h := powers_eval w.count (w.selectedInput c ∘ Sum.inr) (w.root j)
  simp only [Function.comp_apply] at h
  rw [h,Fintype.sum_sum_type]
  have ht := (input_variation b w.Q₀ hr w.speed w.t w.t' (c ∘ (uj q).symm)).2
  have hh (i : Fin b) : w.selectedInput c (.inr (.inr i))=0 := ht.1 i
  simp only [hh,zero_mul,sum_const_zero,add_zero]
  refine Eq.trans ?_ (ht.2 j)
  simp only [mulVec,dotProduct,vandermonde_apply,powers,Sum.elim_inl]
  refine sum_congr rfl fun i _ => mul_comm _ _

end XXZ.Step70.Volume.Window
end

/-! The rapidity in Window is half the cylindrical variable.
Moving vⱼ by t αⱼ/2 therefore changes the root by
t αⱼ sinh(2vⱼ)/2 to first order. -/
noncomputable section
open Complex Matrix Polynomial Finset
namespace XXZ.Step70.Volume.Window
open Step37.FcWronskian Step68.Shift Step65.Det Step65.Det.Isotropic
variable {n q b p a : ℕ} {w : Window n q b p a}
variable {x : Step37.FcWronskian.Index n → ℂ}

def travel (w : Window n q b p a) (α : Fin q → ℂ) (s : ℂ) (i : Fin q) :=
  w.v i+s*(α i/2)

@[simp] theorem travel_zero (w : Window n q b p a) (α : Fin q → ℂ) : w.travel α 0=w.v := by
  funext i;simp [travel]

def movingQ (w : Window n q b p a) (α : Fin q → ℂ) (s : ℂ) := w.Q₀*block (w.travel α s)
def movingT (w : Window n q b p a) (c : Fin (2*q) → ℂ) (s : ℂ) :=
  w.T+C s*dT (w.increment c)

def path (w : Window n q b p a) (c : Fin (2*q) → ℂ) (s : ℂ) :=
  pack n (w.movingQ (positions c) s) (w.movingT c s)

theorem movingQ_monic (w : Window n q b p a) (α : Fin q → ℂ) (s : ℂ) :
    (w.movingQ α s).IsMonicOfDegree n := by
  have h : (w.movingQ α s).IsMonicOfDegree (b+q) :=
    (monic_product w.r).mul (monic_product (base ∘ w.travel α s))
  exact (show b+q=n from (Nat.add_comm _ _).trans w.count.symm) ▸ h

theorem movingT_degree (hT : Step37.FcWronskian.T n x=w.T)
    (c : Fin (2*q) → ℂ) (s : ℂ) : (w.movingT c s).degree < n := by
  have h : (dT (w.increment c)).degree < n := T_degree_lt n (w.increment c)
  rw [movingT,←hT,←smul_eq_C_mul]
  exact (degree_add_le _ _).trans_lt (max_lt (T_degree_lt n x) ((degree_smul_le _ _).trans_lt h))

theorem path_Q (w : Window n q b p a) (c : Fin (2*q) → ℂ) (s : ℂ) :
    Q n (w.path c s)=w.Q₀*block (w.travel (positions c) s) :=
  Q_pack (w.movingQ_monic _ _) _

theorem path_T (hT : Step37.FcWronskian.T n x=w.T) (c : Fin (2*q) → ℂ) (s : ℂ) :
    Step37.FcWronskian.T n (w.path c s)=w.movingT c s :=
  T_pack _ (movingT_degree hT c s)

theorem path_zero (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T)
    (c : Fin (2*q) → ℂ) : w.path c 0=x := by
  simp only [path,movingQ,movingT,travel_zero,map_zero,zero_mul,add_zero,←hQ,←hT]
  exact pack_exact x

theorem speed_deriv (v d : ℂ) :
    HasDerivAt (fun s : ℂ => base (v+s*(d/2))) (sinh (2*v)/2*d) 0 := by
  have h : HasDerivAt base (sinh (2*v)) v := by
    rw [sinh_two_mul]
    simpa using! (hasDerivAt_sinh v).pow 2
  have g := h.comp_of_eq (0:ℂ) (((hasDerivAt_id' (0:ℂ)).mul_const (d/2)).const_add v) (by simp)
  simpa only [one_mul,Function.comp_def,show sinh (2*v)*(d/2)=sinh (2*v)/2*d by ring] using! g

theorem movingQ_analytic (w : Window n q b p a) (α : Fin q → ℂ) :
    Step61.Chart.Family (w.movingQ α) 0 := by
  refine Step61.Chart.Family.by_eval ⟨n,fun s => (w.movingQ_monic α s).1.le⟩ ?_
  intro r
  simp only [movingQ,block,eval_mul,eval_prod,eval_sub,eval_X,eval_C]
  refine analyticAt_const.mul (univ.analyticAt_fun_prod fun i _ => ?_)
  unfold travel base
  fun_prop

theorem movingQ_deriv (hr : Function.Injective w.root) (c : Fin (2*q) → ℂ) :
    DPoly (w.movingQ (positions c)) (dQ (w.increment c)) := by
  have hh := w.movingQ_analytic (positions c)
  obtain ⟨P,hP⟩ := Step65.Det.Isotropic.differential hh
  have he : P=dQ (w.increment c) := by
    apply Polynomial.funext
    intro r
    have hx := hP.value hh.bounded r
    apply hx.unique
    rw [first_input hr c]
    have h (i : Fin q) :
        HasDerivAt (fun s : ℂ => r-base (w.travel (positions c) s i))
          (-(w.speed i*positions c i)) 0 := by
      simpa only [zero_sub] using! (speed_deriv (w.v i) (positions c i)).const_sub r
    have hu := (HasDerivAt.fun_finsetProd (u:=univ)
      (f:=fun i s => r-base (w.travel (positions c) s i))
      (f':=fun i => -(w.speed i*positions c i)) (fun i _ => h i)).const_mul (w.Q₀.eval r)
    simp only [movingQ,block,eval_mul,eval_prod,eval_sub,eval_X,eval_C,root,Function.comp_apply]
    simpa only [travel_zero,smul_eq_mul] using! hu
  rwa [←he]

theorem movingT_deriv (w : Window n q b p a) (c : Fin (2*q) → ℂ) :
    DPoly (w.movingT c) (dT (w.increment c)) := by
  intro j
  simp only [movingT,coeff_add,coeff_C_mul]
  simpa using! ((hasDerivAt_id' (0:ℂ)).mul_const ((dT (w.increment c)).coeff j)).const_add
    (w.T.coeff j)

theorem path_deriv (hr : Function.Injective w.root) (c : Fin (2*q) → ℂ) :
    HasDerivAt (w.path c) (w.increment c) 0 := by
  have h := (movingQ_deriv hr c).pack (w.movingT_deriv c) n
  have he : pack n (dQ (w.increment c)) (dT (w.increment c))=w.increment c := by
    funext i
    rcases i with i|i <;> exact input_low n 0 _ i
  rw [he] at h
  exact h

theorem root_deriv (w : Window n q b p a) (c : Fin (2*q) → ℂ) (i : Fin q) :
    HasDerivAt (fun s => base (w.travel (positions c) s i)) (w.speed i*positions c i) 0 :=
  speed_deriv (w.v i) (positions c i)

theorem transfer_deriv (hr : Function.Injective w.root) (c : Fin (2*q) → ℂ) (i : Fin q) :
    HasDerivAt (fun s => (w.movingT c s).eval (base (w.travel (positions c) s i)))
      (w.t i*transfers c i) 0 := by
  let P := dT (w.increment c)
  let r := fun s => base (w.travel (positions c) s i)
  have hd := w.root_deriv c i
  have h₀ := (w.T.hasDerivAt _).comp (0:ℂ) hd
  have h₁ := (P.hasDerivAt _).comp (0:ℂ) hd
  have hf := h₀.add ((hasDerivAt_id' (0:ℂ)).mul h₁)
  change HasDerivAt (fun s => w.T.eval (r s) + s*P.eval (r s)) _ 0 at hf
  simp only [movingT,eval_add,eval_mul,eval_C]
  change HasDerivAt (fun s => w.T.eval (r s) + s*P.eval (r s)) _ 0
  convert hf using 1
  simp only [Function.comp_apply,travel_zero,one_mul,zero_mul,add_zero,P,
    show base (w.v i)=w.root i from rfl,second_input hr c]
  unfold t t'
  ring

end XXZ.Step70.Volume.Window
end


