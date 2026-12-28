import XXZ.PhaseThreeOddEigen
import XXZ.PhaseFourDetSeries
import XXZ.PhaseFourDetOrders

/-! Step 65 §2. The change X ↦ -X on the double row.
This is the staggered sign of XXZ/Staggered.lean extended to
configurations including the auxiliary site. Conjugation along
the row uses Step37Transfer.tr_telescope. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step65.Det.Reflection
open Step33 Step37
variable {N n : ℕ}

def sign (S : Conf N) := ∏ i ∈ S, (-1:ℂ)^i.val
def Z (N : ℕ) := Matrix.diagonal (sign (N:=N))

theorem sign_sq (S : Conf N) : sign S * sign S = 1 := by
  rw [sign,←prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [←mul_pow,neg_one_mul,neg_neg,one_pow]

theorem sign_flip (j : Fin N) {S : Conf N} (hne : bondFlip j S ≠ S) :
    sign (bondFlip j S) = -sign S := by
  have hm := mt (bondFlip_eq_self j S).mpr hne
  let a := j.castSucc
  let b := j.succ
  let σ := Equiv.swap a b
  let f (i : Fin (N+1)) := (-1:ℂ)^i.val
  have hab : a ≠ b := by
    intro he
    have e := congrArg Fin.val he
    simp [a,b] at e
  have hh : f b = -f a := by simp [f,a,b,pow_succ]
  have h (i) : f (σ i) =
      f i * ((if i = a then (-1:ℂ) else 1)*(if i = b then (-1:ℂ) else 1)) := by
    by_cases ha : i = a
    · subst i; simp [σ,hab,hh]
    by_cases hb : i = b
    · subst i; simp [σ,hab.symm,hh]
    simp [σ,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
  change (∏ i ∈ S.map σ.toEmbedding, f i) = -(∏ i ∈ S, f i)
  simp only [prod_map,Equiv.coe_toEmbedding,h,prod_mul_distrib,prod_ite_eq']
  change ¬ (a ∈ S ↔ b ∈ S) at hm
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all

theorem Z_sq (N : ℕ) : Z N * Z N = 1 := by
  rw [Z,diagonal_mul_diagonal]
  simp [sign_sq]

theorem gate_neg (j : Fin N) (a b c : ℂ) :
    gate a (-b) c j = Z N * gate a b c j * Z N := by
  ext S T
  rw [Z,mul_diagonal,diagonal_mul,tr_gate_apply,tr_gate_apply]
  by_cases h : S = T
  · subst S
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_right_comm,sign_sq,one_mul]
  rw [ite_eq_right h,ite_eq_right h]
  by_cases e : S = bondFlip j T
  · subst S
    rw [ite_eq_left rfl,ite_eq_left rfl,sign_flip j h,mul_right_comm,neg_mul,sign_sq,neg_one_mul]
  rw [ite_eq_right e,ite_eq_right e,mul_zero,zero_mul]

theorem row_neg (a b c : ℂ) : Step37.row (L:=N) a (-b) c = Z N * Step37.row a b c * Z N :=
  tr_telescope N (fun j => gate a b c j) (fun j => gate a (-b) c j)
    (fun _ => Z N) (fun _ => Z_sq N) (fun j => gate_neg j a b c)

theorem double_neg (a b c : ℂ) :
    doubleRow (L:=N) a (-b) c = Z N * doubleRow a b c * Z N := by
  have ht : (Z N).transpose = Z N := diagonal_transpose _
  rw [doubleRow,row_neg,transpose_mul,transpose_mul,ht,doubleRow]
  calc
    _ = Z N * Step37.row a b c * (Z N * Z N) * (Step37.row a b c).transpose * Z N :=
        by simp only [mul_assoc]
    _ = _ := by rw [Z_sq,mul_one];simp only [mul_assoc]

theorem sign_insert (i : Word n) : sign (insert 0 (lift i)) = sign (lift i) := by
  rw [sign,prod_insert (tr_zero_notMem_lift i)]
  simp [sign]

theorem transfer_neg_b (i j : Word n) (a b c : ℂ) :
    transfer a (-b) c i j = sign (lift i) * transfer a b c i j * sign (lift j) := by
  rw [tr_transfer_apply,tr_transfer_apply,double_neg,Z]
  simp only [mul_diagonal,diagonal_mul,sign_insert,mul_add,add_mul]

theorem poly_eval (i j : Word n) (x t c : ℂ) (hc : c^2 = 1-x*t+t^2) :
    ((transferPoly n i j).map (Series.eval x)).eval t = transfer 1 t c i j := by
  let φ := Polynomial.eval₂RingHom (Series.eval x) t
  have hφ : φ X = t := eval₂_X _ _
  have hk : c*c = φ kappa := by
    rw [←sq,hc,kappa,map_add,map_sub,map_mul,map_pow,map_one,hφ]
    simp [φ,Series.eval]
  have e := congrFun (congrFun (transferPoly_map n φ c hk) i) j
  rw [Matrix.map_apply,hφ] at e
  rw [eval_map]
  exact e

theorem coeff_sign (i j : Word n) (x : ℂ) (k : ℕ) :
    Series.eval (-x) (transferCoeff n k i j) * (-1)^k =
      sign (lift i) * Series.eval x (transferCoeff n k i j) * sign (lift j) := by
  have e : ((transferPoly n i j).map (Series.eval (-x))).comp (C (-1) * X) =
      C (sign (lift i) * sign (lift j)) * (transferPoly n i j).map (Series.eval x) := by
    apply Polynomial.funext
    intro t
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1-x*t+t^2) (by decide : 0 < 2)
    rw [eval_comp,eval_mul,eval_C,eval_X,neg_one_mul,eval_mul,eval_C,
      poly_eval i j (-x) (-t) c (by rw [hc];ring),poly_eval i j x t c hc,transfer_neg_b]
    ring
  have h := congrArg (fun P : ℂ[X] => P.coeff k) e
  rw [comp_C_mul_X_coeff,coeff_C_mul,coeff_map,coeff_map,mul_right_comm (sign (lift i))] at h
  exact h

end XXZ.Step65.Det.Reflection

end

/-! Under X ↦ -X and w ↦ -w the auxiliary variables t and u
change sign. The factor -(-1)^j below comes from extraction of an
odd coefficient and from the j-th input power. -/
noncomputable section
open PowerSeries Finset
namespace XXZ.Step65.Det.Reflection
open Step33 Step37
variable {n : ℕ}

theorem flip_D (z : ℂ) : Odd.flip (Ray.D (-z)) = Ray.D z := by
  rw [Ray.D,map_add,map_one,map_mul,flip_C,flip_X,map_neg,neg_mul_neg,Ray.D]

theorem t_mul (z : ℂ) : Ray.D z * Ray.tSeries z = X := by
  have h := congrArg (PowerSeries.map (Series.eval (2*z))) Series.param_eq
  rw [map_mul,Series.D,map_add,map_one,map_mul,map_C,eval_q,map_X] at h
  exact h

theorem flip_t (z : ℂ) : Odd.flip (Ray.tSeries (-z)) = -Ray.tSeries z := by
  have hd : Ray.D z ≠ 0 := by
    intro e
    have h := congrArg constantCoeff e
    simp [Ray.D] at h
  apply mul_left_cancel₀ hd
  rw [mul_neg,t_mul,←flip_D,←map_mul,t_mul,flip_X]

theorem flip_u (z : ℂ) : Odd.flip (Series.param (2*(-z))) = -Series.param (2*z) := by
  have hf : Odd.flip (d (-z)) = d z := by
    rw [d,map_sub,map_one,map_mul,flip_C,map_pow,flip_X,neg_sq,nu,neg_sq]
    rfl
  apply mul_left_cancel₀ (d_ne z)
  rw [mul_neg (d z),param_mul,←hf,←map_mul,param_mul,map_mul,flip_X,neg_mul]
  exact congrArg (fun y : S => -(X * y)) (flip_D z)

def norm (z : ℂ) := PowerSeries.map (Series.eval (2*z)) Series.normFactor

theorem norm_eq (z : ℂ) : norm z = C (1/2:ℂ) * Ray.D z * (1-Ray.tSeries z^2) := by
  have h : Series.eval (2*z) Series.half = 1/2 := by simp [Series.eval,Series.half]
  rw [norm,Series.normFactor,map_mul,map_mul,map_C,h,Series.D,map_add,map_one,map_mul,
    map_C,eval_q,map_X,map_sub,map_one,map_pow]
  rfl

theorem flip_norm (z : ℂ) : Odd.flip (norm (-z)) = norm z := by
  rw [norm_eq,map_mul,map_mul,flip_C,flip_D,map_sub,map_one,map_pow,flip_t,neg_sq,norm_eq]

def term (z : ℂ) (j k : ℕ) := norm z * (Ray.tSeries z)^k * (Series.param (2*z))^j

theorem weight_eq (z : ℂ) (i j k : ℕ) :
    Series.eval (2*z) (Series.weight i j k) = coeff (2*i+1) (term z j k) := by
  rw [Series.weight,←coeff_map]
  simp only [term,norm,Ray.tSeries,Series.param,
    _root_.map_mul (PowerSeries.map (Series.eval (2*z))),
    _root_.map_pow (PowerSeries.map (Series.eval (2*z)))]

theorem flip_term (z : ℂ) (j k : ℕ) :
    Odd.flip (term (-z) j k) = C ((-1:ℂ)^k * (-1)^j) * term z j k := by
  rw [term,map_mul,map_mul,flip_norm,map_pow,map_pow,flip_t,flip_u,neg_pow,neg_pow,
    map_mul,map_pow,map_pow,map_neg,map_one,term]
  ring

theorem weight_sign (x : ℂ) (i j k : ℕ) :
    Series.eval (-x) (Series.weight i j k) =
      -((-1:ℂ)^k * (-1)^j * Series.eval x (Series.weight i j k)) := by
  obtain ⟨z,rfl⟩ : ∃ z : ℂ, x = 2*z := ⟨x/2,by ring⟩
  have h := congrArg (coeff (2*i+1)) (flip_term z j k)
  rw [Odd.flip,coeff_rescale,coeff_C_mul,pow_add,pow_mul,
    show (-1:ℂ)^2 = 1 by norm_num,one_pow,one_mul,pow_one,neg_one_mul] at h
  rw [←mul_neg,weight_eq,weight_eq]
  exact neg_eq_iff_eq_neg.mp h

theorem G_sign (i j : Fin (2*n)) (a b : Word n) (x : ℂ) :
    Series.eval (-x) (Series.G n i j a b) =
      sign (lift a) * Series.eval x (Series.G n i j a b) *
        (-((-1:ℂ)^j.val) * sign (lift b)) := by
  rw [Series.linear,map_sum,map_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul,map_mul,weight_sign]
  linear_combination -( (-1:ℂ)^j.val * Series.eval x (Series.weight i.val j.val k)) *
    coeff_sign a b x k

end XXZ.Step65.Det.Reflection

end

/-! Step 65 §2. Equality of the two endpoint multiplicities for the
actual polynomial det G. The constant factors are determinants of
the fixed diagonal sign matrices. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Step65.Det.Reflection
open Step33 Step37

abbrev Idx (n : ℕ) := Fin (2*n) × Word n
def left (n : ℕ) := diagonal (fun a : Idx n => sign (lift a.2))
def right (n : ℕ) := diagonal (fun a : Idx n => -((-1:ℂ)^a.1.val)*sign (lift a.2))

theorem matrix_neg (n : ℕ) (x : ℂ) :
    (Series.matrix n).map (Series.eval (-x)) =
    left n * (Series.matrix n).map (Series.eval x) * right n := by
  ext i j
  rw [left,right,mul_diagonal,diagonal_mul]
  exact G_sign i.1 j.1 i.2 j.2 x

def factor (n : ℕ) := (left n).det * (right n).det

theorem factor_ne (n : ℕ) : factor n ≠ 0 := by
  have hn (a : Word n) : sign (lift a) ≠ 0 := left_ne_zero_of_mul_eq_one (sign_sq _)
  rw [factor,left,right,det_diagonal,det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => hn _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) (hn _))

theorem neg_poly (n : ℕ) : (poly n).comp (C (-1)*X+C 0) = C (factor n)*poly n := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,add_zero,neg_one_mul,
    eval_mul,eval_C,poly,eval_map,eval_map]
  change Series.eval (-x) (Series.matrix n).det = factor n * Series.eval x (Series.matrix n).det
  rw [RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    matrix_neg,det_mul,det_mul,factor]
  ring

theorem multiplicity_neg (n : ℕ) (x : ℂ) :
    (poly n).rootMultiplicity (-x) = (poly n).rootMultiplicity x := by
  have h := rootMultiplicity_comp_C_mul_X_add_C (poly n) (-1) 0 x (by simp)
  rw [neg_poly,rootMultiplicity_C_mul (factor_ne n),neg_one_mul,add_zero] at h
  exact h.symm

theorem endpoints (n : ℕ) :
    (poly n).rootMultiplicity (-2) = (poly n).rootMultiplicity 2 := multiplicity_neg n 2

end XXZ.Step65.Det.Reflection
