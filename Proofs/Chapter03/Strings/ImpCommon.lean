import StringsIX.ImpRank

/-! The unnormalized two factors of the extra site at λ = 0
act on the auxiliary singlet as multiplication by g_d(y).
The proof treats arbitrary spin and includes the two extreme
weights, where one of the off-diagonal coefficients vanishes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Q.Generic.ABA.Limit (s s_ne s_zero)

namespace Singlet
variable {W : Q.Weights} {n : ℕ}

theorem difference (hW : Physical W) (v a b : ℂ) :
    W.s (v+a)*W.s (v+b) - W.s a*W.s b = W.s (v+(a+b))*W.s v := by
  obtain ⟨c,h⟩ := hW
  rw [h]
  by_cases hc : c = 0
  · rw [hc,s_zero]
    simp only [id_eq]
    ring
  simp only [s_ne hc,mul_add,sinh_add,cosh_add]
  linear_combination c⁻¹^2 * sinh (c*a) * sinh (c*b) * cosh_sq_sub_sinh_sq (c*v)

def rest (i : Fin n) (x : State n) := ∏ j ∈ univ.erase i, entry j x

theorem extract (i : Fin n) (x : State n) :
    amplitude x = sign (x (i,false)) (x (i,true)) * rest i x :=
  (mul_prod_erase _ (fun j => entry j x) (mem_univ i)).symm

theorem rest_update (i : Fin n) (x : State n) (a b : Bool) :
    rest i (Function.update x (i,a) b) = rest i x := by
  refine prod_congr rfl fun j hj => ?_
  have h := (mem_erase.mp hj).1
  simp [entry,Function.update_of_ne,h]

theorem pair_identity (hW : Physical W) {k m : ℕ} (h : k ≤ m) (v : ℂ) :
    W.s (v+W.η+((m-k:ℕ):ℂ)*W.η) * W.s (v+(k:ℂ)*W.η) -
      W.s ((m+1-k:ℕ)*W.η) * W.s (k*W.η) = W.s (v+(m+1:ℕ)*W.η)*W.s v := by
  have e : v+W.η+((m-k:ℕ):ℂ)*W.η = v+(m+1-k:ℕ)*W.η := by
    rw [Nat.cast_sub h, Nat.cast_sub (by omega : k ≤ m+1)]
    push_cast
    ring
  rw [e,difference hW,←add_mul,←Nat.cast_add,Nat.sub_add_cancel (by omega : k ≤ m+1)]

theorem preserves_pair (hW : Physical W) {k m : ℕ} (hk : k ≤ m) (v : ℂ)
    (i : Fin n) (F : Aux (Sites n)) (t : ℕ → ℂ)
    (hF : ∀ j, j ≤ m → ∀ y, F j y = t j * amplitude y) (x : State n) :
    localAction W.s m W.η (v+W.η) (i,false)
      (localAction W.s m W.η v (i,true) F) k x =
      W.s (v+(m+1:ℕ)*W.η)*W.s v * (t k*amplitude x) := by
  have hc := pair_identity hW hk v
  have hc' := pair_identity hW (Nat.sub_le m k) v
  rw [Nat.sub_sub_self hk,show m+1-(m-k) = k+1 by omega] at hc'
  have hs : v+W.η+(k:ℂ)*W.η = v+(k+1:ℕ)*W.η := by push_cast;ring
  have h1 (j : ℕ) (hj : j ≤ m) (u : State n) : F j u =
      t j * (sign (u (i,false)) (u (i,true)) * rest i u) := by rw [hF j hj,extract i]
  have uf (y : State n) (a : Bool) :
      Function.update y (i,true) a (i,false) = y (i,false) := Function.update_of_ne (by simp) _ _
  have ut (y : State n) (a : Bool) :
      Function.update y (i,false) a (i,true) = y (i,true) := Function.update_of_ne (by simp) _ _
  cases hx : x (i,false)
  · rw [←hc]
    by_cases he : 0 < k
    · have hf : k-1 < m := by omega
      have hg : k-1+1=k := by omega
      cases hy : x (i,true) <;>
        simp (config := { contextual := true }) (disch := omega) [localAction,uf,ut,hx,hy,h1,he,hf,hg,show m-(k-1)=m+1-k by omega,
          rest_update,extract i,sign,-mul_eq_zero] <;> ring
    · have h0 : k = 0 := by omega
      subst k
      cases hy : x (i,true) <;>
        simp (config := { contextual := true }) (disch := omega)
          [localAction,uf,hx,hy,h1,W.zero,rest_update,extract i,sign,-mul_eq_zero]
      ring
  · rw [←hc']
    by_cases he : k < m
    · cases hy : x (i,true) <;>
        simp (config := { contextual := true }) (disch := omega) [localAction,uf,ut,hx,hy,h1,he,rest_update,
          extract i,sign,hs,-mul_eq_zero] <;> ring
    · have h0 : k=m := by omega
      subst k
      cases hy : x (i,true) <;>
        simp (config := { contextual := true }) (disch := omega)
          [localAction,uf,hx,hy,h1,W.zero,rest_update,extract i,sign,-mul_eq_zero]
      ring
end Singlet


#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.difference
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.pair_identity
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Singlet.preserves_pair
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end

/-! With all thermal variables set to zero, the full trace is
g_d(y)^n χ_d. The unnormalized equality is valid even when g_d vanishes. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin Singlet
variable {W : Q.Weights} {n : ℕ}

def center (W : Q.Weights) (m : ℕ) (y : ℂ) := (-y-(m+1:ℕ)*W.η)/2

theorem shift_plus (W : Q.Weights) (m : ℕ) (y : ℂ) (i : Fin n) :
    shifted W (shift W (0 : Variables n)) m y (i,false) = center W m y + W.η := by
  simp [shifted,shift,center]
  ring

theorem shift_minus (W : Q.Weights) (m : ℕ) (y : ℂ) (i : Fin n) :
    shifted W (shift W (0 : Variables n)) m y (i,true) = center W m y := by
  simp [shifted,shift,center]
  ring

theorem factor_pair (W : Q.Weights) (m : ℕ) (y : ℂ) :
    W.s (center W m y+(m+1:ℕ)*W.η) * W.s (center W m y) = gFactor W (m+1) y := by
  rw [center,gFactor,phi,phi,show (-y-(m+1:ℕ)*W.η)/2+(m+1:ℕ)*W.η =
    (-y+(m+1:ℕ)*W.η)/2 by ring]

theorem through_singlet (hW : Physical W) (m : ℕ) (y : ℂ) (k : ℕ) (l : List (Fin n))
    (j : ℕ) (hj : j ≤ m) (x : Singlet.State n) :
    ordered W.s m W.η (shifted W (shift W 0) m y) (l.product [false,true])
      (slot k Singlet.amplitude) j x =
      (gFactor W (m+1) y ^ l.length * (if j=k then 1 else 0)) * Singlet.amplitude x := by
  induction l generalizing j x with
  | nil =>
    change slot k Singlet.amplitude j x = _
    simp [slot,ite_mul]
  | cons i l ih =>
    let v := shifted W (shift W (0 : Variables n)) m y
    let F := ordered W.s m W.η v (l.product [false,true]) (slot k Singlet.amplitude)
    let t := fun r => gFactor W (m+1) y ^ l.length * (if r=k then 1 else 0)
    change localAction W.s m W.η (v (i,false)) (i,false)
      (localAction W.s m W.η (v (i,true)) (i,true) F) j x = _
    rw [show v (i,false) = _ from shift_plus W m y i,show v (i,true) = _ from shift_minus W m y i,
      preserves_pair hW hj _ _ F t ih,factor_pair,List.length_cons,pow_succ]
    unfold t
    ring

theorem vacuum_eigen (hW : Physical W) (z : ℝ) (n m : ℕ) (y : ℂ) :
    column W z (shift W (0 : Variables n)) (pairs n) m y Singlet.amplitude =
      (gFactor W (m+1) y ^ n * (trace z (m+1) : ℂ)) • Singlet.amplitude := by
  have ht : twist z m * (∑ k ∈ range (m+1), exp z ^ k) = (trace z (m+1):ℂ) := by
    simpa [column,action,ordered,slot] using
      column_empty (W:=W) z (shift W (0:Variables n)) m y (fun _ => 1) (canonical n)
  funext x
  rw [Pi.smul_apply,smul_eq_mul,←ht,column,action]
  rw [show ∀ p q r t : ℂ, p * (q * r) * t = q * (r * (p * t)) by intros;ring,
    Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [pairs,through_singlet hW m y k _ k (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp

theorem q_vacuum (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n d : ℕ) (y : ℂ) :
    (thermal hW hw z n).q d y 0 = gFactor W d y ^ n * (trace z d : ℂ) := by
  cases d with
  | zero => simp [Branch.zero,trace]
  | succ m =>
    obtain ⟨hx,hv,_⟩ := thermal_spec hW hw z n
    let A := thermal hW hw z n
    rw [Branch.q,Frame.succ]
    change column W z (shift W (0 : Variables n)) (pairs n) m y (A.w 0) A.x = _
    unfold A
    rw [hx,hv,vacuum_eigen hW]
    simp [Singlet.amplitude,Singlet.entry,canonical,Singlet.sign]

theorem empty_coefficient (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n d : ℕ) (y : ℂ)
    (hy : Good W d y) :
    (matrixCoefficients hW hw z n).q d y ∅ / (gFactor W d y)^n = (trace z d:ℂ) := by
  change Jets.mixed direction ∅ ((thermal hW hw z n).q d y) 0 / (gFactor W d y)^n = _
  rw [Jets.empty,q_vacuum,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (show
    gFactor W d y ≠ 0 from mul_ne_zero hy.1 hy.2))]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.factor_pair
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.through_singlet
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.vacuum_eigen
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.q_vacuum
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.empty_coefficient
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
