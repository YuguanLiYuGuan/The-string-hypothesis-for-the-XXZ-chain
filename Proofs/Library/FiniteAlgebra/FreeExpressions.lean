import XXZ.PhaseThreeFreeMatching
import XXZ.FcRecoverFunctions
section
-- PhaseThreeFreeTriangular

/-! Step 60, free point §3, recovery from (6) and (4).
Use ordered polynomial expressions as in FcRecovery.fc_recover_desc
and FcRecoverFunctions.observedSpace. In the coefficient of degree
k+m the indices below k vanish identically. The index k contributes
a fixed nonzero coefficient, while all higher indices are known.
The same expressions can later be evaluated on matrices. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step60.Free.Recovery
open Step37
variable {α κ : Type} {Y : α → κ → ℂ}

def Known (Y : α → κ → ℂ) (f : α → ℂ) : Prop := f ∈ observedSpace Y

namespace Known
variable {f g : α → ℂ}

theorem const (Y : α → κ → ℂ) (c : ℂ) : Known Y (fun _ => c) :=
  ⟨.const c,fun _ => rfl⟩

theorem coord (Y : α → κ → ℂ) (j : κ) : Known Y (fun x => Y x j) :=
  ⟨.var j,fun _ => rfl⟩

theorem add (hf : Known Y f) (hg : Known Y g) : Known Y (fun x => f x + g x) :=
  (observedSpace Y).add_mem hf hg

theorem sub (hf : Known Y f) (hg : Known Y g) : Known Y (fun x => f x - g x) :=
  (observedSpace Y).sub_mem hf hg

theorem mul (hf : Known Y f) (hg : Known Y g) : Known Y (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨.mul a b,fun x => congrArg₂ (· * ·) (ha x) (hb x)⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → α → ℂ} (hf : ∀ j ∈ s, Known Y (f j)) :
    Known Y (fun x => ∑ j ∈ s, f j x) := by
  simp_rw [←Finset.sum_apply]
  exact (observedSpace Y).sum_mem hf

theorem of_eq (hf : Known Y f) (he : ∀ x, f x = g x) : Known Y g := funext he ▸ hf

end Known

theorem recover {P : α → ℂ[X]} {w : α → ℕ → ℕ → ℂ} {d : α → ℕ → ℂ} {b m : ℕ}
    (htop : ∀ j, b ≤ j → Known Y (fun x => (P x).coeff j))
    (hw : ∀ i j, Known Y (fun x => w x i j))
    (hd : ∀ j, Known Y (fun x => d x j))
    (hzero : ∀ x i j, m < j → w x i j = 0)
    (hpiv : ∀ k < b, ∃ c : ℂ, c ≠ 0 ∧ ∀ x, w x k m = c)
    (he : ∀ x j, (∑ i ∈ range (j+1), (P x).coeff i * w x i (j-i)) = d x j) :
    ∀ j, Known Y (fun x => (P x).coeff j) := by
  suffices h : ∀ j : Fin b, Known Y (fun x => (P x).coeff j.val) by
    intro j
    by_cases hj : j < b
    · exact h ⟨j,hj⟩
    exact htop j (le_of_not_gt hj)
  intro j
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    let u := (range (j.val+m+1)).erase j.val
    let t (i : ℕ) (x : α) := (P x).coeff i * w x i (j.val+m-i)
    have hsum (i : ℕ) (hi : i ∈ u) : Known Y (t i) := by
      have hne := (mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hl|hl
      · exact (Known.const Y 0).of_eq fun x => by
          unfold t
          rw [hzero x i _ (by omega),mul_zero]
      have ht : Known Y (fun x => (P x).coeff i) :=
        if h : i < b then ih ⟨i,h⟩ hl else htop i (le_of_not_gt h)
      exact ht.mul (hw i _)
    obtain ⟨c,hc,hc'⟩ := hpiv j.val j.isLt
    refine (((hd (j.val+m)).sub (Known.sum hsum)).mul (Known.const Y c⁻¹)).of_eq ?_
    intro x
    have h := he x (j.val+m)
    rw [← add_sum_erase _ _ (mem_range.mpr (show j.val < j.val+m+1 by omega)),
      Nat.add_sub_cancel_left,hc'] at h
    change ((P x).coeff j.val * c + ∑ i ∈ u, t i x) = d x (j.val+m) at h
    rw [←h,add_sub_cancel_right,mul_inv_cancel_right₀ hc]

theorem leading_term {P : ℂ[X]} {w : ℕ → ℕ → ℂ} {b m : ℕ}
    (hm : P.Monic) (hb : P.natDegree = b) (hz : ∀ i j, m < j → w i j = 0) :
    ∑ i ∈ range (b+m+1), P.coeff i * w i (b+m-i) = w b m := by
  rw [sum_eq_single_of_mem b (mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
  · rw [←hb,coeff_natDegree,hm.leadingCoeff,one_mul]
  intro i _ hi
  rcases lt_or_gt_of_ne hi with h|h
  · rw [hz i _ (by omega),mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt h),zero_mul]

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreePivots

/-! Step 60, free point §3. Multiplying (6) by X gives
f E²P - (E f)(E P) + H P = 0, where E Q = X Q' and H = X g.
The coefficient of degree 3b gives H[2b] = b². This leaves the
pivots (k-b)² and b-k in (6) and (4), including the empty b=0 case. -/
noncomputable section
open Polynomial Finset Lagrange
namespace XXZ.Step60.Free.Recovery
open XXZ.Step60.Free.ODE
open Step61.Auxiliary

def pWeight (f H : ℂ[X]) (i j : ℕ) :=
  ((i:ℂ)^2-i*j) * f.coeff j + H.coeff j

def rWeight (P : ℂ[X]) (i j : ℕ) := ((j:ℂ)-i) * P.coeff j

theorem p_equation {f g P : ℂ[X]} (h : op f g P = 0) (k : ℕ) :
    (∑ i ∈ range (k+1), P.coeff i * pWeight f (X*g) i (k-i)) = 0 := by
  have he : (X * derivative (X * derivative P)) * f -
      (X * derivative P) * (X * derivative f) + P * (X * g) = 0 := by
    rw [derivative_mul,derivative_X]
    unfold op at h
    linear_combination X * h
  have hc := congrArg (fun Q => Q.coeff k) he
  rw [coeff_add,coeff_sub,mul_range,mul_range,mul_range,coeff_zero,←sum_sub_distrib,
    ←sum_add_distrib] at hc
  simp only [log_deriv_coeff] at hc
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
  unfold pWeight
  ring

theorem r_equation {f P R : ℂ[X]} (h : ODE.Pair f P R) (k : ℕ) :
    (∑ i ∈ range (k+1), R.coeff i * rWeight P i (k-i)) = (f-P^2).coeff k := by
  rw [show f-P^2 = -X*wronskian P R by rw [h.wr];ring,wronskian_coeff]
  unfold mixed
  refine sum_congr rfl fun i _ => ?_
  unfold rWeight ordinary
  ring

variable {ι : Type} {B : Finset ι} {x : ι → ℂ} {b : ℕ} {P R : ℂ[X]}

theorem p_high (h : ODE.Pair (nodal B x) P R) (hb : B.card = 2*b)
    (i j : ℕ) (hj : 2*b < j) :
    pWeight (nodal B x) (X*numerator P R) i j = 0 := by
  have hd := h.degree_num
  rw [degree_nodal,hb] at hd
  have hn : (nodal B x).coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_nodal,hb];exact hj)
  rw [pWeight,hn,mul_zero,zero_add]
  cases j with
  | zero => omega
  | succ k =>
    rw [coeff_X_mul]
    exact (degree_lt_iff_coeff_zero _ _).mp hd k (by omega)

theorem p_pivot (h : ODE.Pair (nodal B x) P R) (hb : B.card = 2*b) (k : ℕ) :
    pWeight (nodal B x) (X*numerator P R) k (2*b) = ((k:ℂ)-b)^2 := by
  have hd : (nodal B x).degree = ↑(2*b) := by rw [degree_nodal,hb]
  have hz := (leading_term h.monic (h.natDegree hd) (p_high h hb)).symm.trans
    (p_equation h.solves.ode _)
  have hc : (nodal B x).coeff (2*b) = 1 := by
    rw [←hb,←natDegree_nodal (v := x) (s := B),coeff_natDegree,nodal_monic.leadingCoeff]
  rw [pWeight,hc] at hz ⊢
  push_cast at hz
  push_cast
  linear_combination hz

theorem r_high (h : ODE.Pair (nodal B x) P R) (hb : B.card = 2*b)
    (i j : ℕ) (hj : b < j) : rWeight P i j = 0 := by
  rw [rWeight,coeff_eq_zero_of_natDegree_lt
    ((h.natDegree (b := b) (by rw [degree_nodal,hb])).trans_lt hj),mul_zero]

theorem r_pivot (h : ODE.Pair (nodal B x) P R) (hb : B.card = 2*b) (k : ℕ) :
    rWeight P k b = (b:ℂ)-k := by
  have hc : P.coeff b = 1 := by
    rw [← h.natDegree (b := b) (by rw [degree_nodal,hb]),coeff_natDegree,h.monic.leadingCoeff]
  rw [rWeight,hc,mul_one]

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreeExpressions

/-! Step 60, free point §4. Recover the ordinary centre-map
coordinates of a polynomial pair from the coefficients of f and
X*g by one fixed family of ordered polynomial expressions. -/
noncomputable section
open Polynomial Finset Lagrange
namespace XXZ.Step60.Free.Recovery
open Step37 Step61.Auxiliary
open XXZ.Step60.Free.ODE

variable {ι α κ : Type} {B : Finset ι} {b : ℕ} {Y : α → κ → ℂ}
  {x : α → ι → ℂ} {P R : α → ℂ[X]}

theorem known_P (hb : B.card = 2*b) (hp : ∀ a, ODE.Pair (nodal B (x a)) (P a) (R a))
    (hf : ∀ j, Known Y (fun a => (nodal B (x a)).coeff j))
    (hg : ∀ j, Known Y (fun a => (X*numerator (P a) (R a)).coeff j)) :
    ∀ j, Known Y (fun a => (P a).coeff j) := by
  refine recover (P := P) (b := b) (m := 2*b)
    (w := fun a => pWeight (nodal B (x a)) (X*numerator (P a) (R a)))
    (d := fun _ _ => 0) ?_ ?_ (fun _ => Known.const Y 0) (fun a => p_high (hp a) hb)
    ?_ (fun a => p_equation (hp a).solves.ode)
  · intro j hj
    have hd (a) := (hp a).natDegree (b := b) (by rw [degree_nodal,hb])
    rcases eq_or_lt_of_le hj with e|e
    · subst j
      exact (Known.const Y 1).of_eq fun a => by
        rw [← hd a,coeff_natDegree,(hp a).monic.leadingCoeff]
    exact (Known.const Y 0).of_eq fun a => (coeff_eq_zero_of_natDegree_lt
      ((hd a).trans_lt e)).symm
  · intro i j
    exact ((Known.const Y ((i:ℂ)^2-i*j)).mul (hf j)).add (hg j)
  intro j hj
  exact ⟨((j:ℂ)-b)^2,pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hj.ne)),
    fun a => p_pivot (hp a) hb j⟩

theorem known_R (hb : B.card = 2*b) (hp : ∀ a, ODE.Pair (nodal B (x a)) (P a) (R a))
    (hf : ∀ j, Known Y (fun a => (nodal B (x a)).coeff j))
    (hP : ∀ j, Known Y (fun a => (P a).coeff j)) :
    ∀ j, Known Y (fun a => (R a).coeff j) := by
  refine recover (P := R) (b := b) (m := b)
    (w := fun a => rWeight (P a)) (d := fun a => (nodal B (x a)-(P a)^2).coeff)
    ?_ (fun i j => (Known.const Y ((j:ℂ)-i)).mul (hP j))
    ?_ (fun a => r_high (hp a) hb) ?_ (fun a => r_equation (hp a))
  · intro j hj
    refine (Known.const Y 0).of_eq fun a => ?_
    have hl := (hp a).lower
    rw [degree_eq_natDegree (hp a).monic.ne_zero,
      (hp a).natDegree (b := b) (by rw [degree_nodal,hb])] at hl
    exact ((degree_lt_iff_coeff_zero _ _).mp hl j hj).symm
  · intro j
    have hsum (i) (_ : i ∈ range (j+1)) :
        Known Y (fun a => (P a).coeff i * (P a).coeff (j-i)) := (hP i).mul (hP (j-i))
    exact ((hf j).sub (Known.sum hsum)).of_eq fun a => by rw [coeff_sub,sq,mul_range]
  intro j hj
  exact ⟨(b:ℂ)-j,sub_ne_zero.mpr (by exact_mod_cast hj.ne'),fun a => r_pivot (hp a) hb j⟩

theorem expressions (hb : B.card = 2*b) (hp : ∀ a, ODE.Pair (nodal B (x a)) (P a) (R a))
    (hf : ∀ j, Known Y (fun a => (nodal B (x a)).coeff j))
    (hg : ∀ j, Known Y (fun a => (X*numerator (P a) (R a)).coeff j)) :
    ∃ E : Idx b b → FcExpr κ, ∀ a i, (E i).eval (Y a) = coord b (P a) (R a) i := by
  have hP := known_P hb hp hf hg
  have hR := known_R hb hp hf hP
  have h (i : Idx b b) : ∃ e : FcExpr κ, ∀ a, e.eval (Y a) = coord b (P a) (R a) i := by
    cases i with
    | inl j => exact hP j.val
    | inr j => exact hR j.val
  choose E hE using h
  exact ⟨E,fun a i => hE i a⟩

end XXZ.Step60.Free.Recovery
end
end
