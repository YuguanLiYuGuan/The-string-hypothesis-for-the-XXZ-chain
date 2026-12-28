import StringsIX.ImpJets
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp

/-! A trace calculation at a simple line. If A(0) has range in
the line, the residual E vanishes at zero. Its Rth power makes
no contribution to any mixed coefficient of order < R. No limit
or spectral estimate at a complex thermal parameter is needed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
namespace Reduction
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {A D : Matrix J J ℂ}
  {x : J} {v : J → ℂ} {a b : ℂ}

def rest (x : J) (v : J → ℂ) (A : Matrix J J ℂ) := A - vecMulVec v (A x)

omit [DecidableEq J] in
theorem kills (hx : v x = 1) (h : A *ᵥ v = a • v) :
    rest x v A *ᵥ v = 0 := by
  have hp : A x ⬝ᵥ v = a := by
    change (A *ᵥ v) x = a
    rw [h,Pi.smul_apply,hx,smul_eq_mul,mul_one]
  rw [rest,sub_mulVec,h,vecMulVec_mulVec,hp,sub_eq_zero]
  funext i
  simp [mul_comm]

theorem powers (hx : v x = 1) (h : A *ᵥ v = a • v) (R : ℕ) :
    A^(R+1) - rest x v A^(R+1) = vecMulVec v ((A^(R+1)) x) := by
  induction R with
  | zero => simp [rest]
  | succ R ih =>
    have he : rest x v A * (A^(R+1) - rest x v A^(R+1)) = 0 := by
      rw [ih,mul_vecMulVec,kills hx h]
      ext i j
      simp
    rw [mul_sub,sub_eq_zero] at he
    rw [pow_succ' A (R+1),pow_succ' (rest x v A) (R+1),←he,rest,sub_mul,
      sub_sub_cancel,vecMulVec_mul]
    rfl

theorem eval_pow (h : A *ᵥ v = a • v) (R : ℕ) : A^R *ᵥ v = (a^R) • v := by
  induction R with
  | zero => simp
  | succ R ih => rw [pow_succ,←mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ']

theorem splitting (hx : v x = 1) (h : A *ᵥ v = a • v) (hd : D *ᵥ v = b • v)
    {R : ℕ} (hR : 0 < R) :
    Matrix.trace (A^R * D) = a^R * b + Matrix.trace (rest x v A ^ R * D) := by
  cases R with
  | zero => omega
  | succ R =>
    rw [←sub_eq_iff_eq_add,←Matrix.trace_sub,←sub_mul,powers hx h,vecMulVec_mul,
      Matrix.trace_vecMulVec,dotProduct_comm]
    change ((A^(R+1) * D) *ᵥ v) x = _
    rw [←mulVec_mulVec,hd,mulVec_smul,eval_pow h,Pi.smul_apply,Pi.smul_apply,hx]
    simp [mul_comm]

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [LinearOrder K]
    (e : K → E) {R : ℕ}

def Vanishes (R : ℕ) (f : E → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ ∀ S : Finset K, S.card < R → Jets.mixed e S f 0 = 0

theorem total {I : Type} (u : Finset I) {f : I → E → ℂ}
    (h : ∀ i ∈ u, Vanishes e R (f i)) : Vanishes e R (fun x => ∑ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨analyticAt_const,fun S hs => ?_⟩
    clear hs
    suffices Jets.mixed e S (fun _ => 0) = 0 by rw [this];rfl
    induction S using Finset.induction_on_min with
    | empty => rw [Jets.empty];rfl
    | insert i S hi ih =>
      rw [Jets.insert_min e hi,ih]
      funext b
      simp [Jets.partialAt]
  | @insert i u hi ih =>
    have hu := ih fun j hj => h _ (mem_insert_of_mem hj)
    have hv := h i (mem_insert_self i _)
    simp only [sum_insert hi]
    refine ⟨hv.1.add hu.1,fun S hs => ?_⟩
    exact (Jets.add e hv.1 hu.1 S).trans (by rw [hv.2 S hs,hu.2 S hs,zero_add])

theorem product {f g : E → ℂ} (hf : Vanishes e R f) (hg : AnalyticAt ℂ g 0) :
    Vanishes e R (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg,fun S hs => (Jets.mul e hf.1 hg S).trans ?_⟩
  exact sum_eq_zero fun U hU => by rw [hf.2 U (lt_of_le_of_lt (card_le_card (mem_powerset.mp hU)) hs),zero_mul]

theorem grow {f g : E → ℂ} (hf : Vanishes e R f) (hg : AnalyticAt ℂ g 0) (hz : g 0 = 0) :
    Vanishes e (R+1) (fun x => g x * f x) := by
  refine ⟨hg.mul hf.1,fun S hs => (Jets.mul e hg hf.1 S).trans ?_⟩
  refine sum_eq_zero fun U hU => ?_
  by_cases hu : U = ∅
  · rw [hu,Jets.empty,hz,zero_mul]
  have hx := mem_powerset.mp hU
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
  have hl := card_le_card hx
  rw [hf.2 (S \ U) (by rw [card_sdiff_of_subset hx];omega),mul_zero]

theorem high_power {M : E → Matrix J J ℂ} (hm : ∀ i j, AnalyticAt ℂ (fun u => M u i j) 0)
    (hz : M 0 = 0) (R : ℕ) (i j : J) :
    Vanishes e R (fun u => (M u ^ R) i j) := by
  induction R generalizing i j with
  | zero => simp only [pow_zero];exact ⟨analyticAt_const,by simp⟩
  | succ R ih =>
    simp only [pow_succ',Matrix.mul_apply]
    exact total e _ fun k _ => grow e (ih k j) (hm i k) (by rw [hz];rfl)

theorem high_trace {M D : E → Matrix J J ℂ} (hm : ∀ i j, AnalyticAt ℂ (fun u => M u i j) 0)
    (hz : M 0 = 0) (R : ℕ) (hd : ∀ i j, AnalyticAt ℂ (fun u => D u i j) 0) :
    Vanishes e R (fun u => Matrix.trace (M u ^ R * D u)) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact total e _ fun i _ => total e _ fun k _ =>
    product e (high_power e hm hz R i k) (hd k i)

theorem quotient {C D : E → Matrix J J ℂ} {v : E → J → ℂ} {a b : E → ℂ} {x : J}
    (hc : ∀ i j, AnalyticAt ℂ (fun u => C u i j) 0)
    (hd : ∀ i j, AnalyticAt ℂ (fun u => D u i j) 0)
    (hv : ∀ i, AnalyticAt ℂ (fun u => v u i) 0)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hn : a 0 ≠ 0) (hr : rest x (v 0) (C 0) = 0)
    (h : ∀ᶠ u in 𝓝 0, v u x = 1 ∧ C u *ᵥ v u = a u • v u ∧ D u *ᵥ v u = b u • v u)
    (S : Finset K) (hs : S.card < R) :
    Jets.mixed e S (fun u => Matrix.trace (C u^R * D u) / Matrix.trace (C u^R)) 0 =
      Jets.mixed e S b 0 := by
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hs
  let M := fun u => rest x (v u) (C u)
  let L := fun u => D u - b u • (1:Matrix J J ℂ)
  have hm (i j : J) : AnalyticAt ℂ (fun u => M u i j) 0 :=
    (hc i j).sub ((hv i).mul (hc x j))
  have hz : M 0 = 0 := hr
  have hl (i j : J) : AnalyticAt ℂ (fun u => L u i j) 0 :=
    (hd i j).sub (hb.mul (analyticAt_const (v := (1 : Matrix J J ℂ) i j)))
  have herr := high_trace e hm hz R hl
  let T := fun u => Matrix.trace (C u ^ R)
  have he : T =ᶠ[𝓝 0] fun u => a u^R + Matrix.trace (M u^R * 1) := by
    filter_upwards [h] with u hu
    have ht := splitting hu.1 hu.2.1 (D:=1) (b:=1) (by simp) hR
    simpa [M,T] using ht
  have ht : AnalyticAt ℂ T 0 := ((ha.pow R).add
    (high_trace e hm hz R (D:=fun _ => 1) (fun _ _ => analyticAt_const)).1).congr he.symm
  have ht0 : T 0 ≠ 0 := by
    rw [he.self_of_nhds]
    change a 0^R + Matrix.trace (M 0^R * 1) ≠ 0
    rw [hz,zero_pow hR.ne',Matrix.zero_mul,Matrix.trace_zero,add_zero]
    exact pow_ne_zero R hn
  have err : Vanishes e R (fun u => Matrix.trace (M u^R * L u) * (T u)⁻¹) :=
    product e herr (ht.inv ht0)
  have heq : (fun u => Matrix.trace (C u^R * D u) / Matrix.trace (C u^R)) =ᶠ[𝓝 0]
      b + (fun u => Matrix.trace (M u^R * L u) * (T u)⁻¹) := by
    filter_upwards [h,ht.continuousAt.eventually_ne ht0] with u hu hu'
    have hlu : L u *ᵥ v u = (0:ℂ) • v u := by
      unfold L
      rw [sub_mulVec,hu.2.2,smul_mulVec,one_mulVec,sub_self,zero_smul]
    have hh := splitting hu.1 hu.2.1 hlu hR
    rw [mul_zero,zero_add] at hh
    change Matrix.trace (C u^R * D u) / T u = b u + Matrix.trace (M u^R * L u) * (T u)⁻¹
    unfold M
    rw [←hh]
    unfold L
    rw [mul_sub,mul_smul_comm,mul_one,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
    change _ = b u + (Matrix.trace (C u^R * D u) - b u*T u) * (T u)⁻¹
    field_simp
    ring
  rw [(Jets.congr e heq S).self_of_nhds,Jets.add e hb err.1,err.2 S hs,add_zero]

end Reduction

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.kills
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.powers
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.splitting
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.high_power
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.high_trace
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Reduction.quotient
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
