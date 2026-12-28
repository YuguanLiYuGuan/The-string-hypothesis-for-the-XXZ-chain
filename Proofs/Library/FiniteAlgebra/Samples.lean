import XXZ.PhaseThreePrimitiveCentered
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Step 61, fixed angle, §6. On the unit circle multiply by z^m
and use the finite geometric sum to recover a polynomial of degree at
most 2m. The odd number of samples keeps every test parameter nonzero. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed

namespace Samples

variable {N m : ℕ} {w : ℂ}

theorem sum_pow (h : IsPrimitiveRoot w N) {j k : ℕ} (hj : j < N) (hk : k < N) :
    (∑ i ∈ range N, (w^j/w^k)^i) = if j=k then (N:ℂ) else 0 := by
  have hn := h.ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hj))
  split
  · subst k; simp [div_self (pow_ne_zero _ hn)]
  next he =>
    have hu := geom_sum_mul (w^j/w^k) N
    rw [div_pow,←pow_mul,←pow_mul,mul_comm j,mul_comm k,pow_mul,pow_mul,h.pow_eq_one,
      one_pow,one_pow,div_one,sub_self] at hu
    exact (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr fun hz =>
      he (h.pow_inj hj hk ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp hz)))

theorem recover (h : IsPrimitiveRoot w N) (P : ℂ[X]) (hd : P.natDegree < N)
    {k : ℕ} (hk : k < N) :
    (∑ i ∈ range N, P.eval (w^i)/(w^k)^i) = P.coeff k * N := by
  simp_rw [eval_eq_sum_range' hd, sum_div, mul_div_assoc]
  rw [sum_comm]
  have eq (i j : ℕ) : (w^i)^j/(w^k)^i = (w^j/w^k)^i := by
    rw [div_pow,←pow_mul,mul_comm i, pow_mul]
  simp_rw [eq,← mul_sum]
  rw [sum_congr (s₂:=range N) (g:=fun j => P.coeff j * (if j=k then (N:ℂ) else 0))
    rfl (fun j hj => by rw [sum_pow h (mem_range.mp hj) hk])]
  simp [mul_ite,hk]

theorem bound (h : IsPrimitiveRoot w N) (P : ℂ[X]) (hd : P.natDegree < N)
    {B : ℝ} (hs : ∀ i < N, ‖P.eval (w^i)‖ ≤ B) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖P.eval z‖ ≤ N*B := by
  have hp := lt_of_le_of_lt (Nat.zero_le _) hd
  have hw := h.norm'_eq_one hp.ne'
  rw [eval_eq_sum_range' hd]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ _i ∈ range N, B) _ (by simp)
  apply sum_le_sum
  intro k hk
  rw [norm_mul,norm_pow,hz,one_pow,mul_one]
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ) by exact_mod_cast hp)
  rw [←Complex.norm_natCast,←norm_mul,← recover h P hd (mem_range.mp hk)]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ _i ∈ range N, B) _ (by simp [mul_comm])
  exact sum_le_sum fun i hi => by simpa [norm_div,norm_pow,hw] using hs i (mem_range.mp hi)

theorem circle (hw : ‖w‖ = 1) : w+w⁻¹ = 2*(w.re:ℂ) := by
  rw [Complex.inv_eq_conj hw]; apply Complex.ext <;> simp; ring

theorem real_ne (hw : ‖w‖=1) (hp : w^(2*m+1) = 1) : w.re ≠ 0 := by
  intro hz
  have ha := circle hw
  rw [hz,Complex.ofReal_zero,mul_zero] at ha
  have he : w^2 = -1 := by
    have h0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    have eq := congrArg (fun x => x*w) ha
    rw [add_mul,inv_mul_cancel₀ h0,zero_mul] at eq
    rw [sq]; exact eq_neg_of_add_eq_zero_left eq
  have hq := congrArg (·^2) hp
  rw [←pow_mul,mul_comm,pow_mul,he,pow_succ,pow_mul] at hq
  norm_num at hq

def trig (P : ℝ[X]) : ℂ[X] := (P.map Complex.ofRealHom).comp (C 2*X+1)

theorem trig_degree {P : ℝ[X]} (hp : P.natDegree ≤ m) : (trig P).natDegree ≤ m := by
  rw [trig,natDegree_comp]
  simpa only [mul_one] using Nat.mul_le_mul
    (natDegree_map_le.trans hp : (P.map Complex.ofRealHom).natDegree ≤ m)
    (show (C 2*X+1 : ℂ[X]).natDegree ≤ 1 from
      (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans natDegree_X_le) (by simp)))

theorem on_circle {P : ℝ[X]} (hp : P.natDegree ≤ m) (hw : ‖w‖=1) :
    ‖(Comparison.centered m (trig P)).eval w‖ = |P.eval w.re| := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  rw [Comparison.centered_eval (trig_degree hp) hn, norm_mul,norm_pow,hw,one_pow,one_mul,
    trig,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one,circle hw,
    show 2*((2*(w.re:ℂ)-2)/4)+1 = w.re by ring,
    eval_map]
  change ‖P.eval₂ Complex.ofRealHom (Complex.ofRealHom w.re)‖ = _
  rw [eval₂_at_apply]
  exact (Complex.norm_real _).trans (Real.norm_eq_abs _)

end Samples

theorem real_samples (m : ℕ) :
    ∃ y : Fin (2*m+1) → ℝ, (∀ i, |y i| ≤ 1) ∧ (∀ i, y i ≠ 0) ∧
    ∀ P : ℝ[X], P.natDegree ≤ m → ∀ B : ℝ, 0 ≤ B →
      (∀ i, |P.eval (y i)| ≤ B) → ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ (2*(m:ℝ)+1)*B := by
  let N := 2*m+1
  let w := Complex.exp (2*Real.pi*Complex.I/N)
  have h : IsPrimitiveRoot w N := Complex.isPrimitiveRoot_exp N (Nat.succ_ne_zero _)
  have hw (i : ℕ) : ‖w^i‖ = 1 := by rw [norm_pow,h.norm'_eq_one (Nat.succ_ne_zero _),one_pow]
  refine ⟨fun i => (w^i.val).re,fun i => (Complex.abs_re_le_norm _).trans (hw i).le,
    fun i => Samples.real_ne (m:=m) (hw i) (by rw [←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]),?_⟩
  intro P hp B _ he t ht
  let z : ℂ := ⟨t,Real.sqrt (1-t^2)⟩
  have hz : ‖z‖=1 := by
    have ht' : t^2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have he : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change t*t + Real.sqrt (1-t^2)*Real.sqrt (1-t^2) = 1
      rw [Real.mul_self_sqrt (by linarith)]
      ring
    nlinarith [norm_nonneg z]
  have q := Samples.bound h _ (Nat.lt_succ_of_le (Comparison.centered_degree m (Samples.trig P)))
    (B:=B) (fun i hi => by rw [Samples.on_circle hp (hw i)]; exact he ⟨i,hi⟩) hz
  rw [Samples.on_circle hp hz] at q
  simpa [N,z] using q

end XXZ.Step61.Fixed

