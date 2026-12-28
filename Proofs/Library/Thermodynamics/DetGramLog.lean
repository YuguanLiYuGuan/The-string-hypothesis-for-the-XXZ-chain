import XXZ.PhaseFourDetGramWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field

/-! The last scalar calculation from Step70_det §4.3. The terms involving
unselected roots are combined before estimating either of them. In
particular, no constant below depends on the moduli of those roots. -/
noncomputable section
open Polynomial Finset Real
namespace XXZ.Step70.Volume
variable {q b : ℕ}

def monicProduct (r : Fin b → ℂ) := ∏ j, (X-C (r j))
def omittedSum (r : Fin b → ℂ) := ∑ j, log (max 1 ‖r j‖)
def tailPair (u v : Fin q → ℂ) (F : ℂ[X]) :=
  ∏ i, ‖F.eval (u i) * F.eval (v i)‖

def normalized (u v : Fin q → ℂ) (r : Fin b → ℂ) :=
  ∑ i, ∑ j, (log (‖u i-r j‖ / max 1 ‖r j‖) + log (‖v i-r j‖ / max 1 ‖r j‖))

theorem tail_expand (u v : Fin q → ℂ) (r : Fin b → ℂ) :
    tailPair u v (monicProduct r) = ∏ i, ∏ j, (‖u i-r j‖*‖v i-r j‖) := by
  simp only [tailPair,monicProduct,eval_prod,eval_sub,eval_C,eval_X,norm_mul,norm_prod,
    prod_mul_distrib]

theorem tail_log (u v : Fin q → ℂ) (r : Fin b → ℂ)
    (hp : tailPair u v (monicProduct r) ≠ 0) :
    log (tailPair u v (monicProduct r))/2-q*omittedSum r=normalized u v r/2 := by
  rw [tail_expand] at hp ⊢
  have he := prod_ne_zero_iff.mp hp
  have hf : (↑q:ℝ)=∑ _ : Fin q, (1:ℝ) := by simp
  rw [log_prod he,hf,Finset.sum_mul,sum_div,←sum_sub_distrib,normalized,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hg := prod_ne_zero_iff.mp (he i hi)
  rw [log_prod hg,one_mul,omittedSum,sum_div,←sum_sub_distrib,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have ha := left_ne_zero_of_mul (hg j hj)
  have hb := right_ne_zero_of_mul (hg j hj)
  have hd : max 1 ‖r j‖ ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  rw [log_div ha hd,log_div hb hd,log_mul ha hb]
  ring

/-- U,V are volumes. A,B are the columns of the two multiplication
maps. D,G are the root derivative and paired-row products, T is the
product of the selected transfer values. R,Y are Vandermonde factors
and H,L,g,Z denote boundary, tail, gap and center products. -/
theorem balance {U V A B D G T R Y H L g Z : ℝ} {n : ℕ}
    (hz : Z ≠ 0)
    (h : U * V = A * B * D * T * Y * G / (Z^(2*n))^2)
    (hc : Y * T * H * √L = g * R^2 * Z^(2*n)) :
    U * V * H * √L * Z^(2*n) = A * B * D * g * R^2 * G := by
  apply mul_right_cancel₀ (pow_ne_zero (2*n) hz)
  calc
    _ = (U * V * (Z^(2*n))^2) * H * √L := by ring
    _ = (A * B * D * T * Y * G) * H * √L := by
      rw [(eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hz))).mp h]
    _ = A * B * D * G * (Y * T * H * √L) := by ring
    _ = _ := by rw [hc];ring

theorem balance_log {U V A B D G R H L g Z : ℝ} {n : ℕ}
    (hu : U ≠ 0) (hv : V ≠ 0) (hh : H ≠ 0) (hl : 0 < L) (hz : Z ≠ 0)
    (h : U * V * H * √L * Z^(2*n) = A * B * D * g * R^2 * G) :
    log U + log V + log H + log L/2 + 2*n*log Z =
      log A + log B + log D + log g + 2*log R + log G := by
  have h0 : A*B*D*g*R^2*G ≠ 0 := by rw [←h];positivity
  simp only [mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,hg⟩,hr⟩,hf⟩ := h0
  have hr' : R ≠ 0 := by intro hr₀;apply hr;simp [hr₀]
  have ht := congrArg log h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) hh, log_mul hu hv, log_sqrt hl.le, log_pow,
    log_mul (by positivity) hf, log_mul (by positivity) hr, log_mul (by positivity) hg,
    log_mul (by positivity) hd, log_mul ha hb,log_pow] at ht
  push_cast at ht
  exact ht

def principal (n : ℕ) (Z R G omitted : ℝ) :=
  2*n*log Z - 2*log R - log G + omitted/2

theorem finite_error {J U V A B D G R H g Z δ K W : ℝ} {n : ℕ}
    (u v : Fin q → ℂ) (r : Fin b → ℂ)
    (hu : U ≠ 0) (hv : V ≠ 0) (hh : H ≠ 0) (hl : 0 < tailPair u v (monicProduct r))
    (hz : Z ≠ 0)
    (h : U*V*H*√(tailPair u v (monicProduct r))*Z^(2*n) = A*B*D*g*R^2*G)
    (hJ : |log J + log U + log V| ≤ δ)
    (hA : 0 ≤ log A-q*omittedSum r ∧ log A-q*omittedSum r ≤ K)
    (hB : 0 ≤ log B ∧ log B ≤ W) :
    |log J-principal n Z R G (normalized u v r)| ≤ δ + |log H-log D-log g| + K + W := by
  have he := balance_log hu hv hh hl hz h
  have ht := tail_log u v r hl.ne'
  unfold principal
  rw [abs_le] at hJ ⊢
  constructor
  · linarith only [he,ht,hJ.1,hA.2,hB.2,neg_le_abs (log H-log D-log g)]
  · linarith only [he,ht,hJ.2,hA.1,hB.1,hA.2,hB.2,le_abs_self (log H-log D-log g)]

end XXZ.Step70.Volume
