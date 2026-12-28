import AnnalsGibbs.ClaudeTBARes
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
11_resonance.tex:69–76. The estimates are local in κ at fixed length
and w. Only q₀(w) and h₀(w) are required to be nonzero. In particular
there is no division by either of the fused functions A or C.
-/

set_option autoImplicit false

noncomputable section
open Filter Asymptotics
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Res

/-- Retain two coefficients of the complex series, with the quadratic remainder. -/
theorem linear_remainder {f : ℂ → ℂ} {a d : ℂ} (ha : AnalyticAt ℂ f 0)
    (h0 : f 0 = a) (hd : HasDerivAt f d 0) :
    (fun κ => f κ - (a + κ * d)) =O[𝓝 (0:ℂ)] (fun κ => κ^2) := by
  obtain ⟨p, hp⟩ := ha
  have h1 : p.coeff 1 = d := hp.hasDerivAt.unique hd
  have h2 : ∀ κ : ℂ, p.partialSum 2 κ = a + κ * d := by
    intro κ
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hp.coeff_zero, h0]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, pow_one, h1, smul_eq_mul]
  rw [← isBigO_norm_right]
  simpa only [zero_add, h2, norm_pow] using hp.isBigO_sub_partialSum_pow 2

section Shift
variable {f : ℂ → ℂ → ℂ} {w : ℂ}
  (hf : AnalyticAt ℂ (fun x : ℂ × ℂ => f x.1 x.2) (0, w))
include hf

theorem along_shift {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = w) :
    AnalyticAt ℂ (fun κ => f κ (g κ)) 0 :=
  hf.comp_of_eq (analyticAt_id.prod hg) (by simp [h0])

/-- The derivative with respect to the parameter at fixed argument cancels
when the two values are divided. -/
theorem shift_ratio {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g 0) (hd : HasDerivAt g c 0)
    (h0 : g 0 = w) (hne : f 0 w ≠ 0) :
    AnalyticAt ℂ (fun κ => f κ (g κ) / f κ w) 0 ∧
    HasDerivAt (fun κ => f κ (g κ) / f κ w) (c * (deriv (f 0) w / f 0 w)) 0 := by
  have af := along_shift hf hg h0
  have ag := along_shift hf (g := fun _ => w) analyticAt_const rfl
  refine ⟨af.div ag hne, ?_⟩
  have df := curve hf.differentiableAt hd h0
  have dg := curve hf.differentiableAt (hasDerivAt_const (0:ℂ) w) rfl
  refine (df.fun_div dg hne).congr_deriv ?_
  rw [h0, smul_eq_mul, zero_smul, add_zero]
  field_simp
  ring

theorem shift_sub_remainder :
    (fun κ => f κ (w-κ) - f κ w - (-(κ * deriv (f 0) w))) =O[𝓝 (0:ℂ)] (fun κ => κ^2) := by
  have hg : AnalyticAt ℂ (fun κ : ℂ => w - κ) 0 := by fun_prop
  have ha := (along_shift hf hg (sub_zero w)).sub (along_shift hf (g := fun _ => w) analyticAt_const rfl)
  have df := curve hf.differentiableAt ((hasDerivAt_id (0:ℂ)).const_sub w) (sub_zero w)
  have dg := curve hf.differentiableAt (hasDerivAt_const (0:ℂ) w) rfl
  have dt : HasDerivAt (fun κ => f κ (w-κ) - f κ w) (-deriv (f 0) w) 0 := by
    refine (df.fun_sub dg).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  simpa only [Pi.sub_apply, zero_add, mul_neg] using linear_remainder ha (a := 0) (by simp) dt

/-- The square root is the analytic branch with value 1 at κ = 0. -/
theorem shift_root_remainder (hne : f 0 w ≠ 0) :
    (fun κ => (f κ (w-κ) / f κ w) ^ ((2:ℕ)⁻¹ : ℂ) -
      (1 - κ * (deriv (f 0) w / f 0 w) / 2)) =O[𝓝 (0:ℂ)] (fun κ => κ^2) := by
  have hg : AnalyticAt ℂ (fun κ : ℂ => w - κ) 0 := by fun_prop
  obtain ⟨ha, hd⟩ := shift_ratio hf hg ((hasDerivAt_id (0:ℂ)).const_sub w) (sub_zero w) hne
  have hs : f 0 (w-0) / f 0 w ∈ Complex.slitPlane := by
    rw [sub_zero, div_self hne]
    exact Complex.one_mem_slitPlane
  have ht := ha.cpow (analyticAt_const (v := ((2:ℕ)⁻¹ : ℂ))) hs
  have dt : HasDerivAt (fun κ => (f κ (w-κ) / f κ w) ^ ((2:ℕ)⁻¹ : ℂ)) (-(deriv (f 0) w / f 0 w) / 2) 0 := by
    refine (hd.cpow_const (c := ((2:ℕ)⁻¹ : ℂ)) hs).congr_deriv ?_
    rw [sub_zero, div_self hne, Complex.one_cpow]
    push_cast
    ring
  have he := linear_remainder ht (a := 1) (by rw [sub_zero, div_self hne, Complex.one_cpow]) dt
  simpa only [← mul_div_assoc, mul_neg, neg_div, ← sub_eq_add_neg] using he

end Shift

variable {s : ℕ} {η₀ ω m w : ℂ} {q : ℂ → ℂ → ℂ} {h : ℕ → ℂ → ℂ → ℂ}

/-- 11:69–74 in the notation of the original branch. -/
theorem Branch.shift_remainders (b : Branch s η₀ ω m q h w) :
    ((fun κ => q κ (w+κ) / q κ w - (1 + κ * (deriv (q 0) w / q 0 w))) =O[𝓝 (0:ℂ)] (fun κ => κ^2)) ∧
    ((fun κ => q κ (w-κ) / q κ w - (1 - κ * (deriv (q 0) w / q 0 w))) =O[𝓝 (0:ℂ)] (fun κ => κ^2)) ∧
    ((fun κ => (h 0 κ (w-κ) / h 0 κ w) ^ ((2:ℕ)⁻¹ : ℂ) -
      (1 - κ * (deriv (h 0 0) w / h 0 0 w) / 2)) =O[𝓝 (0:ℂ)] (fun κ => κ^2)) := by
  refine ⟨?_, ?_, shift_root_remainder (b.holh 0 (Nat.zero_le s)) b.h_ne⟩
  · have hg : AnalyticAt ℂ (fun κ : ℂ => w + κ) 0 := by fun_prop
    obtain ⟨ha, hd⟩ := shift_ratio (b.holq w) hg ((hasDerivAt_id (0:ℂ)).const_add w) (add_zero w) b.q_ne
    simpa only [one_mul] using linear_remainder ha (a := 1) (by rw [add_zero, div_self b.q_ne]) hd
  · have hg : AnalyticAt ℂ (fun κ : ℂ => w - κ) 0 := by fun_prop
    obtain ⟨ha, hd⟩ := shift_ratio (b.holq w) hg ((hasDerivAt_id (0:ℂ)).const_sub w) (sub_zero w) b.q_ne
    simpa only [neg_one_mul, mul_neg, ← sub_eq_add_neg] using
      linear_remainder ha (a := 1) (by rw [sub_zero, div_self b.q_ne]) hd

/-- 11:75–76. The same additive estimate applies to A and C even at their zeros. -/
theorem IsF.shift_remainder {i j : ℕ} {F : ℂ → ℂ → ℂ} (hF : IsF s η₀ q h w i j F) :
    (fun κ => F κ (w-κ) - F κ w - (-(κ * deriv (F 0) w))) =O[𝓝 (0:ℂ)] (fun κ => κ^2) :=
  shift_sub_remainder hF.1

#print axioms Branch.shift_remainders
#print axioms IsF.shift_remainder
end XXZ.AnnalsGibbs.TBA.Res
