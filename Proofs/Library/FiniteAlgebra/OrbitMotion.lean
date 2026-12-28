import XXZ.PhaseThreeOrbitSecant

/-! At the moving nodes u+jη the rational differences telescope *before*
taking limits. Only the two endpoints remain. Their separation divided by
δ has a finite limit even for branches without derivatives. -/
noncomputable section
open Polynomial Complex Finset Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d : ℕ} {q r : ℕ → ℂ[X]} {Q R A B : ℂ[X]} {η v : ℂ} {e : ℕ → ℂ}

def δ (m : ℕ) (η : ℂ) := sinh ((m:ℂ)*η) / sinh η
def stepSize (m : ℕ) (v η : ℂ) := sinh η * sinh (2*(v-η/2)+m*η)
def scale (m : ℕ) (v η : ℂ) := sinh η * m * ((4:ℂ)/4^m * sinh ((m:ℂ)*(2*v)))

theorem alternate (v : ℂ) (d : ℕ) :
    sinh (v + (d:ℂ)*π*I) = (-1:ℂ)^d * sinh v := by
  induction d with
  | zero => simp
  | succ j ih =>
    rw [show v+((j+1:ℕ):ℂ)*π*I=v+(j:ℂ)*π*I+π*I by push_cast;ring,
      sinh_add_pi_mul_I,ih,pow_succ]
    ring

theorem δ_zero (hp : (m:ℂ)*η=(d:ℂ)*π*I) : δ m η = 0 := by
  have hz := alternate 0 d
  rw [zero_add,sinh_zero,mul_zero] at hz
  rw [δ,hp,hz,zero_div]

theorem scale_eq (hp : (m:ℂ)*η=(d:ℂ)*π*I) (v : ℂ) (j : ℕ) :
    (s (v+(j:ℂ)*η+η/2)-s (v+(j:ℂ)*η-η/2)) *
        (derivative (orbitZ m)).eval (s (v+(j:ℂ)*η)) = scale m v η := by
  rw [two_shifts,← sinh_two_mul,orbit_derivative,eval_mul,eval_C]
  have hh := orbitB_eval m (v+(j:ℂ)*η)
  rw [show (m:ℂ)*(2*(v+(j:ℂ)*η))=m*(2*v)+2*(((j*d:ℕ):ℂ)*π*I) by
        rw [Nat.cast_mul,mul_assoc (j:ℂ),mul_assoc (j:ℂ),← hp]; ring,sinh_period] at hh
  unfold scale
  linear_combination sinh η * m * hh

theorem scale_ne (hm : 0 < m) (hn : sinh η ≠ 0) (hv : 0 < v.re) :
    scale m v η ≠ 0 := by
  have h : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : 0 < ((m:ℂ)*(2*v)).re := by simp; positivity
  exact mul_ne_zero (mul_ne_zero hn h) (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (sinh_right he))

theorem step_scale (hp : (m:ℂ)*η=(d:ℂ)*π*I) (v : ℂ) :
    (derivative (orbitZ m)).eval (s (v-η/2)) * stepSize m v η = scale m v η := by
  rw [stepSize,hp,alternate,orbit_derivative,eval_mul,eval_C,scale]
  have ht := orbitB_eval m (v-η/2)
  have he := alternate ((m:ℂ)*(2*(v-η/2))) d
  rw [←hp,show (m:ℂ)*(2*(v-η/2))+m*η=m*(2*v) by ring] at he
  rw [he]
  linear_combination sinh η * m * (-1:ℂ)^d * ht

theorem telescope (f : ℂ → ℂ) (m : ℕ) (v η : ℂ) :
    ∑ j : Fin m, (f (s (v+(j.val:ℂ)*η+η/2))-f (s (v+(j.val:ℂ)*η-η/2))) / δ m η =
      (f (s (v+(m:ℂ)*η-η/2))-f (s (v-η/2))) / δ m η := by
  rw [← sum_div]
  have h := sum_range_sub (fun k => f (s (v+(k:ℂ)*η-η/2))) m
  rw [←Fin.sum_univ_eq_sum_range,Nat.cast_zero,zero_mul,add_zero] at h
  apply congrArg (fun z => z / δ m η)
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [show v+((j.val+1:ℕ):ℂ)*η-η/2=v+(j.val:ℂ)*η+η/2 by push_cast;ring]

theorem step_limit (m : ℕ) (v : ℂ) (he : Tendsto e atTop (𝓝 η))
    (hn : ∀ᶠ i in atTop, δ m (e i) ≠ 0) :
    Tendsto (fun i => (s (v+(m:ℂ)*e i-e i/2) - s (v-e i/2)) / δ m (e i)) atTop
      (𝓝 (stepSize m v η)) := by
  have hc : Continuous (stepSize m v) := by unfold stepSize; fun_prop
  refine ((hc.tendsto η).comp he).congr' ?_
  filter_upwards [hn] with i hi
  have hn' := (div_ne_zero_iff.mp hi)
  simp only [Function.comp_apply,stepSize,δ,diff_s]
  rw [show v+(m:ℂ)*e i-e i/2-(v-e i/2) = m*e i by ring,
    show v+(m:ℂ)*e i-e i/2+(v-e i/2)=2*(v-e i/2)+m*e i by ring]
  rw [div_div_eq_mul_div, mul_comm (sinh ((m:ℂ)*e i)), mul_assoc, mul_comm (sinh ((m:ℂ)*e i)),←mul_assoc,mul_div_cancel_right₀ _ hn'.1,mul_comm]

theorem motion (hp : (m:ℂ)*η=(d:ℂ)*π*I) (he : Tendsto e atTop (𝓝 η))
    (hn : ∀ᶠ i in atTop, δ m (e i) ≠ 0)
    (hq : Converges q Q) (hr : Converges r R)
    (hv : Q.eval (s (v-η/2)) ≠ 0) :
    Tendsto (fun i => ∑ j : Fin m,
      ((r i).eval (s (v+(j.val:ℂ)*e i+e i/2)) / (q i).eval (s (v+(j.val:ℂ)*e i+e i/2)) -
      (r i).eval (s (v+(j.val:ℂ)*e i-e i/2)) / (q i).eval (s (v+(j.val:ℂ)*e i-e i/2))) /
      δ m (e i)) atTop
      (𝓝 ((wronskian Q R).eval (s (v-η/2)) / Q.eval (s (v-η/2))^2 * stepSize m v η)) := by
  have h0 : s (v+(m:ℂ)*η-η/2)=s (v-η/2) := by
    rw [s,s,show v+(m:ℂ)*η-η/2=v-η/2+(d:ℂ)*π*I by rw [←hp];ring,
      alternate,mul_pow,←pow_mul,mul_comm d 2,pow_mul]
    norm_num
  have hx : Tendsto (fun i => s (v+(m:ℂ)*e i-e i/2)) atTop (𝓝 (s (v-η/2))) := by
    rw [← h0]
    exact (show Continuous (fun w : ℂ => s (v+(m:ℂ)*w-w/2)) by unfold s;fun_prop).continuousAt.tendsto.comp he
  have hy : Tendsto (fun i => s (v-e i/2)) atTop (𝓝 (s (v-η/2))) :=
    (show Continuous (fun w : ℂ => s (v-w/2)) by unfold s;fun_prop).continuousAt.tendsto.comp he
  refine (hq.ratio_diff hr hv hx hy (step_limit m v he hn)).congr' ?_
  exact Eventually.of_forall fun i => (telescope (fun z => (r i).eval z / (q i).eval z) m v (e i)).symm

end XXZ.Step61.Orbit

