import XXZ.PhaseFourDetOrbitData
import XXZ.PhaseThreeNearGate
import XXZ.PhaseFourDetShiftChart

/-! Step 65 station estimates. Bound the actual polynomial map
on a fixed neighbourhood, using the original two-term recurrence
and PhaseThreeNearGate for coefficient extraction. -/
noncomputable section
open Polynomial Filter Metric
open scoped Topology
namespace XXZ.Step65.Orbits
open Step37.FcWronskian
variable {z y x : ℂ} {K : ℝ} {n : ℕ}

theorem arguments_bound (hz : ‖z‖ ≤ 3) (hy : ‖y‖ = 1) :
    ‖(argSum z).eval y‖ ≤ 10 ∧ ‖(argProd z).eval y‖ ≤ 9 := by
  have ht := norm_sub_le z (1:ℂ)
  rw [norm_one] at ht
  simp only [argSum,argProd,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_pow]
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hy,Complex.norm_ofNat]
    linarith
  rw [norm_pow]
  have h : ‖y-(z-1)/2‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [hy,norm_div,Complex.norm_ofNat]
    linarith
  nlinarith [norm_nonneg (y-(z-1)/2)]

theorem reduce_bound (hz : ‖z‖ ≤ 3) (hy : ‖y‖ = 1) (hk : 1 ≤ K)
    (n : ℕ) {a : ℂ} (ha : ‖a‖ ≤ K) {v : Fin n → ℂ} (hv : ∀ i, ‖v i‖ ≤ K) :
    ‖(reduce z n a v).1.eval y‖ ≤ 16^n*K ∧
      ‖(reduce z n a v).2.eval y‖ ≤ 16^n*K := by
  induction n with
  | zero => simpa [reduce] using And.intro (by linarith : 0 ≤ K) ha
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := arguments_bound hz hy
    obtain ⟨hp,hq⟩ := ih (v:=fun i => v i.succ) fun i => hv _
    have hK := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16)
      (n:=n)) (by linarith : 0 ≤ K)
    simp only [reduce,eval_add,eval_sub,eval_mul,eval_C,pow_succ]
    constructor
    · apply (norm_add_le _ _).trans
      rw [norm_mul]
      linarith [mul_le_mul h₁ hp (norm_nonneg _) (by norm_num)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul h₂ hp (norm_nonneg _) (by norm_num),hv 0]

theorem site_bound (hz : ‖z‖ ≤ 3) (hy : ‖y‖ = 1) (hk : 1 ≤ K)
    {w : Index n → ℂ} (hw : ∀ i, ‖w i‖ ≤ K) :
    ‖(site n z w).eval y‖ ≤ 24*(16^n*K)^2 := by
  have hk' : 0 ≤ K := by linarith
  obtain ⟨h₁,h₂⟩ := arguments_bound hz hy
  obtain ⟨ha,hb⟩ := reduce_bound hz hy hk n (v:=w ∘ Sum.inl)
    (show ‖(1:ℂ)‖ ≤ K by simpa using hk) fun i => hw _
  obtain ⟨hc,hd⟩ := reduce_bound hz hy hk n (v:=w ∘ Sum.inr)
    (show ‖(0:ℂ)‖ ≤ K by simpa using hk') fun i => hw _
  have hh : ‖(1:ℂ)+y‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one,hy];norm_num)
  simp only [site,product,divided,eval_add,eval_sub,eval_mul,eval_pow,eval_one,eval_X]
  apply (norm_add_le _ _).trans
  apply le_trans (b:=20*(16^n*K)^2 + 2*(2*(16^n*K)^2))
  · apply add_le_add
    · apply (norm_add_le _ _).trans
      apply (add_le_add_left (norm_add_le _ _) _).trans
      simp only [norm_mul,norm_pow]
      have ha' := pow_le_pow_left₀ (norm_nonneg _) ha 2
      have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
      linarith [mul_le_mul h₂ ha' (sq_nonneg _) (by norm_num),
        mul_le_mul (mul_le_mul h₁ ha (norm_nonneg _) (by norm_num)) hb
          (norm_nonneg _) (by positivity)]
    rw [norm_mul]
    apply mul_le_mul hh _ (norm_nonneg _) (by norm_num)
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    linarith [mul_le_mul hc hb (norm_nonneg _) (by positivity),
      mul_le_mul hd ha (norm_nonneg _) (by positivity)]
  linarith

abbrev Inputs (n : ℕ) := ℂ × (Index n → ℂ)
def equation (n : ℕ) (p : Inputs n) := mapCoeff n (p.1/2) p.2

theorem equation_bound (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K)
    {w : Index n → ℂ} (hw : ∀ i, ‖w i‖ ≤ K)
    {p : Inputs n} (hp : p ∈ closedBall (x,w) 3) :
    ‖equation n p‖ ≤ 384 * 256^n * K^2 := by
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hp
  have hz : ‖p.1/2‖ ≤ 3 := by
    rw [norm_div,Complex.norm_ofNat]
    have ht : dist p.1 x ≤ 3 := hp.1
    rw [dist_eq_norm] at ht
    linarith [norm_sub_norm_le p.1 x]
  have hv (i) : ‖p.2 i‖ ≤ 4*K := by
    have ht : dist p.2 w ≤ 3 := hp.2
    have h := dist_le_pi_dist p.2 w i
    have hu := h.trans ht
    rw [dist_eq_norm] at hu
    linarith [norm_sub_norm_le (p.2 i) (w i),hw i]
  rw [show (384:ℝ)*256^n*K^2 = 24*(16^n*(4*K))^2 by
    rw [mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul]
    norm_num
    ring]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact Arithmetic.Near.coeff_le_of_circle _ (by positivity)
    (fun y hy => site_bound hz hy (by linarith : 1 ≤ 4*K) hv) _

end XXZ.Step65.Orbits

end

/-! Step 65, step65_orbit.md §3. Cauchy's derivative bound on
unit complex lines gives uniform operator estimates for the first
two derivatives, also when the dimensions vary. -/
noncomputable section
open Polynomial Filter Metric
open scoped Topology
namespace XXZ.Step65.Orbits
open Step37.FcWronskian Step61.Chart Step65.Det.Isotropic

theorem derivative_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x y : E} {K r : ℝ}
    (hf : ∀ p, AnalyticAt ℂ f p) (hk : 0 ≤ K)
    (h : ∀ p ∈ closedBall x (r+1), ‖f p‖ ≤ K)
    (hy : y ∈ closedBall x r) : ‖fderiv ℂ f y‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hk
  intro v hv
  let g := fun z : ℂ => y+z • v
  have hd : Differentiable ℂ (f ∘ g) :=
    Differentiable.comp (show Differentiable ℂ f from fun p => (hf p).differentiableAt)
      (show Differentiable ℂ g by unfold g;fun_prop)
  have he : HasDerivAt (f ∘ g) (fderiv ℂ f y v) 0 :=
    (hf y).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (Rational.affine_line y v)
      (by simp [g])
  rw [←he.deriv]
  have hh (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ‖(f ∘ g) z‖ ≤ K := by
    apply h
    rw [mem_closedBall]
    apply (dist_triangle (g z) y x).trans
    have ht : dist (g z) y = 1 := by
      unfold g
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one]
      simpa [mem_sphere] using hz
    rw [ht,add_comm]
    exact add_le_add_left (mem_closedBall.mp hy) _
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl hh

theorem equation_analytic (n : ℕ) (x : Inputs n) : AnalyticAt ℂ (equation n) x := by
  obtain ⟨hV,hR⟩ := Rational.input_family
    (show AnalyticAt ℂ (fun p : Inputs n => p.2) x from analyticAt_snd)
  let a := fun p : Inputs n => p.1/2
  have ha : AnalyticAt ℂ a x := by
    unfold a
    exact analyticAt_fst.div analyticAt_const two_ne_zero
  have hs : Family (fun y => argSum (a y)) x :=
    (Family.constMul (by fun_prop : AnalyticAt ℂ (fun y => 2*a y) x)
      (Family.const _)).add (Shift.family_C (by fun_prop : AnalyticAt ℂ (fun y => a y-1) x))
  have ht : Family (fun y => argProd (a y)) x := by
    have h := (Family.const X).sub
      (Shift.family_C (by fun_prop : AnalyticAt ℂ (fun y => (a y-1)/2) x))
    simpa only [argProd,pow_two] using h.mul h
  have h := (Shift.family_norm hs ht hV).add
    ((Family.const (1+X)).mul (Shift.family_diff hs ht hR hV))
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [equation,mapCoeff,Shift.site_eq]
  exact h.coeff _

theorem equation_derivatives {n : ℕ} {x : ℂ} {w : Index n → ℂ} {K : ℝ}
    (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K) (hw : ∀ i, ‖w i‖ ≤ K)
    {p : Inputs n} (hp : p ∈ closedBall (x,w) 1) :
    ‖fderiv ℂ (equation n) p‖ ≤ 384 * 256^n * K^2 ∧
      ‖fderiv ℂ (fderiv ℂ (equation n)) p‖ ≤ 384 * 256^n * K^2 := by
  have h (q : Inputs n) (hq : q ∈ closedBall (x,w) (1+1)) :
      ‖fderiv ℂ (equation n) q‖ ≤ 384 * 256^n * K^2 := by
    apply derivative_bound (equation_analytic n) (by positivity) _ hq
    rw [show (1:ℝ)+1+1=3 by norm_num]
    exact fun p hp => equation_bound hx hk hw hp
  exact ⟨h _ (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 1+1) hp),
    derivative_bound (fun x => (equation_analytic n x).fderiv) (by positivity) h hp⟩

end XXZ.Step65.Orbits
