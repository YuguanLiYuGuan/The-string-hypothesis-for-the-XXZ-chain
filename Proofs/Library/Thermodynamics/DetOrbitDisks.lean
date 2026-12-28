import XXZ.PhaseFourDetOrbitInverse
import XXZ.PhaseFourDetNorm

/-! Step 65 orbit §3, regular points. Continue the product identity
in X along the uniformly simple branches. This argument does not
need an a priori lower bound for the separation of two branches. -/
noncomputable section
open Polynomial Complex Matrix Filter Metric
open scoped Topology
namespace XXZ.Step65.Orbits
open Step33 Step37 Step37.FcWronskian Step65.Det Step65.Det.Isotropic
variable {n : ℕ} {α z : ℂ} {x K : ℝ} {w : ℂ → Index n → ℂ}

theorem analytic_B (hw : AnalyticAt ℂ w z) :
    AnalyticAt ℂ (fun y => (B (w y)).det) z := by
  obtain ⟨hu,hv⟩ := Rational.input_family hw
  apply Step22.analytic_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    split <;> [exact (hv.coeff _).neg;exact analyticAt_const]
  | right j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_right]
    split <;> [exact hu.coeff _;exact analyticAt_const]

theorem analytic_J (hw : AnalyticAt ℂ w z) :
    AnalyticAt ℂ (fun y => (J (y/2) (w y)).det) z := by
  apply Step22.analytic_det
  intro i j
  have h (f : ℂ → Index n → ℂ) (hf : AnalyticAt ℂ f z) :
      AnalyticAt ℂ (fun y => (site n (y/2) (f y)).coeff i.val) z := by
    have hh : AnalyticAt ℂ (fun y => equation n (y,f y)) z :=
      (equation_analytic n _).comp (analyticAt_id.prod hf)
    simpa only [equation,mapCoeff,Equiv.apply_symm_apply] using
      analyticAt_pi_iff.mp hh (finSumFinEquiv.symm i)
  simp only [centered_J]
  exact ((h _ (hw.add analyticAt_const)).sub (h _ (hw.sub analyticAt_const))).mul
    analyticAt_const

def diskSize (n : ℕ) (K : ℝ) := 1/(8*inverseSize n K^3)

theorem disk_branch (hx : ‖(x:ℂ)‖ ≤ 2) (hk : 1 ≤ K) (he : (x:ℂ)=2*cosh α)
    (hw : ContinuousAt w α) (hs : ∀ᶠ z in 𝓝[≠] α, site n (cosh z) (w z) = X^(2*n))
    (hb : ∀ j, ‖w α j‖ ≤ K)
    (hD : ∃ D : Square n, J (cosh α) (w α) * D = 1 ∧ ∀ i j, ‖D i j‖ ≤ K) :
    ∃ g : ℂ → Index n → ℂ,
      (∀ᶠ z in 𝓝[≠] α, g (2*cosh z) = w z) ∧
      ∀ y ∈ ball (x:ℂ) (diskSize n K), AnalyticAt ℂ g y ∧ (J (y/2) (g y)).det ≠ 0 := by
  obtain ⟨D,hd,hd'⟩ := hD
  have hD : J ((x:ℂ)/2) (w α) * D = 1 := by rw [he,mul_div_cancel_left₀ _ two_ne_zero,hd]
  have hk' : 1 ≤ inverseSize n K := by
    linarith [((size_ge n hk).1.trans (size_ge n hk).2)]
  obtain ⟨G,hg,hp⟩ := inverse_disk (total_analytic n) hk' (total_size hx hk hb)
    (total_lower hx hk hb hD hd')
  have ht : Tendsto (fun z => (2*cosh z,w z)) (𝓝[≠] α) (𝓝 ((x:ℂ),w α)) := by
    rw [he]
    exact ((show ContinuousAt (fun z => 2*cosh z) α by fun_prop).prodMk hw).continuousWithinAt
  have hu : ∀ᶠ z in 𝓝[≠] α, total n (2*cosh z,w z) = (2*cosh z,0) := by
    filter_upwards [hs] with z hz
    refine Prod.ext rfl ?_
    funext i
    have h : (finSumFinEquiv i).val < 2*n := by rw [two_mul];exact (finSumFinEquiv i).isLt
    simp only [total,equation,mapCoeff,show 2*cosh z/2 = cosh z by ring,hz,
      coeff_X_pow,ite_eq_right h.ne,Pi.zero_apply]
  have h0 : total n ((x:ℂ),w α) = ((x:ℂ),0) := by
    have h := (total_analytic n _).continuousAt.tendsto.comp ht
    have t : Tendsto (fun z => (2*cosh z,(0 : Index n → ℂ))) (𝓝[≠] α) (𝓝 ((x:ℂ),0)) :=
      ht.fst_nhds.prodMk_nhds tendsto_const_nhds
    exact tendsto_nhds_unique h (t.congr' (hu.mono fun _ hu' => hu'.symm))
  rw [h0] at hp
  refine ⟨fun y => (G (y,0)).2,?_,?_⟩
  · filter_upwards [ht.eventually hg,hu] with z hz hv
    rw [hv] at hz
    exact congrArg Prod.snd hz
  intro y hy
  have h1 : (y,(0 : Index n → ℂ)) ∈ ball ((x:ℂ),0) (1/(8*inverseSize n K^3)) := by
    simpa only [mem_ball,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,diskSize] using hy
  obtain ⟨ha,hg',hi⟩ := hp _ h1
  have h2 : (G (y,0)).1 = y := congrArg Prod.fst hg'
  refine ⟨analyticAt_snd.comp (ha.comp (f:=fun z => (z,0)) (analyticAt_id.prod analyticAt_const)),?_⟩
  simpa only [h2] using det_ne _ hi

set_option maxHeartbeats 600000 in
theorem RegularData.disk (h : RegularData n x K) (hx : x ∈ Set.Ioo (-2:ℝ) 2)
    (hk : 1 ≤ K) (y : ℂ) (hy : y ∈ Arithmetic.Near.zeros n) :
    diskSize n K ≤ ‖(x:ℂ)-y‖ := by
  obtain ⟨a,v,he,hv,hs,hp,hv',hi⟩ := h
  have hb : ‖(x:ℂ)‖ ≤ 2 := by
    rw [norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨hx.1.le,hx.2.le⟩
  choose g hg hd using fun i => disk_branch hb hk he (hv i) (hs.mono fun _ h => h i) (hv' i) (hi i)
  let L (t : ℂ) := (poly n).eval t * ∏ i, (B (g i t)).det
  let R (t : ℂ) := nu (t/2)^((2*n)*Fintype.card (Word n)) * ∏ i, (J (t/2) (g i t)).det
  let S := ball (x:ℂ) (diskSize n K)
  have hL : AnalyticOnNhd ℂ L S := fun u hu =>
    (eval_analytic _ u).mul (Finset.univ.analyticAt_fun_prod fun i _ => analytic_B (hd i u hu).1)
  have hR : AnalyticOnNhd ℂ R S := fun u hu =>
    (show AnalyticAt ℂ (fun t => nu (t/2)^((2*n)*Fintype.card (Word n))) u by
      unfold nu;fun_prop).mul (Finset.univ.analyticAt_fun_prod fun i _ => analytic_J (hd i u hu).1)
  have hpos : 0 < diskSize n K := by
    have ht : 0 < inverseSize n K := by linarith [(size_ge n hk).1.trans (size_ge n hk).2]
    unfold diskSize
    positivity
  have hEq : Set.EqOn L R S := by
    apply hL.eqOn_of_preconnected_of_frequently_eq hR (convex_ball _ _).isPreconnected
      (mem_ball_self hpos)
    have ha : sinh a ≠ 0 := by
      intro hz
      have h := cosh_sq_sub_sinh_sq a
      rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
      have e : (x:ℂ)^2 = 4 := by rw [he,mul_pow,h];norm_num
      have e' : x^2 = 4 := by exact_mod_cast e
      nlinarith [hx.1,hx.2]
    have ht : Tendsto (fun t => 2*cosh t) (𝓝[≠] a) (𝓝[≠] (x:ℂ)) := by
      rw [he]
      exact ((hasDerivAt_cosh a).const_mul (2:ℂ)).tendsto_nhdsNE (mul_ne_zero two_ne_zero ha)
    intro hne
    obtain ⟨z,h₁,h₂,h₃⟩ := ((ht.eventually hne).and (hp.and (eventually_all.mpr hg))).exists
    apply h₁
    simp only [L,R,h₃,show 2*cosh z/2 = cosh z by ring,←value_eq]
    exact h₂
  by_contra! hlt
  have hm : y ∈ S := by
    unfold S
    rw [mem_ball,dist_comm,dist_eq_norm]
    exact hlt
  have hpoly : (poly n).eval y = 0 := by
    obtain ⟨P,hP⟩ := trace_dvd n
    rw [hP,eval_mul,show (Arithmetic.polyC (Arithmetic.xxzPoly n)).eval y = 0 from
      (mem_roots (Angle.poly_ne n)).mp hy,zero_mul]
  have hne : nu (y/2) ≠ 0 := by
    intro h
    have hz : y/2 = 1 ∨ y/2 = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp h)
    have hy' : (Arithmetic.polyC (Arithmetic.xxzPoly n)).eval y = 0 :=
      (mem_roots (Angle.poly_ne n)).mp hy
    rcases hz with hz|hz
    · apply Arithmetic.Near.center_ne n 2
      rwa [show ((2:ℝ):ℂ) = y by push_cast;linear_combination -2*hz]
    apply Arithmetic.Near.center_ne n (-2)
    rwa [show ((-2:ℝ):ℂ) = y by push_cast;linear_combination -2*hz]
  have eq := hEq hm
  unfold L R at eq
  rw [hpoly,zero_mul] at eq
  exact mul_ne_zero (pow_ne_zero _ hne)
    (Finset.prod_ne_zero_iff.mpr fun i _ => (hd i y hm).2) eq.symm

end XXZ.Step65.Orbits

end

/-! Step 65 orbit §3. The loss in the distance to the exceptional
grid is a fixed power, independent of the denominator. -/
noncomputable section
open Real Set
namespace XXZ.Step65.Orbits
open Arithmetic Arithmetic.Near Step70.Shift
variable {n k : ℕ} {x δ K c : ℝ}

theorem size_power (hn : 1 ≤ n) (hk : 1 ≤ K) :
    inverseSize n K ≤ (2:ℝ)^(19*n)*K^3 := by
  have hn' : 2*(n:ℝ)+1 ≤ (4:ℝ)^n := by
    clear hn
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl : 1+limitSize n K ≤ 512^n * (256^n*K^2) := by
    have ht : (1:ℝ) ≤ 256^n*K^2 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ hk)
    have hs : (512:ℝ) ≤ 512^n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 512) hn
    rw [limitSize,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 256^n*K^2))
    linarith
  rw [inverseSize]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ K)) hl
    (by unfold limitSize;positivity) (by positivity))
  rw [pow_mul (2:ℝ) 19 n,show (2:ℝ)^19 = 4*512*256 by norm_num,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem diskSize_lower (hn : 1 ≤ n) (hk : 1 ≤ K) :
    ((2:ℝ)^(60*n)*K^9)⁻¹ ≤ diskSize n K := by
  have hn' : 0 < inverseSize n K := by
    linarith [((size_ge n hk).1.trans (size_ge n hk).2)]
  have h8 : (8:ℝ) ≤ 2^(3*n) := by
    calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [diskSize,one_div,inv_le_inv₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul h8 (pow_le_pow_left₀ hn'.le (size_power hn hk) 3)
    (by positivity) (by positivity))
  rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,
    show 3*n+19*n*3 = 60*n by omega]

theorem RegularBounds.disks (hn : 1 ≤ n) (hc : 0 ≤ c) (h : RegularBounds n c k) :
    RegularDisks n (60+9*c) (9*k) := by
  intro x hx δ hd ha y hy
  have hp := hd.1
  have hh := one_cost hx
  have h0 : 0 ≤ cost x := by linarith
  have hK : 1 ≤ exp (c*n*cost x)/δ^k := by
    apply (one_le_div (by positivity)).mpr
    exact (pow_le_one₀ hd.1.le hd.2).trans (Real.one_le_exp_iff.mpr (by positivity))
  apply le_trans _ ((h x hx δ hd ha).disk hx hK y hy)
  apply le_trans _ (diskSize_lower hn hK)
  have ht : 2 ≤ exp (cost x) := by linarith [add_one_le_exp (cost x)]
  have he : (2:ℝ)^(60*n) ≤ exp (60*n*cost x) := by
    have ht' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ht (60*n)
    simpa only [←Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat] using ht'
  apply le_trans _ (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right he
    (show 0 ≤ (exp (c*n*cost x)/δ^k)^9 by positivity)))
  rw [radius,show (60+9*c)*(n:ℝ)*cost x = 60*n*cost x + 9*(c*n*cost x) by ring,
    exp_neg,exp_add,show (9:ℝ)*(c*n*cost x) = (↑(9:ℕ):ℝ)*(c*n*cost x) by norm_num,
    Real.exp_nat_mul,Nat.mul_comm 9 k,pow_mul,div_pow]
  exact le_of_eq (by field_simp)

end XXZ.Step65.Orbits
