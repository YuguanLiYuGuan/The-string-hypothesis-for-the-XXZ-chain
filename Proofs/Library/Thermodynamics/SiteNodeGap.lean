import XXZ.PhaseFourSiteNodeAxis
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Explicit radius for recovery at a node. At a multiple of πi we
retain the linear term. At every other shift we use a lower bound
for a nontrivial m-th root of unity. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Node
open Step60.Fusion Orbit Chart
variable {m n d j : ℕ} {z α : ℂ}

def radius (n : ℕ) := 1/(100*(n:ℝ)^2)

theorem radius_pos (hn : 0 < n) : 0 < radius n := by unfold radius; positivity

theorem jump (hi : α.re=0) (hz : ‖z-α‖ ≤ 1) :
    ‖sinh z - sinh α‖ ≤ 2*‖z-α‖ := by
  have he (w v : ℂ) (hv : v.re=0) (hw : ‖w-v‖ ≤ 1) :
      ‖exp w-exp v‖ ≤ 2*‖w-v‖ := by
    rw [show exp w-exp v = (exp (w-v)-1)*exp v by
      rw [sub_mul,←exp_add,sub_add_cancel,one_mul],norm_mul,norm_exp v,hv,Real.exp_zero,mul_one]
    exact norm_exp_sub_one_le hw
  rw [sinh,sinh,←sub_div,norm_div,norm_ofNat,
    show (exp z-exp (-z))-(exp α-exp (-α))=(exp z-exp α)-(exp (-z)-exp (-α)) by ring]
  have hh : ‖-z - -α‖ = ‖z-α‖ := by rw [neg_sub_neg,norm_sub_rev]
  have hy := he (-z) (-α) (by simp [hi]) (by rwa [hh])
  rw [hh] at hy
  linarith [norm_sub_le (exp z-exp α) (exp (-z)-exp (-α)),he z α hi hz]

theorem small (hz : ‖z‖ ≤ 1/2) :
    ‖z‖/2 ≤ ‖sinh z‖ := by
  have h := norm_exp_sub_one_sub_id_le (show ‖z‖ ≤ 1 by linarith)
  have g := norm_exp_sub_one_sub_id_le (show ‖-z‖ ≤ 1 by rw [norm_neg];linarith)
  rw [norm_neg] at g
  have he : ‖sinh z-z‖ ≤ ‖z‖^2 := by
    rw [sinh,show (exp z-exp (-z))/2-z=((exp z-1-z)-(exp (-z)-1- -z))/2 by ring,norm_div,norm_ofNat]
    linarith [norm_sub_le (exp z-1-z) (exp (-z)-1- -z)]
  rw [norm_sub_rev] at he
  nlinarith [norm_sub_norm_le z (sinh z), norm_nonneg z]

theorem root_gap (hm : 0 < m) {q : ℂ} (hq : q^m = 1) (hn : q ≠ 1) :
    1 ≤ (m:ℝ)*‖q-1‖ := by
  have hu := norm_eq_one_of_pow_eq_one hq hm.ne'
  have hv : ∑ j ∈ range m, q^j = 0 := by
    apply (mul_eq_zero.mp ((geom_sum_mul q m).trans (sub_eq_zero.mpr hq))).resolve_right
    exact sub_ne_zero.mpr hn
  have hp (j : ℕ) : ‖q^j-1‖ ≤ j*‖q-1‖ := by
    rw [← geom_sum_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp [norm_pow,hu]
  have he : ‖∑ j ∈ range m, (q^j-1)‖ = (m:ℝ) := by simp [sum_sub_distrib,hv]
  have hx : ‖∑ j ∈ range m, (q^j-1)‖ ≤ m*((m:ℝ)*‖q-1‖) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ range m, (m:ℝ)*‖q-1‖ := Finset.sum_le_sum fun k hk =>
        (hp k).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (mem_range.mp hk).le) (norm_nonneg _))
      _ = _ := by simp
  rw [he] at hx
  exact le_of_mul_le_mul_left (by simpa using hx : (m:ℝ)*1 ≤ _) (by positivity)

theorem initial (hm : 0 < m) (hd : d.Coprime m)
    (h : sinh (j*angle d m) ≠ 0) : 1 ≤ m*(2*‖sinh (j*angle d m)‖) := by
  let α := j*angle d m
  have hi : α.re=0 := by simp [α,angle_re]
  have hu : exp (α+α)^m = 1 := by
    have hg := (isPrimitiveRoot_exp_of_coprime d m hm.ne' hd).pow_eq_one
    rw [show exp (α+α) = exp (2*Real.pi*I*(d/m:ℂ))^j by
      rw [←exp_nat_mul];congr 1;unfold α angle;ring,←pow_mul,Nat.mul_comm,pow_mul,hg,one_pow]
  have he : exp (α+α)-1 = 2*sinh α *exp α := by
    rw [two_sinh,sub_mul,←exp_add,←exp_add,neg_add_cancel,exp_zero]
  have hn : exp (α+α) ≠ 1 := sub_ne_zero.mp (he.symm ▸
    (show 2*sinh α*exp α ≠ 0 from mul_ne_zero (mul_ne_zero two_ne_zero h) (exp_ne_zero _)))
  have hp := root_gap hm hu hn
  rw [he,norm_mul,norm_exp _,hi,Real.exp_zero,mul_one,norm_mul,norm_ofNat] at hp
  exact hp

theorem times (hn : 0 < n) (hj : j ≤ n) (hz : ‖z-α‖ ≤ radius n) :
    (j:ℝ)*‖z-α‖ ≤ 1/(100*n) := by
  have hu : (n:ℝ)*radius n=1/(100*n) := by unfold radius;field_simp
  exact (mul_le_mul (by exact_mod_cast hj) hz (norm_nonneg _) (by positivity)).trans_eq hu

theorem gap (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (hz : ‖z-angle d m‖ ≤ radius n) (j : ℕ) (h₀ : 1 ≤ j) (hj : j ≤ n) :
    ‖z-angle d m‖/2 ≤ ‖sinh (j*z)‖ := by
  let α := angle d m
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast h₀
  have hq : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : ‖z-α‖ ≤ ‖j*z-j*α‖ := by
    rw [←mul_sub,norm_mul,norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) hp
  have hv : ‖j*z-j*α‖ ≤ 1/(100*n) := by
    rw [←mul_sub,norm_mul,norm_natCast]
    exact times (by omega) hj hz
  have hr : ‖j*z-j*α‖ ≤ 1/2 := hv.trans (by rw [div_le_iff₀ (by linarith)];linarith)
  by_cases he : sinh (j*α)=0
  · have ht := cosh_sq_sub_sinh_sq (j*α)
    rw [he,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
    have hh := norm_eq_one_of_pow_eq_one ht (by decide)
    have hs := small hr
    rw [sinh_sub,he,mul_zero,sub_zero,norm_mul,hh,mul_one] at hs
    exact (div_le_div_of_nonneg_right hu (by norm_num)).trans hs
  have hs : 1 ≤ n*(2*‖sinh (j*α)‖) := (initial (by omega) hd he).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  have ht := jump (show (j*α).re=0 by simp [α,angle_re]) (show ‖j*z-j*α‖ ≤ 1 by linarith)
  rw [norm_sub_rev] at ht
  have hw : 5 * ‖j*z-j*α‖ ≤ ‖sinh (j*α)‖ := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
    linarith [(le_div_iff₀ (by linarith : 0 < 100*(n:ℝ))).mp hv]
  change ‖z-α‖/2 ≤ _
  linarith [norm_sub_norm_le (sinh (j*α)) (sinh (j*z)),norm_nonneg (j*z-j*α)]

end XXZ.Step61.Site.Node
end

noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart
variable {m n d j : ℕ} {z : ℂ} {P : Formula n}

theorem radius_small (hn : 0 < n) : radius n ≤ 1/100 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold radius
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem pivots (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (hz : ‖z-angle d m‖ ≤ radius n) (he : z ≠ angle d m) : Step65.Det.Pivots n z := by
  have hp := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  have hs (k : ℕ) (hk : 0 < k) (hl : k≤n) : sinh (k*z) ≠ 0 :=
    norm_pos_iff.mp (hp.trans_le (gap hm hn hd hz k hk hl))
  exact ⟨by simpa using hs 1 (by omega) (by omega),hs⟩

theorem delta (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hz : ‖z-angle d m‖ ≤ radius n) :
    ‖δ m z‖ ≤ 2*(m:ℝ)^2*‖z-angle d m‖ := by
  let α := angle d m
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hR := hz.trans (radius_small (by omega))
  have hv := times (by omega) hn hz
  have h₀ : sinh (m*α) = 0 := by
    have h := delta_zero (by omega : 0 < m) d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right (by simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm)
  have hs : 1/(m:ℝ) ≤ ‖sinh z‖ := by
    have hh := jump (angle_re d m) (show ‖z-angle d m‖ ≤ 1 by linarith)
    rw [norm_sub_rev] at hh
    have hu : 2*‖z-angle d m‖ ≤ 1/(m:ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hh' : (m:ℝ)*‖z-angle d m‖ ≤ 1/2 :=
        hv.trans (by rw [div_le_iff₀ (by linarith)];linarith)
      linarith
    have hk := (key_node hd h0 h1).1
    rw [show 2/(m:ℝ) = 1/m+1/m by ring] at hk
    linarith [norm_sub_norm_le (sinh (angle d m)) (sinh z)]
  have he : ‖m*z-m*α‖ ≤ 1 := by
    rw [←mul_sub,norm_mul,norm_natCast]
    exact hv.trans (by rw [div_le_iff₀ (by linarith)];linarith)
  have ht := jump (show (m*α).re=0 by simp [α,angle_re]) he
  rw [h₀,sub_zero,←mul_sub,norm_mul,norm_natCast] at ht
  rw [δ,norm_div,div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)]
  have h' := (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mp hs
  change ‖sinh (m*z)‖ ≤ 2*(m:ℝ)^2*‖z-α‖*‖sinh z‖
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*m*‖z-α‖ by positivity)]

theorem ordered (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hz : ‖z-angle d m‖ ≤ radius n) (he : z ≠ angle d m)
    (hP : UnscaledRead P) (hel : ∀ θ, Eligible P z θ) (hi : z.re = 0)
    (θ : FcSite n) (hθ : ∀ i, ‖θ i‖ ≤ 1/8) (j : Index n) (s t : Word n) :
    ‖(scaleMatrix n (δ m z) (recovered P (z,θ)) j) s t‖ ≤ Real.exp (210*n) := by
  have hR := hz.trans (radius_small (by omega))
  exact fusion_axis_entry (by omega) hn hP hel hi (by linarith) he (gap hm hn hd hz)
    (delta hm hn hd h0 h1 hz) θ hθ (Fusion.Zhou.recurrence hi (hel θ).1 hθ) j s t

end XXZ.Step61.Site.Node
end

/-! A half-disc estimate for handling growth off the imaginary axis. -/
noncomputable section
open Complex Filter Set Metric
open scoped Topology
namespace XXZ.Step61.Site.Node
variable {α z : ℂ} {R B C : ℝ} {f : ℂ → ℂ}

private def test (R s : ℝ) (u : ℂ) : ℂ := (2*R*s)*u-u^2

private lemma test_re (s : ℝ) (u : ℂ) :
    (test R s u).re = ‖u‖^2 + 2*u.re*(R*s-u.re) := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [test,sub_re,pow_two,mul_re,mul_im,ofReal_re,ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im=0 by norm_num]
  ring

private lemma test_upper {s : ℝ} (hs : |s| = 1) {u : ℂ} (hu : ‖u‖ ≤ R) (hr : R ≤ 1) :
    (test R s u).re ≤ 3*‖u‖ := by
  have hr₀ := (norm_nonneg u).trans hu
  refine (re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  simp only [norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,hs,abs_of_nonneg hr₀,norm_pow]
  nlinarith [norm_nonneg u]

private lemma half_bound (ha : α.re = 0) (hr : R ≤ 1) (hb : 0 ≤ B)
    (hd : ∀ z, ‖z-α‖ ≤ R → DifferentiableAt ℂ f z)
    (hi : ∀ z, ‖z-α‖ ≤ R → z.re = 0 → ‖f z‖ ≤ Real.exp C)
    (hc : ∀ z, ‖z-α‖ = R → ‖f z‖ ≤ Real.exp (C+B*R^2))
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hx : 0 < s*z.re) (hz : ‖z-α‖ < R) :
    ‖f z‖ ≤ Real.exp (C+3*B*‖z-α‖) := by
  let g (u : ℂ) : ℂ := f u * exp (-B * test R s (u-α))
  have he (u : ℂ) : ‖g u‖ = ‖f u‖ * Real.exp (-(B * (test R s (u-α)).re)) := by
    simp [g,norm_exp,mul_re]
  let U : Set ℂ := ball α R ∩ {w : ℂ | 0 < s*w.re}
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hcl : closure U ⊆ closedBall α R ∩ {w : ℂ | 0 ≤ s*w.re} := by
    refine closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1,(show 0 < s*w.re from hw.2).le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop)))
  have hg : DiffContOnCl ℂ g U := by
    have hh : DifferentiableOn ℂ g (closure U) := by
      intro w hw
      have hh := hd w (by simpa only [mem_closedBall,dist_eq_norm] using (hcl hw).1)
      apply DifferentiableAt.differentiableWithinAt
      unfold g test
      fun_prop
    exact ⟨hh.mono subset_closure,hh.continuousOn⟩
  have hu : ∀ w ∈ frontier U, ‖g w‖ ≤ Real.exp C := by
    intro w hw
    obtain ⟨hw₁,hw₂⟩ := hcl hw.1
    rw [mem_closedBall,dist_eq_norm] at hw₁
    change 0 ≤ s*w.re at hw₂
    have hf : ‖f w‖ ≤ Real.exp (C+B*(test R s (w-α)).re) := by
      rw [test_re,sub_re,ha,sub_zero]
      rcases eq_or_lt_of_le hw₂ with h|h
      · have hw₀ : w.re = 0 := (mul_eq_zero.mp h.symm).resolve_left (by rcases hs with rfl|rfl <;> norm_num)
        apply (hi w hw₁ hw₀).trans
        rw [Real.exp_le_exp,hw₀]
        simp only [mul_zero,zero_mul,add_zero]
        exact le_add_of_nonneg_right (by positivity)
      have hwR : ‖w-α‖ = R := hw₁.eq_or_lt.resolve_right fun hl => hw.2
        (by rw [ho.interior_eq]; exact ⟨by simpa only [mem_ball,dist_eq_norm] using hl,h⟩)
      apply (hc w hwR).trans
      rw [Real.exp_le_exp,hwR]
      refine add_le_add_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hb) _
      have hp := (abs_re_le_norm (w-α)).trans hw₁
      rw [sub_re,ha,sub_zero,abs_le] at hp
      rcases hs with rfl|rfl
      · simp at h
        exact mul_nonneg (by positivity) (by linarith)
      · simp at h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    rw [he]
    exact (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add]; ring_nf)
  have hh := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    hg hu (subset_closure (show z ∈ U from ⟨by simpa only [mem_ball,dist_eq_norm] using hz,hx⟩))
  rw [he,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),←Real.exp_add] at hh
  apply hh.trans
  rw [Real.exp_le_exp]
  have ht := test_upper (show |s|=1 by rcases hs with rfl|rfl <;> norm_num) hz.le hr
  linarith [mul_le_mul_of_nonneg_left ht hb]

theorem derivative (ha : α.re = 0) (hr₀ : 0 < R) (hr : R ≤ 1) (hb : 1 ≤ B*R^2)
    (hd : ∀ z, ‖z-α‖ ≤ R → DifferentiableAt ℂ f z)
    (hi : ∀ z, ‖z-α‖ ≤ R → z.re = 0 → ‖f z‖ ≤ Real.exp C)
    (hc : ∀ z, ‖z-α‖ = R → ‖f z‖ ≤ Real.exp (C+B*R^2)) :
    ‖deriv f α‖ ≤ 4*B*Real.exp (C+1) := by
  have hp : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*R^2) (sq_nonneg _)
  have hz : 0 < 1/(4*B) := by positivity
  have ht : 1/(4*B) < R := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show R^2 ≤ R by nlinarith) hp.le]
  have hf : DiffContOnCl ℂ f (ball α (1/(4*B))) := by
    refine DifferentiableOn.diffContOnCl_ball ?_ subset_rfl
    exact fun z h => (hd z (by rw [mem_closedBall,dist_eq_norm] at h; exact h.trans ht.le)).differentiableWithinAt
  rw [show 4*B*Real.exp (C+1)=Real.exp (C+1)/(1/(4*B)) by field_simp]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hz hf fun z h => ?_
  rw [mem_sphere,dist_eq_norm] at h
  have hg := h.trans_lt ht
  rcases lt_trichotomy z.re 0 with h'|h'|h'
  · apply (half_bound ha hr hp.le hd hi hc (Or.inr rfl) (by linarith) hg).trans
    rw [Real.exp_le_exp,h]
    have : 3*B*(1/(4*B)) = 3/4 := by field_simp
    linarith
  · exact (hi _ hg.le h').trans (Real.exp_le_exp.mpr (by linarith))
  apply (half_bound ha hr hp.le hd hi hc (Or.inl rfl) (by linarith) hg).trans
  rw [Real.exp_le_exp,h]
  have : 3*B*(1/(4*B)) = 3/4 := by field_simp
  linarith

end XXZ.Step61.Site.Node
end

