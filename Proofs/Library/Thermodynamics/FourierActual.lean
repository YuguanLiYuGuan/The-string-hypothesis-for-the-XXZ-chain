import XXZ.PhaseFourStationSystem
import XXZ.PhaseFourFourierSamples

/-! Use the recovered stationary coordinate bound on every physical
branch. In this estimate no exceptional branches need be removed. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Orbits Step70 Arithmetic.Near Step70.Termwise Step70.Shift Physical Harmonic
variable {n m : ℕ} {a b c B : ℝ} {u : ℕ → ℝ}

theorem polynomial_bound (hn : 0 < n) (ha : a ∈ Ioo (0:ℝ) 1) (hd : 0 < c)
    (hg : Avoids n (exp (-(c*n))) (2*point a)) (hb : 0 ≤ b) (hu : Uniform n m b)
    (hB : (5*b+1)*cost (2*point a) + m*c ≤ B) (s : Physical.Data n a) (i : Word n) :
    ∀ k, ‖(Q n (s.w i)).coeff k‖ ≤ exp (B*n) := by
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hp := exp_pos (-(c*n))
  obtain ⟨R,K,hh,hr,hR,hk,hK⟩ :=
    hu _ hx _ ⟨hp, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ hg
  have hm' := hK.trans (control_le hx hb hp)
  have hl : control n m (2*point a) (5*b+1) (exp (-(c*n))) ≤ exp (B*n) := by
    rw [control,←exp_nat_mul,←exp_sub,exp_le_exp]
    convert mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) n) using 1
    ring
  have he : param (2*point a) = Ray.atAngle a := by
    rw [param,show 2*point a/2=point a by ring,angleOf_point (Ioo_subset_Icc_self ha)]
  rw [he] at hh
  have hc := hh.coordinate s.frame (Ray.parameter a).symm s.coordinates
  have hnB : 0 ≤ B := by
    have h := one_cost hx
    have ht : 0 ≤ cost (2*point a) := by linarith
    exact le_trans (by positivity) hB
  have he' : 1 ≤ exp (B*n) := one_le_exp_iff.mpr (by positivity)
  have hw (j) := (hc i j).trans (hm'.trans hl)
  intro k
  rcases lt_trichotomy k n with hk|hk|hk
  · rw [Q,input_low n 1 _ (⟨k,hk⟩:Fin n),Function.comp_apply]
    exact hw _
  · rw [hk,Q,input_top,norm_one]
    exact he'
  · rw [Q,input_high _ _ _ _ hk,norm_zero]
    positivity

def sample (s : ∀ n, Physical.Data n (u n)) (r : ∀ n, Word n) : Samples where
  P n := Q n ((s n).w (r n))
  n := id
  u := u
  monic _ := (Q_leading _ _).1
  bound _ := (Q_leading _ _).2.le

theorem sample_bound (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : Tendsto u atTop (𝓝 a)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, admissible c n (u n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (s : Physical.Data n (u n)) i k, ‖(Q n (s.w i)).coeff k‖ ≤ exp (B*n) := by
  obtain ⟨b,hb,m,hb'⟩ := system
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hm : Tendsto (fun n => 2*point (u n)) atTop (𝓝 (2*point a)) :=
    (show Continuous (fun t => 2*point t) by unfold point;fun_prop).continuousAt.tendsto.comp hu
  have hp := Orbits.pos hx
  have hs := (hm.const_sub (2*point a)).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at hs
  have hx₀ : 0 ≤ cost (2*point a) := le_trans zero_le_one (one_cost hx)
  refine ⟨(5*b+1)*(2*cost (2*point a))+m*c,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hb',ht,hm.eventually (isOpen_Ioo.mem_nhds hx),
    hs.eventually (Iio_mem_nhds (by positivity : 0 < sigma (2*point a)^2))]
    with n hn hn' ha' hm' hs'
  have ha₁ : u n ∈ Ioo (0:ℝ) 1 := ⟨ha'.1.1,by linarith [ha'.1.2]⟩
  have h₁ := cost_near hx hm' (le_of_lt hs')
  exact fun s i => polynomial_bound hn ha₁ hc ha'.2.2 hb hn'
    (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 5*b+1)) _) s i

end XXZ.Step65.Station
end
