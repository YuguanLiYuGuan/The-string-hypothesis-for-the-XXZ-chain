import XXZ.PhaseFourDetFixedSelection

/-! Right inverse of the actual residual differential, including all
boundary cases k=0 and M=0. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.Step65.Orbits.Nodes.Frame
open Annulus Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary Step65.Orbits.Rational
variable (f : Frame)

theorem select_ball (hb : f.bounded) (x : Param f.n f.m f.k 0)
    (hx : x ∈ closedBall f.u 1) : ‖select f.w f.d x‖ ≤ f.selectPrice := by
  have hh := height_control.nonneg f
  rw [mem_closedBall,dist_eq_norm] at hx
  have hx' : ‖x‖ ≤ f.height := by
    apply (norm_le_norm_sub_add x f.u).trans
    unfold height
    linarith [f.origin]
  obtain ⟨hd,hv⟩ := f.vector_size hx'
  have hs : ∀ i, ‖x.1 i-f.u.1 i‖ ≤ 1 := fun i =>
    (norm_le_pi_norm (x.1-f.u.1) i).trans ((le_max_left _ _).trans hx)
  have he : (Step61.Chart.monic x.1).natDegree ≤ 2*f.n := by rw [(monic_degree _).2];omega
  have hu : coeffSum (vector f.w f.d x %ₘ Step61.Chart.monic x.1) ≤ f.red*f.highSum :=
    (reduce_size hd f.budget_ge (monic_degree _).1 he (f.near_budget hb hs)).trans
      (mul_le_mul_of_nonneg_left hv (red_control.nonneg f))
  apply (pi_norm_le_iff_of_nonneg (select_control.nonneg f)).mpr
  rintro (i|i)
  · exact (norm_le_pi_norm x.1 i).trans (((le_max_left _ _).trans hx').trans
      (le_add_of_nonneg_right ((coeffSum_nonneg _).trans hu)))
  apply le_trans _ (le_add_of_nonneg_of_le hh hu)
  exact (coeff_euclidean _ _).trans (euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _)

theorem select_derivative (hb : f.bounded) : ‖f.dSelect‖ ≤ f.selectPrice := by
  apply derivative_bound (regular_select f.positive f.w f.d) (select_control.nonneg f)
    (r:=0) _ (mem_closedBall_self le_rfl)
  simpa only [zero_add] using f.select_ball hb

def inverseCost := f.selectPrice*f.solvePrice

theorem inverse_control : Controlled growth inverseCost := select_control.mul (level solve_control)

theorem inverse_bound (hb : f.bounded) (v : Values f.M₀ 0) :
    ‖v‖ ≤ f.inverseCost*‖f.dResidual v‖ := by
  obtain ⟨u,hu,hs⟩ := f.residual_lift (f.dResidual v)
  rw [inverseCost,mul_assoc]
  calc
    _ = ‖f.dSelect u‖ := congrArg _ (f.residual_bijective.1 hu).symm
    _ ≤ _ := (f.dSelect.le_opNorm u).trans (mul_le_mul (f.select_derivative hb) hs
      (norm_nonneg _) (select_control.nonneg _))

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Matching upper bound on the residual differential. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.Step65.Orbits.Nodes.Frame
open Annulus Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Orbit Step61.Auxiliary
  Step65.Orbits.Rational
variable (f : Frame)

def allowance := f.selectPrice+1
def polyPrice := (f.n+1:ℝ)*f.allowance
def wPrice := (f.n+f.n+1:ℝ)*
    (24*(f.polyPrice*11^f.n)*(f.polyPrice*11^f.n)*‖sinh f.α‖⁻¹)
def residualPrice := f.red*((((2*f.n:ℕ):ℝ)+1)*(f.wPrice+1))

theorem poly_control : Controlled growth polyPrice :=
  (level (n_size.cast.add one scale_one)).mul (select_control.add (level one) growth_scale)

theorem w_control : Controlled growth wPrice := by
  have h := poly_control.mul (level (n_size.power 11 (by norm_num)))
  exact (level ((n_size.cast.add n_size.cast scale_one).add one scale_one)).mul
    ((((growth_scale.const 24 (by norm_num)).mul h).mul h).mul
      (level (inherited Centre.sinh_inv_control)))

theorem residual_control : Controlled growth residualPrice := by
  have hc : Controlled growth (fun g => ((2*g.n:ℕ):ℝ)+1) := by
    simpa using level (count.add one scale_one)
  exact red_control.mul (hc.mul (w_control.add (level one) growth_scale))

theorem residual_ball (hb : f.bounded) (x : Values f.M₀ 0)
    (hx : x ∈ closedBall f.chosen 1) : ‖f.residual x‖ ≤ f.residualPrice := by
  unfold M₀ at x
  let R := Step61.Chart.monic (x ∘ Sum.inl)
  let H := lower (x ∘ Sum.inr)
  let P := normPoly f.α R
  let G := W f.α H R-X^(2*f.n)
  have he : ‖f.chosen‖ ≤ f.selectPrice :=
    f.select_ball hb f.u (mem_closedBall_self zero_le_one)
  erw [mem_closedBall,dist_eq_norm] at hx
  have h₀ : ‖x‖ ≤ f.allowance := by
    apply (norm_le_norm_sub_add x f.chosen).trans
    exact (add_le_add hx he).trans_eq (add_comm _ _)
  have h₁ : 1 ≤ f.allowance := le_add_of_nonneg_left (select_control.nonneg _)
  have hr : R.IsMonicOfDegree f.M₀ := ⟨(monic_degree _).2,(monic_degree _).1⟩
  have hM : f.M₀ ≤ f.n := Nat.sub_le _ _
  have hr' := hr.1.trans_le hM
  have hh : H.natDegree ≤ f.n := (natDegree_le_of_degree_le (lower_degree _).le).trans hM
  have hp : P.IsMonicOfDegree (2*f.M₀) := norm_monic f.α hr
  have hs := xi_sinh f.hm f.hd
  have hg : G.natDegree ≤ 2*f.n := (natDegree_sub_le _ _).trans (max_le
    ((W_le hs _ _).trans ((Nat.add_le_add hh hr').trans_eq (two_mul f.n).symm))
    (natDegree_X_pow_le _))
  have hR : coeffSum R ≤ f.polyPrice := by
    apply sum_of_coeff hr'
    apply Nodes.monic_size h₁
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans h₁)).mpr
    exact fun j => (norm_le_pi_norm x (.inl j)).trans h₀
  have hH : coeffSum H ≤ f.polyPrice := by
    apply sum_of_coeff hh
    intro i
    unfold H
    rw [lower_coeff]
    split
    · rename_i hi
      exact (norm_le_pi_norm x (.inr ⟨i,hi⟩)).trans h₀
    rw [norm_zero]
    exact zero_le_one.trans h₁
  have hw : coeffSum (W f.α H R) ≤ f.wPrice := by
    apply (W_bound (angle_re f.d f.m) hs hh hr').trans
    have hh₀ := coeffSum_nonneg H
    have hr₀ := coeffSum_nonneg R
    have ht := poly_control.nonneg f
    rw [div_eq_mul_inv]
    unfold wPrice α
    have hs' := norm_pos_iff.mpr hs
    gcongr
  have hG : coeffSum G ≤ (((2*f.n:ℕ):ℝ)+1)*(f.wPrice+1) := by
    apply sum_of_coeff hg
    intro i
    rw [show G=W f.α H R-X^(2*f.n) by rfl,coeff_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · apply (coeff_euclidean _ _).trans
      exact (euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _).trans hw
    rw [coeff_X_pow]
    split <;> simp
  have hB : ∀ z, P.IsRoot z → ‖z‖+1 ≤ f.budget :=
    f.norm_budget hb (fun i => (norm_le_pi_norm (x-f.chosen) (.inl i)).trans hx)
  apply (trim_size f.M₀ (G %ₘ P)).trans
  exact (reduce_size hg f.budget_ge hp.2 (hp.1.trans_le (Nat.mul_le_mul_left _ hM)) hB).trans
    (mul_le_mul_of_nonneg_left hG (red_control.nonneg f))

theorem direct_bound (hb : f.bounded) : ‖f.dResidual‖ ≤ f.residualPrice := by
  apply derivative_bound (regular_E (xi_sinh f.hm f.hd) f.n f.M₀) (residual_control.nonneg f)
    (r:=0) _ (mem_closedBall_self le_rfl)
  simpa only [zero_add] using! f.residual_ball hb

theorem uniform_residual : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Frame, g.bounded →
    ‖g.dResidual‖ ≤ Real.exp (C*g.growth) ∧
    ∀ v, ‖v‖ ≤ Real.exp (C*g.growth)*‖g.dResidual v‖ := by
  obtain ⟨C,hC,h⟩ := residual_control.add inverse_control growth_scale
  refine ⟨C,hC,fun g hb => ⟨(g.direct_bound hb).trans
    ((le_add_of_nonneg_right (inverse_control.nonneg g)).trans (h g).2),?_⟩⟩
  exact fun v => (g.inverse_bound hb v).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (residual_control.nonneg g)).trans (h g).2) (norm_nonneg _))

end XXZ.Step65.Orbits.Nodes.Frame
