import XXZ.Paper93BJMProduct
import XXZ.PhaseFourDetFixedDet

/-!
Proposition 3.7, the forward derivative of the group equation.
For a coefficient vector bounded by B, the coefficient sums of R, F and H
are at most (2n+1)B. Use Shape.full_site for the two terms of the equation
and the Cauchy bound on the ball of radius one for the Fréchet derivative.
The estimate works on the entire ball, without a root condition on R.
-/

noncomputable section
open Polynomial Metric Complex
namespace XXZ.Paper93B.HR
open Step37 FcWronskian Step60.Fusion Step61.Limit Step65.Orbits
  Step65.Orbits.Annulus Step65.Orbits.Rational Step65.Orbits.Nodes

variable {n : ℕ} {B : ℝ}

private theorem variable_bound {x : Point n} (hx : ‖x‖ ≤ B) (j : ℕ) :
    ‖MvPolynomial.eval x (variableAt n j)‖ ≤ B := by
  rw [variableAt]
  split
  · rw [MvPolynomial.eval_X]
    exact (norm_le_pi_norm _ _).trans hx
  rw [map_zero, norm_zero]
  exact (norm_nonneg _).trans hx

private theorem monic_bound {x : Point n} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (b a j : ℕ) : ‖(monicValue b a x).coeff j‖ ≤ B := by
  rw [monic_coeff, monicVar]
  split
  · exact variable_bound hx _
  split <;> simp [hB, zero_le_one.trans hB]

private theorem h_bound {x : Point n} (hx : ‖x‖ ≤ B) (m k j : ℕ) :
    ‖(hValue m k x).coeff j‖ ≤ B := by
  rw [h_coeff, hVar]
  split
  · exact variable_bound hx _
  rw [map_zero, norm_zero]
  exact (norm_nonneg _).trans hx

def siteBound (s : Shape) (A : ℝ) : ℝ :=
  let N := 2*s.n
  let D := ((N:ℝ)+1)*A
  let Q := D*11^N
  Q^2 * (D*2^N) + ((N:ℝ)+N+1)*(24*Q*Q*‖sinh s.η‖⁻¹)

set_option maxHeartbeats 700000 in
theorem site_bound (s : Shape) (x : Point s.n) (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) :
    ‖s.Φ x‖ ≤ siteBound s B := by
  let N := 2*s.n
  let D := ((N:ℝ)+1)*B
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hD : 0 ≤ D := by unfold D; positivity
  have hr : (s.R x).natDegree ≤ N := by
    rw [s.R_degree]
    exact (Nat.sub_le _ _).trans (by unfold N; omega)
  have hf : (s.F x).natDegree ≤ 2*s.k := (monic_deg 0 (2*s.k) x).2.le
  have hh : (s.H x).natDegree ≤ N := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    exact h_high s.m s.k j x ((Nat.sub_le _ _).trans hj.le)
  have hkm : 2*s.k*s.m ≤ N := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 s.hk
  have hR : coeffSum (s.R x) ≤ D := sum_of_coeff hr (monic_bound hB hx _ _)
  have hF : coeffSum (s.F x) ≤ D := sum_of_coeff
    (hf.trans ((Nat.le_mul_of_pos_right _ s.pos).trans hkm)) (monic_bound hB hx _ _)
  have hH : coeffSum (s.H x) ≤ D := sum_of_coeff hh (h_bound hx _ _)
  have hw : coeffSum (W s.η (s.H x) (s.R x)) ≤
      ((N:ℝ)+N+1)*(24*(D*11^N)*(D*11^N)*‖sinh s.η‖⁻¹) := by
    apply (W_bound (show s.η.re = 0 from angle_re s.d s.m) s.angle_ne hh hr).trans
    rw [div_eq_mul_inv]
    have hH' := coeffSum_nonneg (s.H x)
    have hR' := coeffSum_nonneg (s.R x)
    gcongr
  apply (pi_norm_le_iff_of_nonneg (by unfold siteBound; dsimp; positivity)).mpr
  intro i
  have he := congrArg (fun G : ℂ[X] => G.coeff i.val) (s.full_site x)
  change (lower (s.Φ x) + X^(2*s.n)).coeff i.val = (_ + _ : ℂ[X]).coeff i.val at he
  rw [coeff_add, lower_low _ i, coeff_X_pow, ite_eq_right i.isLt.ne, add_zero, coeff_add] at he
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (ell_product (d := s.d) s.pos hkm hr hf i.val).trans
    have hR' := coeffSum_nonneg (s.R x)
    have hF' := coeffSum_nonneg (s.F x)
    change _ ≤ (D*11^N)^2 * (D*2^N)
    gcongr
  exact (coeff_euclidean _ _).trans
    ((euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _).trans hw)

theorem site_control {price : Frame → ℝ} (hp : Controlled Frame.growth price) :
    Controlled Frame.growth (fun f => siteBound f.shape (price f + 1)) := by
  have hn : LinearSize Frame.scale (fun f => 2*f.n) := by
    simpa only [two_mul] using Frame.n_size.add Frame.n_size
  have hd := (Frame.level (hn.cast.add Frame.one Frame.scale_one)).mul
    (hp.add (Frame.level Frame.one) Frame.growth_scale)
  have hq := hd.mul (Frame.level (hn.power 11 (by norm_num)))
  have hf := (hq.pow 2).mul (hd.mul (Frame.level (hn.power 2 (by norm_num))))
  have hw := (Frame.level ((hn.cast.add hn.cast Frame.scale_one).add Frame.one Frame.scale_one)).mul
    ((((Frame.growth_scale.const 24 (by norm_num)).mul hq).mul hq).mul
      (Frame.level (Frame.inherited Annulus.Centre.sinh_inv_control)))
  exact hf.add hw Frame.growth_scale

/-- One bound for all lengths, all allowed k and all coefficient centres
of the given size. The cost of varying a coefficient on a unit ball is the
addition of 1 to the assumed size bound. -/
theorem direct_control {price : Frame → ℝ} (hp : Controlled Frame.growth price) :
    ∃ cost : Frame → ℝ, Controlled Frame.growth cost ∧
      ∀ (f : Frame) (x : Step61.Limit.Point f.n), ‖x‖ ≤ price f → ‖f.shape.dΦ x‖ ≤ cost f := by
  refine ⟨_, site_control hp, ?_⟩
  intro f x hx
  apply derivative_bound f.shape.analytic_Φ ((site_control hp).nonneg f)
    (r := 0) _ (mem_closedBall_self le_rfl)
  intro y hy
  apply site_bound f.shape y (le_add_of_nonneg_left (hp.nonneg f))
  erw [mem_closedBall, dist_eq_norm, zero_add] at hy
  exact (norm_le_norm_sub_add y x).trans ((add_le_add hy hx).trans_eq (add_comm _ _))

end XXZ.Paper93B.HR
