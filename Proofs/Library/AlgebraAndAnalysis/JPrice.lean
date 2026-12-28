import XXZ.Paper93BJLift

/-! Norm of the variation P_R δf(ℓ). All exponential bounds in this
file are uniform in the number of complete strings. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

open Annulus Finset

theorem low_disk (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ)
    (v : Values k 0) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(basePoly k v).eval ((orbitEll m d).eval z)‖ ≤
      (2*(n:ℝ) * (2^n)^2)*‖v‖ := by
  have hn := (Nat.le_mul_of_pos_right k hm).trans hk
  have hc : (basePoly k v).support ⊆ range (2*n) := by
    intro i hi
    apply mem_range.mpr
    by_contra! h
    apply mem_support_iff.mp hi
    rw [base_coeff,dite_eq_right (show ¬ i<2*k by omega)]
  have ht : ‖(orbitEll m d).eval z‖ ≤ 2^m := by
    rw [ell_norm]
    simpa [hz,one_add_one_eq_two] using (disc hm 0).upper z
  rw [eval_eq_sum,Polynomial.sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ (basePoly k v).support, (2^n:ℝ)^2 * ‖v‖)
  · refine sum_le_sum fun i hi => ?_
    have hi' : i < 2*k := by
      by_contra h
      exact mem_support_iff.mp hi (by rw [base_coeff,dite_eq_right h])
    rw [norm_mul,norm_pow,mul_comm]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · apply (pow_le_pow_left₀ (norm_nonneg _) ht i).trans
      rw [←pow_mul,←pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      have he := Nat.mul_le_mul_left m hi'.le
      rw [←Nat.mul_assoc,mul_comm m 2,Nat.mul_assoc,mul_comm m k] at he
      exact he.trans (by rw [mul_comm n 2];exact Nat.mul_le_mul_left 2 hk)
    rw [base_coeff,dite_eq_left hi']
    exact norm_le_pi_norm _ _
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := card_le_card hc
  rw [card_range] at he
  exact_mod_cast he

def liftCost (a : Frame) := (coeffSum a.R*11^a.n)^2 * (2*(a.n:ℝ)*(2^a.n)^2)
def centreCost (a : Frame) := a.solvePrice * liftCost a

theorem lift_control : Controlled Frame.scale liftCost :=
  (((Frame.inherited Annulus.Centre.R_control).mul (Frame.n_size.power 11 (by norm_num))).pow 2).mul
    (Frame.count.mul ((Frame.n_size.power 2 (by norm_num)).pow 2))

theorem cost_control : Controlled Frame.scale centreCost :=
  Frame.solve_control.mul lift_control

theorem variation_bound (a : Frame) (v : Values a.k 0) :
    ‖trim a.n (normPoly a.α a.R * (basePoly a.k v).comp (orbitEll a.m a.d))‖ ≤
      liftCost a * ‖v‖ := by
  have hn := mul_nonneg (lift_control.nonneg a) (norm_nonneg v)
  apply (pi_norm_le_iff_of_nonneg hn).mpr
  intro i
  refine (coeff_euclidean _ _).trans (euclidean_le hn ?_)
  intro z hz
  rw [eval_mul,eval_comp,norm_mul,liftCost,mul_assoc]
  apply mul_le_mul _ (low_disk a.positive a.base.bound _ _ hz) (norm_nonneg _) (by positivity)
  apply (prod_unit a.m a.d _ hz).trans
  have hR : a.R.natDegree ≤ a.n := (monic_degree a.x.1).2.trans_le (Nat.sub_le _ _)
  exact pow_le_pow_left₀ (mul_nonneg (coeffSum_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hR) (coeffSum_nonneg _)) _

theorem frame_directions (a : Frame) : Directions a.d a.w a.u := by
  apply Step61.Site.Lift.directions a.base a.lift a.hm a.hd
  intro v
  obtain ⟨e,he,hv,_⟩ := a.variation v
  exact ⟨e,he,hv⟩

theorem frame_inverse (a : Frame) (v : Values a.k 0) :
    ‖v‖ ≤ centreCost a * ‖fderiv ℂ (auxiliaryMap a.k) a.x.2.1 v‖ := by
  obtain ⟨u,hu,hs⟩ := lifted_variation a.hm a.hd a.base.bound (frame_directions a) v
  have hv : a.u.2.1 = a.x.2.1 := congrArg (fun t => t.2.1) a.lift.initial
  have hr := congrArg Prod.fst a.lift.initial
  change a.u.1 = a.x.1 at hr
  rw [hv,hr] at hs
  have h : ‖v‖ ≤ ‖u‖ := by
    rw [← hu]
    exact (norm_fst_le u.2).trans (norm_snd_le u)
  apply (h.trans (a.lower_bound u)).trans
  rw [centreCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Frame.solve_control.nonneg a)
  rw [Frame.CMap,Frame.α,hs]
  exact variation_bound a _

end XXZ.Paper93B.Centre
