import XXZ.PhaseThreeRadiusContinuity
import XXZ.PhaseThreeRadiusEven
import XXZ.PhaseThreeRadiusWindow


/-! Combine the odd and even estimates on the common doubled grid.
    This is the square estimate of ../lean/XXZ/StepElevenOddBound.lean,
    lines 230–271, retaining the exponent 2 in the bound on every nonempty
    layer. We use the same division at odd holes as in lines 31–64. -/
noncomputable section
open Polynomial

namespace XXZ.Arithmetic.Exterior.Angle
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalAnnulus (selected edge U)
open FusionPhysicalAdjacentTelescope (B)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalLayerZero (constant)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (phase Shell)
open FusionPhysicalAngularDifference (difference negative frequency)

abbrev err (q : ℂ) : ℝ :=
  FusionPhysicalLayerConstant.etaNineEleven StepElevenProduct.improved 256 q

variable {L r : ℕ} {q : ℂ} {A P K J : ℂ[X]} {xs : Layers}

theorem err_nonneg (q : ℂ) : 0 ≤ err q := Real.sqrt_nonneg _

theorem err_sq (sm : ‖q‖ ≤ 1/4294967296) : err q ^ 2 = 7722 * ‖q‖ := by
  unfold err FusionPhysicalLayerConstant.etaNineEleven
  have a : 0 ≤ 594 * StepElevenProduct.improved.k * ‖q‖ :=
    mul_nonneg (by norm_num [StepElevenProduct.improved]) (norm_nonneg _)
  rw [Real.sq_sqrt (le_max_of_le_left a),max_eq_left (by linarith)]
  norm_num [StepElevenProduct.improved]

theorem layer_square (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (r : ℕ) : ‖constant q r xs ^ 2 - 1‖ ≤ 80 * err q ^ 2 := by
  obtain ⟨thin,small⟩ := FusionPhysicalWiderBudget.tightNineEleven sm
  change 744 * err q ≤ 1 at small
  have en := err_nonneg q
  cases r with
  | zero =>
    rw [Nat.cast_zero,FusionPhysicalLayerZero.at_origin src nq (by linarith)]
    simp only [one_pow,sub_self,norm_zero]
    positivity
  | succ r =>
    let p := constant q (r+1:ℕ) xs
    have off : p ≠ 0 := FusionPhysicalMarkedGrid.nonzero src _
    have hi : ‖p‖ ≤ 17/16 := (FusionPhysicalMarkedGrid.layerNineEleven
      StepElevenProduct.improved src nq rfl thin (by change 192 * err q ≤ 1; linarith) (r+1)).2
    have near : ‖p-p⁻¹‖ ≤ 2*(6*err q)^2 := by
      have eq : p = (B q r xs).coeff 0 := by
        rw [coeff_zero_eq_eval_zero]
        simp only [p, Nat.cast_succ, constant, B, edge]
      rw [eq]
      by_cases nil : selected q (edge r) xs = []
      · rw [FusionPhysicalLayerConstant.empty nil, inv_one, sub_self, norm_zero]
        positivity
      have h : 2 ≤ H r xs := by
        have p := FusionPhysicalReciprocalRootDisk.twice_length q r xs
        have t := List.length_pos_of_ne_nil nil
        omega
      exact (FusionPhysicalLayerConstant.allNineEleven StepElevenProduct.improved
        src nq rfl thin r).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity : 0 ≤ 6*err q) (by linarith) h) (by norm_num))
    change ‖p^2-1‖ ≤ _
    rw [show p^2-1=p*(p-p⁻¹) by rw [mul_sub,mul_inv_cancel₀ off,pow_two], norm_mul]
    exact (mul_le_mul hi near (norm_nonneg _) (by norm_num)).trans (by nlinarith [sq_nonneg (err q)])


theorem square (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (r : ℕ) : ‖target q r xs ^ 2 - 1‖ ≤ 240 * err q ^ 2 := by
  let a := constant q r xs
  let b := constant q ((r:ℤ)+2) xs
  have aa : ‖a^2-1‖ ≤ 80 * err q ^ 2 := layer_square src nq sm r
  have bb : ‖b^2-1‖ ≤ 80 * err q ^ 2 := by
    simpa only [b,Nat.cast_add,Nat.cast_ofNat] using layer_square src nq sm (r+2)
  have ba : ‖b^2‖ ≤ 2 := by
    have h := norm_sub_norm_le (b^2) (1:ℂ)
    rw [norm_one] at h
    linarith [err_sq sm]
  change ‖(a*b)^2-1‖ ≤ _
  rw [show (a*b)^2-1=(a^2-1)*b^2+(b^2-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul aa ba (norm_nonneg _) (by positivity)) bb).trans_eq (by ring)

theorem square_phase {a t : ℂ} {s : ℝ} (lo : 0 ≤ s) (small : s ≤ 1/500000)
    (bound : ‖t^2-1‖ ≤ 240*s) (close : ‖a/t-1‖ ≤ 15*s) :
    ‖a^2-1‖ ≤ 330*s := by
  have nt : t ≠ 0 := by
    intro e
    rw [e] at bound
    norm_num at bound
    linarith
  have u : ‖t^2‖ ≤ 2 := by
    have h := norm_sub_norm_le (t^2) (1:ℂ)
    rw [norm_one] at h
    linarith
  have v : ‖a/t+1‖ ≤ 3 := by
    have h := norm_sub_norm_le (a/t) (1:ℂ)
    rw [norm_one] at h
    exact (norm_add_le ..).trans (by rw [norm_one]; linarith)
  rw [show a^2-1=(a/t-1)*(a/t+1)*t^2+(t^2-1) by field_simp; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul (mul_le_mul close v (norm_nonneg _) (by positivity)) u
    (norm_nonneg _) (by positivity)) bound).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem odd_residual (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (later : Active xs (r+2)) (odd : Odd (r+1)) (holes : PhysicalHoles (r+1) q A P xs (1/256) K)
    {E : ℂ → ℂ} (prior : Prior L r q A xs (1/256) J E) (ang : Angular L r q A xs J)
    {y : ℂ} (root : y ∈ K.roots) :
    Shell y ∧ ‖phase (logarithm L r q xs J) y ^ d q r xs / target q r xs - 1‖ ≤ 15 * err q ^ 2 := by
  obtain ⟨thin,small⟩ := FusionPhysicalWiderBudget.tightNineEleven sm
  change 744 * err q ≤ 1 at small
  have en := err_nonneg q
  have act := FusionPhysicalSmallerEndpoint.d_positive q r xs (by
    obtain ⟨a,ha,h⟩ := later
    exact ⟨a,ha,by omega⟩)
  cases r with
  | zero =>
    obtain ⟨_,_,all⟩ := FusionPhysicalFirstAngularIdentity.allNineEleven src nq rfl thin small holes
    obtain ⟨_,lo,hi⟩ := all y root
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    have tau : target q 0 xs = (B q 1 xs).coeff 0 := by
      change constant q 0 xs * constant q 2 xs = _
      rw [FusionPhysicalLayerZero.at_origin src nq (by linarith),one_mul,coeff_zero_eq_eval_zero]
      rfl
    have eq := FusionPhysicalFirstAngularIdentity.identityEleven src nq rfl thin prior ang act
      (y:=y) (by linarith) (by linarith)
    rw [holes.complete] at root
    have nr : (FusionPhysicalAnnulus.N 1 q A P xs).eval y = 0 :=
      isRoot_of_mem_roots (Multiset.mem_filter.mp root).1
    rw [nr,zero_div,zero_mul,FusionPhysicalFirstAngularIdentity.discrepancy,
      FusionPhysicalFirstAngularIdentity.power,sub_eq_zero] at eq
    rw [tau,←eq]
    have g := FusionPhysicalPositiveEndpoint.uniformSharp StepElevenProduct.improved
      (j:=1) src nq rfl thin small later (FusionPhysicalAngularDifference.in_closure
        (by linarith : 1/4 ≤ ‖y‖) (by linarith))
    have h := StepElevenEndpoint.loss_small en small (FusionPhysicalPreviousLayer.occupied_H later)
    simp [U] at g
    exact g.trans (h.trans (by nlinarith [sq_nonneg (err q)]))
  | succ j =>
    obtain ⟨lo,hi⟩ := FusionPhysicalInteriorHoleLocation.allNineEleven
      StepElevenProduct.improved src nq rfl thin small holes y root
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    have zero := FusionPhysicalAngularDifference.hole_fixedEleven src nq rfl thin prior act ang
      holes (y:=y) (by linarith) (by linarith) (isRoot_of_mem_roots root)
    let F := phase (logarithm L (j+1) q xs J) y
    let v := FusionPhysicalPositiveEndpoint.G L (j+2) q xs A P y
    let w := negative L j q xs A P y
    have ends := FusionPhysicalAngularDifference.endsSharp StepElevenProduct.improved
      src nq rfl thin small later (y:=y) (by linarith) (by linarith)
    simp only [U, ite_eq_right (Nat.not_even_iff_odd.mpr odd), eval_one] at ends
    have ord := FusionPhysicalPreviousLayer.occupied_H later
    have vp : ‖v-1‖ ≤ 5 * err q ^ 2 := ends.1.trans (StepElevenEndpoint.loss_small en small ord)
    have wp : ‖w-1‖ ≤ 5 * err q ^ 2 := ends.2.trans (StepElevenEndpoint.loss_small en small (by
      have ord' := FusionPhysicalEqualLayerCounts.next_order q j xs
      omega))
    have wlo : 7/8 ≤ ‖w‖ := by
      have h := norm_sub_norm_le (1:ℂ) w
      rw [norm_one,norm_sub_rev] at h
      linarith [err_sq sm]
    have wn : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have eq : v = F^(d q (j+1) xs)/target q (j+1) xs*w := by
      simpa only [difference,frequency,FusionPhysicalTerminalRelation.target_eq,sub_eq_zero,v,w,F]
        using zero
    have frac : F^(d q (j+1) xs)/target q (j+1) xs = v/w := (eq_div_iff wn).mpr eq.symm
    have tri : ‖v-w‖ ≤ ‖v-1‖+‖w-1‖ := by
      simpa only [dist_eq_norm,norm_sub_rev (1:ℂ) w] using dist_triangle v (1:ℂ) w
    rw [frac,show v/w-1=(v-w)/w by field_simp,norm_div,div_le_iff₀ (norm_pos_iff.mpr wn)]
    nlinarith only [vp,wp,tri,mul_le_mul_of_nonneg_left wlo (sq_nonneg (err q)),sq_nonneg (err q)]

end XXZ.Arithmetic.Exterior.Angle
end


/-! Fixed labels for all rows. The odd-row power is squared to obtain
    the same reference set as in FusionPhysicalEvenGridOccupation.doubled.
    We retain the factor 1+y in the error at the exceptional endpoint.
    For fixed degree this suffices for convergence to the assigned label.
    See ../lean/XXZ/{StepElevenOddBound,StepElevenEvenRowsBound,
    FusionPhysicalFrozenMovingCells}.lean. -/
noncomputable section
open Polynomial

namespace XXZ.Arithmetic.Exterior.Angle
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalAnnulus (U)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (phase Shell)
open FusionPhysicalAngularDifference (difference negative frequency)
open FusionPhysicalOddAngularZeros (unique_target power_grid)

variable {L r k : ℕ} {q : ℂ} {A P K J : ℂ[X]} {xs : Layers}

def labels (k : ℕ) : Finset ℂ := nthRootsFinset (2*k) (1:ℂ)

def radius (k : ℕ) := 1 / (16 * ((2*k:ℕ):ℝ))

def belongs (k : ℕ) (F : ℂ) (c : labels k) : Prop := ‖F - c.val‖ ≤ radius k

theorem unique_label (kp : 0 < k) {F : ℂ} {a b : labels k}
    (ha : belongs k F a) (hb : belongs k F b) : a = b := by
  have pos : 0 < 2*k := by omega
  have na := (mem_nthRootsFinset pos (1:ℂ)).mp a.property
  have nb := (mem_nthRootsFinset pos (1:ℂ)).mp b.property
  exact Subtype.ext (unique_target pos (na.trans nb.symm)
    (by rw [Complex.norm_eq_one_of_pow_eq_one nb pos.ne']; norm_num) ha hb)

theorem label_of_power (kp : 0 < k) {F : ℂ} (fb : ‖F‖ ≤ 3)
    (near : ‖F^(2*k)-1‖ ≤ 1/500) :
    ∃! c : labels k, belongs k F c := by
  have pos : 0 < 2*k := by omega
  have pr : 0 < ((2*k:ℕ):ℝ) := by exact_mod_cast pos
  obtain ⟨a,p,h⟩ := power_grid pos one_ne_zero fb (by norm_num : (1:ℝ)/500 ≤ 1/2)
    (by simpa only [div_one] using near)
  let c : labels k := ⟨a,(mem_nthRootsFinset pos _).mpr p⟩
  have hc : belongs k F c := by
    apply h.trans
    unfold radius
    rw [div_le_div_iff₀ pr (by positivity)]
    linarith
  exact ⟨c,hc,fun b hb => unique_label kp hb hc⟩

theorem labelled (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (later : Active xs (r+2)) (holes : PhysicalHoles (r+1) q A P xs (1/256) K) :
    ∃ (J : ℂ[X]) (E : ℂ → ℂ), Prior L r q A xs (1/256) J E ∧ Angular L r q A xs J ∧
      ∀ y ∈ K.roots, Shell y ∧ ∃! c : labels (d q r xs),
        belongs (d q r xs) (phase (logarithm L r q xs J) y) c := by
  obtain ⟨thin,small⟩ := FusionPhysicalWiderBudget.tightNineEleven sm
  have kp : 0 < d q r xs := FusionPhysicalSmallerEndpoint.d_positive q r xs (by
    obtain ⟨a,ha,h⟩ := later
    exact ⟨a,ha,by omega⟩)
  rcases Nat.even_or_odd (r+1) with ev | odd
  · cases r with
    | zero => exact (by decide : ¬Even 1) ev |>.elim
    | succ j =>
      obtain ⟨J,E,pr,ang,loc⟩ := FusionPhysicalEvenHeight.uniform_budgetNineEleven
        src nq sm later ev holes
      refine ⟨J,E,pr,ang,?_⟩
      intro y hy
      obtain ⟨lo,hi⟩ := FusionPhysicalInteriorHoleLocation.allNineEleven
        StepElevenProduct.improved src nq rfl thin small holes y hy
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      obtain ⟨a,h,_⟩ := loc y hy
      have pw := FusionPhysicalEvenGridOccupation.doubled kp a.property
      let c : labels (d q (j+1) xs) := ⟨a.val,(mem_nthRootsFinset (by omega) _).mpr pw⟩
      have hc : belongs _ (phase (logarithm L (j+1) q xs J) y) c := by
        apply h.trans
        unfold radius
        push_cast
        exact le_of_eq (by ring)
      exact ⟨c,hc,fun b hb => unique_label kp hb hc⟩
  · obtain ⟨J,E,pr,ang⟩ := FusionPhysicalAngularInverse.allEleven src nq rfl thin later r (by omega)
    refine ⟨J,E,pr,ang,?_⟩
    intro y hy
    obtain ⟨sh,close⟩ := odd_residual src nq sm later odd holes pr ang hy
    refine ⟨sh,label_of_power kp (FusionPhysicalPhaseDomain.bound ang.1 ⟨y,sh⟩) ?_⟩
    rw [Nat.mul_comm 2, pow_mul]
    have ep : err q ^ 2 ≤ 1/500000 := by linarith [err_sq sm]
    exact (square_phase (sq_nonneg _) ep (square src nq sm r) close).trans (by linarith)

theorem phase_error (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (later : Active xs (r+2)) {E : ℂ → ℂ} (prior : Prior L r q A xs (1/256) J E)
    {y : ℂ} (sh : Shell y) : ‖phase (logarithm L r q xs J) y-y‖ ≤ 4000000 * ‖q‖ := by
  have kp : 0 < d q r xs := FusionPhysicalSmallerEndpoint.d_positive q r xs (by
    obtain ⟨a,ha,h⟩ := later
    exact ⟨a,ha,by omega⟩)
  have row := FusionPhysicalAllRows.allEleven src nq rfl (by linarith) later r (by omega)
  have log := FusionPhysicalWidePhaseModulus.logarithm_boundEleven src nq rfl
    (by linarith) row prior kp (by linarith [FusionAngularInverse.inv_bound sh] : ‖y⁻¹‖≤256/2)
    (by linarith [sh.2] : ‖y‖≤256/2)
  have b := Complex.norm_exp_sub_one_le (log.trans (by linarith))
  unfold phase
  rw [←mul_sub_one, norm_mul]
  exact (mul_le_mul sh.2 b (norm_nonneg _) (by norm_num)).trans (by linarith [norm_nonneg q])


def cost (k : ℕ) : ℝ := (3^k+2)^2 * 5 + 990

theorem residual_bound {W t u v w : ℂ} {s : ℝ}
    (hs : 0 ≤ s) (nu : ‖u‖ ≤ 3) (nt : t ≠ 0) (bound : ‖t‖ ≤ 2)
    (pw : ‖W‖ ≤ 3^k) (close : ‖t^2-1‖ ≤ 240*s)
    (vg : ‖v-u‖ ≤ 5*s) (wg : ‖w-u‖ ≤ 5*s)
    (eq : v = W/t*w) :
    ‖u*(W^2-1)‖ ≤ cost k * s := by
  have eq' : t*v = W*w := by rw [eq,←mul_assoc,mul_div_cancel₀ _ nt]
  have id : u*(W^2-1) = (W+t)*(W*(u-w)+t*(v-u)) + u*(t^2-1) := by
    linear_combination -(W+t)*eq'
  have big : ‖W+t‖ ≤ 3^k+2 := (norm_add_le ..).trans (add_le_add pw bound)
  have low : ‖W*(u-w)+t*(v-u)‖ ≤ (3^k+2)*(5*s) := by
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,norm_sub_rev u,add_mul]
    exact add_le_add (mul_le_mul pw wg (norm_nonneg _) (by positivity))
      (mul_le_mul bound vg (norm_nonneg _) (by norm_num))
  rw [id]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul big low (norm_nonneg _) (by positivity))
    (mul_le_mul nu close (norm_nonneg _) (by norm_num))).trans
  unfold cost
  linarith

theorem power_error (src : Source L q A P xs) (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296)
    (later : Active xs (r+2)) (holes : PhysicalHoles (r+1) q A P xs (1/256) K)
    {E : ℂ → ℂ} (prior : Prior L r q A xs (1/256) J E) (ang : Angular L r q A xs J)
    {y : ℂ} (root : y ∈ K.roots) (sh : Shell y) :
    ‖(1+y)*(phase (logarithm L r q xs J) y^(2*d q r xs)-1)‖ ≤
      cost (d q r xs) * (7722 * ‖q‖) := by
  rw [←err_sq sm,Nat.mul_comm 2,pow_mul]
  have nu : ‖1+y‖ ≤ 3 := (norm_add_le ..).trans (by rw [norm_one]; linarith [sh.2])
  obtain ⟨thin,small⟩ := FusionPhysicalWiderBudget.tightNineEleven sm
  change 744 * err q ≤ 1 at small
  have en := err_nonneg q
  rcases Nat.even_or_odd (r+1) with ev | odd
  · cases r with
    | zero => exact (by decide : ¬Even 1) ev |>.elim
    | succ j =>
      have kp := FusionPhysicalSmallerEndpoint.d_positive q (j+1) xs (by
        obtain ⟨a,ha,h⟩ := later
        exact ⟨a,ha,by omega⟩)
      have bounds := FusionPhysicalMarkedGrid.target_modulusNineEleven StepElevenProduct.improved
        src nq rfl thin (by change 192 * err q ≤ 1; linarith) (j+1)
      have zero := FusionPhysicalAngularDifference.hole_fixedEleven src nq rfl thin prior kp ang
        holes (y:=y) (by linarith [sh.1]) (by linarith [sh.2]) (isRoot_of_mem_roots root)
      simp only [difference, frequency, sub_eq_zero, ←FusionPhysicalTerminalRelation.target_eq] at zero
      have ends := FusionPhysicalAngularDifference.endsSharp StepElevenProduct.improved src nq rfl thin
        small later (y:=y) (by linarith [sh.1]) (by linarith [sh.2])
      simp only [U, ite_eq_left ev, eval_add, eval_X, eval_one, add_comm y (1:ℂ)] at ends
      have ord := FusionPhysicalPreviousLayer.occupied_H later
      exact residual_bound (sq_nonneg _) nu
        (norm_pos_iff.mp ((by norm_num : (0:ℝ)<225/256).trans_le bounds.1))
        (bounds.2.trans (by norm_num)) (by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (FusionPhysicalPhaseDomain.bound ang.1 ⟨y,sh⟩) _)
        (square src nq sm (j+1))
        (ends.1.trans (StepElevenEndpoint.loss_small en small ord))
        (ends.2.trans (StepElevenEndpoint.loss_small en small (by
          have ord' := FusionPhysicalEqualLayerCounts.next_order q j xs
          omega))) zero
  · have close := (odd_residual src nq sm later odd holes prior ang root).2
    have ep := square_phase (sq_nonneg _) (by linarith [err_sq sm] : err q ^ 2 ≤ 1/500000)
      (square src nq sm r) close
    rw [norm_mul]
    apply (mul_le_mul nu ep (norm_nonneg _) (by norm_num)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold cost
    nlinarith [sq_nonneg ((3:ℝ)^d q r xs+2)]

end XXZ.Arithmetic.Exterior.Angle
end


/-! Fixed labels on actual paths. The labels take values in the doubled
    power grid, which permits a common treatment of both parities.
    At a varying endpoint, the smallness of (1+y)(F^(2d)-1) suffices:
    either y is near -1 or the power equation determines a nearby root. -/
noncomputable section
open Polynomial

namespace XXZ.Arithmetic.Exterior.Angle
open FusionPhysicalOddAngularZeros (power_grid)
open FusionPhysicalFrozenShift (height height_iff)
open FusionPhysicalContinuousGrid (degree)
open FusionPhysicalSmallerEndpoint (d)
open FusionAngularInverse (Shell)
open FusionPhysicalHoleCoincidence (PhysicalHoles)

theorem near_labels {k : ℕ} (kp : 0 < k) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q y F : ℂ), ‖q‖ < δ → ‖F‖ ≤ 3 →
    ‖F-y‖ ≤ 4000000*‖q‖ → ‖(1+y)*(F^(2*k)-1)‖ ≤ cost k * (7722*‖q‖) →
    ∀ c : labels k, belongs k F c → ‖y-c.val‖ ≤ ε/2 := by
  let a := min (ε/4) (radius k / 2)
  let b := min (1/2) (a/9)
  have rp : 0 < radius k := by unfold radius; positivity
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  have cp : 0 < cost k := by unfold cost; positivity
  have ae : a ≤ ε/4 := min_le_left ..
  have ar : a ≤ radius k / 2 := min_le_right ..
  refine ⟨min (a/4000000) (a*b/(cost k*7722)),by positivity,?_⟩
  intro q y F hq fb dist power c hc
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hq
  have close : ‖F-y‖ ≤ a := by linarith
  have pos : 0 < 2*k := by omega
  by_cases nz : ‖1+y‖ ≤ a
  · let z : labels k := ⟨-1,(mem_nthRootsFinset pos (1:ℂ)).mpr (by rw [pow_mul];norm_num)⟩
    have wz : ‖y-z.val‖ ≤ a := by
      change ‖y-(-1)‖ ≤ a
      rwa [sub_neg_eq_add,add_comm]
    have hz : belongs k F z := by
      unfold belongs
      exact (norm_sub_le_norm_sub_add_norm_sub F y z.val).trans (by linarith)
    rw [unique_label kp hc hz]
    linarith
  · have near : ‖F^(2*k)-1‖ ≤ b := by
      rw [norm_mul] at power
      rw [lt_div_iff₀ (by positivity)] at hq₂
      have m := mul_le_mul_of_nonneg_right (le_of_not_ge nz) bp.le
      apply le_of_mul_le_mul_left _ (ap.trans (lt_of_not_ge nz))
      linarith
    obtain ⟨w,hw,h⟩ := power_grid pos one_ne_zero fb
      (show b ≤ 1/2 from min_le_left ..) (by simpa only [div_one] using near)
    let z : labels k := ⟨w,(mem_nthRootsFinset pos _).mpr hw⟩
    have hz : ‖F-z.val‖ ≤ a := by
      apply h.trans
      have hu : 1 ≤ ((2*k:ℕ):ℝ) := by exact_mod_cast pos
      apply (div_le_self (by positivity) hu).trans
      linarith [show b ≤ a/9 from min_le_right ..]
    have hf : belongs k F z := hz.trans (by linarith)
    rw [unique_label kp hc hf]
    rw [norm_sub_rev] at close
    exact (norm_sub_le_norm_sub_add_norm_sub y F z.val).trans (by linarith)

variable {n r : ℕ} {f : Fin (2*n) → ℤ}

theorem degree_eq (q : ℂ) (r : ℕ) (f : Fin (2*n) → ℤ) (v : Fin (2*n) → ℂ) :
    d q r (Window.layers f v) = degree r (List.ofFn f) := by
  rw [←FusionPhysicalReciprocalRatio.exponent, FusionPhysicalGridOccupation.order_eq]
  simp only [Window.layers,List.map_ofFn,Function.comp_def]
  rfl

theorem later (v : Fin (2*n) → ℂ) (h : 0 < height f (r+1)) :
    FusionPhysicalRowInduction.Active (Window.layers f v) (r+2) := by
  obtain ⟨i,hi⟩ := (height_iff _).mp h
  exact ⟨(f i,v i),List.mem_ofFn.mpr ⟨i,rfl⟩,by dsimp; omega⟩

theorem degree_pos (h : 0 < height f (r+1)) :
    0 < degree r (List.ofFn f) := by
  rw [←degree_eq 1 r f (fun _ => 1)]
  apply FusionPhysicalSmallerEndpoint.d_positive
  obtain ⟨a,ha,h⟩ := later (fun _ => 1) h
  exact ⟨a,ha,by omega⟩

theorem holes {q : ℂ} {A P : ℂ[X]} {v : Fin (2*n) → ℂ}
    (src : FusionPhysicalRowInduction.Source (2*n) q A P (Window.layers f v))
    (nq : q ≠ 0) (sm : ‖q‖ ≤ 1/4294967296) (hr : 0 < height f (r+1)) :
    PhysicalHoles (r+1) q A P (Window.layers f v) (1/256)
      (Window.block (numerator n q A P r)) := by
  have row := Window.physical_rows src nq sm hr (r+1) le_rfl
  obtain ⟨J,h⟩ := FusionPhysicalHoleCoincidence.of_row src nq (by linarith) row
  have nz : FusionPhysicalAnnulus.N (r+1) q A P (Window.layers f v) ≠ 0 := by
    obtain ⟨D,K,m,_,_,_,fac,_,_,unit,_⟩ := FusionWronskianNormalized.normalized row
    rw [fac]
    refine mul_ne_zero m.ne_zero ?_
    intro zero
    apply (unit 1 (by norm_num [FusionWronskianNormalized.Band])).1
    simp [zero]
  have eq : Window.block (numerator n q A P r) = J := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Window.block_monic _),
        (IsAlgClosed.splits _).eq_prod_roots_of_monic h.monic,
        Window.block_eq src nq sm nz, h.complete]
    norm_num
  exact eq.symm ▸ h

open Window Complex

set_option maxHeartbeats 1200000 in
theorem angular (n : ℕ) : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), 0 < height f (r+1) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (s : Path n f Y) (a : ℝ) (x y : Y), s.At a x → s.At a y → 0 < a →
      ‖exp (-(a:ℂ))‖ ≤ 1/2^200 → ‖exp (-(a:ℂ))‖ < δ →
    ∃ (I : Type) (_ : Finite I) (C : I → Y → ℂ → Prop) (u : I → ℂ),
      (∀ i, IsClosed {p : {p : Y × ℂ | (s.K r p.1).IsRoot p.2} | C i p.val.1 p.val.2}) ∧
      (∀ t z, (s.K r t).IsRoot z → ∃! i, C i t z) ∧
      (∀ i z, (s.K r x).IsRoot z → C i x z → ‖z-u i‖ ≤ ε/2) ∧
      (∀ i z, (s.K r y).IsRoot z → C i y z → ‖z-u i‖ ≤ ε/2) := by
  intro f r hr ε he
  classical
  let k := degree r (List.ofFn f)
  have kp : 0 < k := degree_pos hr
  obtain ⟨δ,hδ,close⟩ := near_labels kp he
  refine ⟨δ,hδ,?_⟩
  intro Y _ _ _ _ s a x y hx hy _ _ hq
  let q (t : Y) := exp (-s.η t)
  choose v roots bounds using s.shell
  let xs (t : Y) := Window.layers f (v t)
  have nq (t : Y) : q t ≠ 0 := exp_ne_zero _
  have sm (t : Y) : ‖q t‖ ≤ 1/4294967296 := s.small t
  have src (t : Y) : FusionPhysicalRowInduction.Source (2*n) (q t) (s.A t) (s.B t) (xs t) :=
    Window.source (s.eq t) (roots t) (bounds t)
  have act (t : Y) : FusionPhysicalRowInduction.Active (xs t) (r+2) := later (v t) hr
  have hs (t : Y) : PhysicalHoles (r+1) (q t) (s.A t) (s.B t) (xs t) (1/256) (s.K r t) :=
    holes (src t) (nq t) (sm t) hr
  have lab (t : Y) := labelled (src t) (nq t) (sm t) (act t) (hs t)
  choose J E pr ang row using lab
  let F (t : Y) := FusionPhysicalGridOccupation.coordinate (2*n) r (q t) (xs t) (J t)
  have de (t : Y) : d (q t) r (xs t) = k := degree_eq _ _ _ _
  have deg (t : Y) : 0 < d (q t) r (xs t) := by rw [de]; exact kp
  have ord (t : Y) : (xs t).map Prod.fst = List.ofFn f := by
    simp [xs, Window.layers, List.map_ofFn, Function.comp_def]
  have cq : Continuous q := continuous_exp.comp s.ce.neg
  have cF : ContinuousOn (fun p : Y × ℂ => F p.1 p.2) {p | Shell p.2} :=
    FusionPhysicalAngularContinuation.phase_continuous x src ord cq nq
      (fun t => (sm t).trans (by norm_num)) s.ca ang (deg x)
  have mem (t : Y) (z : ℂ) (h : (s.K r t).IsRoot z) :
      z ∈ (s.K r t).roots := (mem_roots (hs t).monic.ne_zero).mpr h
  let Z := {p : Y × ℂ // (s.K r p.1).IsRoot p.2}
  have cont : Continuous (fun p : Z => F p.val.1 p.val.2) :=
    cF.comp_continuous continuous_subtype_val
      (fun p => (row p.val.1 p.val.2 (mem _ _ p.property)).1)
  have endpt (t : Y) (ht : s.At a t) (c : labels k) (z : ℂ)
      (h : (s.K r t).IsRoot z) (hc : belongs k (F t z) c) : ‖z-c.val‖ ≤ ε/2 := by
    have hz := mem t z h
    have sh := (row t z hz).1
    have size : ‖q t‖ < δ := by unfold q; rw [ht.1]; exact hq
    have e := power_error (src t) (nq t) (sm t) (act t) (hs t) (pr t) (ang t) hz sh
    rw [de] at e
    exact close (q t) z (F t z) size (FusionPhysicalPhaseDomain.bound (ang t).1 ⟨z,sh⟩)
      (phase_error (src t) (nq t) (sm t) (act t) (pr t) sh) e c hc
  refine ⟨↥(labels k), inferInstance, fun c t z => belongs k (F t z) c, Subtype.val,
    ?_,?_, endpt x hx, endpt y hy⟩
  · intro c
    exact isClosed_le (cont.sub continuous_const).norm continuous_const
  · intro t z hz
    have h := (row t z (mem _ _ hz)).2
    rw [de] at h
    exact h

end XXZ.Arithmetic.Exterior.Angle
end


/-! The non-real cells in FusionPhysicalOrdinaryHalfPlane:11–79.
    For a polynomial family, propagate their union by the same
    compact descent used in Moving.pair. No choice of an ordering of
    the roots that is continuous along the family is needed. -/

noncomputable section
open Complex Polynomial
open scoped ComplexConjugate
namespace XXZ.FusionPhysicalOrdinaryHalfPlane
open FusionAngularInverse (SmallLog phase Shell)
open FusionPhysicalEvenGridOccupation (centers)

private theorem norm_to_real (z:ℂ) : ‖(z.re:ℂ)-z‖=|z.im| := by
  rw [show (z.re:ℂ)-z= -(z.im*I) by linear_combination Complex.re_add_im z]
  simp

private theorem gap {k:ℕ} (kp:0<k) {w:ℂ} (pw:w^k=1) (p:w≠1) (m:w≠ -1) :
    1/(16*(k:ℝ))< |w.im| := by
  have nw:=Complex.norm_eq_one_of_pow_eq_one pw kp.ne'
  by_contra! small
  have c:conj w=w:=by
    apply FusionPhysicalOddAngularZeros.unique_target kp (F:=(w.re:ℂ))
    · rw [←map_pow,pw,map_one]
    · rw [nw];norm_num
    · simpa only [←conj_re w,norm_to_real,conj_im,abs_neg] using small
    · rwa [norm_to_real]
  have im:w.im=0:=by have a:=congrArg Complex.im c;simp at a;linarith
  have sq:=Complex.sq_norm w
  rw [nw,Complex.normSq_apply,im] at sq
  have x:w.re=1 ∨ w.re= -1:=by
    have root:(w.re-1)*(w.re+1)=0:=by nlinarith [sq]
    rcases mul_eq_zero.mp root with e|e <;> first | left;linarith | right;linarith
  rcases x with a|a
  · exact p (Complex.ext (by simpa using a) (by simpa using im))
  · exact m (Complex.ext (by simpa using a) (by simpa using im))

private theorem pole (w:ℂ) (nw:‖w‖=1) :
    ∃ e:ℂ,(e=1 ∨ e= -1) ∧ ‖w-e‖≤2*|w.im| := by
  have sq:=Complex.sq_norm w
  rw [nw,Complex.normSq_apply] at sq
  have up:=Complex.abs_re_le_norm w
  rw [nw,abs_le] at up
  by_cases pos:0≤w.re
  · refine ⟨1,Or.inl rfl,?_⟩
    have d:=Complex.sq_norm (w-1)
    simp only [Complex.normSq_apply,sub_re,one_re,sub_im,one_im,sub_zero] at d
    nlinarith [sq_abs w.im,abs_nonneg w.im,norm_nonneg (w-1),mul_nonneg pos (sub_nonneg.mpr up.2)]
  · refine ⟨-1,Or.inr rfl,?_⟩
    have d:=Complex.sq_norm (w-(-1))
    simp only [Complex.normSq_apply,sub_re,neg_re,one_re,sub_im,neg_im,one_im,neg_zero,sub_zero] at d
    nlinarith [sq_abs w.im,abs_nonneg w.im,norm_nonneg (w-(-1)),mul_nonneg (neg_nonneg.mpr (le_of_not_ge pos)) (by linarith [up.1] : 0≤1+w.re)]

/-- An ordinary occupied cell stays entirely in the same open half plane
even when its angular distance to a real endpoint tends to zero with k. -/
theorem sign {k:ℕ} (kp:0<k) {w a:ℂ} (pw:w^k=1) (p:w≠1) (m:w≠ -1)
    {g:ℂ→ℂ} (sm:SmallLog g) (sa:Shell a) (near:‖phase g a-w‖≤1/(32*(k:ℝ))) :
    ‖a-w‖< |w.im| ∧ 0<a.im*w.im := by
  have ig:=gap kp pw p m
  have kp':0<(k:ℝ):=by exact_mod_cast kp
  have delta:1/(32*(k:ℝ))< |w.im|/2:=by
    rw [show 1/(32*(k:ℝ))=(1/(16*(k:ℝ)))/2 by ring]
    linarith
  obtain ⟨e,es,ew⟩:=pole w (Complex.norm_eq_one_of_pow_eq_one pw kp.ne')
  have se:Shell e := by rcases es with rfl|rfl <;> norm_num [Shell]
  have fe:phase g e=e := by rcases es with rfl|rfl <;> simp [phase]
  have shift:=FusionAngularInverse.chord sm sa se
  rw [fe,sub_self,sub_zero] at shift
  have aw:‖a-w‖≤‖phase g a-a‖+‖phase g a-w‖:=by
    simpa only [dist_eq_norm,norm_sub_rev a (phase g a)] using dist_triangle a (phase g a) w
  have ae:‖a-e‖≤‖a-w‖+‖w-e‖:=by simpa only [dist_eq_norm] using dist_triangle a w e
  have close:‖a-w‖< |w.im|:=by
    linarith only [aw,near.trans_lt delta,shift,ae,ew,abs_nonneg w.im]
  refine ⟨close,?_⟩
  have im':=Complex.abs_im_le_norm (a-w)
  rw [sub_im] at im'
  have both:=abs_lt.mp (im'.trans_lt close)
  by_cases pos:0≤w.im
  · rw [abs_of_nonneg pos] at both
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_neg (lt_of_not_ge pos)] at both
    exact mul_pos_of_neg_of_neg (by linarith) (lt_of_not_ge pos)

end XXZ.FusionPhysicalOrdinaryHalfPlane

open Set

namespace XXZ.Arithmetic.Exterior.Angle

open FusionPhysicalEvenGridOccupation (centers doubled)
open FusionPhysicalOrdinaryHalfPlane (sign)
open FusionAngularInverse (Shell phase SmallLog)
open FusionPhysicalContinuousGrid (degree)
open FusionPhysicalFrozenShift (height)
open FusionPhysicalSmallerEndpoint (d)
open Window

private theorem propagate {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [PreconnectedSpace Y] {k : ℕ} (K : Y → ℂ[X])
    (mon : ∀ t, (K t).Monic) (deg : ∀ t, (K t).natDegree = k)
    (cc : ∀ i, Continuous fun t => (K t).coeff i)
    {I : Type} [Finite I] (C : I → Y → ℂ → Prop)
    (closed : ∀ i, IsClosed {p : {p : Y × ℂ | (K p.1).IsRoot p.2} | C i p.val.1 p.val.2})
    (unique : ∀ t z, (K t).IsRoot z → ∃! i, C i t z)
    (good : I → Prop) (x : Y)
    (base : ∀ z, (K x).IsRoot z → ∀ i, C i x z → good i) :
    ∀ t z, (K t).IsRoot z → ∀ i, C i t z → good i := by
  classical
  let G := {p : Y × ℂ | (K p.1).IsRoot p.2}
  let B := {p : G | ∀ i, C i p.val.1 p.val.2 → good i}
  have cl : IsClopen B := by
    let cell (i : I) := {p : G | C i p.val.1 p.val.2}
    have bg : B = ⋃ i : {i // good i}, cell i.val := by
      ext p
      obtain ⟨s,hs,only⟩ := unique p.val.1 p.val.2 p.property
      simp only [B,cell,mem_ofPred_eq,mem_iUnion]
      constructor
      · intro h
        exact ⟨⟨s,h s hs⟩,hs⟩
      · rintro ⟨⟨i,hi⟩,hc⟩ j hj
        exact ((only _ hc).trans (only _ hj).symm) ▸ hi
    have ng : Bᶜ = ⋃ i : {i // ¬good i}, cell i.val := by
      ext p
      simp only [B,cell,mem_ofPred_eq,mem_compl_iff,mem_iUnion]
      constructor
      · intro h
        push Not at h
        obtain ⟨i,hi,hb⟩ := h
        exact ⟨⟨i,hb⟩,hi⟩
      · rintro ⟨⟨i,hi⟩,hc⟩ g
        exact hi (g i hc)
    constructor
    · rw [bg]
      exact isClosed_iUnion_of_finite fun i => closed i.val
    · rw [←isClosed_compl_iff,ng]
      exact isClosed_iUnion_of_finite fun i => closed i.val
  let S := {t | ∀ z, (K t).IsRoot z → ∀ i, C i t z → good i}
  have all : IsClopen S := by
    apply (continuous_boolIndicator_iff_isClopen S).mp
    apply descend K mon deg cc
    let T := {p : Y × (Fin k → ℂ) | K p.1 = ∏ j, (X-Polynomial.C (p.2 j))}
    have rt (p : T) (j : Fin k) : (K p.val.1).IsRoot (p.val.2 j) := by
      rw [p.property,IsRoot.def,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    let pick (j : Fin k) (p : T) : G := ⟨(p.val.1,p.val.2 j),rt p j⟩
    have pc (j : Fin k) : Continuous (pick j) := by
      apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
    change ContinuousOn (Prod.fst ⁻¹' S).boolIndicator T
    rw [continuousOn_boolIndicator_iff_isClopen]
    change IsClopen {p : T | p.val.1 ∈ S}
    have e : {p : T | p.val.1 ∈ S} = ⋂ j, pick j ⁻¹' B := by
      ext p
      simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
      constructor
      · intro h j
        exact h _ (rt p j)
      · intro h z hz
        have roots := (mem_roots (mon p.val.1).ne_zero).mpr hz
        rw [p.property,roots_tuple] at roots
        obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp roots
        exact h j
    rw [e]
    exact isClopen_iInter_of_finite fun j => cl.preimage (pc j)
  exact fun t => (all.eq_univ ⟨x,base⟩).ge (mem_univ t)

variable {n r : ℕ} {f : Fin (2*n) → ℤ}

private theorem positive_cells (hr : 0 < height f (r+1)) :
    0 < gap (cells f r) := by
  have hp : 0 < cells f r := by unfold cells; omega
  unfold gap
  positivity

def ordinaryCells {Y : Type} [TopologicalSpace Y] (s : Path n f Y) (r : ℕ) :=
  (∀ t, (s.H r t).Monic) ∧ ∀ t, ∀ z ∈ (s.H r t).roots, z.im ≠ 0

set_option maxHeartbeats 1400000 in
theorem ordinary (ev : Even (r+1)) (hr : 0 < height f (r+1)) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (s : Path n f Y) (a : ℝ) (x : Y), s.At a x →
      ‖exp (-(a:ℂ))‖ < δ → Clear (cells f r) (s.row r x) → ordinaryCells s r := by
  classical
  let k := degree r (List.ofFn f)
  have kp : 0 < k := degree_pos hr
  obtain ⟨δ,hδ,close⟩ := near_labels kp (positive_cells hr)
  refine ⟨δ,hδ,?_⟩
  intro V _ _ _ _ s a x hx hq clear
  let q (t : V) := exp (-s.η t)
  choose v roots bounds using s.shell
  let xs (t : V) := Window.layers f (v t)
  have nq (t : V) : q t ≠ 0 := exp_ne_zero _
  have sm (t : V) : ‖q t‖ ≤ 1/4294967296 := s.small t
  have src (t : V) : FusionPhysicalRowInduction.Source (2*n) (q t) (s.A t) (s.B t) (xs t) :=
    Window.source (s.eq t) (roots t) (bounds t)
  have act (t : V) : FusionPhysicalRowInduction.Active (xs t) (r+2) := later (v t) hr
  have hs (t : V) : FusionPhysicalHoleCoincidence.PhysicalHoles
      (r+1) (q t) (s.A t) (s.B t) (xs t) (1/256) (s.K r t) :=
    holes (src t) (nq t) (sm t) hr
  have fac (t : V) : s.K r t = (X-C 1)*s.H r t :=
    (mul_divByMonic_eq_iff_isRoot.mpr (hs t).positive_endpoint).symm
  obtain ⟨deg,_,cc⟩ := family s r hr
  have mon (t) : (s.H r t).Monic := (monic_X_sub_C (1:ℂ)).of_mul_monic_left
    (by rw [←fac];exact (hs t).monic)
  have dh (t) : (s.H r t).natDegree = 2*height f (r+1) := by
    have z := deg t
    rw [fac,natDegree_mul (X_sub_C_ne_zero _) (mon t).ne_zero,natDegree_X_sub_C,
      countHoles,ite_eq_left ev] at z
    omega
  have mem (t : V) (z : ℂ) (h : (s.H r t).IsRoot z) : z ∈ (s.K r t).roots := by
    apply (mem_roots (hs t).monic.ne_zero).mpr
    rw [fac,IsRoot.def,eval_mul,h,mul_zero]
  have sh (t : V) (z : ℂ) (h : (s.H r t).IsRoot z) : Shell z := by
    obtain ⟨thin,small⟩ := FusionPhysicalWiderBudget.tightNineEleven (sm t)
    cases r with
    | zero => exact ((by decide : ¬Even 1) ev).elim
    | succ j =>
      obtain ⟨lo,hi⟩ := FusionPhysicalInteriorHoleLocation.allNineEleven
        StepElevenProduct.improved (src t) (nq t) rfl thin small (hs t) z (mem t z h)
      exact ⟨by linarith,by linarith⟩
  have lab (t : V) : ∃ (J : ℂ[X]) (E : ℂ → ℂ),
      FusionPhysicalPriorRow.Prior (2*n) r (q t) (s.A t) (xs t) (1/256) J E ∧
      FusionPhysicalAngularInverse.Angular (2*n) r (q t) (s.A t) (xs t) J ∧
      ∀ z ∈ (s.K r t).roots, ∃! c : centers k,
        ‖phase (FusionPhysicalAngularInverse.logarithm (2*n) r (q t) (xs t) J) z-c.val‖
          ≤ 1/(32*(k:ℝ)) := by
    have de : d (q t) r (xs t) = k := degree_eq _ _ _ _
    rw [←de]
    cases r with
    | zero => exact ((by decide : ¬Even 1) ev).elim
    | succ j =>
      exact FusionPhysicalEvenHeight.uniform_budgetNineEleven (src t) (nq t) (sm t)
        (act t) ev (hs t)
  choose J E pr ang row using lab
  let F (t : V) := FusionPhysicalGridOccupation.coordinate (2*n) r (q t) (xs t) (J t)
  have ord (t : V) : (xs t).map Prod.fst = List.ofFn f := by
    simp [xs, Window.layers, List.map_ofFn, Function.comp_def]
  have cq : Continuous q := continuous_exp.comp s.ce.neg
  have cF : ContinuousOn (fun p : V × ℂ => F p.1 p.2) {p | Shell p.2} :=
    FusionPhysicalAngularContinuation.phase_continuous x src ord cq nq
      (fun t => (sm t).trans (by norm_num)) s.ca ang (by rw [degree_eq];exact kp)
  let Z := {p : V × ℂ // (s.H r p.1).IsRoot p.2}
  have cont : Continuous (fun p : Z => F p.val.1 p.val.2) :=
    cF.comp_continuous continuous_subtype_val (fun p => sh _ _ p.property)
  let C' (i : centers k) (t : V) (z : ℂ) := ‖F t z-i.val‖ ≤ 1/(32*(k:ℝ))
  have good : ∀ t z, (s.H r t).IsRoot z → ∀ i, C' i t z → i.val ≠ 1 ∧ i.val ≠ -1 := by
    apply propagate (s.H r) mon dh (continuous_ordinary fac cc) C'
      (fun i => isClosed_le (cont.sub continuous_const).norm continuous_const)
      (fun t z h => row t z (mem t z h)) (fun i => i.val ≠ 1 ∧ i.val ≠ -1) x
    intro z hz i hi
    have pos : 0 < 2*k := by omega
    let c : labels k := ⟨i.val,(mem_nthRootsFinset pos _).mpr (doubled kp i.property)⟩
    have hit : belongs k (F x z) c := by
      refine hi.trans ?_
      unfold radius
      push_cast
      exact le_of_eq (by ring)
    have hz' := mem x z hz
    have st := sh x z hz
    have size : ‖q x‖ < δ := by unfold q;rw [hx.1];exact hq
    have e := power_error (src x) (nq x) (sm x) (act x) (hs x) (pr x) (ang x) hz' st
    rw [show d (q x) r (xs x) = k from degree_eq _ _ _ _] at e
    have bound : ‖z-i.val‖ ≤ gap (cells f r)/2 :=
      close (q x) z (F x z) size (FusionPhysicalPhaseDomain.bound (ang x).1 ⟨z,st⟩)
        (phase_error (src x) (nq x) (sm x) (act x) (pr x) st) e c hit
    have dv : (X-C 1)*(X-C z) ∣ s.row r x := by
      apply dvd_trans (mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hz))
      rw [←fac]; exact block_dvd _
    have le := bound.trans (half_le_self (positive_cells hr).le)
    constructor
    · intro p
      rw [p] at le
      exact clear z dv (Or.inl (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))
    · intro m
      rw [m] at le
      exact clear z dv (Or.inr (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))
  refine ⟨mon,?_⟩
  intro t z hz im
  have root := (mem_roots (mon t).ne_zero).mp hz
  obtain ⟨i,hi,_⟩ := row t z (mem t z root)
  obtain ⟨p,m⟩ := good t z root i hi
  have pow : i.val^k=1 :=
    (mem_nthRootsFinset kp _).mp ((Finset.mem_insert.mp i.property).resolve_left m)
  have pos := (sign kp pow p m (ang t).1 (sh t z root) hi).2
  rw [im,zero_mul] at pos
  exact lt_irrefl _ pos

end XXZ.Arithmetic.Exterior.Angle
end
