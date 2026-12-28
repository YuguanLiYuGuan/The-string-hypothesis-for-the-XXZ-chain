import XXZ.PhaseThreeChartRaw
import XXZ.PhaseThreeChartSample

/-! Step 61 §5.2. The analytic map for nonzero δ returns precisely
the original equations at all the nodes. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m k r d : ℕ} {η : ℂ}

def recoverAt (w : Normal n m k r) (d : ℕ) (η : ℂ) (x : Param n m k r) :=
  coord (n-r*m) (n+r*m) (Auxiliary.scalar x.2.1) (qMove w d (δ m η) x)
    (C ((δ m η)⁻¹) * tMove w d η (δ m η) x)

theorem delta_ne (hm : 0 < m) (hη : 0 < η.re) : δ m η ≠ 0 :=
  div_ne_zero (sinh_right (v:=m*η) (by simp; positivity)) (sinh_right hη)

set_option maxHeartbeats 500000 in
private theorem unscale_second (hm : 0 < m) (hη : 0 < η.re) (hrr : r*m ≤ n)
    (Q T : ℂ[X]) (a : ℂ) (ht : T.natDegree ≤ n+r*m) (ht' : T.coeff (n-r*m) = 0)
    (ht'' : 0 < r → T.coeff (n+r*m) = (-1:ℂ)^d * (factor m d r η)⁻¹) :
    C (δ m η) * Nearby.secondAt η (coord (n-r*m) (n+r*m) a Q (C ((δ m η)⁻¹) * T)) = T := by
  have hd := delta_ne hm hη
  rw [Nearby.recover_second (p:=n-r*m) (b:=n+r*m) (by omega) hη Q (C ((δ m η)⁻¹) * T) a ((natDegree_C_mul_le _ _).trans ht)
    (by rw [coeff_C_mul,ht',mul_zero]) ?_,←mul_assoc,←map_mul,mul_inv_cancel₀ hd,map_one,one_mul]
  intro h
  have h₀ : 0 < r := Nat.pos_of_ne_zero (by rintro rfl;simp at h)
  have h₁ := factor_mul m d r η
  have h₂ := delta_ne (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two h₀) hm) hη
  have h₃ : factor m d r η ≠ 0 :=
    left_ne_zero_of_mul (h₁.trans_ne (mul_ne_zero (pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))) h₂))
  rw [show n+r*m-(n-r*m)=2*r*m by rw [Nat.mul_assoc];omega,
    coeff_C_mul,ht'' h₀,show δ (2*r*m) η * ((δ m η)⁻¹ * ((-1:ℂ)^d * (factor m d r η)⁻¹)) =
    ((-1:ℂ)^d * δ (2*r*m) η)/(factor m d r η * δ m η) by rw [div_eq_mul_inv,mul_inv]; ring,←h₁,
    div_self (mul_ne_zero h₃ hd)]

set_option maxHeartbeats 1100000 in
theorem decoded (hm : 0 < m) (hη : 0 < η.re) (hk : k*m ≤ n) (hr : r ≤ k)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r) :
    Auxiliary.scalar (recoverAt w d η x) = Auxiliary.scalar x.2.1 ∧
    first (recoverAt w d η x) = qMove w d (δ m η) x ∧
    C (δ m η) * Nearby.secondAt η (recoverAt w d η x) = tMove w d η (δ m η) x := by
  obtain ⟨hq,hq'⟩ := qdata_move hm hk hr x w d (δ m η)
  obtain ⟨ht,ht',ht''⟩ := tdata_move hm hk hr w d η (δ m η) x
  have hrr := (Nat.mul_le_mul_right m hr).trans hk
  have hp (h : n-r*m=n+r*m) : r=0 :=
    (Nat.mul_eq_zero.mp (show r*m=0 by omega)).resolve_right hm.ne'
  unfold recoverAt
  refine ⟨coord_scalar (p:=n-r*m) (b:=n+r*m) (a:=Auxiliary.scalar x.2.1) (by omega) _ _ (fun h => scalar_one _ (hp h)),coord_first hq hq' _ _ _,?_⟩
  exact unscale_second (d:=d) hm hη hrr (qMove w d (δ m η) x) (tMove w d η (δ m η) x) (Auxiliary.scalar x.2.1) ht ht' ht''

theorem scale_W (hη : sinh η ≠ 0) (t : ℂ) (V Q : ℂ[X]) :
    W η (C t * V) Q = C t * W η V Q := by
  apply positive_ext
  intro u hu
  have hs : s (u+η/2)-s (u-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  rw [eval_mul,eval_C,mul_left_comm _ t,W_eval,W_eval]
  simp only [eval_mul,eval_C]
  ring

set_option maxHeartbeats 1000000 in
theorem output_full (hm : 0 < m) (hη : 0 < η.re) (hk : k*m ≤ n) (hr : r ≤ k)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r) :
    output w d (η,x) = sample n
      (full (prodK (cosh η)) (diffK (cosh η)) (recoverAt w d η x)) := by
  obtain ⟨ha,hq,ht⟩ := decoded hm hη hk hr w d x
  have hn := (qdata_move hm hk hr x w d (δ m η)).2
  have hs := sinh_right hη
  have hB := (Nearby.first_monic x.2.1).2.trans_lt
    (show k-r < k+r+1 by omega)
  have hV : (v0 d η x).natDegree < k+r+1 := Nat.lt_succ_of_le (moveV_bound _ _ _ _ _ _)
  funext i
  rw [Nearby.full_eq (by omega) hs,ha,hq]
  apply mul_left_cancel₀ (delta_ne hm hη)
  have hh := normEval_scaled hs (node_pos i) hB hV
    (rfl : qMove w d (δ m η) x =
      monic x.1 * (first x.2.1).comp (orbitLambda m d) + C (δ m η)*leftMap w x.2.2)
    (rfl : tMove w d η (δ m η) x =
      monic x.1 * (v0 d η x).comp (orbitLambda m d) + C (δ m η)*rightMap w x.2.2)
    (Auxiliary.scalar x.2.1)
  rw [←ht,scale_W hs,eval_mul,eval_C] at hh
  dsimp only [sample,output]
  rw [hh,eval_add,eval_mul,eval_C,
    Limit.prod_eval (argSum_eval (node i) η) (argProd_eval (node i) η) _ hn]
  unfold pair Nearby.secondAt
  ring

theorem output_iff (hm : 0 < m) (hη : 0 < η.re) (hk : k*m ≤ n) (hr : r ≤ k)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r) (y : Limit.Point n) :
    output w d (η,x) = target y ↔
    ∀ i, MvPolynomial.eval (recoverAt w d η x) (atSite (cosh η) n (r*m) i) =
      Limit.segment n n (r*m) y i := by
  rw [output_full hm hη hk hr,sample_iff hη ((Nat.mul_le_mul_right m hr).trans hk)]

end XXZ.Step61.Chart

