import XXZ.Paper93BCentreEstimate
import XXZ.PhaseFourDetFixedLog
import XXZ.PhaseFourDetOrbitSize

/-!
# The value of the centre polynomial at zero

Step 93B §8.5. Apply the actual group equation at y = −1. The two
arguments coincide there and have modulus at most one. The existing
polynomial root bound on R then controls the logarithm of f(0).
-/
noncomputable section
open Finset Polynomial Lagrange Real
open XXZ.Step60.Fusion (orbitEll angle angle_re)
open XXZ.Step61.Limit (Point prod_eval)
open XXZ.Step61.Site.Node.Fine (base)
open XXZ.Step61.Auxiliary (centerPolynomial)
open XXZ.Step65.Orbits.Rational (Shape)
open XXZ.Step65.Orbits.Nodes (Frame lower lower_coeff)
open XXZ.Step37.FcWronskian (argSum argProd)

namespace XXZ.Paper93B.Centre

private def endpoint (s : Shape) : ℂ := -(Complex.cosh s.η + 1) / 2

private theorem endpoint_size (s : Shape) : ‖endpoint s‖ ≤ 1 := by
  have h := (XXZ.Step65.Orbits.Annulus.imaginary_hyp (angle_re s.d s.m)).2
  change ‖Complex.cosh s.η‖ ≤ 1 at h
  rw [endpoint, norm_div, norm_neg, Complex.norm_ofNat]
  have ha := norm_add_le (Complex.cosh s.η) (1:ℂ)
  rw [norm_one] at ha
  linarith

/-- The sign from the power 2n is positive and the Wronskian term vanishes. -/
theorem group_origin (s : Shape) {x : Point s.n} (hx : s.Φ x = 0) :
    (s.P x).eval (-1) * (s.F x).eval 0 = 1 := by
  have ht := s.full_site x
  have hl : lower (s.Φ x) + X^(2*s.n) = X^(2*s.n) := by
    rw [hx]
    ext j
    simp [lower_coeff]
  rw [hl] at ht
  have he := congrArg (Polynomial.eval (-1:ℂ)) ht.symm
  have hL : s.L.eval (-1) = 0 := by simp [Shape.L, orbitEll]
  rw [eval_add, XXZ.Step61.Chart.w_end, add_zero, eval_mul, eval_comp, hL,
    eval_pow, eval_X, pow_mul, neg_one_sq, one_pow] at he
  exact he

private theorem endpoint_value (s : Shape) (x : Point s.n) :
    (s.P x).eval (-1) = (s.R x).eval (endpoint s) ^ 2 := by
  have h₁ : (argSum (Complex.cosh s.η)).eval (-1) = endpoint s + endpoint s := by
    simp only [argSum, eval_add, eval_mul, eval_C, eval_X, endpoint]
    ring
  have h₂ : (argProd (Complex.cosh s.η)).eval (-1) = endpoint s * endpoint s := by
    simp only [argProd, eval_pow, eval_sub, eval_X, eval_C, endpoint]
    ring
  rw [pow_two]
  exact prod_eval h₁ h₂ (s.R x) rfl

private theorem upper_roots {B : ℝ} (hb : 0 ≤ B) (u : Multiset ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ∀ a ∈ u, ‖a‖ ≤ B) : ‖(u.map (z-·)).prod‖ ≤ (1+B)^u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add hz (h a (by simp))))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))) (norm_nonneg _) (by positivity)

theorem group_origin_bound (s : Shape) {x : Point s.n} (hx : s.Φ x = 0)
    {B : ℝ} (hb : 0 ≤ B) (hr : ∀ a, (s.R x).IsRoot a → ‖a‖ ≤ B) :
    -(s.M:ℝ) * log (1+B) ≤ log ‖(s.F x).eval 0‖ / 2 := by
  have ha : ‖(s.R x).eval (endpoint s)‖ ≤ (1+B)^s.M := by
    have hm := s.R_monic x
    have hs := IsAlgClosed.splits (s.R x)
    rw [hs.eval_eq_prod_roots_of_monic hm, ← s.R_degree x, hs.natDegree_eq_card_roots]
    exact upper_roots hb _ (endpoint_size s) fun a h => hr a ((mem_roots hm.ne_zero).mp h)
  have he := group_origin s hx
  rw [endpoint_value] at he
  have ht := congrArg norm he
  rw [norm_mul, norm_pow, norm_one] at ht
  have hn : ‖(s.R x).eval (endpoint s)‖ ^ 2 * ‖(s.F x).eval 0‖ ≠ 0 := ht.trans_ne one_ne_zero
  have hn' := left_ne_zero_of_mul hn
  have h0 : 0 < ‖(s.R x).eval (endpoint s)‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h => hn' (by rw [← h]; norm_num)
  have hd := log_le_log h0 ha
  rw [log_pow] at hd
  have hh := congrArg log ht
  rw [log_mul hn' (right_ne_zero_of_mul hn), log_pow, Nat.cast_ofNat, log_one] at hh
  linarith

/-- The explicit old root bound is 2·1000·(100n²)⁴. -/
private theorem base_log {n : ℕ} (hn : 1 ≤ n) :
    log (1 + 2*base n) ≤ 40 * log (2*(n:ℝ)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := one_le_pow₀ h (n:=8)
  have h₂ := pow_le_pow_right₀ h (show 8 ≤ 40 by decide)
  have hb : 1 + 2*base n ≤ (2*(n:ℝ))^40 := by
    rw [mul_pow]
    unfold base
    linarith only [h₁,h₂]
  have hl := log_le_log (by unfold base; positivity) hb
  rw [log_pow] at hl
  norm_num at hl
  exact hl

/-- Specialization to a bounded homogeneous branch. No assumptions here
    on root separation, the multiplicities of P, or a nonzero value at 0. -/
theorem frame_origin (f : Frame) (hb : f.bounded) :
    -(40:ℝ) * f.n * log (2*f.n) ≤ log ‖(centerPolynomial f.x.2.1).eval 0‖ / 2 := by
  obtain ⟨x,hx,hr,hf,_⟩ := f.site_exists
  have h := group_origin_bound f.shape hx (B:=2*base f.n)
    (by unfold base; positivity) (by rw [hr]; exact hb)
  rw [hf] at h
  have hn := f.positive.trans_le f.hn
  have hM : (f.shape.M:ℝ) ≤ f.n := by
    exact_mod_cast (show f.shape.M ≤ f.n from Nat.sub_le _ _)
  have hl := base_log hn
  have hg := log_nonneg (show 1 ≤ 1 + 2*base f.n by
    exact le_add_of_nonneg_right (by unfold base; positivity))
  refine le_trans ?_ h
  linarith only [mul_le_mul_of_nonneg_right hM hg,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg f.n)]

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {P S : α → ℂ[X]} {w : α → ℕ} {l : ι → ℝ}

/-- The finite lower estimate for the mean logarithm at the original nodes.
    Root bounds on R and the group equation are supplied by the frame. -/
theorem frame_logDifference_lower (f : Frame) (hb : f.bounded)
    (hn : Fintype.card ι = 2*f.k) (hk : 0 < f.k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hzf : centerPolynomial f.x.2.1 = nodal univ (fun i => (l i:ℂ)))
    (hp : ∀ a, (P a).IsMonicOfDegree f.k) (hs : ∀ a, (S a).degree < f.k)
    (hf : ∀ a, centre (P a) (S a) = centerPolynomial f.x.2.1)
    (hw : ∑ a, w a = f.k.centralBinom)
    {A : ℝ} (ha : 0 ≤ A) (hc : ∀ i, log (1 + ‖(l i:ℂ)‖) ≤ A * log (2*f.n)) :
    -(40+A) * f.n * log (2*f.n) ≤ logDifference f.k P S w := by
  have he := frame_origin f hb
  rw [hzf] at he
  have h := logDifference_lower hn hk hl hz hp hs (fun a => (hf a).trans hzf) hw
  have h₁ : (∑ i, log (1+‖(l i:ℂ)‖)) ≤ (f.n:ℝ) * (A * log (2*f.n)) := by
    refine (sum_le_sum fun i _ => hc i).trans ?_
    rw [sum_const, card_univ, hn, nsmul_eq_mul]
    have hn' : 1 ≤ (f.n:ℝ) := by exact_mod_cast f.positive.trans_le f.hn
    have hk' : 2*f.k ≤ f.n := (Nat.mul_comm 2 f.k).le.trans
      ((Nat.mul_le_mul_left f.k f.hm).trans f.base.bound)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk')
      (mul_nonneg ha (log_nonneg (by linarith)))
  have h₂ := log_nonneg (show (1:ℝ) ≤ f.k.factorial by exact_mod_cast f.k.factorial_pos)
  refine le_trans ?_ h
  dsimp only
  linarith only [he,h₁,h₂]

omit [DecidableEq ι] in
theorem frame_node_count {z : ι → ℂ} (f : Frame)
    (hzf : centerPolynomial f.x.2.1 = nodal univ z) :
    Fintype.card ι = 2*f.k := by
  obtain ⟨x,_,_,hf,_⟩ := f.site_exists
  have h := (XXZ.Step61.Limit.monic_deg 0 (2*f.k) x).2
  change (f.shape.F x).natDegree = 2*f.k at h
  rw [hf, hzf, natDegree_nodal, card_univ] at h
  exact h

/-- Uniform lower estimate, including the empty group. The radius uses
    the same exponent as the polynomial perturbation in §8.5. -/
theorem frame_lower (f : Frame) (hb : f.bounded)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hzf : centerPolynomial f.x.2.1 = nodal univ (fun i => (l i:ℂ)))
    (hp : ∀ a, (P a).IsMonicOfDegree f.k) (hs : ∀ a, (S a).degree < f.k)
    (hf : ∀ a, centre (P a) (S a) = centerPolynomial f.x.2.1)
    (hw : ∑ a, w a = f.k.centralBinom)
    {A : ℕ} (hc : ∀ i, ‖(l i:ℂ)‖ ≤ (f.n:ℝ)^A) :
    -(41+(A:ℝ)) * f.n * log (2*f.n) ≤ logDifference f.k P S w := by
  have hn : 1 ≤ (f.n:ℝ) := by exact_mod_cast f.positive.trans_le f.hn
  have hn' : 1 ≤ 2*(f.n:ℝ) := by linarith
  rcases f.k.eq_zero_or_pos with h|hk
  · rw [h] at hp ⊢
    rw [(empty_products hp S w).2.2]
    have hh := log_nonneg hn'
    rw [neg_mul, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hh (i : ι) : log (1 + ‖(l i:ℂ)‖) ≤ ((A:ℝ)+1) * log (2*f.n) := by
    have h₁ : (f.n:ℝ)^A ≤ (2*(f.n:ℝ))^A := by gcongr; linarith
    have h₂ : 1 + ‖(l i:ℂ)‖ ≤ (2*(f.n:ℝ))^(A+1) := by
      rw [pow_succ]
      calc
        _ ≤ (2*(f.n:ℝ))^A * 2 := by linarith [hc i, one_le_pow₀ hn (n:=A)]
        _ ≤ _ := by gcongr; linarith
    have h₃ := log_le_log (by positivity) h₂
    rw [log_pow, Nat.cast_add, Nat.cast_one] at h₃
    exact h₃
  have H := frame_logDifference_lower f hb (frame_node_count f hzf) hk hl hz hzf hp hs hf hw
    (by positivity : (0:ℝ) ≤ A+1) hh
  convert H using 1
  ring

end XXZ.Paper93B.Centre
end
