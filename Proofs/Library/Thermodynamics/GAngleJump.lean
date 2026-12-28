import XXZ.PhaseFourGAngleRational
import XXZ.PhaseFourGAngleTie

/-! Step 69 §3. The first tie determines the jump at a rational angle. -/
noncomputable section
open Set Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Angles

theorem summable_sideWeight {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : Summable (sideWeight u v) := by
  refine (summable_bound 1).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_of_pos (sideWeight_pos hu hv n), bound, NNReal.coe_one, mul_one]
  have hw (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hn : n+2 ≤ a+b) :
      w a b ≤ 2 / ((n:ℝ)+2)^2 := by
    refine (w_bound ha hb).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
  cases n with
  | zero => exact hw u v hu hv (by omega)
  | succ n =>
    have h : n ≤ n * (u+v) := Nat.le_mul_of_pos_right _ (by omega)
    exact hw (v+n*(u+v)) (u+v) (by omega) (by omega) (by omega)

def sideSum (u v : ℕ) : ℝ := ∑' k, sideWeight u v k

theorem sideSum_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : 0 < sideSum u v :=
  (summable_sideWeight hu hv).tsum_pos (fun k => (sideWeight_pos hu hv k).le)
    0 (sideWeight_pos hu hv 0)

/-- Positive series for the right derivative minus the left derivative. -/
def jump (u v : ℕ) : ℝ :=
  (sideSum v u + sideSum u v) * (J (1 / ((u:ℝ)+v)) * ((u:ℝ)+v))

theorem jump_pos {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : 0 < jump u v := by
  have hs : 2 ≤ (u:ℝ)+v := by exact_mod_cast (show 2 ≤ u+v by omega)
  have hJ := J_pos (show 1 / ((u:ℝ)+v) ∈ Ioc (0:ℝ) (1/2) from
    ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) hs⟩)
  exact mul_pos (add_pos (sideSum_pos hv hu) (sideSum_pos hu hv)) (mul_pos hJ (by linarith))

theorem hasDerivWithinAt_G_tail {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {S : Set ℝ} {N : ℕ}
    (h₀ : ∀ k < N, DifferentiableAt ℝ (summand k) x)
    {t : ℕ → ℝ} (ht : Summable t) (h₁ : ∀ k, HasDerivWithinAt (summand (k+N)) (t k) S x) :
    HasDerivWithinAt G ((∑ k ∈ range N, deriv (summand k) x) + ∑' k, t k) S x := by
  let g (k : ℕ) := if k < N then deriv (summand k) x else t (k-N)
  have hg (k : ℕ) : HasDerivWithinAt (summand k) (g k) S x := by
    by_cases hk : k < N
    · simp only [g,ite_eq_left hk]
      exact (h₀ k hk).hasDerivAt.hasDerivWithinAt
    · simp only [g,ite_eq_right hk]
      simpa only [Nat.sub_add_cancel (le_of_not_gt hk)] using h₁ (k-N)
  have eg (k : ℕ) : g (k+N) = t k := by simp [g]
  have sg : Summable g := (summable_nat_add_iff N).mp (by simpa only [eg] using ht)
  have es : ∑ k ∈ range N, g k = ∑ k ∈ range N, deriv (summand k) x := by
    exact sum_congr rfl fun k hk => by simp [g, mem_range.mp hk]
  have h := hasDerivWithinAt_G hx hg
  rw [← sg.sum_add_tsum_nat_add N, es] at h
  simpa only [eg] using h

namespace Pair
variable (p : Pair) {x : ℝ}

theorem hasDerivAt_a : HasDerivAt p.a (-(p.u:ℝ)) x := by
  unfold a
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (p.u:ℝ)).const_sub (p.m:ℝ)

theorem hasDerivAt_b : HasDerivAt p.b (p.v:ℝ) x := by
  unfold b
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (p.v:ℝ)).sub_const (p.n:ℝ)

theorem left_deriv (hx : p.Active x) (he : p.a x = p.b x) (k : ℕ) :
    HasDerivWithinAt (p.atStep k)
      (sideWeight p.u p.v k * (J (p.a x)*(-(p.u:ℝ)-p.v))) (Iio x) x := by
  apply hasDerivWithinAt_term_of_tie p.hasDerivAt_a p.hasDerivAt_b hx.1 he
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y ≤ x := (show y < x from hy).le
  unfold a b at *
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p.u),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p.v)]

theorem right_deriv (hx : p.Active x) (he : p.a x = p.b x) (k : ℕ) :
    HasDerivWithinAt (p.atStep k)
      (sideWeight p.v p.u k * (J (p.b x)*((p.v:ℝ)- -(p.u:ℝ)))) (Ioi x) x := by
  have hS : ∀ᶠ y in 𝓝[>] x, p.a y ≤ p.b y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h : x ≤ y := (show x < y from hy).le
    unfold a b at *
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p.u),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) p.v)]
  have h := hasDerivWithinAt_term_of_tie p.hasDerivAt_b p.hasDerivAt_a hx.2 he.symm hS p.v p.u k
  apply h.congr_of_eventuallyEq _ (term_swap k p.u p.v hx.1.1.le)
  have ha : ∀ᶠ y in 𝓝 x, 0 < p.a y :=
    p.hasDerivAt_a.continuousAt.eventually (lt_mem_nhds hx.1.1)
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with y hy
  exact term_swap k _ _ hy.le

end Pair

theorem jump_of_reaches {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) {q : Pair} {N : ℕ}
    (hp : Pair.start.Reaches q x N) :
    ∃ L R, HasDerivWithinAt G L (Iio x) x ∧ HasDerivWithinAt G R (Ioi x) x ∧
      R-L = jump q.u q.v := by
  obtain ⟨ha,he,h₀,h₁⟩ := hp
  simp only [Pair.start_step] at h₀ h₁
  have hl := hasDerivWithinAt_G_tail hx h₀ ((summable_sideWeight q.hu q.hv).mul_right
    (J (q.a x)*(-(q.u:ℝ)-q.v))) (S := Iio x) (fun k =>
      (q.left_deriv ha he k).congr_of_eventuallyEq ((h₁ k).filter_mono nhdsWithin_le_nhds) (h₁ k).eq_of_nhds)
  have hr := hasDerivWithinAt_G_tail hx h₀ ((summable_sideWeight q.hv q.hu).mul_right
    (J (q.b x)*((q.v:ℝ)- -(q.u:ℝ)))) (S := Ioi x) (fun k =>
      (q.right_deriv ha he k).congr_of_eventuallyEq ((h₁ k).filter_mono nhdsWithin_le_nhds) (h₁ k).eq_of_nhds)
  refine ⟨_,_,hl,hr,?_⟩
  rw [tsum_mul_right, tsum_mul_right, ← he, q.tie_value he]
  unfold jump sideSum
  ring

theorem jump_at_reduced {x : ℝ} {r s : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x * s = r) (hr : Nat.Coprime r s) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u+v = s ∧ r*u ≡ 1 [MOD s] ∧
      ∃ L R, HasDerivWithinAt G L (Iio x) x ∧ HasDerivWithinAt G R (Ioi x) x ∧
        R-L = jump u v ∧ 0 < jump u v := by
  obtain ⟨q,N,hq⟩ := finite_path hx hs he
  have ht := q.tie_den hq.1 hs he hr hq.2.1
  have hi := q.tie_inverse hq.1 hs he hr hq.2.1
  obtain ⟨L,R,hl,hr',hj⟩ := jump_of_reaches hx hq
  refine ⟨q.v,q.u,q.hv,q.hu,by rw [add_comm,ht],?_,L,R,hl,hr',?_,jump_pos q.hv q.hu⟩
  · rw [hi]
    simp [Nat.ModEq]
  · rw [hj,jump,jump,add_comm (q.u:ℝ) _, add_comm (sideSum q.v q.u) _]

theorem differentiableAt_G_iff {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ G x ↔ Irrational x := by
  refine ⟨fun hd hi => ?_, differentiableAt_G_of_irrational hx⟩
  obtain ⟨r,hr⟩ := hi
  have h : x * r.den = (r.num:ℝ) := by
    rw [← hr, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have h' : x * r.den = (r.num.natAbs:ℝ) := by
    have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    simpa only [Nat.cast_natAbs, Int.cast_abs,abs_of_pos (mul_pos hx.1 hp)] using congrArg abs h
  obtain ⟨q,N,hq⟩ := finite_path hx r.pos h'
  obtain ⟨L,R,hl,hr',hj⟩ := jump_of_reaches hx hq
  have el := hl.derivWithin (uniqueDiffWithinAt_Iio x)
  have er := hr'.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hdl := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio x)
  have hdr := hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  linarith only [el,er,hdl,hdr,hj,jump_pos q.hu q.hv]

end XXZ.Step70.Angles
