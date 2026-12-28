import XXZ.PhaseThreeOrbitConstant

/-! Polynomial and rational divided differences with moving coefficients.
Step 61, (8) assumes only coefficientwise convergence in a fixed degree bound. -/
noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Orbit

def Converges (q : ℕ → ℂ[X]) (Q : ℂ[X]) : Prop :=
  (∃ N, ∀ᶠ i in atTop, (q i).natDegree ≤ N) ∧
    ∀ j, Tendsto (fun i => (q i).coeff j) atTop (𝓝 (Q.coeff j))

variable {q r : ℕ → ℂ[X]} {Q R : ℂ[X]} {x y δ : ℕ → ℂ} {z b : ℂ}

theorem Converges.const (Q : ℂ[X]) : Converges (fun _ => Q) Q :=
  ⟨⟨Q.natDegree,Eventually.of_forall fun _ => le_rfl⟩,fun _ => tendsto_const_nhds⟩

theorem Converges.bound (h : Converges q Q) :
    ∃ N, Q.natDegree < N ∧ ∀ᶠ i in atTop, (q i).natDegree < N := by
  obtain ⟨n,hn⟩ := h.1
  exact ⟨max n Q.natDegree + 1,by omega,hn.mono fun i hi => by omega⟩

theorem Converges.value (h : Converges q Q) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun i => (q i).eval (x i)) atTop (𝓝 (Q.eval z)) := by
  obtain ⟨N,hN,hb⟩ := h.bound
  rw [eval_eq_sum_range' hN]
  refine (tendsto_finsetSum (range N) (fun j _ => (h.2 j).mul (hx.pow j))).congr' ?_
  exact hb.mono fun i hi => (eval_eq_sum_range' hi _).symm

theorem Converges.diff (h : Converges q Q)
    (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hb : Tendsto (fun i => (x i - y i) / δ i) atTop (𝓝 b)) :
    Tendsto (fun i => ((q i).eval (x i) - (q i).eval (y i)) / δ i)
      atTop (𝓝 ((derivative Q).eval z * b)) := by
  obtain ⟨N,hN,hbnd⟩ := h.bound
  have hs (k : ℕ) : Tendsto (fun i => (x i^k - y i^k) / δ i)
      atTop (𝓝 (↑k * z^(k-1) * b)) := by
    rw [← geom_sum₂_self]
    refine ((tendsto_finsetSum (range k)
      (fun j _ => (hx.pow j).mul (hy.pow (k-1-j)))).mul hb).congr' ?_
    apply Eventually.of_forall
    intro i
    dsimp
    rw [← mul_div_assoc,geom_sum₂_mul]
  have he : (derivative Q).eval z * b =
      ∑ j ∈ range N, Q.coeff j * (↑j * z^(j-1) * b) := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' hN]
    simp only [map_sum,eval_finsetSum,derivative_C_mul,derivative_X_pow,eval_mul,
      eval_C,eval_pow,eval_X,sum_mul,mul_assoc]
  rw [he]
  refine (tendsto_finsetSum (range N) (fun j _ => (h.2 j).mul (hs j))).congr' ?_
  filter_upwards [hbnd] with i hi
  simp only [eval_eq_sum_range' hi,← sum_sub_distrib,← mul_sub,sum_div,mul_div_assoc]

theorem Converges.ratio_diff (h : Converges q Q) (hR : Converges r R)
    (hz : Q.eval z ≠ 0) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hb : Tendsto (fun i => (x i - y i) / δ i) atTop (𝓝 b)) :
    Tendsto (fun i => ((r i).eval (x i) / (q i).eval (x i) -
      (r i).eval (y i) / (q i).eval (y i)) / δ i)
      atTop (𝓝 ((wronskian Q R).eval z / Q.eval z^2 * b)) := by
  have he := ((hR.diff hx hy hb).mul (h.value hy) |>.sub
    ((h.diff hx hy hb).mul (hR.value hy))).div
      ((h.value hx).mul (h.value hy)) (mul_ne_zero hz hz)
  rw [show (wronskian Q R).eval z / Q.eval z ^ 2 * b =
    ((derivative R).eval z * b * Q.eval z - (derivative Q).eval z * b * R.eval z) /
      (Q.eval z * Q.eval z) by simp only [wronskian,eval_sub,eval_mul,sq]; ring]
  refine he.congr' ?_
  filter_upwards [(h.value hx).eventually_ne hz,(h.value hy).eventually_ne hz] with i hi hj
  dsimp
  rw [div_sub_div _ _ hi hj]
  ring

end XXZ.Step61.Orbit

