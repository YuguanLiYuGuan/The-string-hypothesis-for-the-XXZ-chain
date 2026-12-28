import AnnalsGibbs.UniformMean

/-! A compact set, a varying finite sample space, and arbitrary nonnegative
Gibbs weights. The constants in the probability estimate do not involve
the number of states. -/
noncomputable section
open Filter Metric Set Real
open scoped Classical Topology
namespace XXZ.AnnalsGibbs.Inversion
set_option maxHeartbeats 600000

def bad {ι : Type*} [Fintype ι] (p : ι → ℝ) (F : ι → ℂ → ℂ)
    (K : Set ℂ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ z ∈ K, t < ‖F i z‖), p i

theorem compact_estimate {K U : Set ℂ} (hk : IsCompact K) (hu : IsOpen U)
    (hku : K ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type} [Fintype ι] (p : ι → ℝ) (F : ι → ℂ → ℂ) {a t : ℝ},
    (∀ i, 0 ≤ p i) → (∀ i, DifferentiableOn ℂ (F i) U) →
    (∀ z ∈ U, ∑ i, p i * ‖F i z‖ ≤ a) →
    t * bad p F K t ≤ C * a := by
  choose r hr hd using fun x : K =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hku x.property))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover
    (fun x : K => ball x.val (r x/2)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩)
  refine ⟨s.card * 2,by positivity,?_⟩
  intro ι inst p F a t hp hf hm
  let m (x : K) := majorant p F x.val (r x)
  have hF (x : K) (i : ι) := (hf i).mono (hd x)
  have hn (x : K) (i : ι) : 0 ≤ m x i :=
    (mul_nonneg (hp i) (norm_nonneg _)).trans
      (majorant_controls hp (hr x) (hF x) (mem_ball_self (half_pos (hr x))) i)
  unfold bad
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ x ∈ s, m x i := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset (fun i => ∃ z ∈ K, t < ‖F i z‖) Finset.univ)
        (fun i _ _ => Finset.sum_nonneg fun x _ => hn x i))
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨w,hw,hw'⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (hs hw)
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_left hw'.le (hp i)).trans ?_
      exact (majorant_controls hp (hr x) (hF x) hb i).trans
        (Finset.single_le_sum (f:=fun y => m y i) (fun y _ => hn y i) hx)
    _ = ∑ x ∈ s, ∑ i, m x i := Finset.sum_comm
    _ ≤ ∑ _x ∈ s, 2*a := by
      exact Finset.sum_le_sum (fun x _ => disc_mean (hr x) (hF x)
        (fun z hz => hm z (hd x (sphere_subset_closedBall hz))))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

theorem uniform_in_probability {K U : Set ℂ} (hk : IsCompact K) (hu : IsOpen U)
    (hku : K ⊆ U) {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    (p : ∀ L, ι L → ℝ) (F : ∀ L, ι L → ℂ → ℂ) {a γ : ℝ}
    (hg : 0 < γ) (hp : ∀ L i, 0 ≤ p L i)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (F L i) U)
    (hm : ∀ᶠ L in atTop, ∀ z ∈ U,
      ∑ i, p L i * ‖F L i z‖ ≤ a * exp (-γ * L)) :
    Tendsto (fun L => bad (p L) (F L) K (exp (-(γ/2)*L))) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := compact_estimate hk hu hku
  have hz : Tendsto (fun L : ℕ => exp (-(γ/2)*L)) atTop (𝓝 0) := by
    simpa only [mul_comm (-(γ/2)),Real.exp_nat_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-(γ/2))).le
        (Real.exp_lt_one_iff.mpr (by linarith)))
  have ht := hz.const_mul (C*a)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun L => Finset.sum_nonneg
    (fun i _ => hp L i)) ?_ ht
  filter_upwards [hf,hm] with L hl hl'
  apply (mul_le_mul_iff_right₀ (exp_pos (-(γ/2)*L))).mp
  refine (h (p L) (F L) (hp L) hl hl').trans_eq ?_
  rw [mul_left_comm (exp _) (C*a),← exp_add,show -(γ/2)*(L:ℝ) + -(γ/2)*L = -γ * L by ring,mul_assoc]

end XXZ.AnnalsGibbs.Inversion
end
