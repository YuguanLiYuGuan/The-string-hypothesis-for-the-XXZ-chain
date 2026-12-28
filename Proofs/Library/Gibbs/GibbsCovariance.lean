import AnnalsGibbs.GibbsVariance

/-! The approximation and clustering estimates are needed only through
bounds on correlations of two centred insertions. Summing the nearby
pairs costs at most (2R+1) times the number of locations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

abbrev Site (d n : ℕ) := Fin (n-d+1)

def centred (H : Product.State) (r : Bool) (d n : ℕ) (i : Site d n) : Physical n :=
  let S := root H n
  let R := interval (root H) r d n i
  S⁻¹ * (S * Sᴴ - R * Rᴴ) * S⁻¹

def covariance (H : Product.State) (r : Bool) (d n : ℕ) (i j : Site d n) : ℝ :=
  let S := root H n
  (S * Sᴴ * ((centred H r d n i)ᴴ * centred H r d n j)).trace.re

theorem centred_average (H : Product.State) (r : Bool) (d n : ℕ) :
    let S := root H n
    S⁻¹ * difference (root H) r d n * S⁻¹ =
      (((n-d+1 : ℕ):ℂ))⁻¹ • ∑ i, centred H r d n i := by
  have ht : (((n-d+1 : ℕ):ℂ))⁻¹ • ∑ _ : Site d n, root H n * (root H n)ᴴ =
      root H n * (root H n)ᴴ := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  dsimp only [centred, difference, average]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← smul_mul_assoc,
    ← mul_smul_comm, smul_sub, ht]

theorem variance_eq (H : Product.State) (r : Bool) (d n : ℕ) :
    variance H r d n = (((n-d+1 : ℕ):ℝ))⁻¹ ^ 2 *
      ∑ i, ∑ j, covariance H r d n i j := by
  unfold variance
  dsimp only
  rw [centred_average, weighted_trace]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_sum, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_mul, Finset.mul_sum,
    trace_sum, Complex.re_sum, covariance, sq, mul_assoc]
  rw [Finset.sum_comm]

theorem near_pairs {N R : ℕ} {B ε : ℝ} {f : Fin N → ℝ} (i : Fin N)
    (hb : 0 ≤ B) (he : 0 ≤ ε) (h : ∀ j, f j ≤ B)
    (hf : ∀ j, i.val + R < j.val ∨ j.val + R < i.val → f j ≤ ε) :
    ∑ j, f j ≤ (2*(R:ℝ)+1)*B + N*ε := by
  let s := univ.filter (fun j : Fin N => i.val ≤ j.val + R ∧ j.val ≤ i.val + R)
  have hs : s.card ≤ 2*R+1 := by
    have hu : s.image Fin.val ⊆ Finset.Icc (i.val-R) (i.val+R) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hh := (mem_filter.mp hj).2
      rw [Finset.mem_Icc]
      omega
    have ht := card_le_card hu
    rw [card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at ht
    omega
  have hh : (∑ j, f j) ≤ ∑ j : Fin N, ((if j ∈ s then B else 0) + ε) := by
    refine sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact (h j).trans (le_add_of_nonneg_right he)
    rw [zero_add]
    apply hf j
    simp only [s, mem_filter, mem_univ, true_and] at hj
    omega
  refine hh.trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb) _

def Clustering (H : Product.State) (r : Bool) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (R : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ n in atTop,
    (∀ i j, covariance H r d n i j ≤ B) ∧
    (∀ i j, i.val + R < j.val ∨ j.val + R < i.val → covariance H r d n i j ≤ ε)

theorem variance_limit {H : Product.State} {r : Bool} (hc : Clustering H r d) :
    Tendsto (variance H r d) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  obtain ⟨R,B,hB,hc'⟩ := hc (t/2) (half_pos ht)
  let C := (2*(R:ℝ)+1)*B
  have hs : Tendsto (fun n : ℕ => n-d+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (tendsto_sub_atTop_nat d)
  have hu : Tendsto (fun n : ℕ => C / ((n-d+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  filter_upwards [hc', hu.eventually (gt_mem_nhds (half_pos ht))] with n hn hu'
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    near_pairs (f:=covariance H r d n i) i hB (half_pos ht).le (hn.1 i) (hn.2 i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hpos : 0 < (((n-d+1:ℕ):ℝ)) := by positivity
  have hz : 0 ≤ variance H r d n := weighted_nonneg _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hz, variance_eq]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) ?_
  have hj := (div_lt_iff₀ hpos).mp hu'
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity)]
  have hh := mul_lt_mul_of_pos_left hj hpos
  unfold C at hh
  linarith

#print axioms centred_average
#print axioms variance_eq
#print axioms near_pairs
#print axioms variance_limit
end XXZ.AnnalsGibbs.Gibbs
end
