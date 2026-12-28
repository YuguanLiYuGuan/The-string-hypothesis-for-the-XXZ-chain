import AnnalsGibbs.GibbsCovariance

/-! Count positions lost at either boundary separately from pairs with a
short gap.  N is the number of translates of a fixed interval of length
k+1, so that N+k=n. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}

theorem boundary_count (N m : ℕ) :
    (univ.filter (fun i : Fin N => i.val < m ∨ N ≤ i.val + m)).card ≤ 2*m := by
  let s := univ.filter (fun i : Fin N => i.val < m ∨ N ≤ i.val + m)
  have hs : s.image Fin.val ⊆ range m ∪ Ico (N-m) N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hh := (mem_filter.mp hi).2
    rw [mem_union, mem_range, mem_Ico]
    omega
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_image_of_injective _ Fin.val_injective, card_range, Nat.card_Ico] at ht
  change s.card ≤ _
  omega

theorem boundary_sum {D ε : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε) (f : Fin N → ℝ)
    (hu : ∀ i, f i ≤ D) (hb : ∀ i, m ≤ i.val → i.val + m < N → f i ≤ ε) :
    (∑ i, f i) ≤ 2 * m * D + N * ε := by
  let s := univ.filter (fun i : Fin N => i.val < m ∨ N ≤ i.val + m)
  have hs : s.card ≤ 2*m := boundary_count N m
  have hh : (∑ i, f i) ≤ ∑ i : Fin N, ((if i ∈ s then D else 0) + ε) := by
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact (hu i).trans (le_add_of_nonneg_right he)
    rw [zero_add]
    have hn : ¬(i.val < m ∨ N ≤ i.val + m) := by simpa [s] using hi
    exact hb i (by omega) (by omega)
  refine hh.trans ?_
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  gcongr
  exact_mod_cast hs

theorem boundary_difference {ε : ℝ} {z : ℂ} (hB : 0 ≤ B) (he : 0 ≤ ε)
    (f : Fin N → ℂ) (hz : ‖z‖ ≤ B) (hu : ∀ i, ‖f i‖ ≤ B)
    (hb : ∀ i, m ≤ i.val → i.val + m < N → ‖f i - z‖ ≤ ε * B)
    (hk : N + k = n) (hn : (n : ℝ) * ε ≤ 1) :
    ‖(∑ i, f i) - (n:ℂ) * z‖ ≤ (4 * m + k + 1) * B := by
  have hh : (∑ i, ‖f i - z‖) ≤ 2 * m * (2 * B) + N * (ε * B) := by
    refine boundary_sum (by positivity) (by positivity) _ ?_ hb
    intro i
    exact (norm_sub_le (f i) z).trans ((add_le_add (hu i) hz).trans_eq (two_mul _).symm)
  have hs : (∑ i, f i) - (n:ℂ) * z = (∑ i, (f i - z)) - (k:ℂ) * z := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← hk, Nat.cast_add]
    ring
  have hN : (N:ℝ) * ε ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show N ≤ n by omega)) he).trans hn
  rw [hs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  refine (add_le_add ((norm_sum_le _ _).trans hh)
    (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hN hB]

theorem pair_sum {ε : ℝ} (he : 0 ≤ ε) (hN : N ≤ n) (hn : (n : ℝ) * ε ≤ 1)
    (f : Fin N → Fin N → ℝ)
    (hu : ∀ i j, f i j ≤ 2 * B^2)
    (hc : ∀ i j, i.val + m < j.val ∨ j.val + m < i.val → f i j ≤ ε * B^2) :
    (∑ i, ∑ j, f i j) ≤ n * ((4 * m + 3) * B^2) := by
  have hv : (N:ℝ) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) he).trans hn
  have hs (i : Fin N) : (∑ j, f i j) ≤ (4 * m + 3) * B^2 := by
    refine (near_pairs i (show 0 ≤ 2 * B^2 by positivity)
      (show 0 ≤ ε * B^2 by positivity) (hu i) (hc i)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg B)]
  have h := sum_le_sum (s:=univ) fun i _ => hs i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) (by positivity))

theorem combine_single {x y : ℝ} (hn : 1 ≤ n) (hk : k ≤ R) (hB : 0 ≤ B)
    (hx : x ≤ n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2))
    (hy : y ≤ (4 * m + k + 1) * B) (hy' : 0 ≤ y) :
    x + y^2 ≤ 20 * n * (1 + (R:ℝ) + m)^2 * B^2 := by
  let T := 1 + (R:ℝ) + m
  have ht : 1 ≤ T := by
    unfold T
    linarith only [Nat.cast_nonneg (α:=ℝ) R, Nat.cast_nonneg (α:=ℝ) m]
  have ht' : T ≤ T^2 := by nlinarith only [ht]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ R := by exact_mod_cast hk
  have hx' : x ≤ n * ((4 * T^2) * B^2) := by
    refine hx.trans ?_
    gcongr
    rw [Nat.cast_add]
    unfold T at *
    linarith only [ht', hk']
  have hy'' : y ≤ (4*T) * B := by
    refine hy.trans (mul_le_mul_of_nonneg_right ?_ hB)
    unfold T
    linarith only [hk', Nat.cast_nonneg (α:=ℝ) R]
  calc
    _ ≤ n * ((4 * T^2) * B^2) + (4*T*B)^2 := add_le_add hx' (pow_le_pow_left₀ hy' hy'' _)
    _ ≤ n * ((4 * T^2) * B^2) + n * (4*T*B)^2 := by
      gcongr
      exact le_mul_of_one_le_left (sq_nonneg _) hn'
    _ = _ := by unfold T; ring

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.boundary_count
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.boundary_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.boundary_difference
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.pair_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.combine_single
end XXZ.AnnalsGibbs.Gibbs.Centered
end
