import XXZ.PhaseThreeFrozenColumns
import XXZ.PhaseThreeRamifiedCommon
import XXZ.PhaseThreePrimitiveCompanion

/-! The mass identity at the actual real anchor from reciprocal Baxter
polynomials. Only orders of leading terms at exponents ±1 are needed. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.FusionPhysicalFrozenShift
open FusionPhysicalFrozenRows FusionPhysicalFrozenGrid
open Step61.Fixed.Comparison Step37 FusionPhysicalTerminalTelescope
variable {n : ℕ} {I : Type*} [Fintype I] {p : ℕ → Line n} {f : I → ℤ} {b : I → ℂ}

private theorem ord_cmp {q A : ℕ → ℂ} (nq : ∀ i, q i ≠ 0)
    (lim : Tendsto q atTop (𝓝 0)) {a c : ℂ} {i j : ℤ}
    (h : Tendsto (fun k => A k / q k ^ i) atTop (𝓝 a)) (ha : a ≠ 0)
    (k : Tendsto (fun k => A k / q k ^ j) atTop (𝓝 c)) : j ≤ i := by
  by_contra! r
  have t := k.mul (positive_pow lim (sub_pos.mpr r))
  rw [mul_zero] at t
  refine ha (tendsto_nhds_unique h (t.congr' ?_))
  filter_upwards with k
  rw [zpow_sub₀ (nq k)]
  field_simp [nq]

theorem total (g : Germ atTop (fun i => (p i).q)
    (fun i => FcWronskian.A n (p i).w) f b)
    (lim : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (nz : ∀ i, b i ≠ 0) :
    height f 0 = 2*n := by
  obtain ⟨y,hy⟩ := (infinite_good b).nonempty
  have nq := fun i => (p i).q_ne
  have ne := Eventually.of_forall (f:=atTop) nq
  have a := FusionPhysicalFrozenRows.eval g ne lim 1 (tendsto_const_nhds (x:=y))
  have b' := (FusionPhysicalFrozenRows.eval g ne lim (-1) (tendsto_const_nhds (x:=y⁻¹))).const_mul (y^(2*n))
  have a0 := nonzero_layer (f:=f) nz hy.1 hy.2.2.1 1
  have b0 := mul_ne_zero (pow_ne_zero (2*n) hy.1)
    (nonzero_layer (f:=f) nz (inv_ne_zero hy.1) hy.2.2.2 (-1))
  have b'' : Tendsto (fun i => (FcWronskian.A n (p i).w).eval ((p i).q^(1:ℤ)*y) /
      (p i).q^((2*n:ℕ)+order f (-1))) atTop (𝓝 (y^(2*n) * layer f b (-1) y⁻¹)) := by
    apply b'.congr'
    filter_upwards with i
    have t := Fused.baxter_reciprocal (p i) (mul_ne_zero (nq i) hy.1)
    unfold Line.baxter at t
    rw [zpow_one,t,zpow_add₀ (nq i),zpow_natCast,zpow_neg,zpow_one,mul_inv,mul_pow]
    field_simp [nq]
  have o := le_antisymm (ord_cmp nq lim a a0 b'') (ord_cmp nq lim b'' b0 a)
  have ee := order_height f 0
  norm_num at ee
  omega

def width (f : I → ℤ) (r : ℕ) : ℕ := rowSize f r + rowSize f (r+1)

theorem height_step (f : I → ℤ) (r : ℕ) :
    height f r = width f r + height f (r+1) := by
  unfold height width rowSize
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem height_iff (r : ℕ) :
    0 < height f r ↔ ∃ i, (r:ℤ) ≤ f i := by
  rw [height, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i,by split_ifs at h <;> omega⟩
  · rintro ⟨i,h⟩
    exact ⟨i,mem_univ _,by split_ifs <;> omega⟩

theorem height_grid (f : I → ℤ) (r : ℕ) :
    gridSize f (r+1) + rowSize f (r+2) =
      rowSize f r + 2*height f (r+1) := by
  unfold gridSize above height rowSize
  simp only [←sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega
end XXZ.FusionPhysicalFrozenShift

