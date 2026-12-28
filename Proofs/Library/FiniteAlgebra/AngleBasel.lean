import XXZ.PhaseThreeAnglePoles
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-! Step 64 (17). Mathlib supplies Nat.sum_totient and hasSum_zeta_two.
All cutoffs are finite. Bound the error by telescoping before passing
to the limit, so no Möbius inversion error estimate is required. -/
noncomputable section
open Finset Filter
open scoped Real Topology
namespace XXZ.Step64.Angles

def zeta (n : ℕ) := ∑ i ∈ range (n+1), 1/(i:ℝ)^2

theorem zeta_limit : Tendsto zeta atTop (𝓝 (π^2/6)) :=
  hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem zeta_next (n : ℕ) : zeta (n+1) = zeta n + 1/((n:ℝ)+1)^2 := by
  unfold zeta
  rw [sum_range_succ]
  push_cast
  rfl

theorem zeta_upper (n : ℕ) : zeta n ≤ π^2/6 := by
  refine ge_of_tendsto zeta_limit (eventually_atTop.2 ⟨n,fun k hk => ?_⟩)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun _ _ _ => by positivity)

theorem zeta_lower {n : ℕ} (hn : 0<n) : π^2/6 ≤ zeta n + 1/(n:ℝ) := by
  apply le_of_tendsto zeta_limit
  refine eventually_atTop.2 ⟨n,fun k hk => ?_⟩
  have mono (j : ℕ) (hj : n ≤ j) :
      zeta (j+1)+1/((j:ℝ)+1) ≤ zeta j+1/(j:ℝ) := by
    rw [zeta_next,add_assoc,add_le_add_iff_left]
    have hp : 0<(j:ℝ) := by exact_mod_cast (hn.trans_le hj)
    field_simp
    nlinarith
  have hh : zeta k + 1/(k:ℝ) ≤ zeta n + 1/(n:ℝ) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => rw [Nat.cast_succ]; exact (mono j hj).trans ih
  exact (le_add_of_nonneg_right (by positivity)).trans hh

theorem zeta_along {s n : ℕ} (hs : 0<s) :
    zeta (n/s) / (s:ℝ)^2 = ∑ l ∈ Icc 1 n, (pick s l:ℝ) * (1/(l:ℝ)^2) := by
  simp only [pick,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [zeta,sum_range_succ',Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),div_zero,add_zero,sum_div]
  apply sum_bij (fun i _ => (i+1)*s)
  · intro i hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hs,?_⟩,dvd_mul_left _ _⟩
    exact (Nat.le_div_iff_mul_le hs).mp (mem_range.mp hi)
  · exact fun _ _ _ _ e => Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hs e)
  · intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    obtain ⟨hl,hn⟩ := mem_Icc.mp hl
    obtain ⟨r,rfl⟩ := he
    have hr : 0<r := Nat.pos_of_mul_pos_left hl
    refine ⟨r-1,mem_range.mpr ?_,by rw [Nat.sub_add_cancel hr,mul_comm]⟩
    apply lt_of_lt_of_le (Nat.sub_lt hr (by decide : 0<1))
    exact (Nat.le_div_iff_mul_le hs).mpr (by rwa [mul_comm])
  · intro i _
    rw [Nat.cast_mul,mul_pow,div_div]

theorem convolution (n : ℕ) :
    ∑ s ∈ Icc 1 n, ((s.totient:ℝ)/(s:ℝ)^2)*zeta (n/s) = (harmonic n:ℝ) := by
  trans ∑ s ∈ Icc 1 n, ∑ l ∈ Icc 1 n,
      ((s.totient:ℝ)*(pick s l:ℝ))*(1/(l:ℝ)^2)
  · refine sum_congr rfl fun s hs => ?_
    rw [div_mul_eq_mul_div,mul_div_assoc,zeta_along (mem_Icc.mp hs).1,mul_sum]
    simp only [mul_assoc]
  rw [sum_comm,harmonic_eq_sum_Icc,Rat.cast_sum]
  refine sum_congr rfl fun l hl => ?_
  have he := congrArg (fun t : ℤ => (t:ℝ)) (total (mem_Icc.mp hl).1 (mem_Icc.mp hl).2)
  push_cast at he
  rw [←sum_mul,he,Rat.cast_inv,Rat.cast_natCast]
  have hn : 0 < (l:ℝ) := by exact_mod_cast (mem_Icc.mp hl).1
  field_simp

end XXZ.Step64.Angles

