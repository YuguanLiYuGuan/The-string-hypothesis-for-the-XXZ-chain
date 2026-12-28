import Envelope
import GaussBound

/-! Upper bound on the complementary interval J. Its field can be
chosen according to the length of the whole chain. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond

theorem free_sector_uniform (b Δ z : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝 z, ∀ n : ℕ, 0 < n →
      ∀ m : ℕ, mass m (freeExponent b x Δ n) ≤ C / √(n:ℝ) := by
  obtain ⟨p,A,h⟩ := complex_expansion b Δ z
  obtain ⟨C,c,hC,hc,N,he⟩ := h.gaussian
  let K := 1 / (2 * π) * C * √(π / c)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max K (√(N:ℝ)),lt_of_lt_of_le hK (le_max_left _ _),?_⟩
  filter_upwards [he] with x hx n hn m
  by_cases hN : N ≤ n
  · exact (gaussian_mass_bound b Δ x n m hn hC hc (hx n hN m)).trans
      (div_le_div_of_nonneg_right (le_max_left K _) (sqrt_nonneg _))
  have h1 : mass m (freeExponent b x Δ n) ≤ 1 := by
    by_cases hm : m ∈ Finset.range (n+1)
    · exact (Finset.single_le_sum (f := fun j => mass j (freeExponent b x Δ n))
        (fun j _ => mass_nonneg (free_self b x Δ n) j) hm).trans_eq (mass_total (free_self _ _ _ _))
    · rw [mass_sectorZ,sectorZ_outside _ _ _ _ _ hm,zero_div]
      exact zero_le_one
  apply h1.trans
  exact (one_le_div (by positivity : 0 < √(n:ℝ))).mpr
    ((Real.sqrt_le_sqrt (by exact_mod_cast (le_of_not_ge hN) : (n:ℝ) ≤ N)).trans (le_max_right _ _))

end XXZ.AnnalsGibbs.Original
