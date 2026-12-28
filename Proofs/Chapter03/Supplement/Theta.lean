import AFActualCut
import Bridge.CluCut

/- Annals final 3.1(iii). Turn the commutator expansion into a bound
on the difference of the two actual relative Gibbs factors.
Use Bridge.CluCut.evolve_close on both truncated exponents. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Growth
open Finset Gibbs Product NormedSpace Gibbs.Bond
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1050000

theorem geo_tail (d m ℓ : ℕ) {x y J H : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ J) (hy' : y ≤ H) :
    remainderBound d m x y (ℓ+1) ≤ (2:ℝ)⁻¹^ℓ * total d (2*m) J H := by
  have hj := hx.trans hx'
  have hp := hy.trans hy'
  have hs := (hasSum_nat_add_iff' (ℓ+1)).mpr (sum_extensions d (2*m) J H)
  have h0 : 0 ≤ ∑ i ∈ range (ℓ+1), row d (2*m) J H i := by
    apply sum_nonneg
    intro i _
    unfold row
    positivity
  have hm := hs.mul_left ((2:ℝ)⁻¹^ℓ)
  refine (Summable.tsum_le_tsum ?_ ((summable_nat_add_iff (ℓ+1)).mpr
    (sum_extensions d m x y).summable) hm.summable).trans ?_
  swap
  · rw [hm.tsum_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h0) (by positivity)
  intro i
  change row d m x y (i+(ℓ+1)) ≤ (2:ℝ)⁻¹^ℓ * row d (2*m) J H (i+(ℓ+1))
  generalize hn : i+(ℓ+1) = n
  have hmul : row d (2*m) J H n = (2:ℝ)^n * row d m J H n := by
    unfold row
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (2:ℝ) (m:ℝ), mul_pow]
    ring
  rw [hmul,← mul_assoc]
  have hb : (1:ℝ) ≤ (2:ℝ)⁻¹^ℓ * 2^n := by
    rw [inv_pow,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))
  refine le_trans (b := row d m J H n) ?_ (le_mul_of_one_le_left ?_ hb)
  · unfold row
    gcongr
  · unfold row
    positivity

open TBA.Bridge
variable {N : ℕ} {a r s : Finset ℤ} {T : ℤ → Physical N} {V : Physical N}

theorem evolve_radius {d M ℓ : ℕ} {J H : ℝ}
    (hr : r ⊆ a) (hk : keeps a r s ℓ) (h : localOn a T s V) (hs : separated a T)
    (hJ : 0 ≤ J) (ht : ∀ i ∈ a, ‖T i‖ ≤ J) (hH : ‖V‖ ≤ H)
    (hd : s.card ≤ d) (hm : (outer s).card ≤ M) :
    let F := fun t : Finset ℤ => evolve (∑ i ∈ t, T i) ((∑ i ∈ t, T i) + V) (2:ℝ)⁻¹
    ‖F a - F r‖ ≤ total d (2*M) J H * Real.exp (total d M J H + 1) * (2:ℝ)⁻¹^ℓ := by
  intro F
  have h0 : 0 ≤ H := (norm_nonneg _).trans hH
  have hx {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) : 2 * J * |u| ≤ J := by
    rw [abs_of_nonneg hu.1]
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hJ]
  have hb (t : Finset ℤ) (hst : t ⊆ a) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :
      ‖conjugate (∑ i ∈ t, T i) V u‖ ≤ total d M J H := by
    have hv : localOn t T s V := fun i hi => h i (hst hi)
    have hw : separated t T := fun i hi j hj => hs i (hst hi) j (hst hj)
    refine (norm_conjugate hv hw hJ (fun i hi => ht i (hst hi)) hd hm u).trans ?_
    have := hx hu
    unfold total
    gcongr
  have hδ (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹) :=
    (deleted_sum hr hk h hs hJ ht hd hm u).trans
      (geo_tail d M ℓ (by positivity) (norm_nonneg V) (hx hu) hH)
  exact (Clu.evolve_close (by unfold total; positivity) (by unfold total; positivity)
    (hb a (Subset.refl _)) (hb r hr) hδ).trans_eq (by ring)

#print axioms geo_tail
#print axioms evolve_radius
end XXZ.AnnalsGibbs.Original.Growth
end
