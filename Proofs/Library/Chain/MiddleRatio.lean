import JointRealBulk
import PairInsert
import LocalDenominator

/-! The physical finite-chain expectation on a joint neighbourhood of
the two real parameters. Its possible growth in the boundary distance
is at most one third of the real decay rate. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Metric Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open XXZ.StringsIX.TraceLimit
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1300000

def middleRatio (Δ : ℝ) (X : (k : ℕ) → Physical (k+1)) (k n : ℕ) (v : Params) :=
  pairNumerator Δ (XXZ.StringsIX.TraceLimit.middle X k n) v / matrixPairZ Δ n v

def realBulk (Δ : ℝ) (X : (k : ℕ) → Physical (k+1)) (k : ℕ) (w : ℝ × ℝ) :=
  bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k

private theorem grow_power {ε D : ℝ} {N k l n : ℕ} (he : 0 < ε)
    (hD : 3 * Real.exp (ε * (N+3)) ≤ D) (hn : n ≤ N+k+3+2*l) :
    3 * Real.exp (ε*n) ≤ D^(k+1) * Real.exp (2*ε*l) := by
  have hn' : n ≤ (k+1)*(N+3)+2*l := by nlinarith
  have ht : (n : ℝ) ≤ ((k+1:ℕ):ℝ) * (N+3)+2*l := by exact_mod_cast hn'
  calc
    _ ≤ 3 * Real.exp (((k+1:ℕ):ℝ) * (ε*(N+3)) + 2*ε*l) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht he.le])
    _ ≤ (3 * Real.exp (ε * (N+3)))^(k+1) * Real.exp (2*ε*l) := by
      rw [Real.exp_add,Real.exp_nat_mul,mul_pow,← mul_assoc]
      gcongr
      exact le_self_pow₀ (by norm_num) (by omega)
    _ ≤ _ := by gcongr

theorem middle_ratio_window (b z Δ : ℝ) :
    ∃ (D δ r : ℝ) (N : ℕ), 1 ≤ D ∧ 0 < δ ∧ 0 < r ∧
      ∀ X : (k : ℕ) → Physical (k+1), ∀ k l n : ℕ,
        N+k+2+l ≤ n → n ≤ N+k+3+2*l →
        let F := middleRatio Δ X k n
        let W := D^(k+1) * ‖X k‖
        DifferentiableOn ℂ F (ball ((b:ℂ),(z:ℂ)) r) ∧
        (∀ v ∈ ball ((b:ℂ),(z:ℂ)) r, ‖F v‖ ≤ W * Real.exp (δ*l)) ∧
        (∀ w ∈ ball (b,z) r, ‖F (w.1,w.2) - realBulk Δ X k w‖ ≤
          W * Real.exp (-3 * (δ*l))) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := gibbs_real_bulk b z Δ
  let ε := γ/12
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := insertion_denominator b Δ z he
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.eventually_nhds_iff.mp hN
  let D := max (C^2) (3 * Real.exp (ε*(N+3)))
  have hD : 1 ≤ D := (one_le_pow₀ hC).trans (le_max_left ..)
  refine ⟨D,2*ε,min r₁ r₂,N,hD,by positivity,lt_min hr₁ hr₂,?_⟩
  intro X k l n hl hu F W
  have hk : k < n := by omega
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have hv' := (@h₂ v (lt_of_lt_of_le hv (min_le_right ..)) n (by omega)).1
    exact ((pairNumerator_analytic Δ (XXZ.StringsIX.TraceLimit.middle X k n) v).div
      (matrixPairZ_joint_analytic Δ n v trivial) hv').differentiableAt.differentiableWithinAt
  · intro v hv
    obtain ⟨hZ,hb⟩ := @h₂ v (lt_of_lt_of_le hv (min_le_right ..)) n (by omega)
    unfold F middleRatio W
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hZ)]
    refine (norm_pairNumerator_le ..).trans ?_
    rw [(middle_place (U:=X) hk (freeExponent b z Δ)).2]
    refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
    have hcost := grow_power (D := D) (N := N) he (le_max_right ..) hu
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
      (norm_nonneg (matrixPairZ Δ n v))) (norm_nonneg (X k)) using 1
    ring
  · intro w hw
    have hreal := @h₁ w (lt_of_lt_of_le hw (min_le_left ..)) X n k ((l+1)/2) (by omega)
    unfold F middleRatio W realBulk
    rw [pairNumerator_ratio]
    have hl' : (l : ℝ) ≤ 2 * (((l+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : l ≤ 2*((l+1)/2))
    have he' : -γ*(((l+1)/2:ℕ):ℝ) ≤ -3*(2*ε*l) := by
      unfold ε
      nlinarith only [mul_le_mul_of_nonneg_left hl' hγ.le]
    refine hreal.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (Real.exp_le_exp.mpr he')
      (Real.exp_pos _).le (by positivity))
    calc
      C^(k+2) ≤ C^(2*(k+1)) := pow_le_pow_right₀ hC (by omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (le_max_left ..) _

#print axioms middle_ratio_window
end XXZ.AnnalsGibbs.Original
end
