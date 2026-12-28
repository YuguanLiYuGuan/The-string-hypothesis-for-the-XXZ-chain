import XXZ.PhaseThreePrimitivePolynomial
import XXZ.PhaseThreePrimitiveClearLimit

/-! At fixed z away from 0 and ±1 all spectral inverses used by the
fusion recursion exist for sufficiently small q. The extra clearing
polynomial has constant coefficient one, so interpolation then gives
the limits of the original test coefficients. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n j H d : ℕ} {p : ℕ → Line n} {z : ℂ} {S : Set ℂ} {B K : ℂ[X]}
  {P : Line n → ℂ[X]} {D : List Factor}

theorem goodPoint_of_norm (p : Line n) (hp : z ≠ 1) (hm : z ≠ -1)
    (hi : ‖p.q‖ < ‖z‖) (hi' : ‖p.q‖*‖z‖ < 1) : GoodPoint p z := by
  intro a
  by_cases ha : a = 0
  · rw [ha,zpow_zero,one_mul]
    refine ⟨fun h => hm ?_,sub_ne_zero.mpr hp.symm⟩
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  have hne : ‖p.q^a*z‖ ≠ 1 := by
    rw [norm_mul]
    cases a with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast,zpow_natCast,norm_pow]
      exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one (norm_nonneg _) p.q_lt.le (show k ≠ 0 from fun h => ha (by rw [h]; rfl)))
        (norm_nonneg _)) hi').ne
    | negSucc k =>
      rw [zpow_negSucc,norm_inv,norm_pow]
      intro e
      have hn := pow_ne_zero (k+1) (norm_ne_zero_iff.mpr p.q_ne)
      have e' := congrArg (fun z => ‖p.q‖^(k+1) * z) e
      rw [mul_inv_cancel_left₀ hn,mul_one] at e'
      exact (lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) p.q_lt.le
        (Nat.succ_ne_zero k)) hi).ne e'.symm
  constructor
  · intro e
    have hx : p.q^a*z = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
    exact hne (by rw [hx,norm_neg,norm_one])
  · intro e
    exact hne (by rw [← sub_eq_zero.mp e,norm_one])

private theorem eventually_good (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hz : z ≠ 0) (hp : z ≠ 1) (hm : z ≠ -1) : ∀ᶠ i in atTop, GoodPoint (p i) z := by
  have hl := hq.norm
  rw [norm_zero] at hl
  have h₁ := hl.mul_const ‖z‖
  rw [zero_mul] at h₁
  filter_upwards [hl.eventually (gt_mem_nhds (norm_pos_iff.mpr hz)),
    h₁.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  exact goodPoint_of_norm (p i) hp hm hi hi'

theorem polynomial_limit (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hP : ∀ x, (P x).natDegree ≤ d ∧
      (P x : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded x j D ∧
      ∀ z, GoodPoint x z → (P x).eval z = K.eval z * ((clearPoly x D).eval z * value x j z))
    (hH : H ≤ 2*n)
    (ht : ∀ z ∈ S, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * value (p i) j z)
      atTop (𝓝 (z^(2*n-H)*B.eval z)))
    : ∀ z ∈ S \ {0,1,-1}, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * (P (p i)).eval z)
      atTop (𝓝 (K.eval z * (z^(2*n+offset D-H)*B.eval z))) := by
  intro z hz
  have hsz := hz.1
  obtain ⟨hz,hp,hm⟩ := (show z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 by simpa using hz.2)
  have ht' := ((clearPoly_limit hq D z).mul (ht z hsz)).const_mul (K.eval z)
  rw [← mul_assoc (z ^ offset D),← pow_add,show offset D + (2*n-H) = 2*n+offset D-H by omega]
    at ht'
  apply ht'.congr'
  filter_upwards [eventually_good hq hz hp hm] with i hi
  rw [(hP (p i)).2.2 z hi]
  ring

theorem polynomial_bound (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hP : ∀ x, (P x).natDegree ≤ d ∧
      (P x : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded x j D ∧
      ∀ z, GoodPoint x z → (P x).eval z = K.eval z * ((clearPoly x D).eval z * value x j z))
    (ht : ∀ z ∈ S, ∃ c : ℝ, ∀ᶠ i in atTop, ‖value (p i) j z‖ ≤ c)
    : ∀ z ∈ S \ {0,1,-1}, ∃ c : ℝ, ∀ᶠ i in atTop, ‖(P (p i)).eval z‖ ≤ c := by
  intro z hz
  obtain ⟨c,hc⟩ := ht z hz.1
  obtain ⟨hn,hp,hm⟩ := (show z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 by simpa using hz.2)
  have hl := (clearPoly_limit hq D z).norm.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨‖K.eval z‖ * ((‖z^offset D‖+1) * c),?_⟩
  filter_upwards [eventually_good hq hn hp hm,hc,hl] with i hi h g
  rw [(hP (p i)).2.2 z hi,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul g h (norm_nonneg _) (by positivity)) (norm_nonneg _)

private theorem point_limit (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hK : K.coeff 0 = 1)
    (hP : ∀ x, (P x).natDegree ≤ d ∧
      (P x : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded x j D ∧
      ∀ z, GoodPoint x z → (P x).eval z = K.eval z * ((clearPoly x D).eval z * value x j z))
    (hH : H ≤ 2*n) (hS : S.Infinite)
    (ht : ∀ z ∈ S, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * value (p i) j z)
      atTop (𝓝 (z^(2*n-H)*B.eval z)))
    (k : Fin (4*(2*n)+1)) :
    Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * test (p i) j D k) atTop
      (𝓝 (shifted B H ((k:ℤ)-↑(2*n)))) := by
  apply test_tendsto (P := fun i => P (p i))
    (hS.sdiff (show ({0,1,-1} : Set ℂ).Finite by simp)) hH hK
    (Eventually.of_forall fun i => (hP (p i)).1)
    (Eventually.of_forall fun i => (hP (p i)).2.1)
  exact polynomial_limit hq hP hH ht

private theorem point_bound (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (hK : K.coeff 0 = 1)
    (hP : ∀ x, (P x).natDegree ≤ d ∧
      (P x : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded x j D ∧
      ∀ z, GoodPoint x z → (P x).eval z = K.eval z * ((clearPoly x D).eval z * value x j z))
    (hS : S.Infinite) (ht : ∀ z ∈ S, ∃ c : ℝ, ∀ᶠ i in atTop, ‖value (p i) j z‖ ≤ c)
    (k : Fin (4*(2*n)+1)) :
    ∃ c : ℝ, ∀ᶠ i in atTop, ‖test (p i) j D k‖ ≤ c := by
  apply test_bounded (P := fun i => P (p i))
    (hS.sdiff (show ({0,1,-1} : Set ℂ).Finite by simp)) hK
    (Eventually.of_forall fun i => (hP (p i)).1)
    (Eventually.of_forall fun i => (hP (p i)).2.1)
  exact polynomial_bound hq hP ht

theorem interpolation (n j : ℕ) :
    ∃ D : List Factor, ∀ p : ℕ → Line n, Tendsto (fun i => (p i).q) atTop (𝓝 0) →
      (∀ (H : ℕ) (B : ℂ[X]) (S : Set ℂ), H ≤ 2*n → S.Infinite →
        (∀ z ∈ S, Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * value (p i) j z)
          atTop (𝓝 (z^(2*n-H)*B.eval z))) →
        ∀ k : Fin (4*(2*n)+1), Tendsto (fun i => (p i).q ^ (-(H:ℤ)) * test (p i) j D k)
          atTop (𝓝 (shifted B H ((k:ℤ)-↑(2*n))))) ∧
      (∀ S : Set ℂ, S.Infinite →
        (∀ z ∈ S, ∃ c : ℝ, ∀ᶠ i in atTop, ‖value (p i) j z‖ ≤ c) →
        ∀ k : Fin (4*(2*n)+1), ∃ c : ℝ, ∀ᶠ i in atTop, ‖test (p i) j D k‖ ≤ c) := by
  obtain ⟨D,K,d,P,hK,hP⟩ := uniform_polynomial n j
  exact ⟨D,fun _ hq => ⟨fun _ _ _ => point_limit hq hK hP,fun _ => point_bound hq hK hP⟩⟩

end XXZ.Step61.Fixed.Comparison.Fused
