import StringsIX.CoreBulk
import StringsIX.ClusterIXTensor
import StringsIX.CenterLimit

/-! The centred sum of all translates of one matrix per block length.
Each block uses its own bulk expectation at the actual field. Reversing
the tensor order of its two *exterior identities* does not reflect the
block matrix. A reflected family of matrices would be a different X. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {b w z Δ B C γ δ J D : ℝ} {H : Product.State} {n k : ℕ}
  {X : (k : ℕ) → Physical (k+1)} {r : Bool}

def blockMean (X : (k : ℕ) → Physical (k+1)) (b w Δ : ℝ) : ℂ :=
  ∑' k, bulkMean (freeExponent b w Δ) (translates false X) k

def blockDifference (r : Bool) (X : (k : ℕ) → Physical (k+1))
    (b w Δ : ℝ) (n : ℕ) : Physical n :=
  mainTerm (translates r X n) n (blockMean X b w Δ)

theorem translates_order (r : Bool) (X : (k : ℕ) → Physical (k+1)) :
    translates r X = translates false X := by
  funext n k i
  have h := (pack_attach r i (X k)).trans (pack_attach false i (X k)).symm
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem blockDifference_order (r : Bool) (X : (k : ℕ) → Physical (k+1))
    (b w Δ : ℝ) (n : ℕ) :
    blockDifference r X b w Δ n = blockDifference false X b w Δ n := by
  unfold blockDifference
  rw [translates_order r]

theorem blockDifference_zero (r : Bool) (X : (k : ℕ) → Physical (k+1)) (b w Δ : ℝ) :
    blockDifference r X b w Δ 0 = 0 := by
  simp [blockDifference,mainTerm]

theorem block_local_returns (hX : ∀ k, Preserves (X k)) (hb : ∀ k, ‖X k‖ ≤ B)
    (he : ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    LocalReturns (freeExponent b w Δ) X B δ :=
  ⟨hX,hb,fun k => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (he k),
    fun k => (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (he k)⟩

/-- Uniform summable control of the individual coefficients. -/
theorem block_summable (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ w in 𝓝 z,
      let Z := bulkMean (freeExponent b w Δ) (translates false X)
      Summable Z ∧ ∀ k, ‖Z k‖ ≤ u k := by
  have hB := (norm_nonneg _).trans (hb 0)
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  obtain ⟨C,γ,hC,hg,hw⟩ := hu
  refine ⟨fun k => ((1+cutConstant J)*B) * Real.exp (-δ*k),?_,?_⟩
  · simp_rw [mul_comm (-δ),Real.exp_nat_mul]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))).mul_left _
  filter_upwards [hw,he,hJ] with w ha he' hj
  have hr := (block_local_returns hX hb he').xxz hB hj (translates_inserted false X)
  have ho := ha.1 X hX
  have hc := zero_le_one.trans hC
  exact ⟨hr.summable (free_self b w Δ) hd hc hg ho,hr.bulk (free_self b w Δ) hc hg ho⟩

theorem blockMean_continuous (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ContinuousAt (fun w => blockMean X b w Δ) z := by
  obtain ⟨u,hs,ht⟩ := block_summable hu hX hb hd he
  obtain ⟨C,γ,hC,hg,hw⟩ := hu
  let Z (w : ℝ) := bulkMean (freeExponent b w Δ) (translates false X)
  have hm : ∀ n k i, ‖translates false X n k i‖ ≤ B :=
    fun _ k i => (attach_norm false i (X k)).trans_le (hb k)
  have ho : ∀ᶠ w in 𝓝 z, OnePoint (freeExponent b w Δ) (translates false X) (Z w) C γ :=
    hw.mono fun _ ha => ha.1 X hX
  exact tendsto_tsum_of_dominated_convergence (f:=Z) hs
    (one_continuous hg (zero_le_one.trans hC) hm ho) (ht.mono fun _ ha => ha.2)

/-- One constant for the two adjoints, both tensor orders, all fields
near z and every positive volume. -/
theorem blockDifference_bound (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 1 ≤ n → ∀ r : Bool,
      let A := blockDifference r X b w Δ n
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
        D * (Real.sqrt n * (1 + Real.log n)^2) := by
  have hB := (norm_nonneg _).trans (hb 0)
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  obtain ⟨C,γ,hC,hg,hw⟩ := hu
  let D := Real.sqrt (passCost B C γ δ J)
  have hp : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨2*D+1,by positivity,?_⟩
  filter_upwards [hw,he,hJ] with w ha he' hj n hn r
  dsimp only
  rw [blockDifference_order]
  obtain ⟨h₁,h₂⟩ := xxz_norm false hn hB hd hC hg hj
    (block_local_returns hX hb he') (ha.1 X hX) (ha.2 n)
  refine (add_le_add h₁ h₂).trans ?_
  change D * Real.sqrt n * (1+Real.log n)^2 + D * Real.sqrt n * (1+Real.log n)^2 ≤ _
  rw [←two_mul,mul_assoc D,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem blockDifference_all (hu : uniformBulk b z Δ) (hX : ∀ k, Preserves (X k))
    (hb : ∀ k, ‖X k‖ ≤ B) (hd : 0 < δ)
    (he : ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (X k) +
      freeNorm (rootAt b w Δ) (X k)ᴴ ≤ B * Real.exp (-δ*k)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, ∀ r : Bool,
      let A := blockDifference r X b w Δ n
      freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤
        D * (Real.sqrt (1+n) * (1 + Real.log (1+n))^2) := by
  obtain ⟨D,hD,h⟩ := blockDifference_bound hu hX hb hd he
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with w hw n r
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [blockDifference_zero,freeNorm,weighted,square,hD.le]
  refine (hw n hn r).trans ?_
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_nonneg hn'
  gcongr <;> linarith

#print axioms XXZ.StringsIX.Resonance.Model.translates_order
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_order
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_zero
#print axioms XXZ.StringsIX.Resonance.Model.block_local_returns
#print axioms XXZ.StringsIX.Resonance.Model.block_summable
#print axioms XXZ.StringsIX.Resonance.Model.blockMean_continuous
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_bound
#print axioms XXZ.StringsIX.Resonance.Model.blockDifference_all
end XXZ.StringsIX.Resonance.Model
end
