import AnnalsGibbs.CovLimit

/-! At fixed radius, the maximum lengths of the two supports are fixed.
In the second estimate of eq:cluster, C here absorbs the prefactor
C₀^(d₁+d₂+1) and D accounts for both lengths and offsets. Loc is the
test class of observables supported on the indicated intervals and
preserving particle number. It may depend on the radius. The bound is
applied to the adjoint of the first observable and the second one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d : ℕ} {K : Physical n} {H : Product.State} {r : Bool}

def ExponentialCovariance (H : Product.State) (d : ℕ)
    (Loc : ∀ n, Site d n → Physical n → Prop) : Prop :=
  ∃ (D : ℕ) (C γ : ℝ), 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ n in atTop,
    ∀ (m : ℕ) (i j : Site d n) (X Y : Physical n), Loc n i X → Loc n j Y →
      (i.val + (D+m) < j.val ∨ j.val + (D+m) < i.val) →
      ‖connected (H n) X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-γ * m)

theorem far_of_exponential {Loc : ∀ n, Site d n → Physical n → Prop}
    {A : ∀ n, Site d n → Physical n} {B : ℝ} (hb : 0 ≤ B)
    (hA : ∀ᶠ n in atTop, ∀ i, ‖A n i‖ ≤ B)
    (hl : ∀ᶠ n in atTop, ∀ i, Loc n i (A n i))
    (hc : ExponentialCovariance H d Loc) : FarCovariance H d A := by
  intro ε hε
  obtain ⟨D, C, γ, hC, hγ, h⟩ := hc
  have hm : Tendsto (fun m : ℕ => γ * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hγ
  have he : Tendsto (fun m : ℕ => Real.exp (-γ * m)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)
  have hs : Tendsto (fun m : ℕ => C * B * B * Real.exp (-γ * m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (C * B * B)
  obtain ⟨m, hm'⟩ := (hs.eventually_le_const hε).exists
  refine ⟨D + m, ?_⟩
  filter_upwards [hA, hl, h] with n hn hl' h'
  intro i j hij
  refine (h' m i j _ _ (hl' i) (hl' j) hij).trans (le_trans ?_ hm')
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (hn i) hC) (hn j)
      (norm_nonneg _) (mul_nonneg hC hb)) (Real.exp_pos _).le

theorem clustering_of_local {A : ℕ → ∀ n, Site d n → Physical n}
    {Loc : ℕ → ∀ n, Site d n → Physical n → Prop} {B : ℝ}
    (hh : ∀ n, IsSelfAdjoint (H n)) (hb : 0 ≤ B)
    (hA : ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i, ‖A R n i‖ ≤ B)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i,
      ‖centred H r d n i - A R n i‖ ≤ ε)
    (hl : ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i, Loc R n i (A R n i))
    (hc : ∀ᶠ R in atTop, ExponentialCovariance H d (Loc R)) : Clustering H r d := by
  refine clustering_of_approx hh hb hA ha ?_
  filter_upwards [hA, hl, hc] with R hR hR' hR''
  exact far_of_exponential hb hR hR' hR''

#print axioms far_of_exponential
#print axioms clustering_of_local
end XXZ.AnnalsGibbs.Gibbs
end
