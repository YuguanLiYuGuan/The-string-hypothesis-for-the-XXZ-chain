import Bridge.PressTBA
import StringsIX.TrIXPressure

/-!
L⁻¹ log Z_L → P for every Δ ≥ 0 from one statement of the literature on the infinite chain.

`Bridge.PressTBA` leaves the real analyticity of b ↦ p(b,z) as the only premise.  Here it is replaced by

* `ArakiAnalytic`: H. Araki, Gibbs states of a one dimensional quantum lattice, Comm. Math. Phys. 14 (1969) 120-157, on the mean
  free energy of chains with interactions of finite range, for spin 1/2 and nearest neighbours, or
* `BergamaschiChen B` for all B > 0 (`StringsIX.CompactIXCited`), two finite-volume estimates of the preprint arXiv:2510.08533v2;
  the analyticity then is `Unconditional.analytic_free` (`StringsIX.TrIXPressure`).

The existence of the limits L⁻¹ log Z_L is not taken from the literature; it is proved in `ClaudeTBAGapD18`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)

/-! ### Araki's theorem -/

/-- The operator h on the sites j ≠ k of a chain. -/
def bondOp {L : ℕ} (j k : Fin L) (h : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Matrix (Chain.Conf L) (Chain.Conf L) ℂ :=
  Matrix.of fun σ τ => if ∀ i, i ≠ j → i ≠ k → σ i = τ i then h (σ j, σ k) (τ j, τ k) else 0

/-- The sum of all translates, inside a chain of L sites with free ends, of a one-site term u and a two-site term h. -/
def chainX (u : Matrix Bool Bool ℂ) (h : Matrix (Bool × Bool) (Bool × Bool) ℂ) (L : ℕ) : Matrix (Chain.Conf L) (Chain.Conf L) ℂ :=
  ∑ j : Fin L, Chain.site j u + ∑ j : Fin L, ∑ k : Fin L, (if (j:ℕ) + 1 = k then bondOp j k h else 0)

/-- **Araki's theorem for spin 1/2 and nearest-neighbour interactions** (H. Araki, Gibbs states of a one dimensional quantum
lattice, Comm. Math. Phys. 14 (1969) 120-157): the mean free energy of a one-dimensional quantum lattice with interactions of
finite range is a real analytic function of the potential.  Specialized here to spin 1/2, to potentials with one-site terms and
terms of two neighbouring sites, to real lines (u + bu', h + bh') of Hermitian potentials and to chains with free ends: if
f(b) = lim L⁻¹ log Tr exp(Σ_j u_j(b) + Σ_j h_{j,j+1}(b)) for every real b, then f is real analytic on ℝ.  The existence of the
limit is a premise of the statement, not a part of its conclusion. -/
def ArakiAnalytic : Prop := ∀ (u u' : Matrix Bool Bool ℂ) (h h' : Matrix (Bool × Bool) (Bool × Bool) ℂ),
  u.IsHermitian → u'.IsHermitian → h.IsHermitian → h'.IsHermitian → ∀ f : ℝ → ℝ,
    (∀ b : ℝ, Tendsto (fun L : ℕ => Real.log (NormedSpace.exp (chainX (u + (b:ℂ) • u') (h + (b:ℂ) • h') L)).trace.re / L)
      atTop (𝓝 (f b))) → AnalyticOnNhd ℝ f univ

/-- The form of the theorem that contains the existence of the mean free energy implies `ArakiAnalytic`. -/
theorem arakiAnalytic_of_exists (H : ∀ (u u' : Matrix Bool Bool ℂ) (h h' : Matrix (Bool × Bool) (Bool × Bool) ℂ),
    u.IsHermitian → u'.IsHermitian → h.IsHermitian → h'.IsHermitian → ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f univ ∧
      ∀ b : ℝ, Tendsto (fun L : ℕ => Real.log (NormedSpace.exp (chainX (u + (b:ℂ) • u') (h + (b:ℂ) • h') L)).trace.re / L)
        atTop (𝓝 (f b))) : ArakiAnalytic := fun u u' h h' h1 h2 h3 h4 f hf => by
  obtain ⟨g, hg, hl⟩ := H u u' h h' h1 h2 h3 h4
  rwa [show f = g from funext fun b => tendsto_nhds_unique (hf b) (hl b)]

/-! ### The interaction of the chain -/

/-- 2H_{j,j+1}, the interaction of the exponent -b𝐇. -/
def hXXZ (Δ : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ := fun a c =>
  if a.1 ≠ a.2 ∧ c = (a.2, a.1) then 1 else if a = c ∧ a.1 ≠ a.2 then -Δ else 0

theorem hXXZ_herm (Δ : ℝ) : (hXXZ Δ).IsHermitian := by
  ext a c
  rw [Matrix.conjTranspose_apply]
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _⟩ <;> simp [hXXZ]

theorem bondOp_eq (Δ : ℝ) {L : ℕ} {j k : Fin L} (hjk : j ≠ k) : bondOp j k (hXXZ Δ) = (2:ℂ) • Chain.bond Δ 0 j k := by
  ext σ τ
  unfold Chain.bond Chain.sp Chain.sm Chain.sz bondOp
  rw [Matrix.of_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Chain.site_mul hjk]
  by_cases h : ∀ i, i ≠ j → i ≠ k → σ i = τ i
  · have h1 : (1 : Matrix (Chain.Conf L) (Chain.Conf L) ℂ) σ τ = if σ j = τ j ∧ σ k = τ k then 1 else 0 := by
      rw [Matrix.one_apply]
      congr 1
      refine propext ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => funext fun i => ?_⟩
      by_cases hj : i = j
      · rw [hj, e.1]
      by_cases hk : i = k
      · rw [hk, e.2]
      exact h i hj hk
    rw [h1]
    simp only [ite_eq_left h]
    cases σ j <;> cases σ k <;> cases τ j <;> cases τ k <;>
      simp [hXXZ, Chain.pauliX, Chain.pauliY, Chain.pauliZ] <;> ring_nf <;> simp
  · have h1 : (1 : Matrix (Chain.Conf L) (Chain.Conf L) ℂ) σ τ = 0 := Matrix.one_apply_ne fun e => h fun i _ _ => by rw [e]
    simp only [ite_eq_right h, h1]
    simp

theorem site_smul {L : ℕ} (j : Fin L) (c : ℂ) (m : Matrix Bool Bool ℂ) : Chain.site j (c • m) = c • Chain.site j m := by
  ext σ τ
  change (if _ then c * m _ _ else 0) = c * (if _ then m _ _ else 0)
  split_ifs <;> ring

theorem chainX_free (Δ b z : ℝ) (L : ℕ) :
    chainX (((-z/2 : ℝ) : ℂ) • Chain.pauliZ + (b:ℂ) • 0) (0 + (b:ℂ) • hXXZ Δ) L = Chain.freeX Δ b z L := by
  unfold chainX Chain.freeX Chain.num
  have e1 : ∀ j : Fin L, Chain.site j (((-z/2 : ℝ) : ℂ) • Chain.pauliZ + (b:ℂ) • 0) = (-z:ℂ) • Chain.sz j := fun j => by
    unfold Chain.sz
    rw [smul_zero, add_zero, show ((-z/2 : ℝ) : ℂ) • Chain.pauliZ = (-z:ℂ) • ((1/2 : ℂ) • Chain.pauliZ) by
      rw [smul_smul]; congr 1; push_cast; ring, site_smul]
  have e2 : ∀ j k : Fin L, (if (j:ℕ) + 1 = k then bondOp j k (0 + (b:ℂ) • hXXZ Δ) else 0) =
      ((2*b : ℝ) : ℂ) • (if (j:ℕ) + 1 = k then Chain.bond Δ 0 j k else 0) := fun j k => by
    by_cases h : (j:ℕ) + 1 = k
    · have hjk : j ≠ k := fun e => by rw [e] at h; omega
      rw [ite_eq_left h, ite_eq_left h]
      have h1 : bondOp j k (0 + (b:ℂ) • hXXZ Δ) = (b:ℂ) • bondOp j k (hXXZ Δ) := by
        ext σ τ
        unfold bondOp
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [h1, bondOp_eq Δ hjk, smul_smul]
      congr 1; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right h, smul_zero]
  simp_rw [e1, e2]
  rw [← Finset.smul_sum]
  simp_rw [← Finset.smul_sum]
  rw [add_comm, neg_smul, smul_neg]

/-- **Araki's theorem gives the real analyticity of b ↦ p(b,z) on ℝ**, for all real Δ and z.  The limit is the one of
`Chain.press_spec`. -/
theorem press_of_araki (H : ArakiAnalytic) (Δ z : ℝ) : AnalyticOnNhd ℝ (fun b => Chain.press Δ b z) univ := by
  have h1 : (((-z/2 : ℝ) : ℂ) • Chain.pauliZ).IsHermitian := by
    ext a c
    rw [Matrix.conjTranspose_apply]
    rcases a with _ | _ <;> rcases c with _ | _ <;> simp [Chain.pauliZ]
  refine H _ 0 0 (hXXZ Δ) h1 Matrix.isHermitian_zero Matrix.isHermitian_zero (hXXZ_herm Δ) _ fun b => ?_
  simp_rw [chainX_free]
  have h2 : Tendsto (fun L : ℕ => 2 * |b| * Chain.cb Δ / (L:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  rw [Real.dist_eq, le_div_iff₀ hL']
  refine le_trans (le_of_eq ?_) (Chain.press_spec Δ b z L)
  unfold Chain.logZ
  rw [← abs_of_pos hL', ← abs_mul, abs_of_pos hL']
  congr 1
  field_simp

/-! ### The estimates of Bergamaschi and Chen -/

section Clustering
open Distinct.ColumnTrace.Charge.Grid.Cumulant

/-- **Real analyticity of b ↦ p(b,z) on ℝ** for Δ ≥ 0 from the two finite-volume estimates of the preprint arXiv:2510.08533v2 at
the inverse temperatures of the links. -/
theorem press_analytic {Δ : ℝ} (hΔ : 0 ≤ Δ) (z : ℝ) (hc : ∀ t, BergamaschiChen (linkTemperature t z Δ)) :
    AnalyticOnNhd ℝ (fun b => Chain.press Δ b z) Set.univ := by
  intro b hb
  have h := Unconditional.analytic_free (weights_physical Δ) (weights_ne hΔ) (weights_value hΔ) z hc b hb
  refine ((Complex.reCLM.analyticAt _).comp h).congr (Eventually.of_forall fun t => ?_)
  change ((Gibbs.Bond.pressure t Δ z : ℝ) : ℂ).re = Chain.press Δ t z
  rw [Complex.ofReal_re, press_eq]

/-- Real analyticity of b ↦ p(b,z) at b = 0 for Δ ≥ 0, without hypotheses. -/
theorem press_analytic_zero {Δ : ℝ} (hΔ : 0 ≤ Δ) (z : ℝ) : AnalyticAt ℝ (fun b => Chain.press Δ b z) 0 := by
  have h := Unconditional.analytic_temperature hΔ z
  refine ((Complex.reCLM.analyticAt _).comp h).congr (Eventually.of_forall fun t => ?_)
  change ((Gibbs.Bond.pressure t Δ z : ℝ) : ℂ).re = Chain.press Δ t z
  rw [Complex.ofReal_re, press_eq]

end Clustering

/-! ### L⁻¹ log Z_L → P -/

theorem cos_rational {p s : ℕ} (hp : 0 < p) (hs : 2 * p ≤ s) : 0 ≤ Real.cos (π * (p / s)) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h2 : (p:ℝ)/s ≤ 1/2 := by
    rw [div_le_iff₀ hs']
    have : (2:ℝ) * p ≤ s := by exact_mod_cast hs
    linarith
  have h3 : 0 ≤ (p:ℝ)/s := by positivity
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;> nlinarith [Real.pi_pos]

section Limits
variable {J : ℝ} (hJ : J ≠ 0) (h hL hR φ : ℝ) (per : Bool)
include hJ

/-- **L⁻¹ log Z_L → P at Δ = 1 from Araki's theorem**, for free ends with fields and for the ring with a twist. -/
theorem lim_isotropic (H : ArakiAnalytic) {l : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))) :=
  lim_isotropic_of_analytic hJ h hL hR φ per (press_of_araki H 1) hl b z

/-- **L⁻¹ log Z_L → P for Δ > 1 from Araki's theorem**, for free ends with fields and for the ring with a twist. -/
theorem lim_easyAxis (H : ArakiAnalytic) {Δ : ℝ} (hΔ : 1 < Δ) {l : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))) :=
  lim_easyAxis_of_analytic hJ h hL hR φ per hΔ (press_of_araki H Δ) hl b z

/-- **L⁻¹ log Z_L → P for Δ = cos πα, 0 < α ≤ 1/2, rational or not, from Araki's theorem**, for free ends with fields and for the
ring with a twist. -/
theorem lim_easyPlane (H : ArakiAnalytic) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) :=
  lim_easyPlane_of_analytic hJ h hL hR φ per (fun z _ _ _ _ _ => press_of_araki H _ z) h0 h1 b z

/-- L⁻¹ log Z_L → P at Δ = 1 from the estimates of the preprint arXiv:2510.08533v2 at all temperatures. -/
theorem lim_isotropic_of_clustering (H : ∀ B, 0 < B → BergamaschiChen B) {l : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per 1 b z) atTop (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))) :=
  lim_isotropic_of_analytic hJ h hL hR φ per
    (fun z => press_analytic zero_le_one z fun t => H _ (linkTemperature_pos t z 1)) hl b z

/-- L⁻¹ log Z_L → P for Δ > 1 from the estimates of the preprint arXiv:2510.08533v2 at all temperatures. -/
theorem lim_easyAxis_of_clustering (H : ∀ B, 0 < B → BergamaschiChen B) {Δ : ℝ} (hΔ : 1 < Δ) {l : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per Δ b z) atTop (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ))
      (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))) :=
  lim_easyAxis_of_analytic hJ h hL hR φ per hΔ
    (fun z => press_analytic (by linarith) z fun t => H _ (linkTemperature_pos t z Δ)) hl b z

/-- L⁻¹ log Z_L → P for Δ = cos πα, 0 < α ≤ 1/2, from the estimates of the preprint arXiv:2510.08533v2 at all temperatures. -/
theorem lim_easyPlane_of_clustering (H : ∀ B, 0 < B → BergamaschiChen B) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Tendsto (Chain.freeE J h hL hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)) :=
  lim_easyPlane_of_analytic hJ h hL hR φ per (fun z _ _ _ hp hs =>
    press_analytic (cos_rational hp hs) z fun t => H _ (linkTemperature_pos t z _)) h0 h1 b z

end Limits

/-- **p = P for Δ = cos πα, 0 < α ≤ 1/2, from Araki's theorem**, for the function `Gibbs.Bond.pressure`, all real b and z: the
premise on p = P of `Bridge.chain_irrational` and `Bridge.chain_rational`. -/
theorem bond_easyPlane (H : ArakiAnalytic) {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (b z : ℝ) :
    Gibbs.Bond.pressure b (Real.cos (π * α)) z = Plane.Pr α b z :=
  (press_eq _ b z).symm.trans (press_easyPlane (fun _ _ _ _ _ => press_of_araki H _ z) h0 h1 b)

#print axioms arakiAnalytic_of_exists
#print axioms press_of_araki
#print axioms press_analytic
#print axioms press_analytic_zero
#print axioms lim_isotropic
#print axioms lim_easyAxis
#print axioms lim_easyPlane
#print axioms lim_isotropic_of_clustering
#print axioms lim_easyAxis_of_clustering
#print axioms lim_easyPlane_of_clustering
#print axioms bond_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge
end
