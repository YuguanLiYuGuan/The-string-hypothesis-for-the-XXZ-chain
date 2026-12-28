import Bridge.EndsAxis
import Bridge.Rows
import StringsIX.SplitIXDerLaw

/-!
Interface with StringsIX at Δ ≥ 1: Proposition 3.2 for the Gibbs law of the finite chains.

`Inversion.Control` is the form of Proposition 3.2 in StringsIX: an exponentially small mean and an exponentially small bound that
holds with probability tending to 1.  For the law Σ_i p_L(i) δ_i it implies `ProbZero` (`control_prob`).  With the identities of
`Bridge.EndsAxis` this gives the premise `Inv.EstP` of Section 3.2 for every D ≥ 2, for the Gibbs law of the vectors of every
orthonormal basis of joint eigenvectors of the transfer matrices in the sectors N = m_L (`estP_isotropic`, `estP_easyAxis`):
Δ = 1 and Δ = cosh t > 1, periodic chains with a twist and open chains with two end fields, every real b, every sequence m_L with
ε ≤ m_L/L ≤ 1 - ε.  The weights are e^{-bE}, where E are the eigenvalues of the reduced Hamiltonian (`levels_isotropic`,
`levels_easyAxis`).

The last part states in which form (3.14) in the terms of StringsIX implies the premise `Inv.EstDer`: as an estimate of the
absolute mean, `SplitIX.InMean` (`estDer_isotropic`, `estDer_easyAxis`), or as `SplitIX.Conclusion`, the conclusion of
`SplitIX.thermal` for the hyperbolic weight (`der_isotropic`, `der_easyAxis`), for the factors of `Bridge.EndsAxis`.  The first
form is proved in `Bridge.AxisSplitThm`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Inversion.Reorder.Fusion (SineEnds RatEnds)
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open StringsIX.Resonance.Opp.General (scale)

/-! ### Exponential control and convergence in probability -/

section Control
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
  {w : StringsIX.Prob.Weights ι}

/-- The probability that sup_K ‖F‖ ≥ ε is at most the weight of the exceptional set of `Inversion.bad` for every t < ε. -/
theorem lawM_le_bad {L : ℕ} {F : ι L → ℂ → ℂ} {K : Set ℂ} {ε t : ℝ} (h : t < ε) :
    lawM w L {i | ∃ ζ ∈ K, ε ≤ ‖F i ζ‖} ≤ ENNReal.ofReal (Inversion.bad (w.p L) F K t) := by
  classical
  set S : Set (ι L) := {i | ∃ ζ ∈ K, ε ≤ ‖F i ζ‖} with hS
  have h1 : lawM w L S = ∑ i, ENNReal.ofReal (w.p L i) * S.indicator 1 i := by
    rw [← lint_lawM, lintegral_indicator_one (MeasurableSet.of_discrete)]
  rw [h1]
  unfold Inversion.bad
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => w.pos L i, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · have h2 : ∃ ζ ∈ K, t < ‖F i ζ‖ := by
      obtain ⟨ζ, hζ, h4⟩ := hi
      exact ⟨ζ, hζ, h.trans_le h4⟩
    rw [indicator_of_mem hi, Pi.one_apply, mul_one, ite_eq_left h2]
  · rw [indicator_of_notMem hi, mul_zero]; exact zero_le

/-- **`Inversion.Control` on a neighbourhood of every compact set implies `Inv.ProbZero`** for the law Σ_i p_L(i) δ_i. -/
theorem control_prob {U : Set ℂ} {f : ∀ L, ι L → ℂ → ℂ}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ (W : Set ℂ) (γ : ℝ), K ⊆ W ∧ Inversion.Control w.p f W γ) :
    Inv.ProbZero (lawM w) U f := by
  intro K hK hKU ε hε
  obtain ⟨W, γ, hW, hγ, -, hb⟩ := h K hK hKU
  have h1 := ENNReal.tendsto_ofReal (hb K hW hK)
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun L => zero_le) ?_
  have h2 : Tendsto (fun L : ℕ => Real.exp (-(γ/2) * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with L hL
  exact lawM_le_bad hL
end Control

/-! ### The Gibbs law of a joint eigenbasis -/

section Law
open Q.Generic Gibbs Gibbs.Bond
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {per : Bool} {t a g b Δ : ℝ}

/-- The reduced Hamiltonian -(2/J)(H - h(N - L/2)) of the chain of L sites at the anisotropy Δ: periodic with the twist angle a,
or open with the end fields a, g in units of J. -/
def reducedD (Δ : ℝ) (per : Bool) (a g : ℝ) (L : ℕ) : Product.Physical L :=
  match per with
  | true => reduced Δ 0 0 a true L
  | false => reduced Δ a g 0 false L

/-- The mean values E of the reduced Hamiltonian in the vectors of the bases V_L of the sectors N = m_L. -/
def levelsD (Δ : ℝ) (per : Bool) (a g : ℝ) (V : ∀ L, Frame L (m L)) (L : ℕ) (i : Sector L (m L)) : ℝ :=
  (dotProduct (star (liftVector (spinBasis (V L) i)).ofLp)
    ((reducedD Δ per a g L).mulVec (liftVector (spinBasis (V L) i)).ofLp)).re

/-- For Δ > 1 the vectors of a joint eigenbasis of the transfer matrices are eigenvectors of the reduced Hamiltonian with the
eigenvalues `levelsD`, L ≥ 2. -/
theorem levels_easyAxis (ht : 0 < t) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L)) {L : ℕ} (hL : 2 ≤ L)
    (i : Sector L (m L)) : (reducedD (Real.cosh t) per a g L).mulVec (liftVector (spinBasis (V L) i)).ofLp =
      (levelsD (Real.cosh t) per a g V L i : ℂ) • (liftVector (spinBasis (V L) i)).ofLp := by
  cases per
  · exact (SineEnds.mk t a g).reduced_action ht hL (lift_unit (spinBasis (V L)) i) ((JointZ.sine ht h).1 L i).1
  · exact (JointZ.trig ht h).2.1 L hL i

/-- For Δ = 1 the same, for all large L. -/
theorem levels_isotropic (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) :
    ∀ᶠ L in atTop, ∀ i, (reducedD 1 per a g L).mulVec (liftVector (spinBasis (V L) i)).ofLp =
      (levelsD 1 per a g V L i : ℂ) • (liftVector (spinBasis (V L) i)).ofLp := by
  cases per
  · exact (JointZ.rat h).2.1
  · refine (Inversion.Reorder.Fusion.Twisted.Linear.energy_on_basis (JointZ.lin h)).mono fun L hL i => (hL i).trans ?_
    unfold Inversion.Reorder.Fusion.Twisted.energy
    rw [Real.cos_zero]
    rfl

variable [∀ L, Nonempty (Sector L (m L))]

/-- The Gibbs law on the vectors of the bases V_L of the sectors N = m_L at the anisotropy Δ, with the weights e^{-bE}. -/
def gibbsD (Δ : ℝ) (per : Bool) (a g : ℝ) (V : ∀ L, Frame L (m L)) (b : ℝ) (L : ℕ) : Measure (Sector L (m L)) :=
  lawM (StringsIX.Boundary.thermal b (levelsD Δ per a g V)) L

instance (L : ℕ) : IsProbabilityMeasure (gibbsD Δ per a g V b L) := lawM_univ _ (Gibbs.sum_boltzmann _)

/-- For Δ = cos t this is the law `gibbs` of `Bridge.Rows`. -/
theorem gibbsD_cos : gibbsD (Real.cos t) per a g V b = gibbs per t a g V b := by
  have h1 : levelsD (Real.cos t) per a g V = StringsIX.Resonance.Opp.General.levels per t a g V := by
    funext L i
    cases per <;> rfl
  funext L
  unfold gibbsD gibbs StringsIX.Resonance.Opp.General.law
  rw [h1]

/-! ### Proposition 3.2 -/

omit [∀ L, Nonempty (Sector L (m L))] in
theorem control_mono {ι : ℕ → Type} [∀ L, Fintype (ι L)] {p : ∀ L, ι L → ℝ} {F : ∀ L, ι L → ℂ → ℂ} {W W' : Set ℂ} {γ : ℝ}
    (h : Inversion.Control p F W γ) (hW : W' ⊆ W) : Inversion.Control p F W' γ :=
  ⟨h.1, h.2.1.imp fun _ hC => hC.mono fun _ h1 z hz => h1 z (hW hz), fun K hK => h.2.2 K (hK.trans hW)⟩

theorem closed_sin : IsClosed {x | Real.sin x = 0} := isClosed_eq Real.continuous_sin continuous_const

/-- **Proposition 3.2 for Δ = cosh t > 1 in the form of StringsIX**, both kinds of ends, for the prescribed basis: p_D - 1 is
exponentially small in mean and in probability near every compact subset of the strip. -/
theorem control_easyAxis (ht : 0 < t) (b : ℝ) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) (M : ℕ) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ Inv.offLines t {x | Real.sin x = 0}) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ W ⊆ Inv.offLines t {x | Real.sin x = 0} ∧ ∃ γ : ℝ,
      Inversion.Control (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V)).p
        (fun L i ζ => prodSin per M L t a g (f L i) ζ - 1) W γ := by
  cases per
  · have hp : (SineEnds.mk t a g).probabilityH (-2) 0 b (lifted V) =
        (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) false a g V)).p := by
      rw [SineEnds.probabilityH_eq, show -(-2)*b/2 = b by ring]
      rfl
    obtain ⟨W, h1, h2, h3, -, γ, h4⟩ := (SineEnds.mk t a g).compact_basis (JointZ.sine ht h) (-2) 0 b hm hi ht M K hK
      (hKU.trans (domain_sin t a g).le)
    rw [hp] at h4
    exact ⟨W, h1, h2, h3.trans (domain_sin t a g).ge, γ, h4⟩
  · have hp : Inversion.Reorder.Fusion.Twisted.Trig.probabilityH t a (-2) 0 b (lifted V) =
        (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) true a g V)).p := by
      rw [Inversion.Reorder.Fusion.Twisted.Trig.probabilityH_eq, show -(-2)*b/2 = b by ring]
      rfl
    obtain ⟨W, h1, h2, -, -, γ, h4⟩ := Inversion.Reorder.Fusion.Twisted.Trig.on_compact_for_basis (JointZ.trig ht h) hm hi
      (-2) 0 b M hK (hKU.trans (domain_trig t))
    rw [hp] at h4
    exact ⟨W ∩ Inv.offLines t {x | Real.sin x = 0}, h1.inter (Inv.offLines_open t closed_sin), subset_inter h2 hKU,
      inter_subset_right, γ, control_mono h4 inter_subset_left⟩

/-- **Proposition 3.2 for Δ = 1 in the form of StringsIX**, both kinds of ends, for the prescribed basis. -/
theorem control_isotropic (b : ℝ) (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) (M : ℕ) (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ Inv.offLines 1 {0}) :
    ∃ W : Set ℂ, IsOpen W ∧ K ⊆ W ∧ W ⊆ Inv.offLines 1 {0} ∧ ∃ γ : ℝ,
      Inversion.Control (StringsIX.Boundary.thermal b (levelsD 1 per a g V)).p
        (fun L i ζ => prodRat per M L a g (f L i) ζ - 1) W γ := by
  cases per
  · have hp : (RatEnds.mk a g).probabilityH (-2) 0 b (lifted V) =
        (StringsIX.Boundary.thermal b (levelsD 1 false a g V)).p := by
      rw [RatEnds.probabilityH_eq, show -(-2)*b/2 = b by ring]
      rfl
    obtain ⟨W, h1, h2, h3, -, γ, h4⟩ := (RatEnds.mk a g).compact_basis (JointZ.rat h) (-2) 0 b hm hi M K hK
      (hKU.trans domain_rat.le)
    rw [hp] at h4
    exact ⟨W, h1, h2, h3.trans domain_rat.ge, γ, h4⟩
  · have hp : Inversion.Reorder.Fusion.Twisted.probabilityH 0 a (-2) 0 b (lifted V) =
        (StringsIX.Boundary.thermal b (levelsD 1 true a g V)).p := by
      rw [Inversion.Reorder.Fusion.Twisted.probabilityH_eq, show -(-2)*b/2 = b by ring]
      funext L
      unfold Inversion.Reorder.Fusion.Twisted.prob Inversion.Reorder.Fusion.Twisted.energy
      rw [Real.cos_zero]
      rfl
    obtain ⟨W, h1, h2, h3, -, γ, h4⟩ := Inversion.Reorder.Fusion.Twisted.Linear.on_compact_for_basis (JointZ.lin h) (-2) 0 b
      hm hi M hK (hKU.trans domain_rat.le)
    rw [hp] at h4
    exact ⟨W, h1, h2, h3.trans domain_rat.ge, γ, h4⟩

/-- **(P1), Proposition 3.2 at Δ = cosh t > 1**, for the Gibbs law e^{-bE} on the vectors of every orthonormal basis of joint
eigenvectors of the transfer matrices in the sectors N = m_L: p_D(ζ - Dη) → 1 in probability, uniformly on the compact subsets of
|Im ζ| < t, sin Re ζ ≠ 0, for every D ≥ 2, every real b, periodic chains with a twist and open chains with two end fields. -/
theorem estP_easyAxis (ht : 0 < t) (b : ℝ) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) {D : ℕ} (hD : 2 ≤ D) :
    Inv.EstP (gibbsD (Real.cosh t) per a g V b) t 0 t {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (t * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sin Complex.cos t L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have h1 := control_prob (w := StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
    (f := fun L i ζ => prodSin per M L t a g (f L i) ζ - 1) fun K hK hKU => by
      obtain ⟨W, -, h2, -, γ, h3⟩ := control_easyAxis ht b h hm hi M K hK hKU
      exact ⟨W, γ, h2, h3⟩
  intro K hK hKU ε hε
  refine (h1 K hK hKU ε hε).congr fun L => ?_
  simp only [(quot_wron_sin per M L t a g _ _).1]
  rfl

/-- **(P1), Proposition 3.2 at Δ = 1**, for the Gibbs law e^{-bE} on the vectors of every orthonormal basis of joint eigenvectors
of the transfer matrices in the sectors N = m_L: p_D(ζ - iD) → 1 in probability, uniformly on the compact subsets of |Im ζ| < 1,
Re ζ ≠ 0, for every D ≥ 2, every real b, periodic chains with a twist and open chains with two end fields. -/
theorem estP_isotropic (b : ℝ) (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) {D : ℕ} (hD : 2 ≤ D) :
    Inv.EstP (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => Inv.fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have h1 := control_prob (w := StringsIX.Boundary.thermal b (levelsD 1 per a g V))
    (f := fun L i ζ => prodRat per M L a g (f L i) ζ - 1) fun K hK hKU => by
      obtain ⟨W, -, h2, -, γ, h3⟩ := control_isotropic b h hm hi M K hK hKU
      exact ⟨W, γ, h2, h3⟩
  intro K hK hKU ε hε
  refine (h1 K hK hKU ε hε).congr fun L => ?_
  simp only [(quot_wron_rat per M L a g _ _).1]
  rfl
end Law

/-! ### (3.14) -/

section Der
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : StringsIX.Prob.Weights ι} {U : Set ℂ} {s : ℕ → ℝ} {A B P : Sigma ι → ℂ → ℂ}
  {H : ℕ → ℂ → ℂ} {G d : ℂ → ℂ}

/-- The conclusion of (3.14) in StringsIX and p_D → 1 in mean give E|(AB' - A'B)/(2sH) - p_D d_D| → 0. -/
theorem inMean_of_conclusion (ho : IsOpen U) (h1 : StringsIX.SplitIX.Conclusion w U s A B H P G d)
    (h2 : StringsIX.SplitIX.InMean w U fun n ζ => P n ζ - 1) : StringsIX.SplitIX.InMean w U fun n ζ =>
      StringsIX.SplitIX.difference (s n.1) (A n) (B n) (H n.1) ζ - P n ζ * d ζ := by
  have h3 : TendstoLocallyUniformlyOn (fun _ : ℕ => d) d atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    exact fun ε hε _ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε⟩
  refine (((h1.meanB.sub h1.meanA).mul_const (1/2 : ℂ)).sub (h2.product ho h1.holomorphic.continuousOn h3)).congr
    (Eventually.of_forall fun L i ζ _ => ?_)
  dsimp only
  unfold StringsIX.SplitIX.weightedB StringsIX.SplitIX.weightedA StringsIX.SplitIX.difference
  ring
end Der

section Hol
variable (per : Bool) (M L : ℕ) (t b g : ℝ) {τ : ℂ → ℂ}

theorem prodSin_hol (hτ : ∀ u, AnalyticAt ℂ τ u) :
    DifferentiableOn ℂ (prodSin per M L t b g τ) (Inv.offLines t {x | Real.sin x = 0}) := by
  cases per
  · have h1 : ∀ u, AnalyticAt ℂ (SineEnds.rescale L τ) u := fun u =>
      analyticAt_const.mul ((hτ _).comp (by fun_prop : AnalyticAt ℂ (fun z => z*Complex.I) u))
    have h2 : DifferentiableOn ℂ ((SineEnds.mk t b g).start M) (Inv.offLines t {x | Real.sin x = 0}) := by
      unfold SineEnds.start; fun_prop
    have h3 : MapsTo ((SineEnds.mk t b g).start M) (Inv.offLines t {x | Real.sin x = 0}) {v | Real.sin (2*v.im) ≠ 0} :=
      fun ζ hζ => (((SineEnds.mk t b g).in_strip M ζ).2 (domain_sin t b g ▸ hζ)).1
    have h4 : DifferentiableOn ℂ ((SineEnds.mk t b g).P L (M+2) (SineEnds.rescale L τ)) {v | Real.sin (2*v.im) ≠ 0} :=
      (SineEnds.mk t b g).P_holomorphic (fun v hv => hv) h1 L (M+2)
    exact h4.comp h2 h3
  · have h2 : DifferentiableOn ℂ (Inversion.Reorder.Fusion.Twisted.start M t) (Inv.offLines t {x | Real.sin x = 0}) := by
      unfold Inversion.Reorder.Fusion.Twisted.start; fun_prop
    have h3 : MapsTo (Inversion.Reorder.Fusion.Twisted.start M t) (Inv.offLines t {x | Real.sin x = 0})
        {v | Real.sin v.re ≠ 0} := fun ζ hζ => by
      change Real.sin (Inversion.Reorder.Fusion.Twisted.start M t ζ).re ≠ 0
      rw [Inversion.Reorder.Fusion.Twisted.Trig.start_re]
      exact (domain_trig t hζ).1
    have h4 : DifferentiableOn ℂ (Inversion.Reorder.Fusion.Twisted.Trig.P t b L (M+2) τ) {v | Real.sin v.re ≠ 0} :=
      Inversion.Reorder.Fusion.Twisted.Trig.P_holomorphic t b (fun v hv => hv) hτ L (M+2)
    exact h4.comp h2 h3

theorem prodRat_hol (hτ : ∀ u, AnalyticAt ℂ τ u) : DifferentiableOn ℂ (prodRat per M L b g τ) (Inv.offLines 1 {0}) := by
  have h0 : ∀ ζ ∈ Inv.offLines 1 {0}, (Inversion.Reorder.Fusion.Twisted.Linear.start M ζ).re ≠ 0 := fun ζ hζ =>
    Inversion.Reorder.Fusion.Twisted.Linear.start_re M hζ.2
  have h2 : DifferentiableOn ℂ (Inversion.Reorder.Fusion.Twisted.Linear.start M) (Inv.offLines 1 {0}) := by
    unfold Inversion.Reorder.Fusion.Twisted.Linear.start; fun_prop
  cases per
  · exact ((RatEnds.mk b g).P_holomorphic (U := {v | v.re ≠ 0}) (fun v hv => hv) hτ L (M+2)).comp h2 h0
  · refine DifferentiableOn.comp (t := {v : ℂ | v.re ≠ 0}) (g := Inversion.Reorder.Fusion.Twisted.Linear.P b L (M+2) τ)
      (fun v hv => ?_) h2 h0
    exact (Inversion.Reorder.Fusion.Twisted.Linear.P_analytic b hv hτ L (M+2)).differentiableAt.differentiableWithinAt
end Hol

section Law
open Gibbs.Bond
variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {per : Bool} {t a g b : ℝ}
  [∀ L, Nonempty (Sector L (m L))]

/-- Proposition 3.2 for Δ = cosh t > 1 in absolute mean. -/
theorem inMean_easyAxis (ht : 0 < t) (b : ℝ) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) (M : ℕ) : StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
      (Inv.offLines t {x | Real.sin x = 0}) fun n ζ => prodSin per M n.1 t a g (f n.1 n.2) ζ - 1 :=
  StringsIX.SplitIX.InMean.of_controls (Eventually.of_forall fun L i =>
    (prodSin_hol per M L t a g ((h L).analytic i)).sub (differentiableOn_const 1)) (control_easyAxis ht b h hm hi M)

/-- Proposition 3.2 for Δ = 1 in absolute mean. -/
theorem inMean_isotropic (b : ℝ) (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) (M : ℕ) : StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD 1 per a g V))
      (Inv.offLines 1 {0}) fun n ζ => prodRat per M n.1 a g (f n.1 n.2) ζ - 1 :=
  StringsIX.SplitIX.InMean.of_controls (Eventually.of_forall fun L i =>
    (prodRat_hol per M L a g ((h L).analytic i)).sub (differentiableOn_const 1)) (control_isotropic b h hm hi M)

/-- **(3.14) for Δ > 1 in the terms of StringsIX implies the premise `Inv.EstDer`**: the mean of |(AB' - A'B)/(2rLH) - p_D d_D|
tends to zero for the factors A, B, H, p_D of `Bridge.EndsAxis`. -/
theorem estDer_easyAxis {M : ℕ} {d : ℂ → ℂ}
    (h : StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
      (Inv.offLines t {x | Real.sin x = 0}) fun n ζ => StringsIX.SplitIX.difference (scale per n.1)
        (factorSin per M n.1 t a g (f n.1 n.2) 0) (factorSin per M n.1 t a g (f n.1 n.2) 1) (denSin per M n.1 t a g) ζ -
          prodSin per M n.1 t a g (f n.1 n.2) ζ * d ζ) :
    Inv.EstDer (gibbsD (Real.cosh t) per a g V b) t 0 t {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (t * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sin Complex.cos t L (f L i)) (M+2) (fun L => (ends per a g).r * L) d := by
  have h1 := mean_zero h (g := fun ζ => ζ) continuousOn_id (mapsTo_id _)
  intro K hK hKU
  refine (h1 K hK hKU).congr fun L => ?_
  refine iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun i => ?_
  congr 1
  dsimp only
  have e1 := (quot_wron_sin per M L t a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_sin per M L t a g (f L i) ζ).1, e1, ends_r per a g L]

/-- **(3.14) for Δ = 1 in the terms of StringsIX implies the premise `Inv.EstDer`.** -/
theorem estDer_isotropic {M : ℕ} {d : ℂ → ℂ}
    (h : StringsIX.SplitIX.InMean (StringsIX.Boundary.thermal b (levelsD 1 per a g V))
      (Inv.offLines 1 {0}) fun n ζ => StringsIX.SplitIX.difference (scale per n.1)
        (factorRat per M n.1 a g (f n.1 n.2) 0) (factorRat per M n.1 a g (f n.1 n.2) 1) (denRat per M n.1 a g) ζ -
          prodRat per M n.1 a g (f n.1 n.2) ζ * d ζ) :
    Inv.EstDer (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => Inv.fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (M+2) (fun L => (ends per a g).r * L) d := by
  have h1 := mean_zero h (g := fun ζ => ζ) continuousOn_id (mapsTo_id _)
  intro K hK hKU
  refine (h1 K hK hKU).congr fun L => ?_
  refine iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun i => ?_
  congr 1
  dsimp only
  have e1 := (quot_wron_rat per M L a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_rat per M L a g (f L i) ζ).1, e1, ends_r per a g L]

/-- **(3.14) for Δ > 1 as the conclusion of StringsIX**, D = M + 2: d_D is holomorphic, and the premise `Inv.EstDer` holds. -/
theorem der_easyAxis (ht : 0 < t) (h : ∀ L, JointZ per L (m L) Complex.I t a g (V L) (f L)) (hm : ∀ L, m L ≤ L)
    (hi : Interior m) {M : ℕ} {G d : ℂ → ℂ}
    (hc : StringsIX.SplitIX.Conclusion (StringsIX.Boundary.thermal b (levelsD (Real.cosh t) per a g V))
      (Inv.offLines t {x | Real.sin x = 0}) (scale per) (fun n => factorSin per M n.1 t a g (f n.1 n.2) 0)
      (fun n => factorSin per M n.1 t a g (f n.1 n.2) 1) (fun L => denSin per M L t a g)
      (fun n => prodSin per M n.1 t a g (f n.1 n.2)) G d) :
    DifferentiableOn ℂ d (Inv.offLines t {x | Real.sin x = 0}) ∧
    Inv.EstDer (gibbsD (Real.cosh t) per a g V b) t 0 t {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (t * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sin Complex.cos t L (f L i)) (M+2) (fun L => (ends per a g).r * L) d := by
  have h1 := inMean_of_conclusion (Inv.offLines_open t closed_sin) hc (inMean_easyAxis ht b h hm hi M)
  exact ⟨hc.holomorphic, estDer_easyAxis h1⟩

/-- **(3.14) for Δ = 1 as the conclusion of StringsIX**, D = M + 2: d_D is holomorphic, and the premise `Inv.EstDer` holds. -/
theorem der_isotropic (h : ∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) (hm : ∀ L, m L ≤ L) (hi : Interior m) {M : ℕ}
    {G d : ℂ → ℂ} (hc : StringsIX.SplitIX.Conclusion (StringsIX.Boundary.thermal b (levelsD 1 per a g V))
      (Inv.offLines 1 {0}) (scale per) (fun n => factorRat per M n.1 a g (f n.1 n.2) 0)
      (fun n => factorRat per M n.1 a g (f n.1 n.2) 1) (fun L => denRat per M L a g)
      (fun n => prodRat per M n.1 a g (f n.1 n.2)) G d) :
    DifferentiableOn ℂ d (Inv.offLines 1 {0}) ∧
    Inv.EstDer (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => Inv.fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (M+2) (fun L => (ends per a g).r * L) d := by
  have h1 := inMean_of_conclusion (Inv.offLines_open 1 isClosed_singleton) hc (inMean_isotropic b h hm hi M)
  exact ⟨hc.holomorphic, estDer_isotropic h1⟩
end Law

#print axioms control_prob
#print axioms levels_easyAxis
#print axioms levels_isotropic
#print axioms gibbsD_cos
#print axioms control_easyAxis
#print axioms control_isotropic
#print axioms estP_easyAxis
#print axioms estP_isotropic
#print axioms estDer_easyAxis
#print axioms estDer_isotropic
#print axioms der_easyAxis
#print axioms der_isotropic
end XXZ.AnnalsGibbs.TBA.Bridge
end
