import Bridge.Node

/-!
Theorem A(i), (ii) for the finite chains, 0 < α ≤ 1/2, with all premises at the one point (b,z), p_z(b,z) = ν - 1/2.

`Bridge.chain_irrational`, `Bridge.chain_rational` give the convergence of the root measures and the assignment for one sequence
of sectors.  Here (5.23) is no longer a premise of the second theorem (`Node.lean`), the root measures are identified with the
measures `roots` of StringsIX (`roots_eq`), and the theorems of StringsIX on the assignment and on the full Gibbs law apply.  The
schedules of StringsIX, which connect (b,z) with (0,0) and use clustering at all temperatures, are not needed.

Main results: `theoremA_rational`, `theoremA_irrational`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Axis Ang Plane Seg Lim
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Rellich Prescribed Frame Coeff Fixed onSphere sphere_mass
  PotentialIdentity limitPotential projectedKernel passes)
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace (hyperbolic_formula log_identification normalizedLog mass)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp XXZ.StringsIX.Resonance.Opp.Absolute
open XXZ.StringsIX.Segment.Plane (Schedule Index)
open XXZ.AnnalsGibbs.Gibbs.Bond (pressure)
open XXZ.StringsIX.Resonance.Model (uniformBulk)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The root measures -/

theorem toCyl_toSph (q : Cyl) : toCyl (toSph q) = q := by
  rcases q with ⟨θ, x⟩ | b
  · set z : ℂ := ((Real.exp x : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) with hz
    have h1 : ‖z‖ = Real.exp x := by
      rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), Circle.norm_coe, mul_one]
    have h0 : z ≠ 0 := norm_pos_iff.1 (h1 ▸ Real.exp_pos x)
    change toC (.inl z) = _
    have h2 : toC (.inl z) = .inl (((Complex.arg z : ℝ) : Circ), Real.log ‖z‖) := by simp [toC, h0]
    rw [h2, h1, Real.log_exp]
    congr 2
    apply AddCircle.injective_toCircle (T := 2*π) Real.two_pi_pos.ne'
    apply Circle.ext
    rw [toCircle_coe]
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rw [h1, hz] at h3
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos x).ne') h3
  · cases b
    · change toC (.inl 0) = _; simp [toC]
    · rfl

/-- The coordinates e^{x+iθ} and e^{-x+iθ} on the sphere differ by ζ ↦ 1/ζ̄. -/
theorem toSph_zeta (q : Cyl) : toSph q = Lim.invS (zeta q) := by
  rw [← Lim.zeta_conj]
  rcases q with ⟨θ, x⟩ | b
  · change ((((Real.exp x : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) : ℂ) : OnePoint ℂ) = ((zC θ (-x) : ℂ) : OnePoint ℂ)
    unfold zC
    rw [neg_neg]
  · cases b <;> rfl

/-- ζ ↦ 1/ζ̄ as a continuous map. -/
def flipS : C(OnePoint ℂ, OnePoint ℂ) := ⟨Lim.invS, Lim.invS_cont⟩

section Roots
variable {T : Type} {per : Bool} {t a g : ℝ}

/-- The root measure of StringsIX is the measure (rL)⁻¹Σ_iδ_{w_i} of all roots of Q, the losses of degree at the ends included. -/
theorem roots_eq (G : General.Frames per t a g) {y : Sigma Index} (hL : 0 < y.1)
    {r : Fin ((ends per a g).r * y.2.1) → ℂ ⊕ Bool}
    (hr : ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (G.Q y.1 y.2.1 y.2.2) (ends per a g) w = C * Qplane r w) :
    (roots G y : Measure (OnePoint ℂ)) = (rootM ((ends per a g).r * y.1) (cylP ∘ r)).map toSph := by
  obtain ⟨μ, -, hp, hρ⟩ := represents_roots (G := G) hL
  obtain ⟨C, hC, hq⟩ := hr
  set N := (ends per a g).r * y.1 with hN
  have hpas : passes per = (ends per a g).r := by cases per <;> rfl
  have hr0 : 0 < (ends per a g).r := by cases per; exacts [Nat.two_pos, Nat.one_pos]
  have hN0 : 0 < N := Nat.mul_pos hr0 hL
  let κ : FiniteMeasure (OnePoint ℂ) := ⟨(rootM N (cylP ∘ r)).map toSph, inferInstance⟩
  have hκ : (κ : Measure (OnePoint ℂ)).map toCyl = rootM N (cylP ∘ r) := by
    change ((rootM N (cylP ∘ r)).map toSph).map toCyl = _
    rw [Measure.map_map toCyl_meas toSph_meas, show toCyl ∘ toSph = id from funext toCyl_toSph, Measure.map_id]
  -- the polynomial
  have hpol : ∀ w, G.qSample y w = C * Qplane r w := fun w => by
    rw [← hq w]
    unfold General.Frames.qSample
    cases per <;> rfl
  have hn : G.qSample y ≠ 0 := (G.fixed y.1 y.2.1 y.2.2).2.1
  -- the masses
  have hm : mass (roots G y) = mass κ := by
    rw [← hρ]
    refine (sphere_mass hp.1).trans (hp.2.1.trans ?_)
    change _ = ((rootM N (cylP ∘ r)).map toSph).real univ
    rw [measureReal_def, Measure.map_apply toSph_meas MeasurableSet.univ, preimage_univ, ← measureReal_def, rootM_univ, hN]
    have h1 : ((ends per a g).r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    rw [mul_div_mul_left _ _ h1]
  -- the potentials
  obtain ⟨K, hK⟩ := log_identification hp (G.q_analytic y) hn
  rw [hρ] at hK
  have h1 := (MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod).quasiMeasurePreserving
  have h2 := (Complex.volume_preserving_equiv_real_prod).quasiMeasurePreserving.ae (ae_not_rootP r)
  have key : ∀ᵐ w : ℂ, limitPotential (roots G y) (projectedKernel id) w =
      limitPotential κ (projectedKernel id) w + (K + (N:ℝ)⁻¹ * Real.log ‖C‖ + κplane N r) := by
    filter_upwards [hK, h2] with w hw hw2
    have e1 : wL (w.re, w.im) = w := by unfold wL; exact Complex.re_add_im w
    obtain ⟨h3, h4⟩ := Qplane_lg_wL N r (x := w.re) (u := w.im) hw2
    rw [e1] at h3 h4
    have h5 : limitPotential κ (projectedKernel id) w = VC (rootM N (cylP ∘ r)) ((w.im : ℝ) : Circ) w.re := by
      rw [← hκ]; exact V_eq κ w
    rw [hw, h5]
    unfold normalizedLog
    have h6 : ((passes per : ℝ) * y.1) = N := by rw [hpas, hN]; push_cast; ring
    rw [hpol, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hC) (norm_ne_zero_iff.2 h3), h6, mul_add]
    have h7 : (N:ℝ)⁻¹ * Real.log ‖Qplane r w‖ = Seg.lg N (Qplane r w) := by unfold Seg.lg; ring
    rw [h7, h4]
    ring
  exact congrArg (fun ρ : FiniteMeasure (OnePoint ℂ) => (ρ : Measure (OnePoint ℂ))) (hyperbolic_formula.unique hm key)

/-- One sequence of sectors at one coupling, as a schedule with a single member. -/
def single (m : (L : ℕ) → Fin (L+1)) (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val) (b : ℝ) : Schedule Unit where
  m _ := m
  interior := by
    obtain ⟨ε, hε, h⟩ := hm
    exact ⟨ε, hε, h.mono fun L hL _ => hL⟩
  coupling _ := b
  compact := by simp

/-- The Gibbs law e^{-bE} on the sectors N = m_L, as a law on all joint eigenvectors. -/
abbrev sectorW (G : General.Frames per t a g) (m : (L : ℕ) → Fin (L+1))
    (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val) (b : ℝ) : Prob.Weights Index :=
  G.activeWeights (single m hm b) ()

/-- Weak convergence in probability of the measures `roots` from the convergence of the integrals in the form of
`Bridge.chain_irrational` and `Bridge.chain_rational`. -/
theorem roots_large (G : General.Frames per t a g) (m : (L : ℕ) → Fin (L+1))
    (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val) (b : ℝ) [∀ L, Nonempty (XXZ.Sector L (m L))]
    (r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool)
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (G.Q L (m L) i) (ends per a g) w = C * Qplane (r L i) w)
    {κ : Measure Cyl} {σ : FiniteMeasure (OnePoint ℂ)} (hσ : (σ : Measure (OnePoint ℂ)) = κ.map toSph)
    (h : ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbs per t a g (fun L => G.V L (m L)) b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends per a g).r * L) (cylP ∘ r L i)) - ∫ q, φ (zeta q) ∂κ|}) atTop (𝓝 0)) :
    Tendsto (roots G) (Prob.large (sectorW G m hm b)) (𝓝 σ) := by
  rw [General.Frames.large_eq, tendsto_map'_iff, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (large_iff _ _).2 ?_
  refine (h (f.toContinuousMap.comp flipS) hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  change lawM _ L _ = lawM _ L _
  have hs : ∀ ρ : Measure Cyl, ∫ q, (f.toContinuousMap.comp flipS) (zeta q) ∂ρ = ∫ x, f x ∂(ρ.map toSph) := fun ρ => by
    rw [integral_map toSph_meas.aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun q => by
      change f (Lim.invS (zeta q)) = f (toSph q)
      rw [toSph_zeta])
  congr 1
  ext i
  have h1 := roots_eq G (y := ⟨L, m L, i⟩) hL (hr L i)
  simp only [mem_ofPred_eq, not_lt, Real.dist_eq]
  change _ ↔ ε ≤ |∫ x, f x ∂(roots G ⟨L, m L, i⟩ : Measure (OnePoint ℂ)) - ∫ x, f x ∂(σ : Measure (OnePoint ℂ))|
  rw [h1, hσ, hs, hs]
end Roots

/-! ### Rational angles: one sequence of sectors -/

section Chain
variable {α : ℝ} {J : ℕ} {c : XXZ.StringsIX.Resonance.Model} {b z ν : ℝ}
  {m : ℕ → ℕ} [∀ L, Nonempty (XXZ.Sector L (m L))] {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
  {q : ∀ L, Coeff L (m L)}

/-- **Theorem A(i), (ii) for the finite chain at rational angles 0 < α ≤ 1/2**, without (5.23) as a premise.  The eigenvectors and
Baxter polynomials in the sectors N = m_L are the prescribed ones of 02_spectrum.tex:197-211, m_L/L → ν ∈ (0,1/2], and
p_z(b,z) = ν - 1/2.  Premises: Rellich's theorem for these sectors, clustering near z, p = P near z, (P3) and (5.24) at (b,z). -/
theorem chain_preset (hJ : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hr : ∀ L, Rellich (XXZ.Sector L (m L)))
    (hF : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L)) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk b z (Real.cos c.t)) (hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos c.t) y = Pr α b y)
    (hmid : Mid428 α J b z) (h524 : Returns524 c α J b z)
    (r : ∀ L (_ : XXZ.Sector L (m L)), Fin ((ends c.per c.b c.d).r * m L) → ℂ ⊕ Bool)
    (hr' : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (q L i) (ends c.per c.b c.d) w = C * Qplane (r L i) w) :
    ((∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbs c.per (π*α) c.b c.d V b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends c.per c.b c.d).r * L) (cylP ∘ r L i)) -
        ∫ q, φ (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
          atTop (𝓝 0)) ∧
    Asg.Assigned (gibbs c.per (π*α) c.b c.d V b) (ends c.per c.b c.d).r volume (fun i : Sp J => i.1.len α)
      (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => spd (rhoE J α b z) (tauE J α b z) i.1)
      (Asg.halfR (ends c.per c.b c.d)) fun L ω i => Asg.posP (r L ω i) := by
  have h1 := exists_I hJ.isLen b z hJ.one_le le_rfl
  have hIs : DataRow α b z J _ := ⟨h1.1, h1.2.1, h1.2.2⟩
  have h523 := limitDp_preset hJ hs hα hsJ hr hF hν hν' hn hz hu hmid h524 r hr' hIs
  refine chain_rational hJ.pos hJ.le_half (fun L => hα ▸ (hF L).fixed c.hn)
    (fun _ => XXZ.StringsIX.Resonance.Opp.Primitive.sector_size) hν (by linarith) hn (hα ▸ hz) (hα ▸ hu) (hα ▸ hP) r hr' hJ
    (fun j hj hj2 => (mid_iff hJ.isLen).1 hmid j hj (by exact_mod_cast hj2)) hIs h523
end Chain

/-! ### All sequences of sectors, and the full Gibbs law -/

section Laws
open XXZ.StringsIX.Ensemble (Vanishes spliced)
open XXZ.StringsIX.LineMeasures.Cylinder (embed)
open XXZ.StringsIX.LineMeasures (Rows.model)
variable {per : Bool} {t a g φ : ℝ} {ν b z α : ℝ} {Λ : ℕ∞} {J : ℕ} {σ : FiniteMeasure (OnePoint ℂ)}

/-- Convergence in probability of the root measures to σ under e^{-bE} on the sectors N = m_L, for every sequence m_L/L → ν. -/
def Weak (ν b : ℝ) (σ : FiniteMeasure (OnePoint ℂ)) (G : General.Frames per t a g) : Prop :=
  ∀ (m : (L : ℕ) → Fin (L+1)) (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val),
    Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) → Tendsto (roots G) (Prob.large (sectorW G m hm b)) (𝓝 σ)

open scoped Classical in
theorem fail_single (G : General.Frames per t a g) (m : (L : ℕ) → Fin (L+1))
    (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val) (b : ℝ) (S : Set (Sigma Index)) (L : ℕ) :
    XXZ.StringsIX.Prob.fail (sectorW G m hm b) S L = sectorLoss G b S L (m L) := by
  have h := (single m hm b).push G.energy () L (fun i => if (⟨L,i⟩ : Sigma Index) ∈ S then 0 else 1)
  simp only [mul_ite, mul_zero, mul_one] at h
  exact h

theorem Weak.vanishes {G : General.Frames per t a g} (h : Weak ν b σ G) (hν : 0 < ν) (hν' : ν < 1)
    {U : Set (FiniteMeasure (OnePoint ℂ))} (hU : U ∈ 𝓝 σ) : Vanishes ν (miss G b U) := fun m hn => by
  have hm := XXZ.AnnalsGibbs.Gibbs.Bond.interior_of_limit hν hν' hn
  have h1 : Tendsto (XXZ.StringsIX.Prob.fail (sectorW G m hm b) (roots G ⁻¹' U)) atTop (𝓝 0) := h m hm hn hU
  exact h1.congr fun L => fail_single G m hm b _ L

section General
open XXZ.StringsIX.LineMeasures.Cylinder (Base)
variable {I : Type} (u : I → Circ) (step : Circ) (l : I → ℕ) (ξ : I → Measure Base)

/-- The statements (i), (ii) of Theorem A for the limit measure σ and the strings j with the members u_j + k·step, 1 ≤ k ≤ l_j,
and the centre densities ξ_j; for the open chains G, F with the ratios (a,g), (-a,-g) of the end fields and the periodic chains
P, R with the twists φ, -φ. -/
structure StringLimit (b z ν : ℝ) (σ : FiniteMeasure (OnePoint ℂ)) (G : General.Frames false t a g)
    (P : General.Frames true t φ 0) (F : General.Frames false t (-a) (-g)) (R : General.Frames true t (-φ) 0) : Prop where
  /-- (i) for the open chain on the sectors N = m_L, m_L/L → ν. -/
  weak_open : Weak ν b σ G
  /-- (i) for the periodic chain on the sectors N = m_L, m_L/L → ν. -/
  weak_twisted : Weak ν b σ P
  /-- (i) for the full Gibbs law of the open chain; in the sectors N > L/2 the roots are those after spin reversal. -/
  gibbs_open : ∀ U ∈ 𝓝 σ, Tendsto (fullLoss b (Real.cos t) z a g 0 false (miss G b U) (miss F b U)) atTop (𝓝 0)
  /-- (i) for the full Gibbs law of the periodic chain. -/
  gibbs_twisted : ∀ U ∈ 𝓝 σ, Tendsto (fullLoss b (Real.cos t) z 0 0 φ true (miss P b U) (miss R b U)) atTop (𝓝 0)
  /-- (ii) for the open chain on the sectors N = m_L, m_L/L → ν. -/
  strings_open : ∀ (m : (L : ℕ) → Fin (L+1)) (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val),
    Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) → OpenAt u step l ξ (sectorW G m hm b) G ν
  /-- (ii) for the periodic chain on the sectors N = m_L, m_L/L → ν. -/
  strings_twisted : ∀ (m : (L : ℕ) → Fin (L+1)) (hm : XXZ.AnnalsGibbs.Gibbs.Bond.Interior fun L => (m L).val),
    Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) → TwistedAt u step l ξ (sectorW P m hm b) P ν
  /-- (ii) for the full Gibbs law of the open chain. -/
  strings_gibbs_open : FullOpen u step l ξ G F b z ν
  /-- (ii) for the full Gibbs law of the periodic chain. -/
  strings_gibbs_twisted : FullTwisted u step l ξ P R b z ν

variable {u step l ξ} [Countable I] [∀ i, IsFiniteMeasure (ξ i)] [∀ i, NullSingletonClass (ξ i)]

/-- Theorem A(i), (ii) from the convergence on the sectors N = m_L, if the limit is the measure of the strings. -/
theorem limit_of_weak (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z)
    (hm : (σ : Measure (OnePoint ℂ)).real univ = ν) (hσ : (σ : Measure (OnePoint ℂ)) = Rows.model embed u step l ξ)
    (hl : ∀ i, 0 < l i) {G : General.Frames false t a g} {P : General.Frames true t φ 0} {F : General.Frames false t (-a) (-g)}
    {R : General.Frames true t (-φ) 0} (hG : Weak ν b σ G) (hP : Weak ν b σ P) (hF : Weak ν b σ F) (hR : Weak ν b σ R) :
    StringLimit u step l ξ b z ν σ G P F R := by
  have h1 : ν < 1 := by linarith
  exact {
    weak_open := hG
    weak_twisted := hP
    gibbs_open := fun U hU => spliced _ _ _ _ _ _ _ hν' hz (sectorLoss_unit G _ _) (sectorLoss_unit F _ _)
      (hG.vanishes hν h1 hU) (hF.vanishes hν h1 hU)
    gibbs_twisted := fun U hU => spliced _ _ _ _ _ _ _ hν' hz (sectorLoss_unit P _ _) (sectorLoss_unit R _ _)
      (hP.vanishes hν h1 hU) (hR.vanishes hν h1 hU)
    strings_open := fun m hm' hn => reflecting_assignment (hG m hm' hn) hm hσ hl
    strings_twisted := fun m hm' hn => twisted_assignment (hP m hm' hn) hm hσ hl
    strings_gibbs_open := full_open hν' hz (fun U hU => hG.vanishes hν h1 hU) (fun U hU => hF.vanishes hν h1 hU) hm hσ hl
    strings_gibbs_twisted :=
      full_twisted hν' hz (fun U hU => hP.vanishes hν h1 hU) (fun U hU => hR.vanishes hν h1 hU) hm hσ hl }
end General

/-- The statements (i), (ii) of Theorem A for the strings of the table of α with the densities ρ_j(b,z) of (4.22). -/
abbrev TheoremA (Λ : ℕ∞) (α b z ν : ℝ) (σ : FiniteMeasure (OnePoint ℂ)) (G : General.Frames false t a g)
    (P : General.Frames true t φ 0) (F : General.Frames false t (-a) (-g)) (R : General.Frames true t (-φ) 0) : Prop :=
  StringLimit (startS (Λ := Λ) α) (stepS α) (lenS α) (centS Λ α b z) b z ν σ G P F R

/-- Theorem A(i), (ii) from the convergence on the sectors N = m_L, if the limit is the measure of the strings at (b,z). -/
theorem theoremA_of_weak (hL : IsLen α Λ) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z) (hm : (σ : Measure (OnePoint ℂ)).real univ = ν)
    (hσ : (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := Λ) α) (stepS α) (lenS α) (centS Λ α b z))
    {G : General.Frames false t a g} {P : General.Frames true t φ 0} {F : General.Frames false t (-a) (-g)}
    {R : General.Frames true t (-φ) 0} (hG : Weak ν b σ G) (hP : Weak ν b σ P) (hF : Weak ν b σ F) (hR : Weak ν b σ R) :
    TheoremA Λ α b z ν σ G P F R :=
  have : ∀ i : Sp Λ, IsFiniteMeasure (centS Λ α b z i) := rowM_fin hL (eqComp hL b z)
  limit_of_weak hν hν' hz hm hσ len_pos hG hP hF hR

theorem field_nonpos {Δ : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z) : z ≤ 0 := by
  obtain ⟨y, hy, -, h, -⟩ := XXZ.AnnalsGibbs.Gibbs.Bond.physical_reference b Δ hν hν'
  rw [h z hz]; exact hy

/-- The measure of the strings at (b,z) on the sphere. -/
abbrev stringS (Λ : ℕ∞) (α b z : ℝ) : Measure (OnePoint ℂ) :=
  ((Plane.target α Λ (rhoE Λ α b z) (tauE Λ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).map toSph

theorem stringS_model : stringS Λ α b z = Rows.model embed (startS (Λ := Λ) α) (stepS α) (lenS α) (centS Λ α b z) := by
  have h : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  unfold stringS
  rw [Measure.map_map toSph_meas h]
  exact target_rows rfl _ _

theorem mass_map (μ : Measure (ℝ × Circ)) :
    ((μ.map fun p => (Sum.inl (p.2, p.1) : Cyl)).map toSph).real univ = μ.real univ := by
  have h : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  rw [measureReal_def, Measure.map_apply toSph_meas MeasurableSet.univ, preimage_univ, Measure.map_apply h MeasurableSet.univ,
    preimage_univ, ← measureReal_def]

/-! ### The theorems -/

variable {c : XXZ.StringsIX.Resonance.Model}

theorem weak_rational (hJ : Complete α J) (hs : c.strip) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (hu : uniformBulk b z (Real.cos c.t))
    (hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos c.t) y = Pr α b y) (hmid : Mid428 α J b z) (h524 : Returns524 c α J b z)
    (hσ : (σ : Measure (OnePoint ℂ)) = stringS J α b z) {G : General.Frames per c.t a g} (hG : Preset c G) : Weak ν b σ G := by
  intro m hm hn
  have : ∀ L, Nonempty (XXZ.Sector L (m L)) := fun L =>
    XXZ.AnnalsGibbs.Q.Generic.sector_index_nonempty (Nat.le_of_lt_succ (m L).isLt)
  let c' : XXZ.StringsIX.Resonance.Model := {c with per := per, b := a, d := g}
  have hF : ∀ L, Prescribed c'.per L (m L) c'.p c'.s c'.t c'.b c'.d (G.V L (m L)) (G.F L (m L)) (G.Q L (m L)) :=
    fun L => hG L (m L)
  have hfix : ∀ L, Fixed per L (m L) (π*α) a g (G.V L (m L)) (G.F L (m L)) (G.Q L (m L)) := fun L => by
    rw [← hα]; exact G.fixed L (m L)
  obtain ⟨r, hr'⟩ := exists_roots hfix
  have h1 := chain_preset (c := c') hJ hs hα hsJ (fun L => hr L (m L)) hF hν hν' hn hz hu hP hmid h524 r hr'
  have h2 := h1.1.2.2.2
  simp only [← hα] at h2
  exact roots_large G m hm b r hr' hσ h2

theorem weak_irrational (h0 : 0 < α) (h12 : α ≤ 1/2) (hi : Irrational α) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hu : uniformBulk b z (Real.cos (π*α)))
    (hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos (π*α)) y = Pr α b y) (hmid : Mid428 α ⊤ b z)
    (hσ : (σ : Measure (OnePoint ℂ)) = stringS ⊤ α b z) (G : General.Frames per (π*α) a g) : Weak ν b σ G := by
  intro m hm hn
  have : ∀ L, Nonempty (XXZ.Sector L (m L)) := fun L =>
    XXZ.AnnalsGibbs.Q.Generic.sector_index_nonempty (Nat.le_of_lt_succ (m L).isLt)
  have hfix : ∀ L, Fixed per L (m L) (π*α) a g (G.V L (m L)) (G.F L (m L)) (G.Q L (m L)) := fun L => G.fixed L (m L)
  obtain ⟨r, hr'⟩ := exists_roots hfix
  exact roots_large G m hm b r hr' hσ (chain_irrational h0 h12 hfix (fun L => Nat.le_of_lt_succ (m L).isLt) hν (by linarith) hn hz
    hu hP r hr' hi (field_nonpos hν hν' hz)
    (fun j hj => (mid_iff (inf_of_irrational h0 h12 hi)).1 hmid j hj le_top)).1.2.2.2

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 0 < α ≤ 1/2 rational.**  Let c.t = πα = πp/s with p, s coprime
(`exists_model`), and let z satisfy p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2.  The eigenvectors and Baxter polynomials are the prescribed
ones of Section 2.2 (`Preset`).  The measure σ of the strings with the densities ρ_j(b,z) of (4.22) is the limit of the root
measures for the open and the periodic chains, and the roots are assigned to these strings, for all laws with N/L → ν and for the
full Gibbs law.  Premises: `hr` Rellich's theorem; at the point (b,z) only `hu` clustering, `hP` p = P near z, `hmid` (P3),
`h524` (5.24). -/
theorem theoremA_rational (hs : c.strip) (hJ : Complete α J) (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hr : ∀ L (k : Fin (L+1)), Rellich (XXZ.Sector L k)) (hu : uniformBulk b z (Real.cos c.t))
    (hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos c.t) y = Pr α b y) (hmid : Mid428 α J b z) (h524 : Returns524 c α J b z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := J) α) (stepS α) (lenS α) (centS J α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false c.t a g) (P : General.Frames true c.t φ 0) (F : General.Frames false c.t (-a) (-g))
        (R : General.Frames true c.t (-φ) 0), Preset c G → Preset c P → Preset c F → Preset c R →
          TheoremA J α b z ν σ G P F R := by
  have := targetJ_fin hJ (eqComp hJ.isLen b z)
  let σ : FiniteMeasure (OnePoint ℂ) := ⟨stringS J α b z, inferInstance⟩
  have hσ : (σ : Measure (OnePoint ℂ)) = stringS J α b z := rfl
  have hd : HasDerivAt (fun z => Pr α b z) (ν-1/2) z := hz.congr_of_eventuallyEq (hP.mono fun y hy => hy.symm)
  have e1 : nuE J α b z = ν := by linarith [(hasDerivAt_Pr_z hJ.isLen b z).unique hd]
  have hm : (σ : Measure (OnePoint ℂ)).real univ = ν :=
    (mass_map _).trans ((targetJ_real hJ (eqComp hJ.isLen b z)).trans e1)
  refine ⟨σ, hm, hσ.trans stringS_model, fun a g φ G P F R hG hQ hF hR => ?_⟩
  have key : ∀ {per : Bool} {a g : ℝ} {G : General.Frames per c.t a g}, Preset c G → Weak ν b σ G :=
    fun h => weak_rational hJ hs hα hsJ hν hν' hz hr hu hP hmid h524 hσ h
  exact theoremA_of_weak hJ.isLen hν hν' hz hm (hσ.trans stringS_model) (key hG) (key hQ) (key hF) (key hR)

/-- **Theorem A(i), (ii) for the finite chains, Δ = cos πα, 0 < α ≤ 1/2 irrational.**  Let z satisfy p_z(b,z) = ν - 1/2,
0 < ν ≤ 1/2.  The joint eigenvectors and the Baxter polynomials are arbitrary.  The measure σ of the strings with the densities
ρ_j(b,z) of (4.22) is the limit of the root measures for the open and the periodic chains, and the roots are assigned to these
strings, for all laws with N/L → ν and for the full Gibbs law.  Premises, at the point (b,z) only: `hu` clustering, `hP` p = P
near z, `hmid` (P3). -/
theorem theoremA_irrational (h0 : 0 < α) (h12 : α ≤ 1/2) (hi : Irrational α) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) (hu : uniformBulk b z (Real.cos (π*α)))
    (hP : ∀ᶠ y in 𝓝 z, pressure b (Real.cos (π*α)) y = Pr α b y) (hmid : Mid428 α ⊤ b z) :
    ∃ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)).real univ = ν ∧
      (σ : Measure (OnePoint ℂ)) = Rows.model embed (startS (Λ := ⊤) α) (stepS α) (lenS α) (centS ⊤ α b z) ∧
      ∀ (a g φ : ℝ) (G : General.Frames false (π*α) a g) (P : General.Frames true (π*α) φ 0)
        (F : General.Frames false (π*α) (-a) (-g)) (R : General.Frames true (π*α) (-φ) 0), TheoremA ⊤ α b z ν σ G P F R := by
  have hL : IsLen α ⊤ := inf_of_irrational h0 h12 hi
  have := target_fin hL (eqComp hL b z)
  let σ : FiniteMeasure (OnePoint ℂ) := ⟨stringS ⊤ α b z, inferInstance⟩
  have hσ : (σ : Measure (OnePoint ℂ)) = stringS ⊤ α b z := rfl
  have hd : HasDerivAt (fun z => Pr α b z) (ν-1/2) z := hz.congr_of_eventuallyEq (hP.mono fun y hy => hy.symm)
  have e1 : nuE ⊤ α b z = ν := nuE_field hL b (field_nonpos hν hν' hz) hd
  have hm : (σ : Measure (OnePoint ℂ)).real univ = ν := (mass_map _).trans ((target_real hL (eqComp hL b z)).trans e1)
  refine ⟨σ, hm, hσ.trans stringS_model, fun a g φ G P F R => ?_⟩
  have key : ∀ {per : Bool} {a g : ℝ} (G : General.Frames per (π*α) a g), Weak ν b σ G :=
    fun G => weak_irrational h0 h12 hi hν hν' hz hu hP hmid hσ G
  exact theoremA_of_weak hL hν hν' hz hm (hσ.trans stringS_model) (key G) (key P) (key F) (key R)

/-- The conditions on c in `theoremA_rational` can be met for every rational angle 0 < α ≤ 1/2: α = p/s in lowest terms, and
s = D_J = u_J + v_J is the sum of the lengths of the last two types of Definition 1.1. -/
theorem exists_model (h0 : 0 < α) (h12 : α ≤ 1/2) (hq : ¬ Irrational α) :
    ∃ (J : ℕ) (c : XXZ.StringsIX.Resonance.Model), Complete α J ∧ c.strip ∧ c.t = π * α ∧ c.s = Src.dimD α J := by
  obtain ⟨J, hl⟩ : ∃ J : ℕ, (J : ℕ∞) = len α := ENat.ne_top_iff_exists.1 fun h => hq ((len_eq_top_iff h0 h12).1 h)
  have hJ : Complete α J := (show IsLen α J by rw [hl]; exact isLen_len h0 h12).complete
  obtain ⟨-, -, ⟨p, hp, hcop, -⟩, -⟩ := last_pair hJ
  have hs0 : 0 < (row α J).u + (row α J).v := by have := v_pos α J; omega
  have hsR : (0:ℝ) < ((row α J).u + (row α J).v : ℕ) := by exact_mod_cast hs0
  have hp0 : 0 < p := by
    have h1 : (0:ℝ) < p := by
      rw [hp] at h0
      exact (div_pos_iff_of_pos_right hsR).1 h0
    exact_mod_cast h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp0.le
  refine ⟨J, ⟨false, 0, 0, n, (row α J).u + (row α J).v, π*α, 0, 0, 1 + π * Complex.I, hs0, ?_, ?_, by simp⟩, hJ,
    ⟨?_, ?_⟩, rfl, rfl⟩
  · have h1 : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = n := by
      rw [eq_div_iff hsR.ne'] at hp
      rw [mul_comm, hp]; simp
    linear_combination π * h1
  · rw [mul_comm, Complex.sinh_mul_I]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  · exact Nat.isCoprime_iff_coprime.1 hcop
  · change |(1 + π * Complex.I : ℂ).im - π| < π / _
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero, zero_add, sub_self, abs_zero]
    positivity

end Laws

#print axioms toCyl_toSph
#print axioms roots_eq
#print axioms roots_large
#print axioms chain_preset
#print axioms limit_of_weak
#print axioms theoremA_of_weak
#print axioms theoremA_rational
#print axioms theoremA_irrational
#print axioms exists_model
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
