import AnnalsGibbs.ClaudeTBAGapD4
import AnnalsGibbs.ClaudeTBAGapD7
import AnnalsGibbs.ClaudeTBAAe
import AnnalsGibbs.ClaudeTBATargetL
import AnnalsGibbs.ClaudeTBAPlaneConv

/-!
The entropy at (b,z) ≠ (0,0) and the relative cardinality of a carrier of the Gibbs law (01_introduction.tex, l. 76-78).

At b = z = 0 the variational inequality reads S ≤ P(0,0) = log 2 for all admissible densities, with equality only at the
solution of the equations at (0,0).  If the equilibrium entropy at (b,z) were log 2, the solution at (b,z) would agree with that
at (0,0).  The density 1/2 then forces z = 0, and the first row of the nonlinear equation forces b = 0.  Hence S(b,z) < log 2
for (b,z) ≠ (0,0), and at every such (b,z) a set of basis vectors of vanishing relative cardinality carries the Gibbs law in the
limit.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

theorem fill_inj {x y : ℝ} (h : fill x = fill y) : x = y := by
  unfold fill at h
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos y
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Real.exp_injective (by linarith)

section Axis
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

/-- The equilibrium entropy is below log 2 at every (b,z) ≠ (0,0) with z ≤ 0, for a model of the case Δ ≥ 1. -/
theorem Model.entropy_lt (hM : M.Tails) {l T : ℝ → ℝ → ℕ → X → ℝ} (hl : ∀ z b, NonlinearTBA μ M.S.s M.g b z (l z b))
    (hT : ∀ z b, LinearTBA μ M.S.s (fun j x => fill (l z b j x)) (T z b)) (b : ℝ) {z : ℝ} (hz : z ≤ 0)
    (hne : ¬ (b = 0 ∧ z = 0)) : entropyYY μ (holes (l z b) (T z b)) (T z b) < Real.log 2 := by
  have V := M.variational hM hl hT
  have F := M.field_statement hM hl hT
  have C := V.admissible z b
  have p0 : pressureTBA μ M.S.s M.a M.g 0 (l 0 0) = Real.log 2 := by
    rw [Chain.pressure_zero_model M (hl 0 0), zero_div, Real.cosh_zero, mul_one]
  have h1 := V.le 0 le_rfl 0 _ _ C
  have h2 := V.eq_iff 0 le_rfl 0 _ _ C
  rw [p0, zero_mul, zero_mul, sub_zero, add_zero] at h1 h2
  refine lt_of_le_of_ne h1 fun he => hne ?_
  have h3 := h2.1 he
  -- the density
  have d1 : ∀ n, holes (l z b) (T z b) (n+1) =ᵐ[μ] M.H 0 0 (n+1) ∧ T z b (n+1) =ᵐ[μ] M.T 0 0 (n+1) := fun n => by
    obtain ⟨a1, a2⟩ := h3 (n+1) (by omega)
    refine ⟨a1.trans (Eventually.of_forall fun x => ?_), a2.trans (Eventually.of_forall fun x => ?_)⟩
    · exact congrFun (Axis.holes_eq (hl 0 0) (hT 0 0) n) x
    · exact (M.solution_eq (hl 0 0) (hT 0 0) (by omega) x).2
  have d2 : densityTBA μ (holes (l z b) (T z b)) (T z b) = 1/2 := by
    rw [(M.functionals_congr d1).2.2, Model.dens_eq (M.equilibrium_comp 0 0) (M.mass_zero 0), sub_zero]
  have hz0 : z = 0 := (F.density b (1/2) (by norm_num) le_rfl).unique ⟨hz, d2⟩ ⟨le_rfl, Axis.density_zero M (hl 0 b) (hT 0 b)⟩
  refine ⟨?_, hz0⟩
  -- the solution of the nonlinear equation
  have e1 : ∀ i, 1 ≤ i → l z b i =ᵐ[μ] l 0 0 i := fun i hi => by
    obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    obtain ⟨a1, a2⟩ := h3 (n+1) hi
    filter_upwards [a1, a2] with x b1 b2
    have hTp : T 0 0 (n+1) x ≠ 0 := by
      rw [(M.solution_eq (hl 0 0) (hT 0 0) (by omega) x).2]
      exact (M.T_pos 0 0 n x).ne'
    have b3 : fill (l z b (n+1) x) * T z b (n+1) x = fill (l 0 0 (n+1) x) * T 0 0 (n+1) x := b1
    rw [b2] at b3
    exact fill_inj (mul_right_cancel₀ hTp b3)
  have e2 : ∀ x, KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (l z b i y))) 1 x =
      KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (l 0 0 i y))) 1 x := fun x =>
    M.KOp_congr_ae (fun i hi => (e1 i hi).mono fun y hy => by beta_reduce; rw [hy]) le_rfl x
  have hμ : NeZero μ := ⟨fun h => by
    have h0 : ∀ f : X → ℝ, ∫ x, f x ∂μ = 0 := fun f => by rw [h, integral_zero_measure]
    have := M.S.half
    rw [h0] at this
    norm_num at this⟩
  obtain ⟨x, hx⟩ := (e1 1 le_rfl).exists
  rw [(hl z b).eq 1 le_rfl x, (hl 0 0).eq 1 le_rfl x, e2 x] at hx
  have e3 : src M.S.s 1 x = M.S.s x := ite_eq_left rfl
  rw [e3] at hx
  have h4 : 4 * π * b * M.g * M.S.s x = 0 := by linarith
  have h5 := Real.pi_pos
  have h6 := M.g_pos
  have h7 := M.S.pos x
  simpa [h5.ne', h6.ne', h7.ne'] using h4

/-- **S_YY < log 2 at Δ = 1** for z ≤ 0 and (b,z) ≠ (0,0). -/
theorem entropy_lt_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) (b : ℝ)
    {z : ℝ} (hz : z ≤ 0) (hne : ¬ (b = 0 ∧ z = 0)) : entropyYY volume (holes (l z b) (T z b)) (T z b) < Real.log 2 := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  exact lineModel.entropy_lt lineTails hl hT b hz hne

/-- **S_YY < log 2 for Δ > 1**, z ≤ 0 and (b,z) ≠ (0,0). -/
theorem entropy_lt_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) (b : ℝ) {z : ℝ} (hz : z ≤ 0)
    (hne : ¬ (b = 0 ∧ z = 0)) : entropyYY volume (holes (l z b) (T z b)) (T z b) < Real.log 2 :=
  (circleModel Δ hΔ).entropy_lt (circleTails hΔ) hl hT b hz hne

end Axis

namespace Plane

/-- The density ν' depends only on the classes of ρ_j and ρ_-. -/
theorem nuS_congr {α : ℝ} {N : ℕ∞} {ρ ρ' : ℕ → ℝ → ℝ} {τ τ' : ℝ → ℝ} (h1 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ρ j =ᵐ[volume] ρ' j)
    (h2 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) = N → τ =ᵐ[volume] τ') : nuS α N ρ τ = nuS α N ρ' τ' := by
  unfold nuS
  refine tsum_congr fun j => ?_
  have e1 : (if ((j+1:ℕ):ℕ∞) ≤ N then (row α (j+1)).u * ∫ x, ρ (j+1) x else 0) =
      if ((j+1:ℕ):ℕ∞) ≤ N then (row α (j+1)).u * ∫ x, ρ' (j+1) x else 0 := by
    split_ifs with h
    · rw [integral_congr_ae (h1 (j+1) (by omega) h)]
    · rfl
  have e2 : (if ((j+1:ℕ):ℕ∞) = N then (row α (j+1)).v * ∫ x, τ x else 0) =
      if ((j+1:ℕ):ℕ∞) = N then (row α (j+1)).v * ∫ x, τ' x else 0 := by
    split_ifs with h
    · rw [integral_congr_ae (h2 (j+1) (by omega) h)]
    · rfl
  unfold spc
  rw [e1, e2]

/-- **S_YY < log 2 for Δ = cos πα**, 0 < α ≤ 1/2, z ≤ 0 and (b,z) ≠ (0,0). -/
theorem entropy_lt {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) (hne : ¬ (b = 0 ∧ z = 0)) :
    entE N α b z < Real.log 2 := by
  have V := variational hL 0 (z := 0) fun _ => le_rfl
  have C : Competitor α N (TE α b z) (rhoE N α b z) (tauE N α b z) := (variational hL b fun _ => hz).admissible
  have p0 : Pr α 0 0 = Real.log 2 := by rw [Pr_zero hL.pos hL.le_half, zero_div, Real.cosh_zero, mul_one]
  have h1 := V.le _ _ _ C
  have h2 := V.eq_iff _ _ _ C
  rw [p0, zero_mul, zero_mul, sub_zero, add_zero] at h1 h2
  refine lt_of_le_of_ne h1 fun he => hne ?_
  have h3 := h2.1 he
  -- the density
  have d1 : nuE N α b z = 1/2 := (nuS_congr (fun j h4 h5 => (h3 j h4 h5).2.1)
    fun j h4 h5 => (h3 j h4 h5.le).2.2 h5).trans (nuE_zero hL 0)
  have hz0 : z = 0 := (strictMonoOn_nuE hL b).injOn hz (le_refl (0:ℝ)) (d1.trans (nuE_zero hL b).symm)
  refine ⟨?_, hz0⟩
  subst hz0
  -- the solution of the nonlinear equation
  have e1 : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → lE α b 0 i =ᵐ[volume] lE α 0 0 i := fun i h4 h5 => by
    obtain ⟨a1, a2, -⟩ := h3 i h4 h5
    filter_upwards [a1, a2] with x b1 b2
    have hTp := (TE_pos hL 0 0 h4 h5 x).ne'
    have b3 : TE α b 0 i x * thE N α b 0 i x = TE α 0 0 i x * thE N α 0 0 i x := b2
    rw [b1] at b3
    have b4 := mul_left_cancel₀ hTp b3
    unfold thE at b4
    split_ifs at b4 with h
    · unfold thp at b4
      have := Real.exp_injective (add_left_cancel (inv_injective b4))
      linarith
    · exact Real.exp_injective (add_left_cancel (inv_injective b4))
  have hN := hL.eq_len
  have h1N : ((1:ℕ):ℕ∞) ≤ N := hL.one_le
  have e2 : ∀ x, KP α (len α) (fun i => hE α b 0 i) 1 x = KP α (len α) (fun i => hE α 0 0 i) 1 x := fun x =>
    KP_congr_ae (fun i h4 h5 => (e1 i h4 (hN ▸ h5)).mono fun y hy => by
      beta_reduce
      rw [hE_apply α b 0 h4, hE_apply α 0 0 h4, hy]) le_rfl (hN ▸ h1N) x
  obtain ⟨x, hx⟩ := (e1 1 le_rfl h1N).exists
  rw [lE_eq hL.pos hL.le_half b 0 le_rfl (hN ▸ h1N), lE_eq hL.pos hL.le_half 0 0 le_rfl (hN ▸ h1N), e2 x, ite_eq_left rfl,
    ite_eq_left rfl] at hx
  unfold ampl at hx
  have h4 : 4 * π * b * Real.sin (π * α) * sP α x = 0 := by linear_combination hx
  have h5 := Real.pi_pos
  have h6 : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi (mul_pos h5 hL.pos) (by nlinarith [hL.le_half])
  have h7 := sP_pos hL.pos x
  simpa [h5.ne', h6.ne', h7.ne'] using h4

end Plane

namespace Chain

/-- **A carrier of vanishing relative cardinality** (01_introduction.tex, l. 76-78).  Let p = P and let S(b,-|z|) < log 2 for the
equilibrium entropy.  There are sets A_L of basis vectors with |A_L|/2^L → 0 whose Gibbs probability tends to one. -/
theorem EqFun.carrier {P ν e S : ℝ → ℝ → ℝ} (Q : EqFun P ν e S) {J h hL hR Δ φ : ℝ} {per : Bool} (hJ : J ≠ 0)
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z))) (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n))
    {b z : ℝ} (hS : S b (-|z|) < Real.log 2) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) := by
  refine ((Q.concentrated hJ hP B b z).carrier (hP b z) ?_).2 hS
  by_cases hz : z ≤ 0
  · rw [ite_eq_left hz, abs_of_nonpos hz, neg_neg, Q.value b z hz]; ring
  · have hz' : -z ≤ 0 := by linarith
    rw [ite_eq_right hz, abs_of_pos (not_le.1 hz), ← pressure_even_eq hJ hP b z, Q.value b (-z) hz']; ring

/-- The easy plane 0 < α ≤ 1/2: at every (b,z) ≠ (0,0). -/
theorem carrier_plane {α : ℝ} {N : ℕ∞} (hL : Plane.IsLen α N) {J h hl hR φ : ℝ} {per : Bool} (hJ : J ≠ 0)
    (hP : ∀ b z, Tendsto (freeE J h hl hR φ per (Real.cos (π * α)) b z) atTop (𝓝 (Plane.Pr α b z)))
    (B : ∀ n, EigBasis (bH J h hl hR (Real.cos (π * α)) φ per n)) {b z : ℝ} (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  (eqFun_plane hL).carrier hJ hP B (Plane.entropy_lt hL b (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨h.1, by simpa using h.2⟩)

/-- Δ = 1: at every (b,z) ≠ (0,0). -/
theorem carrier_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {J h hL hR φ : ℝ} {per : Bool} (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per 1 b z) atTop
      (𝓝 (pressureTBA volume (fun x : ℝ => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR 1 φ per n)) {b z : ℝ} (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  (eqFun_isotropic hl hT).carrier hJ hP B
    (entropy_lt_isotropic hl hT b (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨h.1, by simpa using h.2⟩)

/-- Δ > 1: at every (b,z) ≠ (0,0). -/
theorem carrier_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) {J h hL hR φ : ℝ} {per : Bool}
    (hJ : J ≠ 0) (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop
      (𝓝 (pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    (B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)) {b z : ℝ} (hne : ¬ (b = 0 ∧ z = 0)) :
    ∃ A : ∀ n, Set (Conf (n+2)), Tendsto (fun n => ((B n).law b z).real (A n)) atTop (𝓝 1) ∧
      Tendsto (fun n => ((A n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) :=
  (eqFun_easyAxis hΔ hl hT).carrier hJ hP B
    (entropy_lt_easyAxis hΔ hl hT b (neg_nonpos.2 (abs_nonneg z)) fun h => hne ⟨h.1, by simpa using h.2⟩)

end Chain

#print axioms Model.entropy_lt
#print axioms entropy_lt_isotropic
#print axioms entropy_lt_easyAxis
#print axioms Plane.entropy_lt
#print axioms Chain.EqFun.carrier
#print axioms Chain.carrier_plane
#print axioms Chain.carrier_isotropic
#print axioms Chain.carrier_easyAxis
end XXZ.AnnalsGibbs.TBA
end
