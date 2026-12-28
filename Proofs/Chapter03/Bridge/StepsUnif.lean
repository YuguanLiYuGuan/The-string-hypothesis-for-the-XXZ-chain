import Bridge.StepsUnifBase

/-!
Proposition 3.2 (04_inversion.tex:160-168) with constants that do not depend on the joint eigenbases, on the numbers of down spins
or on b in a bounded interval.

The order of the quantifiers is: given Δ (or α), the kind of the ends `per`, the end fields or the twist a, g, the row j or the
dimension D, ε > 0, β and a compact set K in the strip without the lines on which p_D is not defined, there are C, γ > 0 and L₀
such that for all numbers of down spins m_L, all orthonormal bases V_L of joint eigenvectors of the transfer matrices in the
sectors N = m_L with eigenvalue functions f_L, all L ≥ L₀ with ε ≤ m_L/L ≤ 1-ε and all b with |b| ≤ β

  E|p_D(ζ) - 1| ≤ Ce^{-γL} for every ζ ∈ K,   P(|p_D(ζ) - 1| ≤ Ce^{-γL} for all ζ ∈ K) ≥ 1 - Ce^{-γL},

where E, P belong to the Gibbs law of the sector N = m_L at the inverse temperature b (`SmallOn`).

* `uniform_plane`: 0 < α ≤ 1/2, every row j of the table.  `uniform_cstar`: C_*/h_0 in place of p_D - 1 at α = p/s for the last
  row, where D = s.
* `uniform_isotropic`: Δ = 1, D ≥ 2.  `uniform_easyAxis`: Δ > 1, D ≥ 2.
* `uniform_norm_plane`, `uniform_norm_isotropic`, `uniform_norm_easyAxis`: the matrix 𝐩_D is bounded in operator norm by a
  constant that depends only on Δ, `per`, a, g, D and K, and the same constant bounds |p_D| for all joint eigenbases.  Here no
  condition on m_L/L is needed.

`StepsNorm.lean` and `StepsNormAxis.lean` contain the statements for one sequence of joint eigenbases, from which these follow by
`uniform_core` and `norm_core`.  For given ν in (0,1) one ε serves for all sequences with m_L/L → ν (`density_window`), and the
probabilities tend to one by `SmallOn.tendsto`.

Section 3.1 of the paper states that its bounds are locally uniform in all real parameters, including the boundary parameters
(03_gibbs.tex:3-4).  In Proposition 3.2 this is proved here for b; Δ, a and g are fixed, and C, γ may depend on them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op)
open Gibbs.Bond (liftVector Interior)
open Step61.Site.Fusion.Spin.MetricForm

/-! ### p_D and C_*/h_0 as functions of the eigenvalue function -/

/-- p_D(ζ) = F_{0D}(w)F_{1,D+1}(w)/(h_0(w)h_D(w)) at w = ζ + iφ - Dη, η = it, for the eigenvalue function τ of the transfer
matrix. -/
def pD (e : Lim.Ends) (s c : ℂ → ℂ) (η : ℂ) (t φ : ℝ) (D L : ℕ) (τ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  Inv.quot (fun w => e.h s c η L 0 w * e.h s c η L D w) (fusedT e s c t L τ 0 D) (fusedT e s c t L τ 1 (D+1)) (shiftD t φ D ζ)

/-- C_*(ζ)/h_0 = F_{1D}(w)/h_0(w) at w = ζ + iφ - Dη. -/
def cD (e : Lim.Ends) (s c : ℂ → ℂ) (η : ℂ) (t φ : ℝ) (D L : ℕ) (τ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  fusedT e s c t L τ 1 D (shiftD t φ D ζ) / e.h s c η L 0 (shiftD t φ D ζ)

/-- p_D and C_*/h_0 are holomorphic for Re ζ ≠ 0. -/
theorem plane_hol (e : Lim.Ends) (t φ : ℝ) {D : ℕ} (hD : 2 ≤ D) (L : ℕ) {τ : ℂ → ℂ} (hτ : Differentiable ℂ τ) :
    DifferentiableOn ℂ (pD e Complex.sinh Complex.cosh (t * Complex.I) t φ D L τ) {ζ | ζ.re ≠ 0} ∧
    DifferentiableOn ℂ (cD e Complex.sinh Complex.cosh (t * Complex.I) t φ D L τ) {ζ | ζ.re ≠ 0} := by
  have hs := Complex.differentiable_sinh
  have hc := Complex.differentiable_cosh
  have hη : (Complex.sinh (t * Complex.I)).re = 0 := by rw [Complex.sinh_mul_I]; simp [← Complex.ofReal_sin]
  have hreg : ∀ w : ℂ, w.re ≠ 0 → Har.EdgeReg Complex.sinh Complex.cosh (t * Complex.I) w := fun _ hw => Har.reg_plane hw
  have hm : MapsTo (shiftD t φ D) {ζ : ℂ | ζ.re ≠ 0} {w : ℂ | w.re ≠ 0} := fun ζ hζ => by
    change (shiftD t φ D ζ).re ≠ 0
    rw [shiftD_re]; exact hζ
  have hd : DifferentiableOn ℂ (shiftD t φ D) {ζ : ℂ | ζ.re ≠ 0} := by unfold shiftD; fun_prop
  have h1 := (holExt_of_TQ (Q := fun _ => 0) (E := {0}) (t := t) e hs hc hη hreg (fun v hv => by
    simpa using (hreg (2*v) (by simpa using hv)).s_ne 0) L hτ (fun u _ => by ring)).hol
  have h2 : ∀ l, DifferentiableOn ℂ (e.h Complex.sinh Complex.cosh (t * Complex.I) L l) {w | w.re ≠ 0} := fun l => by
    have h3 : Differentiable ℂ fun w : ℂ => Complex.sinh (w/2 + l*(t * Complex.I)) ^ (e.r * L) := by fun_prop
    exact ((Har.c₀_good e hs hc hη hreg l).2.mul h3.differentiableOn).congr fun w _ => e.h_eq _ _ _ L l w
  have h3 : ∀ l, ∀ w : ℂ, w.re ≠ 0 → e.h Complex.sinh Complex.cosh (t * Complex.I) L l w ≠ 0 := fun l w hw => by
    rw [e.h_eq]
    exact mul_ne_zero ((Har.c₀_good e hs hc hη (U := {w | w.re ≠ 0}) hreg l).1 w hw) (pow_ne_zero _ ((hreg w hw).s_ne l))
  exact ⟨(((h1 0 D (by omega)).mul (h1 1 (D+1) (by omega))).div ((h2 0).mul (h2 D)) fun w hw =>
    mul_ne_zero (h3 0 w hw) (h3 D w hw)).comp hd hm, ((h1 1 D (by omega)).div (h2 0) (h3 0)).comp hd hm⟩

theorem joint_diff {per : Bool} {a g t : ℝ} {L N : ℕ} {V : Frame L N} {f : Values L N} (h : Joint per L N t a g V f)
    (i : Sector L N) : Differentiable ℂ (f i) := by
  obtain ⟨q, hq⟩ := h.fixed
  exact fun u => (hq.analytic i u).differentiableAt

variable (per : Bool) (a g : ℝ) {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)

/-! ### Δ = cos πα, 0 < α ≤ 1/2 -/

section Plane
variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)

include hε hK h0 h1 in
/-- **Proposition 3.2 for 0 < α ≤ 1/2**, for every row j of the table, D = D_j: p_D = 1 + O(e^{-γL}) in mean at every point of K,
and uniformly on K except on a set of probability O(e^{-γL}). -/
theorem uniform_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → SmallOn (gibbs per (π*α) a g V b L)
        (fun i ζ => pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L
          (f L i) ζ - 1) K (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hj hj2
  simp only [← gibbsD_cos]
  refine uniform_core (A := fun L N => Joint per L N (π*α) a g) (F := fun L τ ζ => pD (ends per a g) Complex.sinh Complex.cosh
    ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j) L τ ζ - 1) (fun L N => exists_joint per L N (π*α) a g)
    (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_) (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · exact ((plane_hol _ _ _ (by omega) L (joint_diff h i)).1.sub_const 1).mono fun ζ hζ => hζ.2
  · choose q hq using fun L => (hF L).fixed
    simp only [gibbsD_cos]
    exact mean_rate_plane hq h0 h1 (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hj hj2 K hKU hK

include hε hK h0 h1 in
/-- **Proposition 3.2, C_*/h_0**, at α = p/s for the last row J of the table, where D_J = s and C_* = F_{1s}. -/
theorem uniform_cstar {J : ℕ} (hJ : Complete α J) (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    ∃ C γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → SmallOn (gibbs per (π*α) a g V b L)
        (fun i => cD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J) L (f L i))
        K (C * Real.exp (-(γ * L))) := by
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le
  simp only [← gibbsD_cos]
  refine uniform_core (A := fun L N => Joint per L N (π*α) a g) (F := cD (ends per a g) Complex.sinh Complex.cosh
    ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α J) (dimR α J)) (fun L N => exists_joint per L N (π*α) a g)
    (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_) (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · exact (plane_hol _ _ _ (by omega) L (joint_diff h i)).2.mono fun ζ hζ => hζ.2
  · choose q hq using fun L => (hF L).fixed
    simp only [gibbsD_cos]
    exact (cstar_plane hq h0 h1 (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hJ hK hKU).1

include hK h0 h1 in
/-- **Proposition 3.2, the norm of 𝐩_D, for 0 < α ≤ 1/2**: one bound for all lengths; it also bounds |p_D| for all joint
eigenbases. -/
theorem uniform_norm_plane {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    let G : ∀ L, ℂ → Product.Physical L := fun L ζ => pMat per (dimR α j - 2) L (π*α) a g
      (Twisted.start (dimR α j - 2) (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I))
    let p := pD (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (π*α) (Ang.phD α j) (dimR α j)
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖G L ζ‖ ≤ C ∧ ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, Joint per L (m L) (π*α) a g (V L) (f L)) → ∀ i,
        op (G L ζ) (liftVector (lifted V L i)) = p L (f L i) ζ • liftVector (lifted V L i) ∧ ‖p L (f L i) ζ‖ ≤ C :=
  norm_core (A := fun L N => Joint per L N (π*α) a g) (fun L N => exists_joint per L N (π*α) a g) fun m V f _ hF hi => by
    choose q hq using fun L => (hF L).fixed
    exact (norm_p_plane hq h0 h1 (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hj hj2 hK hKU).1
end Plane

/-! ### Δ = 1 and Δ > 1 -/

section Axis
variable {D : ℕ} (hD : 2 ≤ D)

include hε hK hD in
/-- **Proposition 3.2 for Δ = 1**, every D ≥ 2. -/
theorem uniform_isotropic (hKU : K ⊆ offLines 1 {0}) :
    ∃ C γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → SmallOn (gibbsD 1 per a g V b L)
        (fun i ζ => pD (ends per a g) id (fun _ => 1) Complex.I 1 0 D L (f L i) ζ - 1) K (C * Real.exp (-(γ * L))) := by
  have hz : conj (0:ℂ) = 0 ∨ conj (0:ℂ) = -0 := Or.inl (map_zero _)
  refine uniform_core (A := fun L N => JointZ per L N 0 1 a g) (F := fun L τ ζ => pD (ends per a g) id (fun _ => 1) Complex.I 1 0
    D L τ ζ - 1) (fun L N => exists_jointZ hz per L N 1 a g) (offLines_open _ isClosed_singleton) (fun L N V f h i => ?_)
    (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    exact ((prodRat_hol per M L a g (h.analytic i)).congr fun ζ _ => (quot_wron_rat per M L a g (f i) ζ).1).sub_const 1
  · choose q hq using fun L => (hF L).fixed hz
    exact mean_rate_isotropic hq (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD K hKU hK

include hε hK hD in
/-- **Proposition 3.2 for Δ > 1**, every D ≥ 2. -/
theorem uniform_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L → ∀ b : ℝ, |b| ≤ β → SmallOn (gibbsD Δ per a g V b L)
        (fun i ζ => pD (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L (f L i) ζ - 1)
        K (C * Real.exp (-(γ * L))) := by
  have hz : conj Complex.I = Complex.I ∨ conj Complex.I = -Complex.I := Or.inr Complex.conj_I
  refine uniform_core (A := fun L N => JointZ per L N Complex.I (Real.arcosh Δ) a g) (F := fun L τ ζ => pD (ends per a g)
    Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D L τ ζ - 1)
    (fun L N => exists_jointZ hz per L N (Real.arcosh Δ) a g) (offLines_open _ closed_sin) (fun L N V f h i => ?_)
    (fun b K hK hKU m V f _ hF hi => ?_) hε β hK hKU
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
    exact ((prodSin_hol per M L (Real.arcosh Δ) a g (h.analytic i)).congr fun ζ _ =>
      (quot_wron_sin per M L (Real.arcosh Δ) a g (f i) ζ).1).sub_const 1
  · choose q hq using fun L => (hF L).fixed hz
    exact mean_rate_easyAxis hq hΔ (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD K hKU hK

include hK hD in
/-- **Proposition 3.2, the norm of 𝐩_D, for Δ = 1.** -/
theorem uniform_norm_isotropic (hKU : K ⊆ offLines 1 {0}) :
    let p := pD (ends per a g) id (fun _ => 1) Complex.I 1 0 D
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatR per (D-2) L a g ζ‖ ≤ C ∧ ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L))
      (f : Inversion.Reorder.Fusion.Ends.Values m) [∀ L, Nonempty (Sector L (m L))],
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) → ∀ i,
        op (pMatR per (D-2) L a g ζ) (liftVector (lifted V L i)) = p L (f L i) ζ • liftVector (lifted V L i) ∧
        ‖p L (f L i) ζ‖ ≤ C := by
  have hz : conj (0:ℂ) = 0 ∨ conj (0:ℂ) = -0 := Or.inl (map_zero _)
  refine norm_core (A := fun L N => JointZ per L N 0 1 a g) (fun L N => exists_jointZ hz per L N 1 a g) fun m V f _ hF hi => ?_
  choose q hq using fun L => (hF L).fixed hz
  exact (norm_p_isotropic hq (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD hK hKU).1

include hK hD in
/-- **Proposition 3.2, the norm of 𝐩_D, for Δ > 1.** -/
theorem uniform_norm_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    let p := pD (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) (Real.arcosh Δ) 0 D
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatS per (D-2) L (Real.arcosh Δ) a g ζ‖ ≤ C ∧ ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L))
      (f : Inversion.Reorder.Fusion.Ends.Values m) [∀ L, Nonempty (Sector L (m L))],
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) → ∀ i,
        op (pMatS per (D-2) L (Real.arcosh Δ) a g ζ) (liftVector (lifted V L i)) =
          p L (f L i) ζ • liftVector (lifted V L i) ∧ ‖p L (f L i) ζ‖ ≤ C := by
  have hz : conj Complex.I = Complex.I ∨ conj Complex.I = -Complex.I := Or.inr Complex.conj_I
  refine norm_core (A := fun L N => JointZ per L N Complex.I (Real.arcosh Δ) a g)
    (fun L N => exists_jointZ hz per L N (Real.arcosh Δ) a g) fun m V f _ hF hi => ?_
  choose q hq using fun L => (hF L).fixed hz
  exact (norm_p_easyAxis hq hΔ (fun L => StringsIX.Resonance.Opp.Primitive.sector_size) hi hD hK hKU).1
end Axis

#print axioms uniform_plane
#print axioms uniform_cstar
#print axioms uniform_norm_plane
#print axioms uniform_isotropic
#print axioms uniform_easyAxis
#print axioms uniform_norm_isotropic
#print axioms uniform_norm_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
