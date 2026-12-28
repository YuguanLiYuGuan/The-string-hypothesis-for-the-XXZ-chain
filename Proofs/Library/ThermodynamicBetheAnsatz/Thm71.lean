import AnnalsGibbs.ClaudeTBARaw

/-!
Theorem 7.1: the thermodynamic equations in terms of the two-body scattering kernels.

The kernels a_i and B_ij are the logarithmic derivatives (7.2), (7.3).  For Δ = 1 and Δ > 1 the
species are the rows i ≥ 1 with u_i = i, φ_i = 0 and σ_i = 1, on the line and on the circle of length
2π.  For Δ = cos(πα), 0 < α ≤ 1/2, the species are those of the table of Section 4.3, including + and -
in the terminal row of a finite table.

P denotes the function pressureTBA, respectively Pr, of the solution of the nearest-neighbour
equations.  Its identification with the physical pressure p is not part of these files.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA
open Raw

/-! ### Δ ≥ 1 -/

section Axis
open Axis
variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

/-- The statement of Theorem 7.1 for Δ ≥ 1, for the solution (l, T) of (4.2) and (4.3). -/
structure ScatteringAxis (μ : Measure X) (s : X → ℝ) (a : ℕ → X → ℝ) (B : ℕ → ℕ → X → ℝ)
    (g b z : ℝ) (l T : ℕ → X → ℝ) : Prop where
  /-- the equilibrium densities belong to the classes below -/
  in_class : (∀ i, 1 ≤ i → Integrable (T i) μ ∧ Integrable (rho l T i) μ ∧
    ∀ x, 0 < rho l T i x ∧ rho l T i x < T i x) ∧ PotClass μ z (ell T (rho l T))
  /-- (7.5), (7.6), (7.7) at every point with absolute convergence, for the equilibrium densities -/
  equilibrium : Coupled μ a B g b z (pressureTBA μ s a g b l) T (rho l T)
  /-- for integrable densities 0 ≤ ρ_i ≤ T_i, (7.5) is equivalent to T = e₁ s + K (T - ρ) with
  bounded masses -/
  density_iff : ∀ T' ρ' : ℕ → X → ℝ, (∀ i, 1 ≤ i → Integrable (T' i) μ) →
    (∀ i, 1 ≤ i → Integrable (ρ' i) μ) → (∀ i, 1 ≤ i → ∀ᵐ x ∂μ, 0 ≤ ρ' i x ∧ ρ' i x ≤ T' i x) →
    ((∀ i, 1 ≤ i → (Summable fun j => ∫ x, |conv μ (B i (j+1)) (ρ' (j+1)) x| ∂μ) ∧
      ∀ᵐ x ∂μ, HasSum (fun j => conv μ (B i (j+1)) (ρ' (j+1)) x) (a i x - T' i x)) ↔
    Competitor μ s (fun j x => T' j x - ρ' j x) T')
  /-- for sup_i ‖ℓ_i - l_i⁰‖_∞ < ∞, (7.6) is equivalent to (4.2) -/
  potential_iff : ∀ ℓ : ℕ → X → ℝ, PotClass μ z ℓ →
    ((∀ i, 1 ≤ i → ∀ᵐ x ∂μ, HasSum (fun j => conv μ (B i (j+1)) (Rl ℓ (j+1)) x)
        (ℓ i x - (4 * π * b * g * a i x - z * i))) ↔
      ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, ℓ i x = 4 * π * b * g * src s i x +
        KOp μ s (fun j y => Real.log (1 + Real.exp (ℓ j y))) i x)
  /-- in these classes (7.5) and (7.6) together have exactly the equilibrium densities as solution -/
  solution : ∀ T' ρ' : ℕ → X → ℝ, (∀ i, 1 ≤ i → Integrable (T' i) μ) →
    (∀ i, 1 ≤ i → Integrable (ρ' i) μ) → (∀ i, 1 ≤ i → ∀ᵐ x ∂μ, 0 < ρ' i x ∧ ρ' i x < T' i x) →
    PotClass μ z (ell T' ρ') →
    ((∀ i, 1 ≤ i → (Summable fun j => ∫ x, |conv μ (B i (j+1)) (ρ' (j+1)) x| ∂μ) ∧
      (∀ᵐ x ∂μ, HasSum (fun j => conv μ (B i (j+1)) (ρ' (j+1)) x) (a i x - T' i x)) ∧
      ∀ᵐ x ∂μ, HasSum (fun j => conv μ (B i (j+1)) (Rl (ell T' ρ') (j+1)) x)
        (ell T' ρ' i x - (4 * π * b * g * a i x - z * i))) ↔
    ∀ i, 1 ≤ i → T' i =ᵐ[μ] T i ∧ ρ' i =ᵐ[μ] rho l T i)

theorem ScatteringAxis.congr {μ : Measure X} {s : X → ℝ} {a a' : ℕ → X → ℝ} {B B' : ℕ → ℕ → X → ℝ}
    {g b z : ℝ} {l T : ℕ → X → ℝ} (h : ScatteringAxis μ s a B g b z l T)
    (ha : ∀ i, 1 ≤ i → a i = a' i) (hB : ∀ i, 1 ≤ i → ∀ j, 1 ≤ j → B i j = B' i j) :
    ScatteringAxis μ s a' B' g b z l T where
  in_class := h.in_class
  equilibrium := by
    have e : pressureTBA μ s a g b l = pressureTBA μ s a' g b l := by
      unfold pressureTBA; rw [ha 1 le_rfl]
    rw [← e]; exact h.equilibrium.congr ha hB
  density_iff T' ρ' h1 h2 h3 := by
    refine Iff.trans (forall₂_congr fun i hi => ?_) (h.density_iff T' ρ' h1 h2 h3)
    simp only [ha i hi, hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))]
  potential_iff ℓ h1 := by
    refine Iff.trans (forall₂_congr fun i hi => ?_) (h.potential_iff ℓ h1)
    simp only [ha i hi, hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))]
  solution T' ρ' h1 h2 h3 h4 := by
    refine Iff.trans (forall₂_congr fun i hi => ?_) (h.solution T' ρ' h1 h2 h3 h4)
    simp only [ha i hi, hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))]

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

theorem Model.scattering (M : Model X μ) {b z : ℝ} (hz : z ≤ 0) {l T : ℕ → X → ℝ}
    (hl : NonlinearTBA μ M.S.s M.g b z l) (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) :
    ScatteringAxis μ M.S.s M.a (Bk M) M.g b z l T where
  in_class := by
    refine ⟨fun i hi => ⟨T_int M hl hT hi, rho_int M hl hT hi, rho_pos M hl hT hi⟩, ?_⟩
    have h := class_of_solution M hl
    have e : ∀ i, 1 ≤ i → ell T (rho l T) i = l i := fun i hi => funext (ell_eq M hl hT hi)
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨fun i hi => by rw [e i hi]; exact h.meas i hi, C, fun i hi => by rw [e i hi]; exact hC i hi⟩
  equilibrium := coupled M hl hT hz
  density_iff _ _ h1 h2 h3 := densities_iff M h1 h2 h3
  potential_iff ℓ h1 := by
    refine Iff.trans (forall₂_congr fun i _ => ?_) (potentials_iff M h1 hz b)
    have e : ∀ x, ℓ i x - (4 * π * b * M.g * M.a i x - z * i) =
        ℓ i x + z * i - 4 * π * b * M.g * M.a i x := fun x => by ring
    simp only [e]
    exact Iff.rfl
  solution _ _ h1 h2 h3 h4 := coupled_iff M hz hl hT h1 h2 h3 h4

/-- **Theorem 7.1**, Δ = 1: φ(w) = w/2, η = i, g = 1, on the line. -/
theorem thm_7_1_isotropic {a : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ}
    (ha : ∀ i : ℕ, 1 ≤ i → ∀ x, (a i x : ℂ) = rawA phiR 1 i 0 x)
    (hB : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ x, (B i j x : ℂ) = rawB phiR 1 i j 0 0 x)
    {b z : ℝ} (hz : z ≤ 0) {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    ScatteringAxis volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) a B 1 b z l T := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT ⊢
  refine (lineModel.scattering hz hl hT).congr (fun i hi => funext fun x => ?_)
    fun i hi j hj => funext fun x => ?_
  · have h1 := ha i hi x
    rw [rawA_line] at h1
    exact (Complex.ofReal_injective h1).symm
  · have h1 := hB i j hi hj x
    rw [rawB_line hi hj] at h1
    exact (Complex.ofReal_injective h1).symm

/-- **Theorem 7.1**, Δ > 1: φ(w) = sin(w/2), η = it with t = arcosh Δ, g = sinh t, on the circle of
length 2π. -/
theorem thm_7_1_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {a : ℕ → Circ → ℝ} {B : ℕ → ℕ → Circ → ℝ}
    (ha : ∀ i : ℕ, 1 ≤ i → ∀ x : ℝ, (a i (x : Circ) : ℂ) = rawA phiT (Real.arcosh Δ) i 0 x)
    (hB : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ x : ℝ,
      (B i j (x : Circ) : ℂ) = rawB phiT (Real.arcosh Δ) i j 0 0 x)
    {b z : ℝ} (hz : z ≤ 0) {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    ScatteringAxis volume (sCirc (Real.arcosh Δ)) a B (Real.sinh (Real.arcosh Δ)) b z l T := by
  refine ((circleModel Δ hΔ).scattering hz hl hT).congr (fun i hi => funext fun y => ?_)
    fun i hi j hj => funext fun y => ?_
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h1 := ha i hi x
    rw [rawA_circle (Real.arcosh_pos hΔ)] at h1
    exact (Complex.ofReal_injective h1).symm
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h1 := hB i j hi hj x
    rw [rawB_circle hΔ hi hj] at h1
    exact (Complex.ofReal_injective h1).symm

end Axis

/-! ### Δ < 1 -/

namespace Plane
open Species

/-- The statement of Theorem 7.1 for a table with N ≤ ∞ rows; the sums run over all species,
including + and - in the terminal row of a finite table. -/
structure ScatteringPlane (α : ℝ) (N : ℕ∞) (a : Species → ℝ → ℝ) (B : Species → Species → ℝ → ℝ)
    (b z : ℝ) : Prop where
  /-- the potentials are defined -/
  pos : ∀ (i : Sp N) x, 0 < rS N α b z i x ∧ rS N α b z i x < TS α b z i x
  /-- the equilibrium densities belong to the classes below -/
  in_class : (∀ i : Sp N, Integrable (TS α b z i) ∧ Integrable (rS N α b z i)) ∧
    PotClass N α z (ellD (TS α b z) (rS N α b z))
  /-- (7.5) at every point -/
  density : ∀ (i : Sp N) x, HasSum (fun j : Sp N => conv (B i j) (rS N α b z j) x)
    (a i x - i.1.sg α * TS α b z i x)
  /-- absolute convergence in L¹ -/
  density_abs : ∀ i : Sp N, Summable fun j : Sp N => ∫ x, |conv (B i j) (rS N α b z j) x|
  /-- (7.6) at every point, for ℓ_i = log((T_i - ρ_i)/ρ_i) and R_i = log(1 + e^{-ℓ_i}) -/
  potential : ∀ (i : Sp N) x, HasSum (fun j : Sp N => j.1.sg α *
      conv (B i j) (fun y => Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j y))) x)
    (ellD (TS α b z) (rS N α b z) i x -
      (4 * π * b * Real.sin (π * α) * a i x - z * i.1.len α))
  /-- absolute convergence in L^∞ -/
  potential_abs : ∀ i : Sp N, ∃ M : Sp N → ℝ, Summable M ∧ ∀ (j : Sp N) x, |j.1.sg α *
    conv (B i j) (fun y => Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j y))) x| ≤ M j
  /-- (7.7) -/
  pressure : HasSum (fun j : Sp N => j.1.sg α * ∫ x, a j x *
    Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j x))) (Pr α b z + z / 2)
  /-- absolute convergence -/
  pressure_abs : Summable fun j : Sp N => |j.1.sg α * ∫ x, a j x *
    Real.log (1 + Real.exp (-ellD (TS α b z) (rS N α b z) j x))|
  /-- for integrable densities 0 ≤ ρ_i ≤ T_i, (7.5) is equivalent to T_- = T_+ and T = e₁ s_α + 𝒦ᵀH -/
  density_iff : ∀ T ρ : Species → ℝ → ℝ, (∀ i : Sp N, Integrable (T i)) →
    (∀ i : Sp N, Integrable (ρ i)) → (∀ i : Sp N, ∀ᵐ x, 0 ≤ ρ i x ∧ ρ i x ≤ T i x) →
    ((∀ i : Sp N, (Summable fun j : Sp N => ∫ x, |conv (B i j) (ρ j) x|) ∧
      ∀ᵐ x, HasSum (fun j : Sp N => conv (B i j) (ρ j) x) (a i x - i.1.sg α * T i x)) ↔
    (∀ J : ℕ, (J:ℕ∞) = N → T (V J) =ᵐ[volume] T (U J)) ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, T (U j) x = (if j = 1 then sP α x else 0) +
        KPt α N (holes N (fun j => T (U j)) (fun j => ρ (U j)) (ρ (V N.toNat))) j x)
  /-- for sup_i ‖ℓ_i - ℓ_i⁰‖_∞ < ∞, (7.6) is equivalent to ℓ_+ + ℓ_- = -(u+v)z and (4.22) -/
  potential_iff : ∀ ℓ : Species → ℝ → ℝ, PotClass N α z ℓ →
    ((∀ i : Sp N, ∀ᵐ x, HasSum (fun j : Sp N => j.1.sg α *
        conv (B i j) (fun y => Real.log (1 + Real.exp (-ℓ j y))) x)
      (ℓ i x - (4 * π * b * Real.sin (π * α) * a i x - z * i.1.len α))) ↔
    (∀ J : ℕ, (J:ℕ∞) = N → ∀ᵐ x, ℓ (U J) x + ℓ (V J) x = -(((row α J).u + (row α J).v) * z)) ∧
      ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, lOf N α z ℓ j x =
        (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
          KP α N (fun i y => hP α z i (lOf N α z ℓ i y)) j x)
  /-- in these classes (7.5) and (7.6) together have exactly the equilibrium densities as solution -/
  solution : ∀ T ρ : Species → ℝ → ℝ, (∀ i : Sp N, Integrable (T i)) →
    (∀ i : Sp N, Integrable (ρ i)) → (∀ i : Sp N, ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x) →
    PotClass N α z (ellD T ρ) →
    ((∀ i : Sp N, (Summable fun j : Sp N => ∫ x, |conv (B i j) (ρ j) x|) ∧
      (∀ᵐ x, HasSum (fun j : Sp N => conv (B i j) (ρ j) x) (a i x - i.1.sg α * T i x)) ∧
      ∀ᵐ x, HasSum (fun j : Sp N => j.1.sg α *
          conv (B i j) (fun y => Real.log (1 + Real.exp (-ellD T ρ j y))) x)
        (ellD T ρ i x - (4 * π * b * Real.sin (π * α) * a i x - z * i.1.len α))) ↔
    ∀ i : Sp N, T i =ᵐ[volume] TS α b z i ∧ ρ i =ᵐ[volume] rS N α b z i)

theorem ScatteringPlane.congr {α : ℝ} {N : ℕ∞} {a a' : Species → ℝ → ℝ}
    {B B' : Species → Species → ℝ → ℝ} {b z : ℝ} (h : ScatteringPlane α N a B b z)
    (ha : ∀ i : Sp N, a i = a' i) (hB : ∀ i j : Sp N, B i j = B' i j) :
    ScatteringPlane α N a' B' b z := by
  obtain ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [ha, hB] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem rS_pos {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b z : ℝ) (i : Sp N) (x : ℝ) :
    0 < rS N α b z i x ∧ rS N α b z i x < TS α b z i x := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | U j =>
    have h1 := TE_pos hL b z hi.1 hi.2 x
    have h2 := thE_mem N α b z j x
    exact ⟨mul_pos h1 h2.1, mul_lt_of_lt_one_right h1 h2.2⟩
  | V j =>
    have h1 := TE_pos hL b z hi.1 hi.2.le x
    have h2 := thm_mem α z j (lE α b z j x)
    exact ⟨mul_pos h1 h2.1, mul_lt_of_lt_one_right h1 h2.2⟩

theorem class_equilibrium {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b z : ℝ) :
    (∀ i : Sp N, Integrable (TS α b z i) ∧ Integrable (rS N α b z i)) ∧
      PotClass N α z (ellD (TS α b z) (rS N α b z)) := by
  refine ⟨fun i => ?_, fun i => ?_, 4 * π * Real.sin (π * α) * |b| * bdC α, fun i =>
    Eventually.of_forall fun x => ?_⟩
  · obtain ⟨i, hi⟩ := i
    cases i with
    | U j => exact ⟨(tot α b z j).integrable, mul_bdd_int (tot α b z j).integrable
        (bm_of_mem (continuous_thE N α b z j) (thE_mem N α b z j))⟩
    | V j => exact ⟨(tot α b z j).integrable, mul_bdd_int (tot α b z j).integrable
        (bm_of_mem (continuous_thm α b z j) fun x => thm_mem α z j _)⟩
  · obtain ⟨i, hi⟩ := i
    cases i with
    | U j =>
      change AEStronglyMeasurable (ellS N α b z (U j)) volume
      rw [ellS_U hL b z hi.1 hi.2]
      exact ((map_continuous (lE α b z j)).sub continuous_const).aestronglyMeasurable
    | V j =>
      change AEStronglyMeasurable (ellS N α b z (V j)) volume
      rw [ellS_V hL b z hi.1 hi.2]
      exact ((map_continuous (lE α b z j)).neg.sub continuous_const).aestronglyMeasurable
  · have h1 : ∀ j, |(dev α b z j).fn x| ≤ 4 * π * Real.sin (π * α) * |b| * bdC α := fun j =>
      (((dev α b z j).fn.norm_coe_le_norm x).trans (BInt.norm_fn_le _)).trans
        (dev_norm hL.pos hL.le_half b z j)
    obtain ⟨i, hi⟩ := i
    cases i with
    | U j =>
      change |ellS N α b z (U j) x - ell0 N α z (U j)| ≤ _
      rw [ellS_U hL b z hi.1 hi.2]
      have e : ellU N α b z j x - ell0 N α z (U j) = (dev α b z j).fn x := by
        unfold ellU ell0; rw [lE_apply]; ring
      rw [e]; exact h1 j
    | V j =>
      change |ellS N α b z (V j) x - ell0 N α z (V j)| ≤ _
      rw [ellS_V hL b z hi.1 hi.2]
      have e : ellV α b z j x - ell0 N α z (V j) = -(dev α b z j).fn x := by
        unfold ellV ell0; rw [lE_apply]; ring
      rw [e, abs_neg]; exact h1 j

theorem scattering {α : ℝ} {N : ℕ∞} (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    ScatteringPlane α N (Species.a α) (Species.B α) b z := by
  have e : ∀ (i : Species) (ℓ x : ℝ), ℓ - (4 * π * b * Real.sin (π * α) * i.a α x - z * i.len α) =
      ℓ + z * i.len α - ampl α b * i.a α x := fun i ℓ x => by unfold ampl; ring
  refine ⟨rS_pos hL b z, class_equilibrium hL b z, coupledD hL b z, absD hL b z, fun i x => ?_, absL hL b z, coupledP hL b hz,
    (coupledP hL b hz).summable.abs, fun T ρ h1 h2 h3 => densities_iff hL h1 h2 h3,
    fun ℓ h1 => ?_, fun T ρ h1 h2 h3 h4 => ?_⟩
  · rw [e]; exact coupledL hL b hz i x
  · simp only [e]; exact potentials_iff hL b hz h1
  · simp only [e]; exact coupled_iff hL b hz h1 h2 h3 h4

/-- **Theorem 7.1**, Δ = cos(πα) with 0 < α ≤ 1/2: φ(w) = sinh(w/2), η = iπα, g = sin(πα).  The
number of rows len α is finite for rational and infinite for irrational α. -/
theorem thm_7_1_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {a : Species → ℝ → ℝ}
    {B : Species → Species → ℝ → ℝ}
    (ha : ∀ (i : Sp (len α)) x, (a i x : ℂ) = rawA phiH (π * α) (i.1.len α) (i.1.phase α) x)
    (hB : ∀ (i j : Sp (len α)) x, (B i j x : ℂ) =
      rawB phiH (π * α) (i.1.len α) (j.1.len α) (i.1.phase α) (j.1.phase α) x)
    (b : ℝ) {z : ℝ} (hz : z ≤ 0) : ScatteringPlane α (len α) a B b z := by
  refine (scattering (isLen_len h0 h) b hz).congr (fun i => funext fun x => ?_)
    fun i j => funext fun x => ?_
  · have h1 := ha i x
    rw [rawA_plane] at h1
    exact (Complex.ofReal_injective h1).symm
  · have h1 := hB i j x
    rw [rawB_plane] at h1
    exact (Complex.ofReal_injective h1).symm

end Plane

#print axioms thm_7_1_isotropic
#print axioms thm_7_1_easyAxis
#print axioms Plane.thm_7_1_easyPlane
end XXZ.AnnalsGibbs.TBA
end
