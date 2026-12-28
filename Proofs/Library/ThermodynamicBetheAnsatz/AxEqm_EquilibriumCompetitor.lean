import AnnalsGibbs.ClaudeTBAAxThm

/-!
Theorem 7.1 for Δ ≥ 1 at equilibrium, at every point of the rapidity space, and the uniqueness of the
solution of the coupled system in the classes of Section 4.1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis

/-! ### Statements -/

section Statement
variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

/-- ρ = T - H, H = (1 + e^{-l})^{-1} T. -/
def rho (l T : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ := T i x - holes l T i x

/-- ℓ_i = log((T_i - ρ_i)/ρ_i). -/
def ell (T ρ : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ := Real.log ((T i x - ρ i x) / ρ i x)

/-- R_i = log(1 + e^{-ℓ_i}). -/
def Rl (ℓ : ℕ → X → ℝ) (i : ℕ) (x : X) : ℝ := Real.log (1 + Real.exp (-ℓ i x))

/-- The equations (7.5)-(7.7) for Δ ≥ 1, for densities T, ρ and a pressure P.  Row j of the paper is
the term j - 1 of the sums. -/
structure Coupled (μ : Measure X) (a : ℕ → X → ℝ) (B : ℕ → ℕ → X → ℝ) (g b z P : ℝ)
    (T ρ : ℕ → X → ℝ) : Prop where
  /-- the potentials are defined -/
  pos : ∀ i, 1 ≤ i → ∀ x, 0 < ρ i x ∧ ρ i x < T i x
  /-- (7.5), at every x -/
  density : ∀ i, 1 ≤ i → ∀ x,
    HasSum (fun j => conv μ (B i (j+1)) (ρ (j+1)) x) (a i x - T i x)
  /-- the sum in (7.5) converges absolutely in L¹ -/
  density_abs : ∀ i, 1 ≤ i → Summable fun j => ∫ x, |conv μ (B i (j+1)) (ρ (j+1)) x| ∂μ
  /-- (7.6), at every x -/
  potential : ∀ i, 1 ≤ i → ∀ x,
    HasSum (fun j => conv μ (B i (j+1)) (Rl (ell T ρ) (j+1)) x)
      (ell T ρ i x - (4 * π * b * g * a i x - z * i))
  /-- the sum in (7.6) converges absolutely in L^∞ -/
  potential_abs : ∀ i, 1 ≤ i → ∃ m : ℕ → ℝ, Summable m ∧
    ∀ j x, |conv μ (B i (j+1)) (Rl (ell T ρ) (j+1)) x| ≤ m j
  /-- (7.7) -/
  pressure : HasSum (fun j => ∫ x, a (j+1) x * Rl (ell T ρ) (j+1) x ∂μ) (P + z / 2)
  /-- the sum in (7.7) converges absolutely -/
  pressure_abs : Summable fun j => |∫ x, a (j+1) x * Rl (ell T ρ) (j+1) x ∂μ|

/-- Only the rows i, j ≥ 1 of the kernels enter. -/
theorem Coupled.congr {μ : Measure X} {a a' : ℕ → X → ℝ} {B B' : ℕ → ℕ → X → ℝ} {g b z P : ℝ}
    {T ρ : ℕ → X → ℝ} (h : Coupled μ a B g b z P T ρ) (ha : ∀ i, 1 ≤ i → a i = a' i)
    (hB : ∀ i, 1 ≤ i → ∀ j, 1 ≤ j → B i j = B' i j) : Coupled μ a' B' g b z P T ρ where
  pos := h.pos
  density i hi x := by
    have := h.density i hi x
    simpa only [ha i hi, hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))] using this
  density_abs i hi := by
    have := h.density_abs i hi
    simpa only [hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))] using this
  potential i hi x := by
    have := h.potential i hi x
    simpa only [ha i hi, hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))] using this
  potential_abs i hi := by
    have := h.potential_abs i hi
    simpa only [hB i hi _ (Nat.succ_le_succ (Nat.zero_le _))] using this
  pressure := by
    have := h.pressure
    simpa only [ha _ (Nat.succ_le_succ (Nat.zero_le _))] using this
  pressure_abs := by
    have := h.pressure_abs
    simpa only [ha _ (Nat.succ_le_succ (Nat.zero_le _))] using this

end Statement

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (M : Model X μ)

section Equilibrium
variable {z b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
  (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T)
include hl

theorem class_of_solution : PotClass μ z l := by
  obtain ⟨C, hC⟩ := hl.bdd
  exact ⟨fun j hj => (hl.meas j hj).aestronglyMeasurable, C, fun j hj => Eventually.of_forall (hC j hj)⟩

include hT

theorem T_bounds {i : ℕ} (hi : 1 ≤ i) (x : X) : 0 < T i x ∧ T i x ≤ M.a i x := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [(M.solution_eq hl hT (by omega) x).2]
  exact ⟨M.T_pos z b n x, M.T_le z b n x⟩

theorem rho_eq (i : ℕ) (x : X) : rho l T i x = (1 + Real.exp (l i x))⁻¹ * T i x := by
  unfold rho holes; rw [← one_sub_fill]; ring

theorem rho_pos {i : ℕ} (hi : 1 ≤ i) (x : X) : 0 < rho l T i x ∧ rho l T i x < T i x := by
  have h1 := (T_bounds M hl hT hi x).1
  refine ⟨?_, ?_⟩
  · rw [rho_eq M hl hT]; positivity
  · unfold rho holes
    have := mul_pos (fill_pos (l i x)) h1
    linarith

/-- The potentials defined by the densities are the solution l. -/
theorem ell_eq {i : ℕ} (hi : 1 ≤ i) (x : X) : ell T (rho l T) i x = l i x := by
  have h1 := (T_bounds M hl hT hi x).1
  unfold ell
  rw [rho_eq M hl hT]
  have h2 : (T i x - (1 + Real.exp (l i x))⁻¹ * T i x) / ((1 + Real.exp (l i x))⁻¹ * T i x) =
      Real.exp (l i x) := by
    have h3 : 1 + Real.exp (l i x) ≠ 0 := by positivity
    field_simp
    ring
  rw [h2, Real.log_exp]

theorem equilibrium_competitor : Competitor μ M.S.s (holes l T) T := by
  have C := M.equilibrium_comp z b
  have eT : ∀ n x, T (n+1) x = M.T z b (n+1) x := fun n x => (M.solution_eq hl hT (by omega) x).2
  have eH : ∀ n x, holes l T (n+1) x = M.H z b (n+1) x := fun n x => by
    rw [holes, (M.solution_eq hl hT (by omega) x).1, eT]; rfl
  have eQ : ∀ n, holes l T (n+1) =ᵐ[μ] M.H z b (n+1) := fun n => Eventually.of_forall (eH n)
  have hj : ∀ j, 1 ≤ j → ∃ n, j = n + 1 := fun j hj => ⟨j - 1, by omega⟩
  refine ⟨fun j hj1 => ?_, fun j hj1 => ?_, fun j hj1 => ?_, ⟨1, fun j hj1 => ?_⟩, fun j hj1 => ?_⟩
  · obtain ⟨n, rfl⟩ := hj j hj1
    exact (C.int n).congr (eQ n).symm
  · obtain ⟨n, rfl⟩ := hj j hj1
    exact Eventually.of_forall fun x => by rw [eH]; exact C.nonneg n x
  · obtain ⟨n, rfl⟩ := hj j hj1
    exact Eventually.of_forall fun x => by rw [eH, eT]; exact C.le n x
  · obtain ⟨n, rfl⟩ := hj j hj1
    rw [integral_congr_ae (eQ n), ← ms_succ]
    exact C.ms_le_one _
  · exact Eventually.of_forall fun x => hT.eq j hj1 x

theorem T_int {i : ℕ} (hi : 1 ≤ i) : Integrable (T i) μ := by
  have ha : Integrable (M.a i) μ := by
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    exact M.a_int n
  refine ha.mono' (hT.meas i hi).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨h1, h2⟩ := T_bounds M hl hT hi x
  rw [Real.norm_of_nonneg h1.le]; exact h2

theorem rho_int {i : ℕ} (hi : 1 ≤ i) : Integrable (rho l T i) μ :=
  (T_int M hl hT hi).sub ((equilibrium_competitor M hl hT).int i hi)

/-- (7.5) at every point. -/
theorem density_eq {i : ℕ} (hi : 1 ≤ i) (x : X) :
    HasSum (fun j => conv μ (Bk M i (j+1)) (rho l T (j+1)) x) (M.a i x - T i x) := by
  obtain ⟨C, hC⟩ := hl.bdd
  obtain ⟨A, hA⟩ := M.a_bdd
  have hA0 : 0 ≤ A := (M.a_pos 0 0).le.trans (hA 0 0)
  have ha : ∀ j, 1 ≤ j → ∀ x, M.a j x ≤ A ∧ 0 < M.a j x := fun j hj x => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact ⟨hA n x, M.a_pos n x⟩
  have hE : 0 ≤ A * Real.exp C := by positivity
  have gb : ∀ n, ∀ᵐ x ∂μ, |rho l T (n+1) x| ≤ A * Real.exp C * wt n := fun n =>
    Eventually.of_forall fun x => by
      obtain ⟨h1, h2⟩ := T_bounds M hl hT (show 1 ≤ n+1 by omega) x
      have h3 := exp_bound (z := z) (n := n) (hC (n+1) (by omega) x)
      rw [abs_of_pos (rho_pos M hl hT (by omega) x).1, rho_eq M hl hT]
      have h4 : (1 + Real.exp (l (n+1) x))⁻¹ ≤ Real.exp (-l (n+1) x) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
      calc (1 + Real.exp (l (n+1) x))⁻¹ * T (n+1) x ≤ (Real.exp C * wt n) * A :=
            mul_le_mul (h4.trans h3) (h2.trans (ha _ (by omega) x).1) h1.le
              (mul_nonneg (Real.exp_pos _).le (wt_nonneg n))
        _ = _ := by ring
  have iH : ∀ j, 1 ≤ j → Integrable (holes l T j) μ := (equilibrium_competitor M hl hT).int
  have lH : ∀ j, 1 ≤ j → LX μ (holes l T j) := fun j hj => LX.of_int (iH j hj)
  have ia : ∀ i, 1 ≤ i → Integrable (M.a i) μ := fun j hj => by
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact M.a_int n
  have eqx : ∀ j, 1 ≤ j → ∀ x, M.a j x - holes l T j x =
      Kf M (fun j x => M.a j x - holes l T j x) j x + rho l T j x := by
    intro j hj x
    have hx := hT.eq j hj x
    have h0 : KOp μ M.S.s (fun i y => fill (l i y) * T i y) j x = Kf M (holes l T) j x :=
      KOp_eq M lH hj x
    rw [h0] at hx
    have e1 : Kf M (fun j x => M.a j x - holes l T j x) j x =
        Kf M M.a j x + (-1) * Kf M (holes l T) j x := by
      rw [← Kf_smul, ← Kf_add M (fun i hi => LX.of_int (ia i hi)) (fun i hi => (lH i hi).smul (-1)) hj]
      congr 1; funext i y; ring
    rw [e1, Kf_a M hj]
    unfold rho
    linarith
  have hφ : Tendsto (fun j : ℕ => (fun _ : ℕ => A) j / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := compare_sup M hE (fun j hj => (rho_int M hl hT hj).1) gb
    (f := fun j x => M.a j x - holes l T j x) (φ := fun _ => A)
    (fun j hj => ((ia j hj).sub (iH j hj)).1) (fun _ _ => hA0) hφ
    (fun j hj => Eventually.of_forall fun x => ?_) (fun j hj => Eventually.of_forall (eqx j hj))
    hi (eqx i hi x)
  · have e : M.a i x - holes l T i x - rho l T i x = M.a i x - T i x := by unfold rho; ring
    rw [e] at h1
    exact h1
  · obtain ⟨h2, h3⟩ := T_bounds M hl hT hj x
    have h4 := (rho_pos M hl hT hj x).1
    have h5 := mul_pos (fill_pos (l j x)) h2
    have h6 := (ha j hj x).1
    unfold rho at h4
    unfold holes at h4 ⊢
    rw [abs_le]; constructor <;> linarith

/-- **Theorem 7.1** at equilibrium, Δ ≥ 1. -/
theorem coupled (hz : z ≤ 0) :
    Coupled μ M.a (Bk M) M.g b z (pressureTBA μ M.S.s M.a M.g b l) T (rho l T) := by
  have hc := class_of_solution M hl
  have eR : ∀ j, Rl (ell T (rho l T)) (j+1) = fun y => Real.log (1 + Real.exp (-l (j+1) y)) :=
    fun j => funext fun y => by unfold Rl; rw [ell_eq M hl hT (by omega)]
  have hnn : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, l i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) i x := fun i hi =>
    Eventually.of_forall fun x => hl.eq i hi x
  have hP := pressure M hc hz b hnn
  have hD := (densities_iff M (T := T) (ρ := rho l T) (fun i hi => T_int M hl hT hi)
    (fun i hi => rho_int M hl hT hi) (fun i hi => Eventually.of_forall fun x =>
      ⟨(rho_pos M hl hT hi x).1.le, (rho_pos M hl hT hi x).2.le⟩)).2 (by
        have e : (fun j x => T j x - rho l T j x) = holes l T := by
          funext j x; unfold rho; ring
        rw [e]; exact equilibrium_competitor M hl hT)
  refine ⟨fun i hi x => rho_pos M hl hT hi x, fun i hi x => density_eq M hl hT hi x,
    fun i hi => (hD i hi).1, fun i hi x => ?_, fun i _ => ?_, ?_, ?_⟩
  · have h1 := pot_forward M hc hz b hnn hi (hl.eq i hi x)
    simp only [eR]
    rw [ell_eq M hl hT hi]
    have e : l i x - (4 * π * b * M.g * M.a i x - z * i) =
        l i x + z * i - 4 * π * b * M.g * M.a i x := by ring
    rw [e]; exact h1
  · simp only [eR]; exact pot_abs M hc i
  · simp only [eR]; exact hP
  · simp only [eR]; exact hP.summable.abs

end Equilibrium

/-! ### Uniqueness for the coupled system -/

/-- An almost everywhere solution of (4.2) in the class agrees almost everywhere with the solution. -/
theorem nl_unique_ae {z b : ℝ} {l l' : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hc : PotClass μ z l') (h : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, l' i x = 4 * π * b * M.g * src M.S.s i x +
      KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l' j y))) i x) {i : ℕ} (hi : 1 ≤ i) :
    l' i =ᵐ[μ] l i := by
  obtain ⟨C, hC⟩ := hl.bdd
  obtain ⟨C', hC'⟩ := hc.bdd
  have hc1 := class_of_solution M hl
  -- the difference of the two solutions of f = K f + R
  have key : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |l' j x - l j x| ≤ C + C' := fun j hj => by
    filter_upwards [hC' j hj] with x hx
    have h1 := hC j hj x
    rw [abs_le] at hx h1 ⊢
    constructor <;> linarith [hx.1, hx.2, h1.1, h1.2]
  have lh := lx_soft hc1
  have lh' := lx_soft hc
  have e1 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, l' j x - l j x =
      Kf M (fun i y => soft (l' i y) - soft (l i y)) j x := by
    intro j hj
    filter_upwards [h j hj] with x hx
    have h2 := hl.eq j hj x
    have h3 : KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l' j y))) j x =
      Kf M (fun j y => soft (l' j y)) j x := KOp_eq M lh' hj x
    have h4 : KOp μ M.S.s (fun j y => Real.log (1 + Real.exp (l j y))) j x =
      Kf M (fun j y => soft (l j y)) j x := KOp_eq M lh hj x
    have h5 : Kf M (fun i y => soft (l' i y) - soft (l i y)) j x =
        Kf M (fun i y => soft (l' i y)) j x + (-1) * Kf M (fun i y => soft (l i y)) j x := by
      rw [← Kf_smul, ← Kf_add M lh' (fun i hi => (lh i hi).smul (-1)) hj]
      congr 1; funext i y; ring
    rw [h5, ← h3, ← h4]
    linarith
  -- |l' - l| ≤ K|l' - l| in the row norms
  have m1 : ∀ j, 1 ≤ j → AEStronglyMeasurable (fun x => l' j x - l j x) μ := fun j hj =>
    (hc.meas j hj).sub (hl.meas j hj).aestronglyMeasurable
  have m2 : ∀ j, 1 ≤ j → AEStronglyMeasurable (fun x => soft (l' j x) - soft (l j x)) μ := fun j hj =>
    (lh' j hj).1.sub (lh j hj).1
  have hφ : Tendsto (fun j : ℕ => (fun _ : ℕ => |C + C'|) j / (j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b2 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, |soft (l' j x) - soft (l j x)| ≤ esup μ (fun x => l' j x - l j x) :=
    fun j hj => (ae_le_esup (key j hj)).mono fun x hx => (soft_lipschitz _ _).trans hx
  have k0 := zero_of_K (D := fun n => if n = 0 then 0 else esup μ (fun x => l' n x - l n x))
    (ite_eq_left rfl) (fun n => by split_ifs; exacts [le_rfl, esup_nonneg _]) (fun n => ?_) hφ
    (fun n hn => ?_) i
  · have hi0 : i ≠ 0 := by omega
    simp only [ite_eq_right hi0] at k0
    filter_upwards [ae_le_esup (key i hi)] with x hx
    rw [k0] at hx
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hx)
  · simp only [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero (n+1))]
    have hD : 0 ≤ (if n = 0 then 0 else esup μ (fun x => l' n x - l n x)) := by
      split_ifs; exacts [le_rfl, esup_nonneg _]
    have h1 : esup μ (fun x => l' (n+1) x - l (n+1) x) ≤
        ((if n = 0 then 0 else esup μ (fun x => l' n x - l n x)) +
          esup μ (fun x => l' (n+2) x - l (n+2) x)) / 2 := by
      refine esup_le (by linarith [esup_nonneg (μ := μ) (fun x => l' (n+2) x - l (n+2) x)]) ?_
      filter_upwards [e1 (n+1) (by omega)] with x hx
      rw [hx]
      unfold Kf
      have h2 := conv_sup (ker_s M) (m2 (n+2) (by omega)) (b2 (n+2) (by omega)) x
      rw [M.S.half] at h2
      by_cases h3 : n = 0
      · subst h3
        rw [ite_eq_left rfl, ite_eq_left rfl, zero_add]
        linarith
      · rw [ite_eq_right (by omega), ite_eq_right h3]
        have h4 := conv_sup (ker_s M) (m2 n (by omega)) (b2 n (by omega)) x
        rw [M.S.half] at h4
        refine (abs_add_le _ _).trans ?_
        change |conv μ M.S.s (fun y => soft (l' n y) - soft (l n y)) x| +
          |conv μ M.S.s (fun y => soft (l' (n+2) y) - soft (l (n+2) y)) x| ≤ _
        linarith
    linarith
  · simp only [ite_eq_right (show n ≠ 0 by omega)]
    exact esup_le (abs_nonneg _) ((key n hn).mono fun x hx => hx.trans (le_abs_self _))

/-- A competitor with the filling fraction of the solution l is the equilibrium. -/
theorem lin_unique_ae {z b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {H' T' : ℕ → X → ℝ}
    (C : Competitor μ M.S.s H' T') (h : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, H' i x = fill (l i x) * T' i x)
    {i : ℕ} (hi : 1 ≤ i) : T' i =ᵐ[μ] T i := by
  obtain ⟨H'', T'', C'', he⟩ := M.exists_comp C
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have h1 : ∀ n, ∀ᵐ x ∂μ, H'' (n+1) x = M.q z b (n+1) x * T'' (n+1) x := fun n => by
    filter_upwards [(he n).1, (he n).2, h (n+1) (by omega)] with x h1 h2 h3
    rw [← h1, ← h2, h3, (M.solution_eq hl hT (by omega) x).1]; rfl
  filter_upwards [(he n).2] with x hx
  rw [hx, Model.comp_eq_of_fill C'' h1 n x, (M.solution_eq hl hT (by omega) x).2]

/-- **Theorem 7.1**, equivalence of the two systems, Δ ≥ 1: let T_i, ρ_i be integrable, 0 < ρ_i < T_i
almost everywhere, and let the potentials ℓ_i = log((T_i - ρ_i)/ρ_i) satisfy
sup_i ‖ℓ_i - l_i⁰‖_∞ < ∞.  The coupled equations (7.5) (with absolute convergence in L¹) and (7.6) hold
almost everywhere if and only if T_i and ρ_i are the equilibrium densities. -/
theorem coupled_iff {z b : ℝ} (hz : z ≤ 0) {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) {T' ρ' : ℕ → X → ℝ}
    (iT : ∀ i, 1 ≤ i → Integrable (T' i) μ) (iρ : ∀ i, 1 ≤ i → Integrable (ρ' i) μ)
    (h0 : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, 0 < ρ' i x ∧ ρ' i x < T' i x) (hc : PotClass μ z (ell T' ρ')) :
    (∀ i, 1 ≤ i → (Summable fun j => ∫ x, |conv μ (Bk M i (j+1)) (ρ' (j+1)) x| ∂μ) ∧
      (∀ᵐ x ∂μ, HasSum (fun j => conv μ (Bk M i (j+1)) (ρ' (j+1)) x) (M.a i x - T' i x)) ∧
      ∀ᵐ x ∂μ, HasSum (fun j => conv μ (Bk M i (j+1)) (Rl (ell T' ρ') (j+1)) x)
        (ell T' ρ' i x - (4 * π * b * M.g * M.a i x - z * i))) ↔
    ∀ i, 1 ≤ i → T' i =ᵐ[μ] T i ∧ ρ' i =ᵐ[μ] rho l T i := by
  -- H' = fill(ℓ) T'
  have hfill : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, T' i x - ρ' i x = fill (ell T' ρ' i x) * T' i x := by
    intro i hi
    filter_upwards [h0 i hi] with x hx
    have h1 : 0 < T' i x - ρ' i x := by linarith [hx.2]
    unfold ell fill
    rw [Real.exp_log (div_pos h1 hx.1)]
    have h2 : ρ' i x ≠ 0 := hx.1.ne'
    have h3 : T' i x ≠ 0 := (hx.1.trans hx.2).ne'
    have h4 : 1 + (T' i x - ρ' i x) / ρ' i x = T' i x / ρ' i x := by field_simp; ring
    rw [h4]
    field_simp
  have e6 : ∀ i x, ell T' ρ' i x - (4 * π * b * M.g * M.a i x - z * i) =
      ell T' ρ' i x + z * i - 4 * π * b * M.g * M.a i x := fun i x => by ring
  have h0' : ∀ i, 1 ≤ i → ∀ᵐ x ∂μ, 0 ≤ ρ' i x ∧ ρ' i x ≤ T' i x := fun i hi =>
    (h0 i hi).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  constructor
  · intro h
    have h1 := (potentials_iff M hc hz b).1 fun i hi => (h i hi).2.2.mono fun x hx => by
      rw [e6] at hx; exact hx
    have h2 : ∀ i, 1 ≤ i → ell T' ρ' i =ᵐ[μ] l i := fun i hi => nl_unique_ae M hl hc h1 hi
    have C := (densities_iff M iT iρ h0').1 fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩
    have h3 : ∀ i, 1 ≤ i → T' i =ᵐ[μ] T i := fun i hi => lin_unique_ae M hl hT C
      (fun i hi => by
        filter_upwards [hfill i hi, h2 i hi] with x a1 a2
        rw [a1, a2]) hi
    refine fun i hi => ⟨h3 i hi, ?_⟩
    filter_upwards [hfill i hi, h2 i hi, h3 i hi] with x a1 a2 a3
    rw [a2, a3] at a1
    unfold rho holes
    linarith
  · intro h i hi
    have hC := coupled M hl hT hz
    have eB : ∀ (x : X) (j : ℕ), conv μ (Bk M i (j+1)) (ρ' (j+1)) x =
        conv μ (Bk M i (j+1)) (rho l T (j+1)) x := fun x j =>
      conv_congr_ae (h (j+1) (by omega)).2 x
    have eR : ∀ (x : X) (j : ℕ), conv μ (Bk M i (j+1)) (Rl (ell T' ρ') (j+1)) x =
        conv μ (Bk M i (j+1)) (Rl (ell T (rho l T)) (j+1)) x := fun x j => by
      refine conv_congr_ae ?_ x
      filter_upwards [(h (j+1) (by omega)).1, (h (j+1) (by omega)).2] with y a1 a2
      unfold Rl ell
      rw [a1, a2]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [eB] using hC.density_abs i hi
    · filter_upwards [(h i hi).1] with x a1
      simp only [eB]
      rw [a1]; exact hC.density i hi x
    · filter_upwards [(h i hi).1, (h i hi).2] with x a1 a2
      simp only [eR]
      have e : ell T' ρ' i x = ell T (rho l T) i x := by unfold ell; rw [a1, a2]
      rw [e]; exact hC.potential i hi x

#print axioms coupled
#print axioms nl_unique_ae
#print axioms coupled_iff
end XXZ.AnnalsGibbs.TBA.Axis
end
