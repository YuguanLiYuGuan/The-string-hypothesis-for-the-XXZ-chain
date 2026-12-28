import Bridge.FieldZ
import Bridge.StepsAxisLine
import Bridge.SixChainGood
import AnnalsGibbs.ClaudeTBAMainI8

/-!
The fractions of the roots in the strings of length j at b = z = 0 (01_introduction.tex:101-126), for both laws of the paper and
for every selection of strings.

* `fraction_of_cover`: for any laws with M/L → ν > 0 and any selection S with the properties of Theorem A(ii), `StringsCover`, the
  strings of the type j contain the fraction j∫ρ_j/ν of the roots in the limit, in probability.
* `fraction_chain_isotropic`, `fraction_chain_easyAxis`: for the chains with Δ = ±1 and ±Δ, Δ > 1, J ≠ 0, twisted periodic and
  open ends, every joint basis, for the full Gibbs law at b = z = 0 (uniform on the 2^L vectors of the basis) and for the uniform
  law on the sectors N = M_L, M_L/L → 1/2: such a selection exists, and for every such selection the strings of length j contain
  the fraction 2/((j+1)(j+2)) of the min(N, L-N) physical roots in the limit, in probability.

`fraction_isotropic`, `fraction_easyAxis` of `StepsAxisLine` treat one selection on the sectors.  There is no premise on the
chain.
-/

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad
open Gibbs.Bond (pressure)

section General
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {θ : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ → ℝ} {S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω)}

/-- For every selection with the properties of Theorem A(ii): the fraction of the roots in the strings of the type j. -/
theorem fraction_of_cover (hS : R.StringsCover P e w (fun j : ℕ => j) θ ρ S) {ν : ℝ} (hν0 : 0 < ν)
    (hN : Regime.RootNumber P e m ν) {j : ℕ} (hj : 1 ≤ j) {a : ℝ} (ha : (e.r : ℝ) * ∫ x in R.centres e, ρ j x = a)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |(j:ℝ) * ({s | (S n ω).typ s = j}.ncard : ℝ) / ((m n ω : ℝ) / e.r) - j * a / ν|})
      atTop (𝓝 0) := by
  classical
  have h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ |({s | (S n ω).typ s = j}.ncard : ℝ) / (n+2 : ℕ) - a|}) atTop
      (𝓝 0) := fun ε hε => by
    refine (hS.cen j hj (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩ (fun _ => rfl) ε hε).congr fun n => ?_
    congr 1
    ext ω
    simp only [mem_ofPred_eq, one_mul, ha]
    have e2 : (∑ s, if (S n ω).typ s = j then (1:ℝ) else 0) = ({s | (S n ω).typ s = j}.ncard : ℝ) := by
      rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
      simp only [Set.toFinset_ofPred]
    rw [← e2]
    convert Iff.rfl
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : (0:ℝ) < e.r := by cases e <;> norm_num [Bdry.r]
  refine (Asg.prob_div hν0.ne' h1 hN (ε := ε / j) (by positivity)).congr fun n => ?_
  have hL : (0:ℝ) < ((n+2 : ℕ) : ℝ) := by positivity
  have e1 : ∀ x y c : ℝ, (j : ℝ) * x / (y / e.r) - j * c / ν = j * (x / (n+2 : ℕ) / (y / (e.r * (n+2) : ℕ)) - c / ν) :=
    fun x y c => by
    push_cast
    push_cast at hL
    rcases eq_or_ne y 0 with h0 | h0
    · rw [h0]; simp only [zero_div, div_zero, zero_sub]; ring
    · field_simp
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [e1, abs_mul, abs_of_pos hj', div_le_iff₀' hj']
end General

section Isotropic
variable {l T : ℕ → ℝ → ℝ} (hl : Class44 0 l ∧ Eq42 sLin 1 0 l) (hT : BddRows T ∧ Eq43 sLin l T)
  {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x)))

include hl hT hρ in
/-- r∫ρ_j over the centres is 1/(j(j+1)(j+2)) at b = z = 0, Δ = ±1. -/
theorem mass_every_isotropic {e : Bdry} {j : ℕ} (hj : 1 ≤ j) :
    (e.r : ℝ) * ∫ x in rational.centres e, ρ j x = 1 / (j * (j+1) * (j+2)) := by
  have h1 := (example_isotropic (nonlinear_iff.2 hl) (linear_iff.2 hT)).1.mass j hj
  rw [Regime.half_even rfl rfl e (even_isotropic hl hT hρ j hj), ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h3 : T j x - ρ j x = holes l T j x := sub_fill _ _ _ (hρ j x)
  change ρ j x = T j x - holes l T j x
  rw [← h3]; ring

include hl hT hρ in
/-- Δ = ±1, b = z = 0: every selection of Theorem A(ii), every law with N/L → 1/2, both kinds of ends. -/
theorem fraction_every_isotropic {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry}
    {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} {θ : ℕ → ℕ → ℝ} {S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω)}
    (hS : rational.StringsCover P e w (fun j : ℕ => j) θ ρ S) (hN : Regime.RootNumber P e m (1/2)) {j : ℕ} (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |(j:ℝ) * ({s | (S n ω).typ s = j}.ncard : ℝ) / ((m n ω : ℝ) / e.r) -
      2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  have h1 := fraction_of_cover hS (by norm_num) hN hj (mass_every_isotropic hl hT hρ (e := e) hj) hε
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rwa [show (j:ℝ) * (1 / (j * (j+1) * (j+2))) / (1/2) = 2 / ((j+1) * (j+2)) by field_simp] at h1
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → AddCircle (2 * π) → ℝ}
  (hl : Class44 0 l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 l)
  (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T)
  {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x)))

include hΔ hl hT hρ in
/-- r∫ρ_j over the centres is 1/(j(j+1)(j+2)) at b = z = 0, ±Δ, Δ > 1. -/
theorem mass_every_easyAxis {e : Bdry} {j : ℕ} (hj : 1 ≤ j) :
    (e.r : ℝ) * ∫ x in (trigonometric Δ).centres e, ρ j (x : AddCircle (2 * π)) = 1 / (j * (j+1) * (j+2)) := by
  have hl' := nonlinear_iff.2 hl
  have hT' := linear_iff.2 hT
  rw [sCir_eq] at hl' hT'
  have h1 := (example_easyAxis hΔ hl' hT').1.mass j hj
  obtain ⟨h4, h5⟩ := even_easyAxis hΔ rfl hl hT hρ j hj
  rw [Regime.half_circ e h4 h5, ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h3 : T j x - ρ j x = holes l T j x := sub_fill _ _ _ (hρ j x)
  change ρ j x = T j x - holes l T j x
  rw [← h3]; ring

include hΔ hl hT hρ in
/-- ±Δ, Δ > 1, b = z = 0: every selection of Theorem A(ii), every law with N/L → 1/2, both kinds of ends. -/
theorem fraction_every_easyAxis {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry}
    {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {θ : ℕ → ℕ → ℝ} {S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω)}
    (hS : (trigonometric Δ).StringsCover P e w (fun j : ℕ => j) θ (fun j x => ρ j x) S)
    (hN : Regime.RootNumber P e m (1/2)) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ |(j:ℝ) * ({s | (S n ω).typ s = j}.ncard : ℝ) / ((m n ω : ℝ) / e.r) -
      2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  have h1 := fraction_of_cover hS (by norm_num) hN hj (mass_every_easyAxis hΔ hl hT hρ (e := e) hj) hε
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  rwa [show (j:ℝ) * (1 / (j * (j+1) * (j+2))) / (1/2) = 2 / ((j+1) * (j+2)) by field_simp] at h1
end EasyAxis

section Chain
variable {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}

/-- p_z(0,0) = 0 for every anisotropy. -/
theorem half_filling (Δ b : ℝ) : HasDerivAt (pressure b Δ) (1/2 - 1/2) 0 := by
  obtain ⟨ν, -, -, h, -, h1⟩ := exists_density b Δ (le_refl (0:ℝ))
  rwa [h1 rfl] at h

/-- The number of physical roots is min(N, L-N). -/
theorem minority_div {Δ : ℝ} (B : ∀ n, JointBasis J h' Δ e n) (M : ℕ → ℕ) (n : ℕ) (i : Spins (n+2)) :
    ((e.r * (B n).minority i : ℕ) : ℝ) / (e.conv J neg M).r = (B n).minority i := by
  have hr : (0:ℝ) < e.r := by exact_mod_cast rowNumber_pos e
  rw [e.conv_r, Nat.cast_mul, mul_div_cancel_left₀ _ hr.ne']

include hJ in
/-- **Δ = ±1 at b = z = 0, the full Gibbs law** (uniform on the 2^L vectors of the basis) and all laws N = M_L, M_L/L → 1/2:
strings with the properties of Theorem A(ii) exist, and for EVERY such selection the strings of length j contain the fraction
2/((j+1)(j+2)) of the min(N, L-N) physical roots in the limit, in probability. -/
theorem fraction_chain_isotropic (B : ∀ n, JointBasis J h' (turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n))
    {l T : ℕ → ℝ → ℝ} (hl : Class44 0 l ∧ Eq42 sLin 1 0 l) (hT : BddRows T ∧ Eq43 sLin l T)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x)))
    {P : ∀ n, Measure (Spins (n+2))} {M : ℕ → ℕ}
    (hP : (M = 0 ∧ P = fun n => (B n).gibbs 0 0) ∨ ((∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) ∧ P = fun n => (B n).sector 0 0 (M n))) :
    (∃ S, rational.StringsCover P (e.conv J neg M) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
    ∀ S, rational.StringsCover P (e.conv J neg M) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S →
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n
        {i | ε ≤ |(j:ℝ) * ({s | (S n i).typ s = j}.ncard : ℝ) / (B n).minority i - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  have hz := half_filling 1 0
  have h0 : turn neg 0 = (0:ℝ) := by cases neg <;> simp [turn]
  obtain ⟨l', T', hl', hT', e1, e2⟩ := Main.family_line hl hT
  have hz' : HasDerivAt (fun z => pressureP sLin aLin 1 0 (l' z 0)) (1/2 - 1/2) 0 :=
    hz.congr_of_eventuallyEq (.of_forall fun y => (pressP_isotropic hl' 0 y).symm)
  obtain ⟨-, sec, -, full⟩ := LinesAxis.theorem_A_isotropic hl' hT' hJ B hw (by norm_num) (by norm_num) hz'
    (ρ := ρ) (fun j x => by rw [hρ, e1, e2])
  rw [h0] at sec full
  have hN : Regime.RootNumber P (e.conv J neg M) (fun n i => e.r * (B n).minority i) (1/2) := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨h2, h3, rfl⟩
    · have h4 := number_limit (neg := neg) hJ B hz
      rw [h0] at h4
      exact rootNumber_gibbs B le_rfl h4 (Boundary.conv_r J neg 0 e)
    · exact rootNumber_sector B J neg h2 le_rfl h3
  refine ⟨?_, fun S hS j hj ε hε => ?_⟩
  · rcases hP with ⟨rfl, rfl⟩ | ⟨h2, h3, rfl⟩
    · exact full
    · exact (sec M h2 h3).2
  · refine (fraction_every_isotropic hl hT hρ hS hN hj hε).congr fun n => ?_
    simp only [minority_div B M n]

include hJ in
/-- **±Δ, Δ > 1, at b = z = 0**, as `fraction_chain_isotropic`. -/
theorem fraction_chain_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))
    {l T : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 0 l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 l)
    (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x)))
    {P : ∀ n, Measure (Spins (n+2))} {M : ℕ → ℕ}
    (hP : (M = 0 ∧ P = fun n => (B n).gibbs 0 0) ∨ ((∀ n, M n ≤ n+2) ∧
      Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 (1/2)) ∧ P = fun n => (B n).sector 0 0 (M n))) :
    (∃ S, (trigonometric Δ).StringsCover P (e.conv J neg M) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
      (fun j x => ρ j x) S) ∧
    ∀ S, (trigonometric Δ).StringsCover P (e.conv J neg M) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
        (fun j x => ρ j x) S →
      ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n
        {i | ε ≤ |(j:ℝ) * ({s | (S n i).typ s = j}.ncard : ℝ) / (B n).minority i - 2 / ((j+1) * (j+2))|}) atTop (𝓝 0) := by
  have hz := half_filling Δ 0
  have h0 : turn neg 0 = (0:ℝ) := by cases neg <;> simp [turn]
  obtain ⟨l', T', hl', hT', e1, e2⟩ := Main.family_circle hΔ rfl hl hT
  have hz' : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) 0 (l' z 0))
      (1/2 - 1/2) 0 := hz.congr_of_eventuallyEq (.of_forall fun y => (pressP_easyAxis hΔ hl' 0 y).symm)
  obtain ⟨-, sec, -, full⟩ := LinesAxis.theorem_A_easyAxis hΔ hl' hT' hJ B hw (by norm_num) (by norm_num) hz'
    (ρ := ρ) (fun j x => by rw [hρ, e1, e2])
  rw [h0] at sec full
  have hN : Regime.RootNumber P (e.conv J neg M) (fun n i => e.r * (B n).minority i) (1/2) := by
    rcases hP with ⟨rfl, rfl⟩ | ⟨h2, h3, rfl⟩
    · have h4 := number_limit (neg := neg) hJ B hz
      rw [h0] at h4
      exact rootNumber_gibbs B le_rfl h4 (Boundary.conv_r J neg 0 e)
    · exact rootNumber_sector B J neg h2 le_rfl h3
  refine ⟨?_, fun S hS j hj ε hε => ?_⟩
  · rcases hP with ⟨rfl, rfl⟩ | ⟨h2, h3, rfl⟩
    · exact full
    · exact (sec M h2 h3).2
  · refine (fraction_every_easyAxis hΔ hl hT hρ hS hN hj hε).congr fun n => ?_
    simp only [minority_div B M n]
end Chain

#print axioms fraction_of_cover
#print axioms fraction_chain_isotropic
#print axioms fraction_chain_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
