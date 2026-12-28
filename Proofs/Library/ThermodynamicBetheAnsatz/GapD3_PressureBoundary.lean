import AnnalsGibbs.ClaudeTBAGapD2

/-!
The physical parameters and the boundary terms (01_statement.tex, l. 14-28 and 157-160).  At the inverse temperature β the
exponent of (1.2) with b = -Jβ/2 and z = -βh is -βH, the physical energy is H = -J𝐇/2 + h(N-L/2), and its density in the Gibbs
state is -Je/2 + h(ν-1/2).  The boundary terms, the twist, the coupling J and the field h change log Z_L(b,z) by a bounded
amount, uniformly in the twist, so that the pressure p(b,z) does not depend on them.  By spin reversal and by the conjugation
with ∏_{2|j} σ_j^z it is even in z, and the pressure at (Δ,b,z) is the one at (-Δ,-b,z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology Real Matrix ENNReal

namespace XXZ.AnnalsGibbs.TBA.Chain

/-! ### The physical parameters -/

section Phys
variable {J h hL hR Δ φ : ℝ} {per : Bool}

/-- **H = -J𝐇/2 + h(N - L/2)**. -/
theorem physH_eq (hJ : J ≠ 0) (n : ℕ) :
    physH J h hL hR Δ φ per n = ((-J/2 : ℝ) : ℂ) • bH J h hL hR Δ φ per n + (h : ℂ) • num (n+2) := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  unfold bH
  rw [smul_smul, show ((-J/2 : ℝ) : ℂ) * (-2 / J : ℂ) = 1 by push_cast; field_simp, one_smul, sub_add_cancel]

/-- **b = -Jβ/2 and z = -βh** (01_statement.tex, l. 23): with these values the exponent -b𝐇 + z(N - L/2) of (1.2) is -βH. -/
theorem expo_phys (hJ : J ≠ 0) (β : ℝ) (n : ℕ) :
    (-β : ℂ) • physH J h hL hR Δ φ per n = expo J h hL hR φ per Δ (-J * β / 2) (-β * h) n := by
  rw [physH_eq hJ]
  unfold expo
  push_cast
  module

/-- Z_L at b = -Jβ/2 and z = -βh is the physical partition function Tr e^{-βH}. -/
theorem Zp_phys (hJ : J ≠ 0) (β : ℝ) (n : ℕ) :
    Zp J h hL hR φ per Δ (-J * β / 2) (-β * h) n = (NormedSpace.exp ((-β : ℂ) • physH J h hL hR Δ φ per n)).trace.re := by
  rw [expo_phys hJ]; rfl

/-- The eigenvalue -JE_i/2 + h(M_i - L/2) of the physical Hamiltonian, L = n+2. -/
def physE (J h : ℝ) {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (i : Conf n) : ℝ :=
  -J / 2 * B.E i + h * ((B.M i : ℝ) - (n:ℝ)/2)

/-- The joint eigenvectors of 𝐇 and N are eigenvectors of H with these eigenvalues. -/
theorem physH_eig (hJ : J ≠ 0) {n : ℕ} (B : EigBasis (bH J h hL hR Δ φ per n)) :
    physH J h hL hR Δ φ per n * B.U = B.U * Matrix.diagonal fun i => ((physE J h B i : ℝ) : ℂ) := by
  have e : (Matrix.diagonal fun i => ((physE J h B i : ℝ) : ℂ)) =
      ((-J/2 : ℝ) : ℂ) • (Matrix.diagonal fun i => ((B.E i : ℝ) : ℂ)) +
        (h : ℂ) • Matrix.diagonal fun i => ((((B.M i : ℕ) : ℝ) - ((n+2 : ℕ):ℝ)/2 : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add]
    congr 1
    funext i
    unfold physE
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [physH_eq hJ, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, B.hE, B.hM, e, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul]

/-- The weight of (1.2) at b = -Jβ/2, z = -βh is the Boltzmann weight of the physical energy. -/
theorem wt_phys (hJ : J ≠ 0) (β : ℝ) {n : ℕ} {A : Matrix (Conf n) (Conf n) ℂ} (B : EigBasis A) (i : Conf n) :
    B.wt (-J * β / 2) (-β * h) i = Real.exp (-β * physE J h B i) := by
  unfold EigBasis.wt physE
  congr 1; ring

theorem phys_split {ν e : ℝ} (n : ℕ) (x y : ℝ) :
    (-J / 2 * x + h * (y - ((n+2 : ℕ):ℝ)/2)) / (n+2 : ℕ) - (-J * e / 2 + h * (ν - 1/2)) =
      -J / 2 * (x / (n+2 : ℕ) - e) + h * (y / (n+2 : ℕ) - ν) := by
  have h0 : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The physical energy per site is -Je/2 + h(ν - 1/2)** (01_statement.tex, l. 159-160): it concentrates exponentially at this
value under the Gibbs law if N/L and E/L concentrate at ν and e, and its mean converges. -/
theorem phys_energy {B : ∀ n, EigBasis (bH J h hL hR Δ φ per n)} {b z ν e : ℝ} (hB : Concentrated B b z ν e) :
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ((B n).law b z).real
      {i | ε ≤ |physE J h (B n) i / (n+2 : ℕ) - (-J * e / 2 + h * (ν - 1/2))|} ≤ 4 * Real.exp (-(c * (n+2 : ℕ)))) ∧
    Tendsto (fun n => (∫ i, physE J h (B n) i ∂((B n).law b z)) / (n+2 : ℕ)) atTop (𝓝 (-J * e / 2 + h * (ν - 1/2))) := by
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨fun ε hε => ?_, ?_⟩
  · set K := |J| / 2 + |h| + 1 with hK
    have K0 : 0 < K := by positivity
    obtain ⟨c, hc, hn⟩ := h1 (ε / K) (by positivity)
    refine ⟨c, hc, hn.mono fun n hn => ?_⟩
    have hs : {i | ε ≤ |physE J h (B n) i / (n+2 : ℕ) - (-J * e / 2 + h * (ν - 1/2))|} ⊆
        {i | ε / K ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|} ∪ {i | ε / K ≤ |(B n).E i / (n+2 : ℕ) - e|} := fun i hi => by
      by_contra hne
      have a1 : |((B n).M i : ℝ) / (n+2 : ℕ) - ν| < ε / K := not_le.1 fun h => hne (Or.inl h)
      have a2 : |(B n).E i / (n+2 : ℕ) - e| < ε / K := not_le.1 fun h => hne (Or.inr h)
      have a3 : ε ≤ |physE J h (B n) i / (n+2 : ℕ) - (-J * e / 2 + h * (ν - 1/2))| := hi
      unfold physE at a3
      rw [phys_split] at a3
      have a4 := abs_add_le (-J / 2 * ((B n).E i / (n+2 : ℕ) - e)) (h * (((B n).M i : ℝ) / (n+2 : ℕ) - ν))
      rw [abs_mul, abs_mul, show |(-J / 2)| = |J| / 2 by rw [abs_div, abs_neg, abs_two]] at a4
      have a5 : |J| / 2 * |(B n).E i / (n+2 : ℕ) - e| ≤ |J| / 2 * (ε / K) := mul_le_mul_of_nonneg_left a2.le (by positivity)
      have a6 : |h| * |((B n).M i : ℝ) / (n+2 : ℕ) - ν| ≤ |h| * (ε / K) := mul_le_mul_of_nonneg_left a1.le (abs_nonneg _)
      have a7 : (|J| / 2 + |h| + 1) * (ε / K) = ε := by rw [← hK]; field_simp
      have a8 : 0 < ε / K := by positivity
      nlinarith
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    linarith [hn.1, hn.2]
  · have h4 := (h3.const_mul (-J / 2)).add ((h2.sub (tendsto_const_nhds (x := (1/2 : ℝ)))).const_mul h)
    rw [show -J / 2 * e + h * (ν - 1/2) = -J * e / 2 + h * (ν - 1/2) by ring] at h4
    refine h4.congr fun n => ?_
    have h0 : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
    have i1 : ∀ f : Conf (n+2) → ℝ, Integrable f ((B n).law b z) := fun f => Integrable.of_finite
    have e1 : ∫ i, physE J h (B n) i ∂((B n).law b z) = -J / 2 * (∫ i, (B n).E i ∂((B n).law b z)) +
        h * ((∫ i, ((B n).M i : ℝ) ∂((B n).law b z)) - ((n+2 : ℕ):ℝ)/2) := by
      unfold physE
      rw [integral_add (i1 _) (i1 _), integral_const_mul, integral_const_mul, integral_sub (i1 _) (i1 _), integral_const,
        probReal_univ, one_smul]
    rw [e1]
    field_simp

end Phys

/-! ### The boundary terms -/

/-- The bound of the boundary terms of 𝐇: the closing bond H_{L,1}(φ), or the end fields g_±, for the normalization (1.1). -/
def cB (J hL hR Δ : ℝ) : ℝ := |2 / J| * (|J| * cb Δ + |hL| / 2 + |hR| / 2)

/-- The boundary terms of 𝐇. -/
def bdry (J hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) : Matrix (Conf (n+2)) (Conf (n+2)) ℂ :=
  (-2 / J : ℂ) • if per then (J : ℂ) • bond Δ φ (Fin.last (n+1)) 0 else (-hL : ℂ) • sz 0 + (-hR : ℂ) • sz (Fin.last (n+1))

theorem rc_bdry (J hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) : RC (cB J hL hR Δ) (bdry J hL hR Δ φ per n) := by
  have hc := cb_nonneg Δ
  unfold bdry cB
  rw [← norm_two]
  refine RC.smul ?_ _
  cases per
  · have h1 := ((rc_sz (0 : Fin (n+2))).smul (-hL : ℂ)).add ((rc_sz (Fin.last (n+1))).smul (-hR : ℂ))
    rw [norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    refine h1.mono ?_
    have : 0 ≤ |J| * cb Δ := by positivity
    linarith
  · have h1 := (rc_bond Δ φ (Fin.last (n+1)) 0).smul (J : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.mono (by linarith [abs_nonneg hL, abs_nonneg hR])

theorem bH_split {J : ℝ} (hJ : J ≠ 0) (h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    bH J h hL hR Δ φ per n = (-2 : ℂ) • ∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ + bdry J hL hR Δ φ per n := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  rw [bH_core]
  unfold core bdry
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hJ']

theorem RC.quad {ι : Type*} [Fintype ι] {c : ℝ} {X : Matrix ι ι ℂ} (h : RC c X) (v : ι → ℂ) :
    |(star v ⬝ᵥ (X *ᵥ v)).re| ≤ c * (star v ⬝ᵥ v).re := by
  have e : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    unfold dotProduct
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.conj_mul']; rfl
  rw [e, Complex.ofReal_re]
  exact (Complex.abs_re_le_norm _).trans (h.form v)

section Bdry
variable {J J' : ℝ} (hJ : J ≠ 0) (hJ' : J' ≠ 0) (h hL hR φ h' hL' hR' φ' : ℝ) (per per' : Bool)
include hJ hJ'

/-- **The boundary terms change log Z_L(b,z) by a bounded amount**: at the same Δ, b, z the difference for two choices of J, h,
of the end fields h_±, of the twist and of the kind of ends is at most |b|(c + c'), where c, c' depend on J, h_±, Δ only. -/
theorem log_Z_boundary (Δ b z : ℝ) (n : ℕ) :
    |Real.log (Zp J h hL hR φ per Δ b z n) - Real.log (Zp J' h' hL' hR' φ' per' Δ b z n)| ≤
      |b| * (cB J hL hR Δ + cB J' hL' hR' Δ) := by
  refine log_trace_exp (expo_herm h hL hR φ per J Δ b z n) (expo_herm h' hL' hR' φ' per' J' Δ b z n) fun v => ?_
  have e : expo J h hL hR φ per Δ b z n - expo J' h' hL' hR' φ' per' Δ b z n =
      ((-b : ℝ) : ℂ) • (bdry J hL hR Δ φ per n - bdry J' hL' hR' Δ φ' per' n) := by
    unfold expo
    rw [bH_split hJ, bH_split hJ']
    push_cast
    module
  have h1 := ((rc_bdry J hL hR Δ φ per n).sub (rc_bdry J' hL' hR' Δ φ' per' n)).smul ((-b : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at h1
  have h2 := h1.quad v
  rw [← e] at h2
  exact h2

end Bdry

theorem freeE_boundary {J J' : ℝ} (hJ : J ≠ 0) (hJ' : J' ≠ 0) (h hL hR φ h' hL' hR' φ' : ℝ) (per per' : Bool) (Δ b z : ℝ)
    (n : ℕ) :
    |freeE J h hL hR φ per Δ b z n - freeE J' h' hL' hR' φ' per' Δ b z n| ≤
      |b| * (cB J hL hR Δ + cB J' hL' hR' Δ) / (n+2 : ℕ) := by
  have h0 : (0:ℝ) < (n+2 : ℕ) := by positivity
  unfold freeE
  rw [← sub_div, abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right (log_Z_boundary hJ hJ' h hL hR φ h' hL' hR' φ' per per' Δ b z n) h0.le

/-- **The pressure is independent of the boundary terms** (01_statement.tex, l. 26).  If L⁻¹ log Z_L(b,z) → p for one choice of
J, h, of the end fields, of the kind of ends and of twists φ_L, then it has the same limit for every other choice, also for
twists that depend on L. -/
theorem pressure_boundary {J J' : ℝ} (hJ : J ≠ 0) (hJ' : J' ≠ 0) {h hL hR : ℝ} (h' hL' hR' : ℝ) {φ : ℕ → ℝ} (φ' : ℕ → ℝ)
    {per : Bool} (per' : Bool) {Δ b z p : ℝ} (hp : Tendsto (fun n => freeE J h hL hR (φ n) per Δ b z n) atTop (𝓝 p)) :
    Tendsto (fun n => freeE J' h' hL' hR' (φ' n) per' Δ b z n) atTop (𝓝 p) := by
  have h1 : Tendsto (fun n : ℕ => |b| * (cB J' hL' hR' Δ + cB J hL hR Δ) / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop len_atTop
  have h2 : Tendsto (fun n => freeE J' h' hL' hR' (φ' n) per' Δ b z n - freeE J h hL hR (φ n) per Δ b z n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      rw [Real.norm_eq_abs]
      exact freeE_boundary hJ' hJ h' hL' hR' (φ' n) h hL hR (φ n) per' per Δ b z n) h1
  simpa using h2.add hp

/-- **p is even in z**: spin reversal carries the pressure at (b,z) to the pressure at (b,-z), and the reversed boundary terms
do not matter. -/
theorem pressure_even {J : ℝ} (hJ : J ≠ 0) {h hL hR φ : ℝ} {per : Bool} {Δ b z p : ℝ}
    (hp : Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 p)) : Tendsto (freeE J h hL hR φ per Δ b (-z)) atTop (𝓝 p) := by
  refine pressure_boundary (φ := fun _ => -φ) hJ hJ h hL hR (fun _ => φ) per (h := -h) (hL := -hL) (hR := -hR) (per := per) ?_
  refine hp.congr fun n => ?_
  unfold freeE
  rw [Zp_rev]

theorem pressure_even_eq {J : ℝ} (hJ : J ≠ 0) {h hL hR φ : ℝ} {per : Bool} {Δ : ℝ} {P : ℝ → ℝ → ℝ}
    (hP : ∀ b z, Tendsto (freeE J h hL hR φ per Δ b z) atTop (𝓝 (P b z))) (b z : ℝ) : P b (-z) = P b z :=
  tendsto_nhds_unique (hP b (-z)) (pressure_even hJ (hP b z))

#print axioms expo_phys
#print axioms physH_eig
#print axioms phys_energy
#print axioms log_Z_boundary
#print axioms pressure_boundary
#print axioms pressure_even

end XXZ.AnnalsGibbs.TBA.Chain
end
