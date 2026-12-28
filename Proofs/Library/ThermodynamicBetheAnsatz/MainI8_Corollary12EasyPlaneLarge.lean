import AnnalsGibbs.ClaudeTBAMainI5
import AnnalsGibbs.ClaudeTBAMainI7
import AnnalsGibbs.ClaudeTBAMainI2
import AnnalsGibbs.ClaudeTBAMainI3

/-!
Statement file for Corollary 1.2 (cor:fraction, sections/01_introduction.tex, l. 90-96) under the two Gibbs laws of the chain, for
the anisotropies ±1, ±Δ with Δ > 1, ±cos πα with 0 < α ≤ 1/2, and cos πα with 1/2 < α < 1.

The chain, its basis of joint eigenvectors ψ_i, the laws `sector` (conditioned on N = M_L) and `gibbs` are those of
`ClaudeTBAMainI`, the roots `w n i` of ψ_i those of Theorem A(i), (ii) in `ClaudeTBAMainI2` and `ClaudeTBAMainI3`:
r min(M_i, L-M_i) points, so the number M of physical roots is min(M_i, L-M_i).  The conclusion is `FractionCovered` in
`ClaudeTBAMainI6`: with probability tending to one there are disjoint strings that contain at least (1-ε)M physical roots with
maximum deviation at most e^{-cL}.  Besides the pressure, `hP`, the input is the conclusion of Theorem 6.2, or of Theorem 6.1 at a
rational angle, `h6`: under the laws conditioned on N = M_L, for every sequence M_L/L → ν, the strings in Theorem A(ii) can be
chosen such that for each fixed type and each fixed compact interval of centres that avoids 0 and, on the circle, π the deviation
is at most e^{-cL} (`FixedTypes` in `ClaudeTBAMainI6`), where c > 0 may depend on the sequence, the type and the interval.  The
exponent of the conclusion depends on ε, but neither on the sequence nor on the law (`fraction_common` in `ClaudeTBAMainI7`).
The conclusion contains the boundary terms only through r and the set of the centres of physical roots.  For the full law it is
therefore stated with `e.conv J neg 0`, and any other sequence in place of 0 gives the same statement.

The statements hold for every orthonormal basis of joint eigenvectors of 𝐇 and N and for every family of points `w n i` with the
stated properties.  That the basis also diagonalizes the transfer matrices, and that `w n i` are the roots of the projective
Baxter polynomial of ψ_i, for open ends with both lifts ±w (01_statement.tex, l. 56-70), is not part of the statements; it enters
only through the input `h6`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Regime

/-! ### The densities are even -/

theorem even_isotropic {l T : ℕ → ℝ → ℝ} {b z : ℝ} (hl : Class44 z l ∧ Eq42 sLin 1 b l) (hT : BddRows T ∧ Eq43 sLin l T)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) (j : ℕ) (hj : 1 ≤ j) (x : ℝ) : ρ j (-x) = ρ j x := by
  obtain ⟨l₀, T₀, u1, u2, u3, -⟩ := lemma_4_1_isotropic z
  have k1 : ∀ j, 1 ≤ j → l j = l₀ b j := (u1 b).2.2 l hl.1 hl.2
  have k2 : ∀ j, 1 ≤ j → T j = T₀ b j := (u2 b).2.2 T hT.1 (eq43_congr k1 hT.2)
  rw [hρ, hρ, k1 j hj, k2 j hj, (u3 b j hj x).1, (u3 b j hj x).2]

theorem even_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℕ → AddCircle (2 * π) → ℝ} {b z : ℝ}
    (hl : Class44 z l ∧ Eq42 (sCir t) (Real.sinh t) b l) (hT : BddRows T ∧ Eq43 (sCir t) l T)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) (j : ℕ) (hj : 1 ≤ j) :
    Continuous (ρ j) ∧ ∀ x, ρ j (-x) = ρ j x := by
  obtain ⟨l₀, T₀, u1, u2, u3, ⟨v, w, u4, -⟩, -⟩ := lemma_4_1_easyAxis hΔ ht z
  have k1 : ∀ j, 1 ≤ j → l j = l₀ b j := (u1 b).2.2 l hl.1 hl.2
  have k2 : ∀ j, 1 ≤ j → T j = T₀ b j := (u2 b).2.2 T hT.1 (eq43_congr k1 hT.2)
  refine ⟨?_, fun x => by rw [hρ, hρ, k1 j hj, k2 j hj, (u3 b j hj x).1, (u3 b j hj x).2]⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e1 : ρ (n+1) = fun x => w b (n, x) / (1 + Real.exp (v b (n, x) + Real.log (chiJ (n+1) z * chiJ (n+3) z))) :=
    funext fun x => by rw [hρ, k1 _ hj, k2 _ hj, (u4 b n x).1, (u4 b n x).2, sub_add_cancel]
  rw [e1]
  have h1 : Continuous fun x : AddCircle (2 * π) => v b (n, x) := (v b).continuous.comp (Continuous.prodMk_right n)
  have h2 : Continuous fun x : AddCircle (2 * π) => w b (n, x) := (w b).continuous.comp (Continuous.prodMk_right n)
  exact h2.div (by fun_prop) fun x => by positivity

theorem even_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℕ → ℝ → ℝ} {b z : ℝ} (hS : Equil α b z l T H)
    (j : {j // Listed α j}) (x : ℝ) : rhoP α z l T j (-x) = rhoP α z l T j x := by
  rw [rhoP_eq h0 h hS j.2]
  exact Plane.spd_even (Plane.isLen_len h0 h) b z (listEquiv h0 h j) x

theorem sum_from_one {f : ℕ → ℝ} {ν : ℝ} (h : HasSum (fun j : ℕ => ((j:ℝ) + 1) * f (j+1)) ν) :
    HasSum (fun j : ℕ => (j:ℝ) * f j) ν := by
  refine (hasSum_nat_add_iff' 1).1 ?_
  simpa using h

/-! ### Corollary 1.2 -/

/-- **Corollary 1.2, Δ = ±1** (sections/01_introduction.tex, l. 90-96).  Under the assumptions of `theorem_A_isotropic` on l, T,
z, ν and the pressure, and with the conclusion `h6` of Theorem 6.2 for the laws conditioned on N = M_L, for every 0 < ε < 1 there
is c > 0 such that with probability tending to one disjoint strings contain at least (1-ε)M physical roots with maximum deviation
at most e^{-cL}: under the law conditioned on N = M_L for every sequence M_L/L → ν, and under the full Gibbs law.  The exponent c
is the same for all these sequences and for the full law (14_limits.tex, l. 12-22). -/
theorem corollary_1_2_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg 1) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP sLin aLin 1 b (l z b))))
    {b z ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit}
    (h6 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∃ S,
      rational.StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S ∧
      rational.FixedTypes (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) S)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.FractionCovered (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
    -- the full Gibbs law
    rational.FractionCovered (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  have hs := ((field_isotropic hl hT b h0 h1).2 z hz hd).1
  simp only [sub_hole hρ] at hs
  refine fraction_common B (gibbs_limits hP B ((prop_4_3_isotropic hl hT hz b).2.2.1) hd).1 h0.le (by linarith) J neg
    fun M h2 h3 => ?_
  obtain ⟨S, h4, h5⟩ := h6 M h2 h3
  exact fraction_covered (inner_line rfl rfl rfl _ (dens_isotropic (hl z b) (hT z b) hρ)
    (even_isotropic (hl z b) (hT z b) hρ) (sum_from_one hs)) h0 (rootNumber_sector B J neg h2 h1 h3) h4 h5 hε hε1

/-- **Corollary 1.2, anisotropy ±Δ with Δ > 1**: the assertions of `corollary_1_2_isotropic` on ℂ/2πℤ, with the angles
θ_{j,k} = (2k-j-1) arcosh Δ. -/
theorem corollary_1_2_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b))
    {J h : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg Δ) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))))
    {b z ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (h6 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∃ S,
      (trigonometric Δ).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S ∧
      (trigonometric Δ).FixedTypes (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) S)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).FractionCovered (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
    -- the full Gibbs law
    (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  have hs := ((field_easyAxis hΔ rfl hl hT b h0 h1).2 z hz hd).1
  simp only [sub_hole hρ] at hs
  refine fraction_common B (gibbs_limits hP B ((prop_4_3_easyAxis hΔ rfl hl hT hz b).2.2.1) hd).1 h0.le (by linarith) J neg
    fun M h2 h3 => ?_
  obtain ⟨S, h4, h5⟩ := h6 M h2 h3
  have he := even_easyAxis hΔ rfl (hl z b) (hT z b) hρ
  exact fraction_covered (inner_circ _ (dens_easyAxis hΔ (hl z b) (hT z b) hρ).1 (fun j hj => (he j hj).1)
    (fun j hj => (he j hj).2) (sum_from_one hs)) h0 (rootNumber_sector B J neg h2 h1 h3) h4 h5 hε hε1

/-- Σ_j u_j∫ρ_j = ν at the field z with P_z = ν - 1/2. -/
theorem mass_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν := by
  have e1 : numP α (rhoP α z (l b z) (T b z)) = ν := by linarith [(proposition_4_6 h0 h hS b fun _ => hz).2.1.unique hd]
  rw [← e1]
  exact (sums_eq h0 h (yang_yang_easyPlane h0 h (fun _ => hz) (hS b z)).1).1.1.hasSum

/-- **Corollary 1.2, anisotropy ±cos πα with 0 < α ≤ 1/2**, for the types recorded in Definition 1.1 and in the transformed
convention: the assertions of `corollary_1_2_isotropic` on ℂ/2πiℤ.  The input `h6` is the conclusion of Theorem 6.2 for irrational
α and that of Theorem 6.1 for rational α. -/
theorem corollary_1_2_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP α b z (l b z))))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (h6 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∃ S,
      (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S ∧
      (hyperbolic α).FixedTypes (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) S)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c := by
  refine fraction_common B (gibbs_limits hP B ((proposition_4_6 h0 h hS b fun _ => hz).2.2.1) hd).1 hν0.le (by linarith) J neg
    fun M h2 h3 => ?_
  obtain ⟨S, h4, h5⟩ := h6 M h2 h3
  exact fraction_covered (inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _
    (dens_list h0 h (hS b z)).1 (fun j _ => even_easyPlane h0 h (hS b z) j) (mass_easyPlane h0 h hS hz hd)) hν0
    (rootNumber_sector B J neg h2 hν1 h3) h4 h5 hε hε1

/-- **Corollary 1.2, anisotropy Δ = cos πα with 1/2 < α < 1**, in the rapidities of the chain itself and with the types of the
last sentences of Definition 1.1: the lengths u_j and the densities ρ_j at the angle 1-α and the parameters (-b,z), and the angles
at 1-α translated by π and taken in reversed order. -/
theorem corollary_1_2_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    (hP : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) (-b) z (l (-b) z))))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (h6 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) → ∃ S,
      (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S ∧
      (hyperbolic α).FixedTypes (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) S)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hP' : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Real.cos (π * α)) e (turn true b) z n) / (n+2 : ℕ)) atTop
      (𝓝 (pressP (1-α) b z (l b z))) := fun b z => by
    have h5 := hP (-b) z
    rw [neg_neg] at h5
    exact h5
  have hc := (gibbs_limits (neg := true) hP' B (b := -b) ((proposition_4_6 h3 h4 hS (-b) fun _ => hz).2.2.1) hd).1
  rw [show turn true (-b) = b from neg_neg b] at hc
  refine fraction_common B hc hν0.le (by linarith) J true fun M h5 h6' => ?_
  obtain ⟨S, h7, h8⟩ := h6 M h5 h6'
  have e3 : ∀ j : {j // Listed (1-α) j}, lenR α j = (entry (1-α) j).u := fun j => ite_eq_right (not_le.2 h1)
  refine fraction_covered (inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _ ?_
    (fun j _ => even_easyPlane h3 h4 (hS (-b) z) j) ?_) hν0 (rootNumber_sector B J true h5 hν1 h6') h7 h8 hε hε1
  · rw [show (fun j : {j // Listed (1-α) j} => lenR α j) = fun j : {j // Listed (1-α) j} => (entry (1-α) j).u from funext e3]
    exact (dens_list h3 h4 (hS (-b) z)).1
  · simpa only [e3] using mass_easyPlane h3 h4 hS hz hd

#print axioms corollary_1_2_isotropic
#print axioms corollary_1_2_easyAxis
#print axioms corollary_1_2_easyPlane
#print axioms corollary_1_2_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Main
end
