import Bridge.FieldZ
import Bridge.SixChainAxis
import Bridge.SixChainGood
import Bridge.SixChainIso
import Bridge.SixChainLarge
import Bridge.SixChainRat
import AnnalsGibbs.ClaudeTBAMainI8

/-!
Almost all eigenvectors of the finite chains are described by strings (Section 1.1, 01_introduction.tex, l. 52-72, 78-81,
241-247).

The orthonormal joint eigenbases of 𝐇, N and the transfer matrices and the roots of their Baxter polynomials are those of
Theorems 6.1 and 6.2: all of them for Δ = ±1, ±Δ with Δ > 1 and ±cos πα with irrational α (`RootsZ`, `Roots`), and those of the
prescription 02_spectrum.tex, l. 197-211, for rational α (`PresetRoots`).  J ≠ 0, h', the sign of the anisotropy and the boundary
terms, a twist or two real fields at the ends, are arbitrary and fixed.

For these vectors `AlmostAll` (`Bridge.SixChainGood`) states: for all real b, z and every ε > 0 the Gibbs probability of 𝒢_L(ε)
tends to one; there are ε_L ↓ 0 with |𝒢_L(ε_L)|/2^L → 1, also after restriction to the vectors with at least L/3 minority spins;
in each of the latter the strings contain at least the fraction 1 - 3ε_L of the min(N, L-N) roots.  No theorem has a premise on
the chain.

* `almost_all_isotropic`: Δ = ±1;
* `almost_all_easyAxis`: ±Δ, Δ > 1;
* `almost_all_easyPlane`: ±cos πα, 0 < α ≤ 1/2, rational or not, in the transformed convention;
* `almost_all_large`: Δ = cos πα, 1/2 < α < 1, rational or not, in the parameters and the rapidities of the chain itself.

At a field z ≤ 0 the probability of 𝒢_L(ε) follows from Theorem 6.1 for h_L = √L (`inG_isotropic`, `inG_easyAxis`,
`inG_easyPlane`), and for z > 0 from a spin reversal (`all_fields`).  For 1/2 < α < 1 the strings are the images of those of the
transformed chain (`flip_inG`).
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis
open Gibbs.Bond (pressure)

/-! ### The anisotropies ±1 and ±Δ, Δ > 1 -/

section Axis
variable {J h' : ℝ}

/-- Δ = ±1: 𝒢_L(ε) has probability tending to one for all real b and z ≤ 0. -/
theorem inG_isotropic (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n)) (b : ℝ) {z : ℝ} (hz : z ≤ 0)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ¬ InG rational (e.conv J neg 0) (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * 1) (n+2) ε (w n i)}) atTop (𝓝 0) := by
  choose l T h using Main.lemma_4_1_isotropic
  have hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b) := fun z b => ⟨((h z).1 b).1, ((h z).1 b).2.1⟩
  have hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b) := fun z b => ⟨((h z).2.1 b).1, ((h z).2.1 b).2.1⟩
  obtain ⟨ν, h0, h1, h2, -⟩ := exists_density b 1 hz
  have h3 : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1/2) z :=
    h2.congr_of_eventuallyEq (.of_forall fun y => (pressP_isotropic hl b y).symm)
  have hρ : ∀ j x, (fun j x => T z b j x / (1 + Real.exp (l z b j x))) j x = T z b j x / (1 + Real.exp (l z b j x)) :=
    fun _ _ => rfl
  obtain ⟨c, -, h4⟩ := theorem_6_isotropic hl hT hJ B hw h0 h1 h3 hρ
  obtain ⟨S, h5, -⟩ := (h4 _ (.inr rfl)).1 _ sqrt_scale.1 sqrt_scale.2
  have hs := ((Main.field_isotropic hl hT b h0 h1).2 z hz h3).1
  simp only [sub_hole hρ] at hs
  exact inG_of_strong h5 (rootNumber_gibbs B h1 (number_limit hJ B h2) (Boundary.conv_r ..)) (Regime.inner_line rfl rfl rfl _
    (dens_isotropic (hl z b) (hT z b) hρ) (even_isotropic (hl z b) (hT z b) hρ) (sum_from_one hs)).sum hε

/-- **Almost all eigenvectors, Δ = ±1** (01_introduction.tex, l. 52-72, 78-81), for all J ≠ 0 and all real boundary terms. -/
theorem almost_all_isotropic (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit} (hw : ∀ n, RootsZ 0 rational (B n) (w n)) :
    AlmostAll (R := rational) B (e.conv J neg 0) (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) w :=
  almostAll_of hJ B (Boundary.conv_r ..) fun b z ε hε => all_fields (ruleZ model_rational) hJ
    (fun n => let ⟨A, a, ha⟩ := exists_basisZ model_rational hJ h' neg e.rvs n; ⟨A, a, ruleZ_admits model_rational A ha⟩)
    (G := fun d n x => InG rational d (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) (n+2) ε x.2)
    (fun _ _ h _ _ => .congr h)
    (fun _ B _ hr _ hz => inG_isotropic hJ B (fun n => ruleZ_roots model_rational (hr n)) b hz hε) B
    (fun n => ruleZ_admits model_rational (B n) (hw n)) z

/-- ±Δ, Δ > 1: 𝒢_L(ε) has probability tending to one for all real b and z ≤ 0. -/
theorem inG_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ¬ InG (trigonometric Δ)
      (e.conv J neg 0) (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (n+2) ε (w n i)}) atTop (𝓝 0) := by
  choose l T h using Main.lemma_4_1_easyAxis hΔ rfl
  have hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) :=
    fun z b => ⟨((h z).1 b).1, ((h z).1 b).2.1⟩
  have hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b) :=
    fun z b => ⟨((h z).2.1 b).1, ((h z).2.1 b).2.1⟩
  obtain ⟨ν, h0, h1, h2, -⟩ := exists_density b Δ hz
  have h3 : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1/2) z := h2.congr_of_eventuallyEq (.of_forall fun y => (pressP_easyAxis hΔ hl b y).symm)
  have hρ : ∀ j x, (fun j x => T z b j x / (1 + Real.exp (l z b j x))) j x = T z b j x / (1 + Real.exp (l z b j x)) :=
    fun _ _ => rfl
  obtain ⟨c, -, h4⟩ := theorem_6_easyAxis hΔ hl hT hJ B hw h0 h1 h3 hρ
  obtain ⟨S, h5, -⟩ := (h4 _ (.inr rfl)).1 _ sqrt_scale.1 sqrt_scale.2
  have hs := ((Main.field_easyAxis hΔ rfl hl hT b h0 h1).2 z hz h3).1
  simp only [sub_hole hρ] at hs
  have he := even_easyAxis hΔ rfl (hl z b) (hT z b) hρ
  exact inG_of_strong h5 (rootNumber_gibbs B h1 (number_limit hJ B h2) (Boundary.conv_r ..)) (Regime.inner_circ _
    (dens_easyAxis hΔ (hl z b) (hT z b) hρ).1 (fun j hj => (he j hj).1) (fun j hj => (he j hj).2) (sum_from_one hs)).sum hε

/-- **Almost all eigenvectors, anisotropies ±Δ, Δ > 1** (01_introduction.tex, l. 52-72, 78-81), as `almost_all_isotropic`. -/
theorem almost_all_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) : AlmostAll (R := trigonometric Δ) B (e.conv J neg 0)
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) w :=
  have W := model_trigonometric hΔ
  almostAll_of hJ B (Boundary.conv_r ..) fun b z ε hε => all_fields (ruleZ W) hJ
    (fun n => let ⟨A, a, ha⟩ := exists_basisZ W hJ h' neg e.rvs n; ⟨A, a, ruleZ_admits W A ha⟩)
    (G := fun d n x => InG (trigonometric Δ) d (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (n+2) ε x.2)
    (fun _ _ h _ _ => .congr h)
    (fun _ B _ hr _ hz => inG_easyAxis hΔ hJ B (fun n => ruleZ_roots W (hr n)) b hz hε) B
    (fun n => ruleZ_admits W (B n) (hw n)) z

end Axis

/-! ### The anisotropies ±cos πα, 0 < α ≤ 1/2 -/

section Plane
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
  (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
  (hw : ∀ n, Roots (B n) (w n)) (hp : ∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))
include h0 h hJ hw hp

/-- ±cos πα, 0 < α ≤ 1/2: 𝒢_L(ε) has probability tending to one for all real b and z ≤ 0. -/
theorem inG_easyPlane (b : ℝ) {z : ℝ} (hz : z ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ¬ InG (hyperbolic α) (e.conv J neg 0)
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) (n+2) ε (w n i)}) atTop (𝓝 0) := by
  have hS := Main.equil_lib h0 h
  obtain ⟨ν, hν0, hν1, h2, -⟩ := exists_density b (Real.cos (π * α)) hz
  have hd := h2
  rw [FieldZ.pressure_eq h0 h hS b] at hd
  have hs := (Regime.inner_line (R := hyperbolic α) (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl
    (e.conv J neg 0) (dens_list h0 h (hS b z)).1 (fun j _ => even_easyPlane h0 h (hS b z) j) (mass_easyPlane h0 h hS hz hd)).sum
  have hN := rootNumber_gibbs B hν1 (number_limit hJ B h2) (Boundary.conv_r J neg 0 e)
  by_cases hi : Irrational α
  · obtain ⟨c, -, h4⟩ := theorem_6_irrational h0 h hi hS hJ B hw hν0 hν1 hd
    obtain ⟨S, h5, -⟩ := (h4 _ (.inr rfl)).1 _ sqrt_scale.1 sqrt_scale.2
    exact inG_of_strong h5 hN hs hε
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨c, -, h4⟩ := theorem_6_rational hc hα h0 h hS hJ B (hp q s hc hα) hν0 hν1 hd
    obtain ⟨S, h5, -⟩ := (h4 _ (.inr rfl)).1 _ sqrt_scale.1 sqrt_scale.2
    exact inG_of_strong h5 hN hs hε

/-- ±cos πα, 0 < α ≤ 1/2: 𝒢_L(ε) has probability tending to one for all real b and z. -/
theorem inG_easyPlane_all (b z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ¬ InG (hyperbolic α) (e.conv J neg 0)
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) (n+2) ε (w n i)}) atTop (𝓝 0) := by
  have hn := Lines.sinh_ne h0 (by linarith : α < 1)
  let G : Bdry → ℕ → RootList (hyperbolic α) → Prop := fun d n x =>
    InG (hyperbolic α) d (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) (n+2) ε x.2
  have hG : ∀ d d' : Bdry, d.r = d'.r → ∀ n x, G d n x → G d' n x := fun _ _ h _ _ => .congr h
  by_cases hi : Irrational α
  · refine all_fields (rulePlane (anyRule (π*α))) hJ (fun n => ?_) hG (fun e B r hr z hz => ?_) B
      (fun n => rulePlane_admits _ (B n) (any_admits (B n) (hw n))) z
    · obtain ⟨A, a, ha⟩ := (anyRule (π*α)).exists_admits hJ hn h' neg e.rvs n
      exact ⟨A, a, rulePlane_admits _ A ha⟩
    · exact inG_easyPlane h0 h hJ B (fun n => Rule.Admits.roots (R := anyRule (π*α)) (hr n))
        (fun q s _ e1 => (FieldZ.not_irrational e1 hi).elim) b hz hε
  · obtain ⟨q, s, -, hc, hα⟩ := FieldZ.lowest_terms h0 hi
    obtain ⟨K, m, hK, hs, hm, hsK, rfl, rfl⟩ := Rational.model_of hc hα h0 h
    let P := presetRule m.p m.hs hn Rel.rellich_sector
    refine all_fields (rulePlane P) hJ (fun n => ?_) hG (fun e B r hr z hz => ?_) B
      (fun n => rulePlane_admits P (B n) (hp _ _ hc hα n)) z
    · obtain ⟨A, a, ha⟩ := P.exists_admits hJ hn h' neg e.rvs n
      exact ⟨A, a, rulePlane_admits _ A ha⟩
    · refine inG_easyPlane h0 h hJ B (fun n => Rule.Admits.roots (R := P) (hr n)) (fun q' s' hc' hα' n => ?_) b hz hε
      obtain ⟨rfl, rfl⟩ := FieldZ.lowest_unique h0 hc hα hc' hα'
      exact hr n

/-- **Almost all eigenvectors, anisotropies ±cos πα, 0 < α ≤ 1/2** (01_introduction.tex, l. 52-72, 78-81), for the types of
Definition 1.1 and as `almost_all_isotropic`; if α = q/s in lowest terms, the bases and roots are those of the prescription. -/
theorem almost_all_easyPlane : AlmostAll (R := hyperbolic α) B (e.conv J neg 0)
    (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) w :=
  almostAll_of hJ B (Boundary.conv_r ..) fun b z _ hε => inG_easyPlane_all h0 h hJ B hw hp b z hε

end Plane

/-! ### Δ = cos πα, 1/2 < α < 1, in the rapidities of the chain itself -/

section Large
variable {α : ℝ}

/-- The strings `flip` have the deviations and the numbers of members of the given ones; hence a vector of 𝒢_L(ε) for the roots
w of the transformed chain belongs to 𝒢_L(ε) for the roots w' of the chain itself. -/
theorem flip_inG {β : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {w w' : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {ι : Type*} {u u' : ι → ℕ} {θ θ' : ι → ℕ → ℝ}
    {κ : ∀ j, Fin (u' j) ≃ Fin (u j)} {σ : ∀ n ω, Equiv.Perm (Fin (m n ω))}
    (hθ : ∀ j (k : Fin (u' j)), ∃ l : ℤ, θ' j ((k:ℕ)+1) = sgn e * θ j ((κ j k : ℕ)+1) + π + l * (2 * π))
    (hw : ∀ n ω i, (∀ x, w n ω i = .inl x → ∃ l : ℤ,
        w' n ω (σ n ω i) = .inl (sgn e * x + π * Complex.I + l * (hyperbolic α).p)) ∧
      ∀ a, w n ω i = .inr a → ∃ a', w' n ω (σ n ω i) = .inr a')
    {n : ℕ} {ω : Ω n} {L : ℕ} {ε : ℝ} (h : InG (hyperbolic β) e u θ L ε (w n ω)) : InG (hyperbolic α) e u' θ' L ε (w' n ω) := by
  obtain ⟨S, h1, h2⟩ := h
  have hu : ∀ j, u' j = u j := fun j => by simpa using Fintype.card_congr (κ j)
  refine ⟨flip (sgn e) κ (σ n ω) S, fun t => ⟨?_, fun k => ?_⟩, ?_⟩
  · have h3 := (h1 t).1
    change (sgn e : ℝ) * S.cen t ∈ _
    rcases sgn_cases e with ⟨-, -, h4⟩ | ⟨-, h5, h4⟩
    · rw [h4]; exact mem_univ _
    · rw [h4] at h3 ⊢; rwa [h5, Int.cast_one, one_mul]
  · obtain ⟨x, h3, h4, h5⟩ := (h1 t).2 (κ _ k)
    obtain ⟨y, h6, h7, h8⟩ := flip_near hθ hw h3 h5
    exact ⟨y, h6, phys_sgn h7 h4, h8⟩
  · have h3 : ∑ t, (u' ((flip (sgn e) κ (σ n ω) S).typ t) : ℝ) = ∑ t, (u (S.typ t) : ℝ) :=
      Finset.sum_congr rfl fun t _ => congrArg _ (hu _)
    rw [h3]
    exact h2

/-- **Almost all eigenvectors, Δ = cos πα, 1/2 < α < 1** (01_introduction.tex, l. 52-72, 78-81), for the types, lengths and angles
of Definition 1.1 at α and the roots w of the chain itself; if 1-α = q/s in lowest terms, the roots iπ - w of the transformed
chain are those of the prescription at the angle 1-α. -/
theorem almost_all_large (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    (hp : ∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) :
    AlmostAll (R := hyperbolic α) B (e.conv J true 0) (fun j : {j // Main.Listed (1-α) j} => lenR α j)
      (fun j k => thetaR α j k) w := by
  have hw' : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) :=
    fun n i => (line_mirror (B n) i).1 (hw n i)
  choose σ hσ using fun n i => exists_pairing (hw' n) 0 i
  simp only [mirror_mirror] at hσ
  refine almostAll_of (neg := false) hJ B (Boundary.conv_r ..) fun b z ε hε => ?_
  have h3 := inG_easyPlane_all (by linarith : 0 < 1-α) (by linarith) hJ (fun n => recast (B n) (large_angle α)) hw' hp (-b) z hε
  simp only [recast_gibbs, show Main.turn true (-b) = b from neg_neg b] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n =>
    measure_mono fun i hi h4 => hi (flip_inG (Ω := fun n => Spins (n+2)) (w := fun n i k => mirror (w n i k))
      (member_angle h1 h2 (e.conv J true 0)) hσ h4)

end Large

#print axioms almost_all_isotropic
#print axioms almost_all_easyAxis
#print axioms almost_all_easyPlane
#print axioms almost_all_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
