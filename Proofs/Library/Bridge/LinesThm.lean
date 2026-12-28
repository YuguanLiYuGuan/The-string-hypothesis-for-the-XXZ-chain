import Bridge.LinesLaw
import Bridge.Final
import Bridge.ThmAiii
import Bridge.Boundary
import AnnalsGibbs.ClaudeTBAMainI9

/-!
Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) for the finite chains with |Δ| < 1, in the form of the statement
files.

The chain, the joint eigenbasis ψ_i, the laws `sector` (conditioned on N = M) and `gibbs` (full ensemble), the boundary terms
`Boundary.conv` and the assertions `RootsConverge`, `StringsCover` are those of the statement files; the conclusions are word for
word those of `Main.theorem_A_easyPlane` and `Main.theorem_A_easyPlane_original`.  J ≠ 0, h, the twist, the end fields, b and the
sign of the anisotropy are arbitrary, and z is the point with p_z(b,z) = ν - 1/2.  Here w_i are the roots of the projective Baxter
polynomials of the vectors ψ_i for the transfer matrices (eq:tau) (`Roots`), and at rational angles those of the prescription of
02_spectrum.tex, l. 197-211 (`PresetRoots`).  The conclusions contain the boundary terms `e.conv J neg M`, and `e.conv J true M`
for α > 1/2, only through r and the set of the centres of physical roots, and both are the same for all sequences M.  For the full
law they are therefore stated with 0 in place of M.

* `theorem_A_irrational`: the anisotropies ±cos πα, 0 < α ≤ 1/2 irrational, in the transformed convention, for every joint
  eigenbasis, without a premise; p = P, the clustering (3.3) and (P3) are the theorems `pressure_easyPlane`, `clusters` and
  `mid428`.
* `theorem_A_irrational_large`: the same for Δ = cos πα, 1/2 < α < 1, in the rapidities of the chain itself.
* `theorem_A_rational`, `theorem_A_rational_large`: rational angles, with two premises: `hr`, Rellich's theorem, by which the
  analytic branches of the prescription exist, and `h524`, (5.24) at the point (b,z), or (-b,z) for α > 1/2.  The conditions on
  the auxiliary model c can be met for every rational angle (`Rows.exists_model`).
* `exists_roots`, `exists_preset`, `exists_preset_large`: there are such bases and roots for every chain and every length.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection

namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main
open Gibbs.Bond (pressure)
open Inversion.Reorder.Fusion.Selection (Rellich Frame Values Coeff Prescribed)
open StringsIX.Resonance.Opp.General (Frames)
open StringsIX.Resonance.Opp.Absolute (miss Preset)
open Rows (Weak Returns524 stringS)
open Plane (len isLen_len len_eq_top_iff)
open Lim (cylP zeta rootM zeta_meas)
open Axis (Cyl)

/-! ### The pressure and the number of down spins -/

/-- L⁻¹ log Z_L tends to the pressure of StringsIX, for both signs of the anisotropy and all boundary terms. -/
theorem partZ_limit {J h : ℝ} (hJ : J ≠ 0) (neg : Bool) (Δ : ℝ) (e : Boundary) (b z : ℝ) :
    Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (pressure b Δ z)) :=
  hP_of hJ neg e (P := fun b z => pressure b Δ z) (press_eq Δ) b z

/-- N/L → ν in probability under the full Gibbs law, if p_z(b,z) = ν - 1/2. -/
theorem number_limit {J h Δ b z ν : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h (turn neg Δ) e n)
    (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0) := by
  have hℓ : ∀ᶠ n : ℕ in atTop, (0:ℝ) < ((n+2 : ℕ) : ℝ) := Eventually.of_forall fun n => by positivity
  have h1 : ∀ δ, Tendsto (fun n => Real.log (∫ i, Real.exp (δ * (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2))
      ∂((B n).toLib.law (turn neg b) z)) / ((n+2 : ℕ):ℝ)) atTop (𝓝 (pressure b Δ (z+δ) - pressure b Δ z)) := fun δ => by
    refine ((partZ_limit (h := h) hJ neg Δ e b (z+δ)).sub (partZ_limit (h := h) hJ neg Δ e b z)).congr fun n => ?_
    have h2 := (B n).toLib.mgf_M (turn neg b) z δ
    rw [partZ_eq, partZ_eq, Chain.Zp_eq (B n).toLib, Chain.Zp_eq (B n).toLib, ← sub_div,
      ← Real.log_div ((B n).toLib.sum_pos _ _).ne' ((B n).toLib.sum_pos _ _).ne', ← h2]
    rfl
  have d1 : HasDerivAt (fun δ => pressure b Δ (z+δ) - pressure b Δ z) (ν - 1/2) 0 := by
    have h3 : HasDerivAt (pressure b Δ) (ν - 1/2) (z+0) := by rwa [add_zero]
    have h4 : HasDerivAt (fun δ => pressure b Δ (z+δ)) ((ν - 1/2) * 1) 0 :=
      HasDerivAt.comp (0:ℝ) h3 ((hasDerivAt_id (0:ℝ)).const_add z)
    rw [mul_one] at h4
    exact h4.sub_const _
  obtain ⟨c, c0, hc⟩ := Chain.concentration (fun n => (B n).toLib.law (turn neg b) z) hℓ
    (fun n i => ((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2) (fun n δ => Integrable.of_finite) h1 d1 hε
  refine real_to_zero c0 (hc.mono fun n hn => ?_)
  rw [(B n).gibbs_eq]
  refine le_trans (le_of_eq ?_) hn
  congr 1
  ext i
  change ε ≤ |_| ↔ ε ≤ |_|
  have h5 : ((n+2 : ℕ):ℝ) ≠ 0 := by positivity
  rw [show (((B n).M i : ℝ) - ((n+2 : ℕ):ℝ)/2) / ((n+2 : ℕ):ℝ) - (ν - 1/2) = ((B n).M i : ℝ) / ((n+2 : ℕ):ℝ) - ν by
    field_simp; ring]

/-- p_z(b,z) = ν - 1/2 for the pressure of the chain, if it holds for the function P of (4.27). -/
theorem field_deriv {α b z ν : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1/2) z) :
    HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z :=
  hd.congr_of_eventuallyEq (.of_forall fun y => (pressure_easyPlane h0 h b y).trans (pressP_eq h0 h (hS b y)).symm)

/-- The root measures of all frames converge to the string measure at an irrational angle, for the laws with M_L/L → ν. -/
theorem weak_all {α b z ν : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z) {σ : FiniteMeasure (OnePoint ℂ)}
    (hσ : (σ : Measure (OnePoint ℂ)) = stringS (len α) α b z) {per : Bool} {a g : ℝ} (G : Frames per (π*α) a g) :
    Weak ν b σ G := by
  have hL := isLen_len h0 h
  rw [(len_eq_top_iff h0 h).2 hi] at hσ hL
  exact Rows.weak_irrational h0 h hi hν0 hν1 hz (clusters b z _) (.of_forall fun y => pressure_easyPlane h0 h b y)
    (mid428 h0 h hL) hσ G

/-- The same for the frames of the prescription at a rational angle πα = c.t, from Rellich's theorem and (5.24). -/
theorem weak_preset {α b z ν : ℝ} {K : ℕ} {c : StringsIX.Resonance.Model} (hK : Plane.Complete α K) (hs : c.strip)
    (hα : c.t = π * α) (hsK : c.s = Plane.Src.dimD α K) (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z) (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k))
    (h524 : Returns524 c α K b z) {σ : FiniteMeasure (OnePoint ℂ)}
    (hσ : (σ : Measure (OnePoint ℂ)) = stringS (len α) α b z) :
    ∀ t : ℝ, t = c.t → ∀ {per : Bool} {a g : ℝ} (G : Frames per t a g),
      (∀ L (k : Fin (L+1)), Prescribed per L k c.p c.s t a g (G.V L k) (G.F L k) (G.Q L k)) → Weak ν b σ G := by
  rintro _ rfl per a g G hG
  rw [← hα] at hz
  rw [← hK.isLen.eq_len] at hσ
  exact Rows.weak_rational hK hs hα hsK hν0 hν1 hz hr (clusters b z _)
    (.of_forall fun y => hα ▸ pressure_easyPlane hK.pos hK.le_half b y) (mid428 hK.pos hK.le_half hK.isLen) h524 hσ hG

/-! ### The conclusions -/

section Rules
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2)
include h0 h

/-- The right side of (1.6) on the sphere, x ↦ e^x, is the measure of the strings in StringsIX. -/
theorem target_sphere {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) :
    ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
      fun j => rhoP α z l T j).map expS = stringS (len α) α b z := by
  unfold Rows.stringS
  rw [← target_list h0 h hS, ← Regime.target_coP α, Measure.map_map Rows.toSph_meas Regime.coP_meas]
  congr 1
  exact funext fun x => (expS_coP x).symm

/-- **Theorem A(i), (ii) from the convergence of the root measures of the frames in StringsIX**, 0 < α ≤ 1/2, for a rule R that
admits joint eigenbases. -/
theorem theorem_A_of_rule {l T H : ℕ → ℝ → ℝ} {b z ν : ℝ} (hS : Equil α b z l T H) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool}
    {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π*α))) e n) (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
    {R : Rule (π*α)} {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, R.Admits (B n) (w n))
    (hR : ∀ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)) = stringS (len α) α b z →
      ∀ (d : Boundary) (G : Frames d.per (π*α) d.fst d.snd),
        (∀ L (k : Fin (L+1)), R.Ok d L k (G.V L k) (G.F L k) (G.Q L k)) → Weak ν b σ G) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z l T j x) ν ∧
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α z l T j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z l T j) S) ∧
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α z l T j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z l T j) S := by
  have hL := isLen_len h0 h
  have hz0 : z ≤ 0 := Rows.field_nonpos hν0 hν1 hz
  have hd : HasDerivAt (fun z => Plane.Pr α b z) (ν - 1/2) z :=
    hz.congr_of_eventuallyEq (.of_forall fun y => (pressure_easyPlane h0 h b y).symm)
  obtain ⟨D, s⟩ := dens_list h0 h hS
  have e1 : Plane.nuE (len α) α b z = ν := by
    by_cases hi : Irrational α
    · have hN := (len_eq_top_iff h0 h).2 hi
      rw [hN] at hL ⊢
      exact Ang.nuE_field hL b hz0 hd
    · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 fun h1 => hi ((len_eq_top_iff h0 h).1 h1)
      rw [← hK] at hL ⊢
      linarith [(Plane.hasDerivAt_Pr_z hL b z).unique hd]
  rw [e1] at s
  have hfin : IsFiniteMeasure ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
      fun j => rhoP α z l T j) := by
    rw [Regime.target_univ]; exact Raw.strT_finite D (Regime.pt_meas _)
  let σ : FiniteMeasure (OnePoint ℂ) := ⟨((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u)
    (fun j k => theta α j k) fun j => rhoP α z l T j).map expS, inferInstance⟩
  have hU : ∀ U ∈ 𝓝 σ, R.Tends ν b U := fun U hU d G hG =>
    (hR σ (target_sphere h0 h hS) d G hG).vanishes hν0 (by linarith) hU
  have key := fun (M : ℕ → ℕ) (h2 : ∀ n, M n ≤ n+2) (h3 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) =>
    sector_converge hJ (σ := σ) rfl hU B hw hν1 h2 h3 z
  have full := rootsConverge_full B (number_limit hJ B hz) hν0.le (by linarith) (e₀ := e.conv J neg 0) fun M h2 h3 =>
    ⟨e.conv J neg M, by rw [e.conv_r, e.conv_r], key M h2 h3⟩
  exact ⟨s, fun M h2 h3 => ⟨key M h2 h3, Regime.strings_plane D (key M h2 h3)⟩, full, Regime.strings_plane D full⟩
end Rules

/-! ### 0 < α ≤ 1/2 -/

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2 irrational** (01_statement.tex,
l. 122-143), without a premise: for every joint eigenbasis ψ_i of 𝐇, N and the transfer matrices with the roots w_i of the Baxter
polynomials (`Roots`), every real b and 0 < ν ≤ 1/2, where z is the point with P_z(b,z) = ν - 1/2. -/
theorem theorem_A_irrational {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α z (l b z) (T b z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α z (l b z) (T b z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S := by
  have hz := field_deriv h0 h hS hd
  exact theorem_A_of_rule h0 h (hS b z) hJ B hν0 hν1 hz (fun n => any_admits (B n) (hw n)) fun σ hσ d G _ =>
    weak_all h0 h hi hν0 hν1 hz hσ G

/-- **The prescription of 02_spectrum.tex, l. 197-211, for the eigenbases of the statement files.**  In every sector N = M ≤ L the
transformed vectors of the ψ_i with M_i = M and Baxter polynomials with the roots r_i are selected at the angle πα = pπ/s by the
prescription `Prescribed` of StringsIX, for the boundary terms of the transformed chain. -/
def PresetRoots (p s : ℕ) {J h' α : ℝ} {neg : Bool} {e : Boundary} {n : ℕ} (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool) : Prop :=
  ∀ M ≤ n+2, ∃ (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
    (f : Values (n+2) (min M (n+2-M))) (q : Coeff (n+2) (min M (n+2-M))),
    Prescribed ((e.conv J neg fun _ => M).at (n+2)).per (n+2) (min M (n+2-M)) p s (π*α) ((e.conv J neg fun _ => M).at (n+2)).fst
      ((e.conv J neg fun _ => M).at (n+2)).snd V f q ∧ Matches B r M σ V q

/-- **Theorem A(i), (ii) for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2 rational** (01_statement.tex,
l. 122-143), for the bases and roots of the prescription; c.t = πα = pπ/s, and s, the denominator of α, is the sum u_J + v_J of
the lengths of the last two types of Definition 1.1.  Premises: Rellich's theorem, and (5.24) at (b,z). -/
theorem theorem_A_rational {α : ℝ} {K : ℕ} {c : StringsIX.Resonance.Model} (hK : Plane.Complete α K) (hs : c.strip)
    (hα : c.t = π * α) (hsK : c.s = Plane.Src.dimD α K) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n)
    (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k))
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, PresetRoots c.p c.s (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z)
    (h524 : Returns524 c α K b z) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
          fun j => rhoP α z (l b z) (T b z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        fun j => rhoP α z (l b z) (T b z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => rhoP α z (l b z) (T b z) j) S := by
  have hz := field_deriv hK.pos hK.le_half hS hd
  have hn : Complex.sinh (Complex.I * ((π * α : ℝ) : ℂ)) ≠ 0 := hα ▸ c.hn
  exact theorem_A_of_rule hK.pos hK.le_half (hS b z) hJ B hν0 hν1 hz (R := presetRule c.p c.hs hn hr) hw fun σ hσ d G hG =>
    weak_preset hK hs hα hsK hν0 hν1 hz hr h524 hσ _ hα.symm G hG

/-! ### The conclusions at 1/2 < α < 1 -/

/-- The conclusions of Theorem A at 1-α for the points iπ - w_i give those at α for the points w_i. -/
theorem laws_mirror {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℕ → ℝ → ℝ} {b z ν : ℝ} (hS : Equil (1-α) b z l T H)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
    (s : HasSum (fun j : {j // Listed (1-α) j} => ((entry (1-α) j).u : ℝ) * ∫ x, rhoP (1-α) z l T j x) ν)
    (h : (hyperbolic (1-α)).RootsConverge P e (fun n ω i => mirror (w n ω i)) ((hyperbolic (1-α)).target
      (fun j : {j // Listed (1-α) j} => (entry (1-α) j).u) (fun j k => theta (1-α) j k) fun j => rhoP (1-α) z l T j)) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z l T j x) ν ∧
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j)
      (fun j k => thetaR α j k) fun j => rhoP (1-α) z l T j) ∧
    ∃ S : ∀ n ω, Choice (fun j : {j // Listed (1-α) j} => lenR α j) (m n ω),
      (hyperbolic α).StringsCover P e w (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z l T j) S := by
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have D := (dens_list h3 h4 hS).1
  have k : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ fun i => mirror (w (L-2) ω i))) -
        ∫ q, f (zeta q) ∂((Ang.targetE (1-α) b z).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
    intro f ε hε
    rw [Ang.targetE_small h4, ← target_list h3 h4 hS, ← Regime.target_coP (1-α)]
    refine (tendsto_add_atTop_iff_nat 2).1 ((Regime.sphere_of (R := hyperbolic (1-α)) Regime.sphP_cont (Regime.sphP_per _)
      (ξ := fun i => zeta (cylP i)) (fun _ => rfl) h f hε).congr fun n => ?_)
    have hm : Measurable fun q : Cyl => f (zeta q) := f.continuous.measurable.comp zeta_meas
    simp only [Lim.integral_rootM _ _ hm, integral_map Regime.coP_meas.aemeasurable hm.aestronglyMeasurable]
    rfl
  have k2 := fun (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) => Ang.weak_neg (P := fun L => P (L-2)) h3 h4 b z
    (M := fun L => e.r * L) (r := fun L ω i => mirror (w (L-2) ω i)) k f hε
  have e1 : ∀ L ω, cylP ∘ Ang.negP ∘ (fun i => mirror (w (L-2) ω i)) = cylP ∘ fun i => Regime.shiftPi (w (L-2) ω i) :=
    fun L ω => funext fun i => cylP_refl _
  simp only [e1] at k2
  rw [Ang.targetE_small h4, ← target_list h3 h4 hS] at k2
  exact laws_shift h1 D s (Regime.roots_plane (α := 1-α) (θ := fun (j : {j // Listed (1-α) j}) k => theta (1-α) j k) D k2)

/-- The same basis for an equal value of the anisotropy. -/
def recast {J h' Δ Δ' : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h' Δ e n) (hΔ : Δ = Δ') : JointBasis J h' Δ' e n :=
  { B with energy := fun i => hΔ ▸ B.energy i }

theorem recast_sector {J h' Δ Δ' : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h' Δ e n) (hΔ : Δ = Δ') (b z : ℝ) (m : ℕ) :
    (recast B hΔ).sector b z m = B.sector b z m := by subst hΔ; rfl

theorem recast_gibbs {J h' Δ Δ' : ℝ} {e : Boundary} {n : ℕ} (B : JointBasis J h' Δ e n) (hΔ : Δ = Δ') (b z : ℝ) :
    (recast B hΔ).gibbs b z = B.gibbs b z := by subst hΔ; rfl

/-- cos πα = -cos π(1-α). -/
theorem large_angle (α : ℝ) : Real.cos (π*α) = turn true (Real.cos (π*(1-α))) := by
  change _ = -Real.cos (π*(1-α))
  rw [show π*(1-α) = π - π*α by ring, Real.cos_pi_sub, neg_neg]

/-- **Theorem A(i), (ii) from the convergence of the root measures of the frames in StringsIX**, Δ = cos πα, 1/2 < α < 1, for a
rule R that admits the transformed eigenbases with the roots iπ - w_i at the angle 1-α. -/
theorem theorem_A_of_rule_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {l T H : ℕ → ℝ → ℝ} {b z ν : ℝ}
    (hS : Equil (1-α) (-b) z l T H) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π*α)) e n)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure (-b) (Real.cos (π*(1-α)))) (ν - 1/2) z)
    {R : Rule (π*(1-α))} {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, R.Admits (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    (hR : ∀ σ : FiniteMeasure (OnePoint ℂ), (σ : Measure (OnePoint ℂ)) = stringS (len (1-α)) (1-α) (-b) z →
      ∀ (d : Boundary) (G : Frames d.per (π*(1-α)) d.fst d.snd),
        (∀ L (k : Fin (L+1)), R.Ok d L k (G.V L k) (G.F L k) (G.Q L k)) → Weak ν (-b) σ G) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z l T j x) ν ∧
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) z l T j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j) S) ∧
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) z l T j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => rhoP (1-α) z l T j) S := by
  obtain ⟨s, sec, full, -⟩ := theorem_A_of_rule (by linarith : 0 < 1-α) (by linarith : 1-α ≤ 1/2) hS hJ (neg := true)
    (fun n => recast (B n) (large_angle α)) hν0 hν1 hz hw hR
  simp only [recast_sector, recast_gibbs, show turn true (-b) = b from neg_neg b] at sec full
  refine ⟨(laws_mirror h1 h2 hS s full).1, fun M h5 h6 => ?_, (laws_mirror h1 h2 hS s full).2⟩
  have : ∀ n, IsProbabilityMeasure ((B n).sector b z (M n)) := fun n => (B n).sector_prob _ _ (h5 n)
  exact (laws_mirror h1 h2 hS s (sec M h5 h6).1).2

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1 irrational**, in the rapidities of the chain itself:
w_i are the roots for the transfer matrices with η = iπα, and z is the point with P_z(-b,z) = ν - 1/2 for the angle 1-α.  There
is no premise. -/
theorem theorem_A_irrational_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} (hw : ∀ n, Roots (neg := false) (α := α) (B n) (w n))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
      (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  have h0 : 0 < 1-α := by linarith
  have h : 1-α ≤ 1/2 := by linarith
  have hz := field_deriv h0 h hS hd
  have hw' : ∀ n, Roots (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k) :=
    fun n i => (line_mirror (B n) i).1 (hw n i)
  have hi' : Irrational (1-α) := by simpa using hi.natCast_sub 1
  exact theorem_A_of_rule_large h1 h2 (hS (-b) z) hJ B hν0 hν1 hz (fun n => any_admits _ (hw' n)) fun σ hσ d G _ =>
    weak_all h0 h hi' hν0 hν1 hz hσ G

/-- **Theorem A(i), (ii) for the finite chains with Δ = cos πα, 1/2 < α < 1 rational**, in the rapidities of the chain itself;
the roots iπ - w_i of the transformed chain are those of the prescription at the angle 1-α.  Premises: Rellich's theorem, and
(5.24) for the angle 1-α at (-b,z). -/
theorem theorem_A_rational_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {K : ℕ} {c : StringsIX.Resonance.Model}
    (hK : Plane.Complete (1-α) K) (hs : c.strip) (hα : c.t = π * (1-α)) (hsK : c.s = Plane.Src.dimD (1-α) K)
    {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z))
    {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k)) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool}
    (hw : ∀ n, PresetRoots c.p c.s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))
    {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z)
    (h524 : Returns524 c (1-α) K (-b) z) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
          fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
      ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S) ∧
    -- the full Gibbs law
    (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
      ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
      (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  have hz := field_deriv hK.pos hK.le_half hS hd
  have hn : Complex.sinh (Complex.I * ((π * (1-α) : ℝ) : ℂ)) ≠ 0 := hα ▸ c.hn
  exact theorem_A_of_rule_large h1 h2 (hS (-b) z) hJ B hν0 hν1 hz (R := presetRule c.p c.hs hn hr) hw fun σ hσ d G hG =>
    weak_preset hK hs hα hsK hν0 hν1 hz hr h524 hσ _ hα.symm G hG

/-! ### Existence of the bases and the roots -/

theorem sinh_ne {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Complex.sinh (Complex.I * ((π * α : ℝ) : ℂ)) ≠ 0 := by
  rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
  refine mul_ne_zero ?_ Complex.I_ne_zero
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'

/-- **Lemma 2.1 for the chain**: for all lengths, boundary terms and anisotropies ±cos πα, 0 < α < 1, there are joint eigenbases
with roots. -/
theorem exists_roots {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (neg : Bool) (e : Boundary) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, Roots (B n) (w n) := by
  choose B w hw using fun n => (anyRule (π * α)).exists_admits hJ (sinh_ne h0 h1) h' neg e n
  exact ⟨B, w, fun n => (hw n).roots⟩

/-- **The prescription can be met** by Rellich's theorem, and the prescribed roots are roots in the sense of `Roots`. -/
theorem exists_preset {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (neg : Bool) (e : Boundary) (p : ℕ) {s : ℕ}
    (hs : 0 < s) (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k)) :
    ∃ (B : ∀ n, JointBasis J h' (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, PresetRoots p s (B n) (w n) ∧ Roots (B n) (w n) := by
  choose B w hw using fun n => (presetRule p hs (sinh_ne h0 h1) hr).exists_admits hJ (sinh_ne h0 h1) h' neg e n
  exact ⟨B, w, fun n => ⟨hw n, (hw n).roots⟩⟩

/-- The same for Δ = cos πα, 1/2 < α < 1, as in `theorem_A_rational_large`: the points w_i are roots for the transfer matrices of
the chain itself. -/
theorem exists_preset_large {J : ℝ} (hJ : J ≠ 0) (h' : ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (e : Boundary) (p : ℕ) {s : ℕ}
    (hs : 0 < s) (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k)) :
    ∃ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
      ∀ n, PresetRoots p s (neg := true) (recast (B n) (large_angle α)) (fun i k => mirror (w n i k)) ∧
        Roots (neg := false) (α := α) (B n) (w n) := by
  obtain ⟨B, w, hw⟩ := exists_preset hJ h' (α := 1-α) (by linarith) (by linarith) true e p hs hr
  refine ⟨fun n => recast (B n) (large_angle α).symm, fun n i k => mirror (w n i k), fun n => ?_⟩
  have h2 : (fun i k => mirror (mirror (w n i k))) = w n := funext fun i => funext fun k => mirror_mirror _
  refine ⟨?_, fun i => (line_mirror (recast (B n) (large_angle α).symm) i).2 ?_⟩
  · have h3 := (hw n).1
    rw [← h2] at h3
    exact h3
  · have h3 := (hw n).2
    rw [← h2] at h3
    exact h3 i

#print axioms number_limit
#print axioms weak_all
#print axioms weak_preset
#print axioms theorem_A_of_rule
#print axioms theorem_A_irrational
#print axioms theorem_A_rational
#print axioms theorem_A_irrational_large
#print axioms theorem_A_rational_large
#print axioms exists_roots
#print axioms exists_preset
#print axioms exists_preset_large
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
end
