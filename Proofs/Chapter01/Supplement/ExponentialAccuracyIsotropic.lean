import Bridge.SixChainUnif

/- annals_final 2ceadfc, cor:fraction. Statements specialized from the local
   Bridge.SixChainUnif, now with the actual pressure and every positive ε. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Plane
open Gibbs.Bond (pressure)
set_option maxHeartbeats 1200000

theorem discard_mono {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
    {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E} {ι : Type*} {u : ι → ℕ}
    {θ : ι → ℕ → ℝ} {δ ε c : ℝ} (h : δ ≤ ε) (a : R.FractionCovered P e w u θ δ c) :
    R.FractionCovered P e w u θ ε c := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun _ => zero_le) fun n => measure_mono ?_
  intro ω hω hs
  obtain ⟨S, hS, hsize⟩ := hs
  exact hω ⟨S, hS, le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hsize⟩

theorem corollary_1_3_isotropic {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ}
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b 1) (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
    -- the full Gibbs law
    rational.FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  obtain ⟨c, hc, hcov⟩ := corollary_1_2_uniform_isotropic hJ
    (partZ_limit (h := h') hJ neg 1 e b) hν0 hν1 hz
    (lt_min hε (show (0 : ℝ) < 1/2 by norm_num))
    ((min_le_right ε (1/2)).trans_lt (by norm_num))
  refine ⟨c, hc, ?_⟩
  intro B w hw
  obtain ⟨hsec, hfull⟩ := hcov B w hw
  exact ⟨fun M hM hν => discard_mono (min_le_left _ _) (hsec M hM hν),
    discard_mono (min_le_left _ _) hfull⟩

#print axioms corollary_1_3_isotropic

theorem corollary_1_3_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ}

    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
    -- the full Gibbs law
    (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  obtain ⟨c, hc, hcov⟩ := corollary_1_2_uniform_easyAxis hΔ hJ
    (partZ_limit (h := h') hJ neg Δ e b) hν0 hν1 hz
    (lt_min hε (show (0 : ℝ) < 1/2 by norm_num))
    ((min_le_right ε (1/2)).trans_lt (by norm_num))
  refine ⟨c, hc, ?_⟩
  intro B w hw
  obtain ⟨hsec, hfull⟩ := hcov B w hw
  exact ⟨fun M hM hν => discard_mono (min_le_left _ _) (hsec M hM hν),
    discard_mono (min_le_left _ _) hfull⟩

#print axioms corollary_1_3_easyAxis

theorem corollary_1_3_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    {b : ℝ}
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg (Real.cos (π * α))) e n)
      (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c := by
  obtain ⟨c, hc, hcov⟩ := corollary_1_2_uniform_easyPlane h0 h hJ
    (partZ_limit (h := h') hJ neg (Real.cos (π * α)) e b) hν0 hν1 hz
    (lt_min hε (show (0 : ℝ) < 1/2 by norm_num))
    ((min_le_right ε (1/2)).trans_lt (by norm_num))
  refine ⟨c, hc, ?_⟩
  intro B w hw hwq
  obtain ⟨hsec, hfull⟩ := hcov B w hw hwq
  exact ⟨fun M hM hν => discard_mono (min_le_left _ _) (hsec M hM hν),
    discard_mono (min_le_left _ _) hfull⟩

#print axioms corollary_1_3_easyPlane

theorem corollary_1_3_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    {b : ℝ}
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π * α))) (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
      PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
        (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
    -- the full Gibbs law
    (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
      (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  obtain ⟨c, hc, hcov⟩ := corollary_1_2_uniform_easyPlane_large h1 h2 hJ
    (partZ_limit (h := h') hJ false (Real.cos (π * α)) e b) hν0 hν1 hz
    (lt_min hε (show (0 : ℝ) < 1/2 by norm_num))
    ((min_le_right ε (1/2)).trans_lt (by norm_num))
  refine ⟨c, hc, ?_⟩
  intro B w hw hwq
  obtain ⟨hsec, hfull⟩ := hcov B w hw hwq
  exact ⟨fun M hM hν => discard_mono (min_le_left _ _) (hsec M hM hν),
    discard_mono (min_le_left _ _) hfull⟩

#print axioms corollary_1_3_easyPlane_large

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
