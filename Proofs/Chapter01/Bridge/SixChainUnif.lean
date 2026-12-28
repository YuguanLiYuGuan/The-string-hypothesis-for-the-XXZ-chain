import Bridge.SixChainFrac
import Bridge.SixChainGood

/-!
Corollary 1.2 (cor:fraction, 01_introduction.tex, l. 90-96) for the actual finite chains with one constant c_ε > 0 for all joint
eigenbases and all choices of their roots.

In `Bridge.SixChainFrac` the joint eigenbases at all lengths and the roots of their Baxter polynomials are given, and c_ε is
chosen then.  Here c_ε is chosen first; it depends on J, h, Δ, the boundary terms, b, z, ν and ε only.  The argument is that of
14_limits.tex, l. 12-25, with the joint eigenbases in place of the sectors.  If none of the constants 1/k served for all joint
eigenbases, there would be for each k a sequence of joint eigenbases with roots and sectors for which the assertion fails with 1/k
at infinitely many lengths.  A sequence that agrees with each of them at infinitely many of these lengths would contradict the
assertion for one sequence.

* `one_index`: this argument for sequences y_n ∈ Y_n in general.  `Bridge.SixChainUnif2` uses it for Theorems 6.1 and 6.2;
* `one_fraction`: one constant for all joint eigenbases, from a constant for each of them;
* `corollary_1_2_uniform_isotropic`, `corollary_1_2_uniform_easyAxis`, `corollary_1_2_uniform_easyPlane`,
  `corollary_1_2_uniform_easyPlane_large`: the statements of `corollary_1_2_*` in `Bridge.SixChainFrac` with c_ε before the
  joint eigenbases and the roots.

For 1/2 < ν < 1 Theorems 6.1, 6.2 and Corollary 1.2 are applied to the chain with reversed spins at the field -z
(01_statement.tex, l. 126-129, "after spin reversal where required").

* `laws_reversed`: the joint eigenbases, the roots and the laws of the reversed chain, from `exists_reversed` and `gibbs_reversed`
  in `Bridge.SixChainRev`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Plane
open Gibbs.Bond (pressure)

/-! ### One index for all sequences -/

/-- **One index for all sequences** (14_limits.tex, l. 16-22).  Let Y_n be sets with functions d_n and p_{k,n} ≥ 0.  If for every
sequence y_n ∈ Y_n with d_n(y_n) → ν there is k such that p_{k,n}(y_n) → 0, then one k serves for all these sequences. -/
theorem one_index {Y : ℕ → Type*} (d : ∀ n, Y n → ℝ) {ν : ℝ} (p : ℕ → ∀ n, Y n → ℝ≥0∞)
    (h : ∀ y : ∀ n, Y n, Tendsto (fun n => d n (y n)) atTop (𝓝 ν) → ∃ k, Tendsto (fun n => p k n (y n)) atTop (𝓝 0)) :
    ∃ k, ∀ y : ∀ n, Y n, Tendsto (fun n => d n (y n)) atTop (𝓝 ν) → Tendsto (fun n => p k n (y n)) atTop (𝓝 0) := by
  classical
  by_contra hn
  push Not at hn
  choose y hy hk using hn
  have h1 : ∀ k, ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ᶠ n in atTop, δ < p k n (y k n) := fun k => by
    by_contra h2
    push Not at h2
    refine hk k (ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_)
    exact (h2 δ hδ).mono fun n hn => hn
  choose δ hδ hf using h1
  -- the sequence y_k is taken at the places φ(i) with i ↔ (k, l)
  obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently (P := fun i n => δ i.unpair.1 < p i.unpair.1 n (y i.unpair.1 n) ∧
    dist (d n (y i.unpair.1 n)) ν < 1 / ((i:ℝ)+1)) fun i => (hf _).and_eventually
      ((hy i.unpair.1).eventually (Metric.ball_mem_nhds ν Nat.one_div_pos_of_nat))
  let κ : ℕ → ℕ := fun n => if h : ∃ i, φ i = n then h.choose.unpair.1 else 0
  have hκ : ∀ i, κ (φ i) = i.unpair.1 := fun i => by
    have h3 : ∃ j, φ j = φ i := ⟨i, rfl⟩
    change (if h : ∃ j, φ j = φ i then h.choose.unpair.1 else 0) = _
    rw [dite_eq_left h3, hφ.injective h3.choose_spec]
  have h3 : Tendsto (fun n => d n (y (κ n) n)) atTop (𝓝 ν) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (φ m), (hy 0).eventually (Metric.ball_mem_nhds ν hε)] with n h4 h5
    by_cases h6 : ∃ i, φ i = n
    · obtain ⟨i, rfl⟩ := h6
      rw [hκ]
      exact (h2 i).2.trans ((Nat.one_div_le_one_div (hφ.le_iff_le.1 h4)).trans_lt hm)
    · have h7 : κ n = 0 := dite_eq_right h6
      rw [h7]
      exact h5
  obtain ⟨k, h4⟩ := h _ h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 h4 (δ k) (hδ k))
  have h5 := hN (φ (Nat.pair k N)) ((Nat.right_le_pair k N).trans (hφ.le_apply))
  have h6 := (h2 (Nat.pair k N)).1
  rw [hκ] at h5
  rw [Nat.unpair_pair] at h5 h6
  exact absurd h5 (not_le.2 h6)

/-! ### One constant for all joint eigenbases -/

/-- **One constant for all joint eigenbases and all roots** (14_limits.tex, l. 12-25).  `Adm n B w` is the condition on the joint
eigenbasis B at the length n+2 and on the roots w.  If for all sequences of joint eigenbases and roots with this condition there
is c > 0 with the conclusion of Corollary 1.2, then one c serves for all of them. -/
theorem one_fraction {R : Regime} {J h' Δ : ℝ} {e : Boundary} {b z ν : ℝ}
    (hc : ∀ (B : ∀ n, JointBasis J h' Δ e n) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    (h0 : 0 ≤ ν) (h1 : ν < 1) (neg : Bool) {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ε : ℝ}
    {Adm : ∀ n (B : JointBasis J h' Δ e n), (∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E) → Prop}
    (hG : ∀ (B : ∀ n, JointBasis J h' Δ e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E), (∀ n, Adm n (B n) (w n)) →
      ∃ c : ℝ, 0 < c ∧
      (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
        R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ ε c) ∧
      R.FractionCovered (fun n => (B n).gibbs b z) (e.conv J neg 0) w u θ ε c) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' Δ e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E),
      (∀ n, Adm n (B n) (w n)) →
      (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
        R.FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J neg M) w u θ ε c) ∧
      R.FractionCovered (fun n => (B n).gibbs b z) (e.conv J neg 0) w u θ ε c := by
  -- the event that there are no such strings with the constant 1/(k+1)
  let F : ∀ (_ : ℕ) n (B : JointBasis J h' Δ e n) (_ : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E), Set (Spins (n+2)) :=
    fun k n B w => {i | ¬ ∃ S : Choice u (e.r * B.minority i),
      (∀ s, S.cen s ∈ R.centres (e.conv J neg 0) ∧ ∀ k', ∃ x, w i (S.mem s k') = .inl x ∧ R.Phys (e.conv J neg 0) x ∧
        ∃ l : ℤ, ‖x - (S.cen s + (θ (S.typ s) (k'+1) : ℂ) * Complex.I) - l * R.p‖ ≤
          Real.exp (-(1 / ((k:ℝ) + 1) * (n+2 : ℕ)))) ∧
      (1 - ε) * (((e.r * B.minority i : ℕ) : ℝ) / (e.conv J neg 0).r) ≤ ∑ s, (u (S.typ s) : ℝ)}
  obtain ⟨k, hk⟩ := one_index (Y := fun n => {x : Σ B : JointBasis J h' Δ e n, ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E //
      Adm n x.1 x.2} × Fin (n+3)) (fun n y => ((y.2 : ℕ) : ℝ) / (n+2 : ℕ)) (ν := ν)
    (fun k n y => y.1.1.1.sector b z y.2 (F k n y.1.1.1 y.1.1.2)) fun y hy => by
      obtain ⟨c, h2, h3, -⟩ := hG (fun n => (y n).1.1.1) (fun n => (y n).1.1.2) fun n => (y n).1.2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h2
      have h4 := h3 (fun n => (y n).2) (fun n => Nat.lt_succ_iff.1 (y n).2.2) hy
      rw [Regime.fraction_conv e J neg _ 0] at h4
      exact ⟨k, h4.mono hk.le⟩
  refine ⟨1 / ((k:ℝ) + 1), Nat.one_div_pos_of_nat, fun B w hw => ?_⟩
  have h2 : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      Tendsto (fun n => (B n).sector b z (M n) (F k n (B n) (w n))) atTop (𝓝 0) := fun M h3 h4 =>
    hk (fun n => (⟨⟨B n, w n⟩, hw n⟩, ⟨M n, Nat.lt_succ_iff.2 (h3 n)⟩)) h4
  refine ⟨fun M h3 h4 => ?_, ?_⟩
  · rw [Regime.fraction_conv e J neg M 0]
    exact h2 M h3 h4
  · obtain ⟨-, h3⟩ := full_of_sectors B (hc B) h0 h1 (G := fun _ n => F k n (B n) (w n)) fun M h3 h4 => ⟨0, h2 M h3 h4⟩
    exact h3

/-! ### Corollary 1.2 -/

/-- **Corollary 1.2 for the finite chains with Δ = ±1, with c_ε chosen before the joint eigenbases and the roots**
(01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_uniform_isotropic {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ} {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      rational.FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
    -- the full Gibbs law
    rational.FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  have h1 : p = pressure b 1 := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg 1 e b z)
  exact one_fraction (fun B => number_limit hJ B (h1 ▸ hz)) hν0.le (by linarith) neg (R := rational)
    (Adm := fun _ B w => RootsZ 0 rational B w) fun B w hw => corollary_1_2_isotropic hJ B hw hp hν0 hν1 hz hε hε1

/-- **Corollary 1.2 for the finite chains with the anisotropies ±Δ, Δ > 1, with c_ε chosen before the joint eigenbases and the
roots** (01_introduction.tex, l. 90-96). -/
theorem corollary_1_2_uniform_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary} {b : ℝ}
    {p : ℝ → ℝ}
    (hp : ∀ z, Tendsto (fun n : ℕ => Real.log (partZ J h' (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
    -- the law conditioned on N = M_L
    (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      (trigonometric Δ).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
        (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
    -- the full Gibbs law
    (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
      (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  have h1 : p = pressure b Δ := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg Δ e b z)
  exact one_fraction (fun B => number_limit hJ B (h1 ▸ hz)) hν0.le (by linarith) neg (R := trigonometric Δ)
    (Adm := fun _ B w => RootsZ Complex.I (trigonometric Δ) B w)
    fun B w hw => corollary_1_2_easyAxis hΔ hJ B hw hp hν0 hν1 hz hε hε1

/-- **Corollary 1.2 for the finite chains with the anisotropies ±cos πα, 0 < α ≤ 1/2, rational or not, with c_ε chosen before the
joint eigenbases and the roots** (01_introduction.tex, l. 90-96), in the transformed convention.  At α = q/s in lowest terms the
joint eigenbases and the Baxter polynomials are those of the prescription 02_spectrum.tex, l. 197-211. -/
theorem corollary_1_2_uniform_easyPlane {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {J h' : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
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
  have h1 : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ neg _ e b z)
  obtain ⟨c, h2, h3⟩ := one_fraction (fun B => number_limit hJ B (h1 ▸ hz)) hν0.le (by linarith) neg (R := hyperbolic α)
    (Adm := fun _ B w => Roots B w ∧ ∀ q s : ℕ, q.Coprime s → α = q / s → PresetRoots q s B w)
    fun B w hw =>
      corollary_1_2_easyPlane h0 h hJ B (fun n => (hw n).1) (fun q s h4 h5 n => (hw n).2 q s h4 h5) hp hν0 hν1 hz hε hε1
  exact ⟨c, h2, fun B w hw hw' => h3 B w fun n => ⟨hw n, fun q s h4 h5 => hw' q s h4 h5 n⟩⟩

/-- **Corollary 1.2 for the finite chains with Δ = cos πα, 1/2 < α < 1, rational or not, with c_ε chosen before the joint
eigenbases and the roots** (01_introduction.tex, l. 90-96), in the parameters and the rapidities of the chain itself.  If
1-α = q/s in lowest terms, the roots iπ - w of the transformed chain are those of the prescription 02_spectrum.tex, l. 197-211, at
the angle 1-α. -/
theorem corollary_1_2_uniform_easyPlane_large {α : ℝ} (h1 : 1/2 < α) (h2 : α < 1) {J h' : ℝ} (hJ : J ≠ 0) {e : Boundary}
    {b : ℝ} {p : ℝ → ℝ} (hp : ∀ z, Tendsto (fun n : ℕ =>
      Real.log (partZ J h' (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (p z)))
    {z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt p (ν - 1/2) z) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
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
  have h3 : p = pressure b (Real.cos (π * α)) := funext fun z => tendsto_nhds_unique (hp z) (partZ_limit hJ false _ e b z)
  have h4 : ∀ (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n) (ε : ℝ), 0 < ε →
      Tendsto (fun n => (B n).gibbs b z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0) := fun B =>
    number_limit hJ (neg := false) B (h3 ▸ hz)
  obtain ⟨c, h5, h6⟩ := one_fraction h4 hν0.le (by linarith) true (R := hyperbolic α)
    (Adm := fun _ B w => Roots (neg := false) (α := α) B w ∧ ∀ q s : ℕ, q.Coprime s → 1 - α = q / s →
      PresetRoots q s (neg := true) (recast B (large_angle α)) fun i k => mirror (w i k)) fun B w hw =>
    corollary_1_2_easyPlane_large h1 h2 hJ B (fun n => (hw n).1) (fun q s h4 h5 n => (hw n).2 q s h4 h5) hp hν0 hν1 hz hε hε1
  exact ⟨c, h5, fun B w hw hw' => h6 B w fun n => ⟨hw n, fun q s a1 a2 => hw' q s a1 a2 n⟩⟩

/-! ### Densities 1/2 < ν < 1 -/

/-- **Spin reversal for 1/2 < ν < 1** (01_statement.tex, l. 30-32, 126-129).  Let p_z(b,z) = ν - 1/2 with ν > 1/2, and let joint
eigenbases with admitted roots r_i be given.  Then p_z(b,-z) = (1-ν) - 1/2, and for the reversed boundary terms there are joint
eigenbases with admitted roots r'_i such that M'_i = L - M_i, E'_i = E_i and r'_i = r_i for all i with M_i > L/2; the boundary
terms of the transformed chains for these vectors agree up to a twist 2πm (`same_rvs`).  For every law P in `Laws` at z and ν the
probability of M_i > L/2 tends to one, and there is a law P' in `Laws` for the reversed chains at -z and 1-ν such that, for large
L, P and P' agree on all sets of such i.  Theorems 6.1, 6.2 and Corollary 1.2 are applied to P'.  The premise `hK`, admitted
bases for the reversed boundary terms, holds in every regime: `exists_basisZ` for |Δ| ≥ 1, `Rule.exists_admits` for |Δ| < 1. -/
theorem laws_reversed {R : Regime} (K : Rules R) {J h' Δ : ℝ} (hJ : J ≠ 0) {neg : Bool} {e : Boundary}
    (hK : ∀ n, ∃ (A : JointBasis J h' (Main.turn neg Δ) e.rvs n) (a : ∀ i, Fin (e.rvs.r * A.minority i) → ℂ ⊕ R.E), K.Admits A a)
    (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {r : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
    (hr : ∀ n, K.Admits (B n) (r n)) {b z ν : ℝ} (hν : 1/2 < ν) (hz : HasDerivAt (pressure b Δ) (ν - 1/2) z) :
    HasDerivAt (pressure b Δ) ((1-ν) - 1/2) (-z) ∧
    ∃ (B' : ∀ n, JointBasis J h' (Main.turn neg Δ) e.rvs n) (r' : ∀ n i, Fin (e.rvs.r * (B' n).minority i) → ℂ ⊕ R.E),
      (∀ n, K.Admits (B' n) (r' n)) ∧
      (∀ n i, n+2 < 2 * (B n).M i → (B' n).M i = n+2 - (B n).M i ∧ (B' n).E i = (B n).E i ∧
        (⟨_, r' n i⟩ : RootList R) = ⟨_, r n i⟩) ∧
      ∀ P ∈ Laws B (Main.turn neg b) z ν, Tendsto (fun n => P n {i | ¬ n+2 < 2 * (B n).M i}) atTop (𝓝 0) ∧
        ∃ P' ∈ Laws B' (Main.turn neg b) (-z) (1-ν), ∀ᶠ n in atTop, ∀ S ⊆ {i | n+2 < 2 * (B n).M i}, P n S = P' n S := by
  choose A a ha using hK
  choose B' r' hr' hB using fun n => exists_reversed K hJ (B n) (hr n) (A n) (ha n)
  have hG : ∀ n S, S ⊆ {i | n+2 < 2 * (B n).M i} → (B n).gibbs (Main.turn neg b) z S = (B' n).gibbs (Main.turn neg b) (-z) S :=
    fun n S hS => gibbs_reversed hJ (B n) (B' n) _ z fun i hi => ⟨(hB n i (hS hi)).1, (hB n i (hS hi)).2.1⟩
  refine ⟨by convert deriv_neg hz using 1; ring, B', r', hr', hB, ?_⟩
  rintro P (⟨M, h1, h2, rfl⟩ | rfl)
  · -- the law conditioned on N = M_L
    have h3 : ∀ᶠ n : ℕ in atTop, n+2 < 2 * M n := by
      filter_upwards [h2.eventually (lt_mem_nhds hν)] with n hn
      rw [lt_div_iff₀ (by positivity)] at hn
      have h4 : ((n+2 : ℕ) : ℝ) < ((2 * M n : ℕ) : ℝ) := by push_cast at hn ⊢; linarith
      exact_mod_cast h4
    refine ⟨tendsto_const_nhds.congr' (h3.mono fun n hn => ?_), _, Or.inl ⟨fun n => n+2 - M n, fun n => Nat.sub_le _ _, ?_, rfl⟩,
      h3.mono fun n hn S hS => ?_⟩
    · have h4 : {i | (B n).M i = M n} ∩ {i | ¬ n+2 < 2 * (B n).M i} = ∅ := by
        ext i
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun h => h ▸ hn
      simp only [JointBasis.sector]
      rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, h4, measure_empty, mul_zero]
    · refine (h2.const_sub 1).congr fun n => ?_
      rw [Nat.cast_sub (h1 n), sub_div, div_self (by positivity)]
    · -- the vectors with N = M_L have N = L - M_L after the reversal, and there are no others
      have h4 : {i | (B' n).M i = n+2 - M n} = {i | (B n).M i = M n} := by
        have h5 : Chain.sec (B n).toLib (M n) = Chain.sec (B' n).toLib (n+2 - M n) := by
          refine Finset.eq_of_subset_of_card_le (fun i hi => ?_)
            (by rw [Chain.card_sec, Chain.card_sec, Nat.choose_symm (h1 n)])
          have h6 : (B n).M i = M n := (Finset.mem_filter.1 hi).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hB n i (h6 ▸ hn)).1.trans (by rw [h6])⟩
        ext i
        have h6 := Finset.ext_iff.1 h5 i
        simp only [Chain.sec, Finset.mem_filter, Finset.mem_univ, true_and] at h6
        exact h6.symm
      have h5 : {i | (B n).M i = M n} ⊆ {i | n+2 < 2 * (B n).M i} := fun i (hi : (B n).M i = M n) => by
        change n+2 < 2 * (B n).M i
        rw [hi]; exact hn
      simp only [JointBasis.sector]
      rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, h4,
        hG n _ h5, hG n _ (inter_subset_left.trans h5)]
  · -- the full Gibbs law
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (number_limit hJ B hz (ν - 1/2) (by linarith))
      (fun _ => zero_le) fun n => measure_mono fun i hi => ?_, _, Or.inr rfl, Eventually.of_forall fun n => hG n⟩
    have h1 : ((2 * (B n).M i : ℕ) : ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hi
    have h2 : ((B n).M i : ℝ) / (n+2 : ℕ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; push_cast at h1 ⊢; linarith
    change ν - 1/2 ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|
    rw [abs_sub_comm]
    exact (by linarith : ν - 1/2 ≤ ν - ((B n).M i : ℝ) / (n+2 : ℕ)).trans (le_abs_self _)

#print axioms one_index
#print axioms one_fraction
#print axioms corollary_1_2_uniform_isotropic
#print axioms corollary_1_2_uniform_easyAxis
#print axioms corollary_1_2_uniform_easyPlane
#print axioms corollary_1_2_uniform_easyPlane_large
#print axioms laws_reversed
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
