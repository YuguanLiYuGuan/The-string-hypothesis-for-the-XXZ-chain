import AFZGlobal
import Bridge.SixChainUnif3

/-!
# A common exponential rate and both limits of Theorem 6.3

Choose the exponent before the joint basis, the prescribed roots, the law and
the deterministic accuracy sequence. We identify the two limiting pressures by
uniqueness. The deterministic assignment changes the original assignment only
on an event of vanishing probability. This preserves both the exponential
estimate and the occupied densities. Available positions do not use a choice.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Lines LinesAxis Lim Axis Seg Asg Plane EndChart
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open Gibbs.Bond (pressure)
open scoped LogQuad
set_option linter.ambiguousOpen false

variable {α : ℝ}

/-- For 0 < α ≤ 1/2, choose the rate before all admissible bases and roots. -/
theorem joint_global_rational_uniform (h0 : 0 < α) (hα : α ≤ 1/2) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) ∧ (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil α b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop
              (𝓝 (pressP α b z (l b z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
          ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧
          ∀ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := rhoP α z (l b z) (T b z)
            ∀ P ∈ Laws B (Main.turn neg b) z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
                  DeterministicStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) (fun j => ρ j)
                    (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  ExpWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j) ∧
                    OccupiedLimits (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) ∧
                AvailableLimits (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_global_rational h0 hα hps hp hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd
  obtain ⟨pressureLimit, hlim, estimates⟩ := theorem_6_uniform_easyPlane h0 hα hJ h neg e b
  have hpressure : pressureLimit = (fun z => pressP α b z (l b z)) :=
    funext fun z => tendsto_nhds_unique (hlim z) (lim b z)
  rw [hpressure] at estimates
  obtain ⟨_, c, _, hc, allBases⟩ :=
    (((estimates ν hν hu).2 z hd).2 _ _ _ (hs b z)).2
  refine ⟨c, hc, ?_⟩
  intro B w roots pr _ P hP
  obtain ⟨_, _, counts⟩ := hz' z hn hd B w roots pr
  refine ⟨?_, (counts P hP).2⟩
  intro g hg hsub
  obtain ⟨S, hstrong, _, hexp, occupied⟩ :=
    (allBases B w roots pr P hP).1 g hg hsub
  have hrat : ¬ Irrational α := FieldZ.not_irrational hp
  have hconc := (Main.gibbs_limits lim B ((Main.proposition_4_6 h0 hα hs b fun _ => hn).2.2.1) hd).1
  have D : (hyperbolic α).InnerData (e.conv J neg 0)
      (fun j : {j // Main.Listed α j} => (entry α j).u)
      (fun j => rhoP α z (l b z) (T b z) j) ν :=
    Regime.inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _
      (Main.dens_list h0 hα (hs b z)).1 (fun j _ => Main.even_easyPlane h0 hα (hs b z) j)
      (Main.mass_easyPlane h0 hα hs hn hd)
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic D
    (rootNumber_laws B neg hν hu hconc hP)
  refine ⟨U, hU, keepExpWith (hexp hrat) heq, ?_⟩
  intro j
  refine ⟨keepOccupied (occupied j) heq, hU.occupied_global (centreDomains_hyperbolic α) D ?_⟩
  exact Main.one_le_len j.2

/-- For 1/2 < α < 1, prescribe the reflected roots at 1 − α. The law and both measures remain in the original variables. -/
theorem joint_global_rational_large_uniform (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : 1 - α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) ∧
                  (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
                    PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) (-b) z (l (-b) z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z →
          ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
                          PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
            ∀ P ∈ Laws B b z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
                  DeterministicStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
                    (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
                    OccupiedLimits (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) ∧
                AvailableLimits (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_global_rational_large h1 h2 hps hp hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd
  obtain ⟨pressureLimit, hlim, estimates⟩ := theorem_6_uniform_large h1 h2 hJ h e b
  have hpressure : pressureLimit = (fun z => pressP (1-α) (-b) z (l (-b) z)) :=
    funext fun z => tendsto_nhds_unique (hlim z) (lim b z)
  rw [hpressure] at estimates
  obtain ⟨_, c, _, hc, allBases⟩ :=
    (((estimates ν hν hu).2 z hd).2 _ _ _ (hs (-b) z)).2
  refine ⟨c, hc, ?_⟩
  intro B w roots pr P hP
  obtain ⟨_, _, counts⟩ := hz' z hn hd B w roots pr
  refine ⟨?_, (counts P hP).2⟩
  intro g hg hsub
  obtain ⟨S, hstrong, _, hexp, occupied⟩ :=
    (allBases B w roots pr P hP).1 g hg hsub
  have hrat : ¬ Irrational α := by
    intro hi
    exact FieldZ.not_irrational hp (by simpa using hi.natCast_sub 1)
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  have hlim : ∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Real.cos (π * α)) e (Main.turn true b) z n) /
      (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) b z (l b z))) := fun b z => by
    have h5 := lim (-b) z
    rw [neg_neg] at h5
    exact h5
  have hconc := (Main.gibbs_limits (neg := true) hlim B (b := -b)
    ((Main.proposition_4_6 h3 h4 hs (-b) fun _ => hn).2.2.1) hd).1
  rw [show Main.turn true (-b) = b from neg_neg b] at hconc
  have D : (hyperbolic α).InnerData (e.conv J true 0)
      (fun j : {j // Main.Listed (1-α) j} => lenR α j)
      (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ν := by
    rw [show (fun j : {j // Main.Listed (1-α) j} => lenR α j) =
        fun j : {j // Main.Listed (1-α) j} => (entry (1-α) j).u from funext fun _ => ite_eq_right (not_le.2 h1)]
    exact Regime.inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _
      (Main.dens_list h3 h4 (hs (-b) z)).1 (fun j _ => Main.even_easyPlane h3 h4 (hs (-b) z) j)
      (Main.mass_easyPlane h3 h4 hs hn hd)
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic D (rootNumber_laws B true hν hu hconc hP)
  refine ⟨U, hU, keepExpWith (hexp hrat) heq, ?_⟩
  intro j
  refine ⟨keepOccupied (occupied j) heq, hU.occupied_global (centreDomains_hyperbolic α) D ?_⟩
  rw [lenR, ite_eq_right (not_le.2 h1)]
  exact Main.one_le_len j.2

/-- For 1/2 < α < 1, prescribe the roots at α itself. Reflection preserves the common rate. -/
theorem joint_global_rational_large_original_uniform (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) ∧
                  (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
                    PresetRoots q s (neg := false) (α := α) (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) (-b) z (l (-b) z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z →
          ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
                          PresetRoots q s (neg := false) (α := α) (B n) (w n)) →
            ∀ P ∈ Laws B b z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
                  DeterministicStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
                    (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
                    OccupiedLimits (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) ∧
                AvailableLimits (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  have h0 : 0 < α := by linarith
  obtain ⟨_, hps', hp'⟩ := reduced_complement (α := 1-α) (by linarith) (by linarith)
    hps (by rw [sub_sub_cancel]; exact hp)
  obtain ⟨_, l, T, H, hs, hl, law⟩ := joint_global_rational_large_uniform h1 h2 hps' hp' hJ h e
  refine ⟨FieldZ.exists_basis h0 h2 hJ h false e, l, T, H, hs, hl, ?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd
  obtain ⟨c, hc, allBases⟩ := hz' z hn hd
  exact ⟨c, hc, fun B w roots pr => allBases B w roots (preset_all_large h0 h2 B w pr)⟩

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
