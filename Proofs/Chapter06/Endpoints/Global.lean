import AFZTight
import AFYPreset

/-! Theorem 6.3(3). Both occupied and available positions on the whole
space of centres. The same laws, bases, shifts, signs, types and local
estimates as in AFYTailAll are retained. -/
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

theorem joint_global_isotropic {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n))) ∧
    ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
          ∧ (∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Main.turn neg 1) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (pressureP sLin aLin 1 b (l z b)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (Main.turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
                        (∀ n, RootsZ 0 rational (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
            ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
                  DeterministicStrings rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ
                    (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
                  FixedWith rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) c S ∧
                  ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j) ∧
                    OccupiedLimits rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
                (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T z b j) ∧
                AvailableLimits rational P (e.conv J neg 0)
                (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T z b j) := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := joint_available_isotropic hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j hj
  have hA := available j hj
  exact ⟨hA.1, hA.2 (tight_isotropic hl hT hJ B roots hν hu hd P hP j hj)⟩

#print axioms joint_global_isotropic

theorem joint_global_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))) ∧
    ∃ l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ,
      (∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
          ∧ (∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Main.turn neg Δ) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (Main.turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
            let ρ : ℕ → AddCircle (2 * π) → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
            ∃ c : ℕ → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : ℕ => j) (e.r * (B n).minority i),
                  DeterministicStrings (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
                    (fun j x => ρ j x)
                    (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i))) h S ∧
                  FixedWith (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) c S ∧
                  ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) (fun x => ρ j x) ∧
                    OccupiedLimits (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) (fun x => ρ j x)) ∧
              ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0)
                (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
                (fun x => T z b j x) ∧
                AvailableLimits (trigonometric Δ) P (e.conv J neg 0)
                (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
                (fun x => T z b j x) := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := joint_available_easyAxis hΔ hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j hj
  have hA := available j hj
  exact ⟨hA.1, hA.2 (tight_easyAxis hΔ hl hT hJ B roots hν hu hd P hP j hj)⟩

#print axioms joint_global_easyAxis

theorem joint_global_irrational (h0 : 0 < α) (hα : α ≤ 1/2) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) ∧ (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil α b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop
              (𝓝 (pressP α b z (l b z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := rhoP α z (l b z) (T b z)
            ∃ c : {j // Main.Listed α j} → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed α j} => (entry α j).u) (e.r * (B n).minority i),
                  DeterministicStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) (fun j => ρ j)
                    (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  FixedWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j) ∧
                    OccupiedLimits (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) ∧
                AvailableLimits (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_available_irrational h0 hα hi hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j
  have hA := available j
  exact ⟨hA.1, hA.2 (tight_irrational h0 hα hi hs hJ B roots hν hu hd P hP j)⟩

#print axioms joint_global_irrational

theorem joint_global_rational (h0 : 0 < α) (hα : α ≤ 1/2) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) ∧ (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil α b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Main.turn neg (Real.cos (π * α))) e (Main.turn neg b) z n) / (n+2 : ℕ)) atTop
              (𝓝 (pressP α b z (l b z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (Main.turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := rhoP α z (l b z) (T b z)
            ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B (Main.turn neg b) z ν,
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
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_available_rational h0 hα hps hp hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j
  have hA := available j
  exact ⟨hA.1, hA.2 (tight_rational hps hp h0 hα hs hJ B (pr p s hps hp) hν hu hd P hP j)⟩

#print axioms joint_global_rational

theorem joint_global_irrational_large (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
                          PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
            ∃ c : {j // Main.Listed (1-α) j} → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B b z ν,
              (∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
                ∃ S : ∀ n i, Choice (fun j : {j // Main.Listed (1-α) j} => lenR α j) (e.r * (B n).minority i),
                  DeterministicStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
                    (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
                    OccupiedLimits (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) ∧
                AvailableLimits (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_available_irrational_large h1 h2 hi hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j
  have hA := available j
  exact ⟨hA.1, hA.2 (tight_irrational_large h1 h2 hi hs hJ B roots hν hu hd P hP j)⟩

#print axioms joint_global_irrational_large

theorem joint_global_rational_large (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : 1 - α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → 1 - α = q / s → ∀ n,
                          PresetRoots q s (neg := true) (recast (B n) (large_angle α)) fun i k => mirror (w n i k)) →
            ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B b z ν,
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
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_available_rational_large h1 h2 hps hp hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨chooseS, ?_⟩
  intro j
  have hA := available j
  exact ⟨hA.1, hA.2 (tight_rational_large hps hp h1 h2 hs hJ B (pr p s hps hp) hν hu hd P hP j)⟩

#print axioms joint_global_rational_large

theorem joint_global_rational_large_original (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
                          PresetRoots q s (neg := false) (α := α) (B n) (w n)) →
            ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B b z ν,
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
  obtain ⟨_, l, T, H, hs, hl, law⟩ := joint_global_rational_large h1 h2 hps' hp' hJ h e
  refine ⟨FieldZ.exists_basis h0 h2 hJ h false e, l, T, H, hs, hl, ?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  exact hz' z hn hd B w roots (preset_all_large h0 h2 B w pr)

#print axioms joint_global_rational_large_original

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
