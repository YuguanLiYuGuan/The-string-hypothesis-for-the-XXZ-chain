import Join55.TheoremA
import Bridge.SixChainFrac
import Bridge.SixChainLarge

/-! Join the pressure limit, field selection and root prescription to
Corollary 1.2 and to §6 at 1/2 < α < 1. Uses the statements of the
ClaudeTBA 23fe857e snapshot, including the reflected roots. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Axis Seg Asg Plane
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open scoped LogQuad
set_option maxHeartbeats 1700000
variable {α : ℝ}

theorem fraction_isotropic {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
            ∀ ε : ℝ, 0 < ε → ε < 1 →
            ∃ c : ℝ, 0 < c ∧
            -- the law conditioned on N = M_L
            (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
              rational.FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
                (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c) ∧
            -- the full Gibbs law
            rational.FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
              (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ε c := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := JointPaper.all_isotropic hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots
  intro ε hε hε'
  exact corollary_1_2_isotropic hJ B roots  (lim b) hν hu hd hε hε'

#print axioms fraction_isotropic

theorem fraction_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
            ∀ ε : ℝ, 0 < ε → ε < 1 →
            ∃ c : ℝ, 0 < c ∧
            -- the law conditioned on N = M_L
            (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
              (trigonometric Δ).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
                (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c) ∧
            -- the full Gibbs law
            (trigonometric Δ).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
              (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) ε c := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := JointPaper.all_easyAxis hΔ hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots
  intro ε hε hε'
  exact corollary_1_2_easyAxis hΔ hJ B roots  (lim b) hν hu hd hε hε'

#print axioms fraction_easyAxis

theorem fraction_easyPlane (h0 : 0 < α) (hα : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
            ∀ ε : ℝ, 0 < ε → ε < 1 →
            ∃ c : ℝ, 0 < c ∧
            -- the law conditioned on N = M_L
            (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
              (hyperbolic α).FractionCovered (fun n => (B n).sector (Main.turn neg b) z (M n)) (e.conv J neg M) w
                (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c) ∧
            -- the full Gibbs law
            (hyperbolic α).FractionCovered (fun n => (B n).gibbs (Main.turn neg b) z) (e.conv J neg 0) w
              (fun j : {j // Main.Listed α j} => (entry α j).u) (fun j k => theta α j k) ε c := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane h0 hα hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  intro ε hε hε'
  exact corollary_1_2_easyPlane h0 hα hJ B roots pr (lim b) hν hu hd hε hε'

#print axioms fraction_easyPlane

theorem fraction_easyPlane_large (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
            ∀ ε : ℝ, 0 < ε → ε < 1 →
            ∃ c : ℝ, 0 < c ∧
            -- the law conditioned on N = M_L
            (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
              (hyperbolic α).FractionCovered (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c) ∧
            -- the full Gibbs law
            (hyperbolic α).FractionCovered (fun n => (B n).gibbs b z) (e.conv J true 0) w
              (fun j : {j // Main.Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) ε c := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane_large h1 h2 hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  intro ε hε hε'
  exact corollary_1_2_easyPlane_large h1 h2 hJ B roots pr (lim b) hν hu hd hε hε'

#print axioms fraction_easyPlane_large

theorem joint_strong_irrational_large (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
                  StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
                    (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  FixedWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane_large h1 h2 hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  exact theorem_6_irrational_large h1 h2 hi hs hJ B roots hν hu hd

#print axioms joint_strong_irrational_large

theorem joint_strong_rational_large (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : 1 - α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
                  StrongStrings (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j)
                    (fun n i j => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  ExpWith (hyperbolic α) P (e.conv J true 0) w (fun j : {j // Main.Listed (1-α) j} => lenR α j)
                    (fun j k => thetaR α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane_large h1 h2 hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  exact theorem_6_rational_large hps hp h1 h2 hs hJ B (pr p s hps hp) hν hu hd

#print axioms joint_strong_rational_large

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
