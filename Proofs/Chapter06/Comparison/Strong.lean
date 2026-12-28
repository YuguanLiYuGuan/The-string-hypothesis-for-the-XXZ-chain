import Join55.TheoremA
import Bridge.SixChainAll
import AnnalsGibbs.ClaudeTBAMainG

/-! §6.1 and §6.2 with the equilibrium family and the unique field derived
from the same finite chains as Theorem A. Statements based on ClaudeTBA
5536d42c. The sign change of b is built into Laws. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Axis Seg Asg Plane
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open scoped LogQuad
set_option maxHeartbeats 1700000
variable {α : ℝ}

/-- This includes both types in the shared terminal row. -/
theorem same_densities (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ}
    {l T H u R G : ℕ → ℝ → ℝ} (e : Equil α b z l T H) (e' : Equil α b z u R G)
    {j : ℕ} (hj : Main.Listed α j) :
    totP α T j = totP α R j ∧ rhoP α z l T j = rhoP α z u R j :=
  ⟨(totP_lib h0 h e hj).trans (totP_lib h0 h e' hj).symm,
    (rhoP_lib h0 h e hj).trans (rhoP_lib h0 h e' hj).symm⟩

#print axioms same_densities

theorem joint_strong_isotropic {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  StrongStrings rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ
                    (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i))) h S ∧
                  FixedWith rational P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) c S ∧
                  ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
                (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T z b j) := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := JointPaper.all_isotropic hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots
  exact theorem_6_isotropic hl hT hJ B roots hν hu hd (fun _ _ => rfl)

#print axioms joint_strong_isotropic

theorem joint_strong_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  StrongStrings (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ)
                    (fun j x => ρ j x)
                    (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i))) h S ∧
                  FixedWith (trigonometric Δ) P (e.conv J neg 0) w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) c S ∧
                  ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j x) ∧
              ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0)
                (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
                fun x => T z b j x := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := JointPaper.all_easyAxis hΔ hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots
  exact theorem_6_easyAxis hΔ hl hT hJ B roots hν hu hd (fun _ _ => rfl)

#print axioms joint_strong_easyAxis

theorem joint_strong_irrational (h0 : 0 < α) (hα : α ≤ 1/2) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) (fun j => ρ j)
                    (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  FixedWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane h0 hα hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  exact theorem_6_irrational h0 hα hi hs hJ B roots hν hu hd

#print axioms joint_strong_irrational

theorem joint_strong_rational (h0 : 0 < α) (hα : α ≤ 1/2) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  StrongStrings (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) (fun j => ρ j)
                    (fun n i j => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i))
                      (e.r * (B n).minority i) j) h S ∧
                  ExpWith (hyperbolic α) P (e.conv J neg 0) w (fun j : {j // Main.Listed α j} => (entry α j).u)
                    (fun j k => theta α j k) c S ∧
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := JointPaper.all_easyPlane h0 hα hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  refine ⟨(law b ν hν hu).1,?_⟩
  intro z _ hd B w roots pr
  exact theorem_6_rational hps hp h0 hα hs hJ B (pr p s hps hp) hν hu hd

#print axioms joint_strong_rational

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
