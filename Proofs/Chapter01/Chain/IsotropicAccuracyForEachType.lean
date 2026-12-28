import ReadDet
import Join55.Strong
import Join55.Fraction

/-!
Theorem A(ii) and Theorem 6.1, with the field, equilibrium functions,
prescribed roots and laws of the six S8 joint statements. Each statement
strengthens the corresponding `joint_strong_*` from Join55.Strong or
Join55.Fraction. In particular the exponents still precede P and h.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Lim Axis Seg Asg Plane
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open scoped LogQuad
set_option maxHeartbeats 1700000
variable {α : ℝ}

theorem joint_deterministic_isotropic {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j, 1 ≤ j → HasDensity rational P (e.conv J neg 0)
                (fun n i => posAxis rational (e.conv J neg fun _ => (B n).M i) (n+2) (rational.Q (w n i)) j) (T z b j) := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := joint_strong_isotropic hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
  let ρ₀ : ℕ → ℝ → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
  have hρ : ∀ j x, ρ₀ j x = T z b j x / (1 + Real.exp (l z b j x)) := fun _ _ => rfl
  have hmass := ((Main.field_isotropic hl hT b hν hu).2 z hn hd).1
  simp only [Main.sub_hole hρ] at hmass
  have hconc := (Main.gibbs_limits lim B ((Main.prop_4_3_isotropic hl hT hn b).2.2.1) hd).1
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic
    (Regime.inner_line rfl rfl rfl _ (Main.dens_isotropic (hl z b) (hT z b) hρ)
      (Main.even_isotropic (hl z b) (hT z b) hρ) (Main.sum_from_one hmass))
    (rootNumber_laws B neg hν hu hconc hP)
  exact ⟨U, hU, keepFixedWith rate heq, fun j hj => keepOccupied (occupied j hj) heq⟩

#print axioms joint_deterministic_isotropic

theorem joint_deterministic_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j x) ∧
              ∀ j, 1 ≤ j → HasDensity (trigonometric Δ) P (e.conv J neg 0)
                (fun n i => posAxis (trigonometric Δ) (e.conv J neg fun _ => (B n).M i) (n+2) ((trigonometric Δ).Q (w n i)) j)
                fun x => T z b j x := by
  obtain ⟨existsB,l,T,hl,hT,lim,law⟩ := joint_strong_easyAxis hΔ hJ h neg e
  refine ⟨existsB,l,T,hl,hT,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
  let ρ₀ : ℕ → AddCircle (2 * π) → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
  have hρ : ∀ j x, ρ₀ j x = T z b j x / (1 + Real.exp (l z b j x)) := fun _ _ => rfl
  have hmass := ((Main.field_easyAxis hΔ rfl hl hT b hν hu).2 z hn hd).1
  simp only [Main.sub_hole hρ] at hmass
  have hconc := (Main.gibbs_limits lim B ((Main.prop_4_3_easyAxis hΔ rfl hl hT hn b).2.2.1) hd).1
  have he := Main.even_easyAxis hΔ rfl (hl z b) (hT z b) hρ
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic
    (Regime.inner_circ _ (Main.dens_easyAxis hΔ (hl z b) (hT z b) hρ).1
      (fun j hj => (he j hj).1) (fun j hj => (he j hj).2) (Main.sum_from_one hmass))
    (rootNumber_laws B neg hν hu hconc hP)
  exact ⟨U, hU, keepFixedWith rate heq, fun j hj => keepOccupied (occupied j hj) heq⟩

#print axioms joint_deterministic_easyAxis

theorem joint_deterministic_irrational (h0 : 0 < α) (hα : α ≤ 1/2) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_strong_irrational h0 hα hi hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
  have hconc := (Main.gibbs_limits lim B ((Main.proposition_4_6 h0 hα hs b fun _ => hn).2.2.1) hd).1
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic
    (Regime.inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _
      (Main.dens_list h0 hα (hs b z)).1 (fun j _ => Main.even_easyPlane h0 hα (hs b z) j)
      (Main.mass_easyPlane h0 hα hs hn hd))
    (rootNumber_laws B neg hν hu hconc hP)
  exact ⟨U, hU, keepFixedWith rate heq, fun j => keepOccupied (occupied j) heq⟩

#print axioms joint_deterministic_irrational

theorem joint_deterministic_rational (h0 : 0 < α) (hα : α ≤ 1/2) {p s : ℕ} (hps : p.Coprime s) (hp : α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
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
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J neg 0) (occupiedBy S j) (ρ j)) ∧
              ∀ j : {j // Main.Listed α j}, HasDensity (hyperbolic α) P (e.conv J neg 0)
                (fun n i => posPlane α (e.conv J neg fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP α (T b z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_strong_rational h0 hα hps hp hJ h neg e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
  have hconc := (Main.gibbs_limits lim B ((Main.proposition_4_6 h0 hα hs b fun _ => hn).2.2.1) hd).1
  obtain ⟨U, hU, heq⟩ := hstrong.deterministic
    (Regime.inner_line (by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp) rfl rfl _
      (Main.dens_list h0 hα (hs b z)).1 (fun j _ => Main.even_easyPlane h0 hα (hs b z) j)
      (Main.mass_easyPlane h0 hα hs hn hd))
    (rootNumber_laws B neg hν hu hconc hP)
  exact ⟨U, hU, keepExpWith rate heq, fun j => keepOccupied (occupied j) heq⟩

#print axioms joint_deterministic_rational

theorem joint_deterministic_irrational_large (h1 : 1/2 < α) (h2 : α < 1) (hi : Irrational α) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_strong_irrational_large h1 h2 hi hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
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
  exact ⟨U, hU, keepFixedWith rate heq, fun j => keepOccupied (occupied j) heq⟩

#print axioms joint_deterministic_irrational_large

theorem joint_deterministic_rational_large (h1 : 1/2 < α) (h2 : α < 1) {p s : ℕ} (hps : p.Coprime s) (hp : 1 - α = p / s) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
                  ∀ j, HasDensity (hyperbolic α) P (e.conv J true 0) (occupiedBy S j) (rhoP (1-α) z (l (-b) z) (T (-b) z) j)) ∧
              ∀ j : {j // Main.Listed (1-α) j}, HasDensity (hyperbolic α) P (e.conv J true 0)
                (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2) ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j)
                (totP (1-α) (T (-b) z) j) := by
  obtain ⟨existsB,l,T,H,hs,lim,law⟩ := joint_strong_rational_large h1 h2 hps hp hJ h e
  refine ⟨existsB,l,T,H,hs,lim,?_⟩
  intro b ν hν hu
  obtain ⟨hz, hz'⟩ := law b ν hν hu
  refine ⟨hz, ?_⟩
  intro z hn hd B w roots pr
  obtain ⟨c, hc, laws⟩ := hz' z hn hd B w roots pr
  refine ⟨c, hc, ?_⟩
  intro P hP
  obtain ⟨chooseS, available⟩ := laws P hP
  refine ⟨?_, available⟩
  intro g hg hsub
  obtain ⟨S, hstrong, rate, occupied⟩ := chooseS g hg hsub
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
  exact ⟨U, hU, keepExpWith rate heq, fun j => keepOccupied (occupied j) heq⟩

#print axioms joint_deterministic_rational_large

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
