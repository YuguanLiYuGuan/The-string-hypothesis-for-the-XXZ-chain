import Bridge.FieldZ
import Bridge.ThmAiii

/-! Annals A. The thermodynamic family is an output. The same densities,
physical partition functions and basis serve all three clauses. Rooted
bases exist and the conclusions apply to each prescribed choice.
Conclusions adapted from TBA.Bridge.FieldZ and ThmAiii (Claude snapshot
8319113a). The join uses uniqueness of each real partition-function limit. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix
namespace XXZ.AnnalsGibbs.TBA.Bridge.JointPaper
open Main Lines LinesAxis
variable {α : ℝ}
set_option maxHeartbeats 1500000

theorem all_isotropic {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
    (∀ n, RootsZ 0 rational (B n) (w n))) ∧
    ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
          ∧ (∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg 1) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (pressureP sLin aLin 1 b (l z b)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (turn neg 1) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit),
                        (∀ n, RootsZ 0 rational (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
            (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
                          -- the law conditioned on N = M_L
                          (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                            rational.RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
                            ∃ S, rational.StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
                          -- the full Gibbs law
                          rational.RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
                          ∃ S, rational.StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S) ∧
            (∀ l' T', Class44 z l' ∧ Eq42 sLin 1 b l' → BddRows T' ∧ Eq43 sLin l' T' →
              ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
            -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4πΣ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
            (∃ S en : ℝ, YYSums aLin 1 (T z b) ρ S en ν ∧
              HasDerivAt (fun b => pressureP sLin aLin 1 b (l z b)) (-en) b ∧
              pressureP sLin aLin 1 b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
              ChainLimits B (turn neg b) z ν (pressureP sLin aLin 1 b (l z b)) (turn neg en)) ∧
            -- the Yang–Yang principle
            Competes sLin (hole (l z b) (T z b)) (T z b) ∧
            ∀ H' T', Competes sLin H' T' → ∃ S' e' ν' : ℝ, YYSums aLin 1 T' (fun j x => T' j x - H' j x) S' e' ν' ∧
              S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP sLin aLin 1 b (l z b) ∧
              (S' - b * e' + z * (ν' - 1 / 2) = pressureP sLin aLin 1 b (l z b) ↔
                ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) := by
  have base := LinesAxis.exists_roots_isotropic hJ h neg e
  refine ⟨base,?_⟩
  obtain ⟨l₀,T₀,u,v,_⟩ := Main.lemma_4_1_isotropic 0
  obtain ⟨l,T,hl,hT,-,-⟩ := Main.family_line (z:=0) (b:=0) (l₀:=l₀ 0) (T₀:=T₀ 0) ⟨(u 0).1,(u 0).2.1⟩ ⟨(v 0).1,(v 0).2.1⟩
  have hlim := hP_isotropic hJ (h:=h) hl neg e
  refine ⟨l,T,hl,hT,hlim,?_⟩
  intro b ν hν hν'
  obtain ⟨p,hp,hw⟩ := FieldZ.theorem_A_isotropic hJ h neg e b
  have he : p = fun z => pressureP sLin aLin 1 b (l z b) :=
    funext fun z => tendsto_nhds_unique (hp z) (hlim b z)
  rw [he] at hw
  refine ⟨(hw ν hν hν').1,?_⟩
  intro z hz hd B w roots
  have hs := (((hw ν hν hν').2 z hd).2 (l z b) (T z b) (hl z b) (hT z b)).2
  exact ⟨hs B w roots _ (fun _ _ => rfl), (theorem_A_iii_isotropic hJ hl hT B b hν hν').2 z hz hd _ (fun _ _ => rfl)⟩

#print axioms all_isotropic

theorem all_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n))) ∧
    ∃ l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ,
      (∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
          ∧ (∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg Δ) e (turn neg b) z n) / (n+2 : ℕ)) atTop (𝓝 (pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (turn neg Δ) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, RootsZ Complex.I (trigonometric Δ) (B n) (w n)) →
            let ρ : ℕ → AddCircle (2 * π) → ℝ := fun j x => T z b j x / (1 + Real.exp (l z b j x))
            (HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
                          -- the law conditioned on N = M_L
                          (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                            (trigonometric Δ).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
                            ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
                          -- the full Gibbs law
                          (trigonometric Δ).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            ((trigonometric Δ).target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
                          ∃ S, (trigonometric Δ).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S) ∧
            (∀ l' T', Class44 z l' ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l' → BddRows T' ∧ Eq43 (sCir (Real.arcosh Δ)) l' T' →
              ∀ j, 1 ≤ j → l' j = l z b j ∧ T' j = T z b j) ∧
            -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sinh (Real.arcosh Δ) Σ_j ∫a_jρ_j, ν = Σ_j j∫ρ_j
            (∃ S en : ℝ, YYSums (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) (T z b) ρ S en ν ∧
              HasDerivAt (fun b => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (-en) b ∧
              pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) = S - b * en + z * (ν - 1 / 2) ∧
              ChainLimits B (turn neg b) z ν (pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b)) (turn neg en)) ∧
            -- the Yang–Yang principle
            Competes (sCir (Real.arcosh Δ)) (hole (l z b) (T z b)) (T z b) ∧
            ∀ H' T', Competes (sCir (Real.arcosh Δ)) H' T' →
              ∃ S' e' ν' : ℝ, YYSums (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) T' (fun j x => T' j x - H' j x) S' e' ν' ∧
              S' - b * e' + z * (ν' - 1 / 2) ≤ pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) ∧
              (S' - b * e' + z * (ν' - 1 / 2) = pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) ↔
                ∀ j, 1 ≤ j → H' j =ᵐ[volume] hole (l z b) (T z b) j ∧ T' j =ᵐ[volume] T z b j) := by
  have base := LinesAxis.exists_roots_easyAxis hΔ hJ h neg e
  refine ⟨base,?_⟩
  obtain ⟨l₀,T₀,u,v,_⟩ := Main.lemma_4_1_easyAxis hΔ rfl 0
  obtain ⟨l,T,hl,hT,-,-⟩ := Main.family_circle hΔ rfl (z:=0) (b:=0) (l₀:=l₀ 0) (T₀:=T₀ 0) ⟨(u 0).1,(u 0).2.1⟩ ⟨(v 0).1,(v 0).2.1⟩
  have hlim := hP_easyAxis hJ (h:=h) hΔ rfl hl neg e
  refine ⟨l,T,hl,hT,hlim,?_⟩
  intro b ν hν hν'
  obtain ⟨p,hp,hw⟩ := FieldZ.theorem_A_easyAxis hΔ hJ h neg e b
  have he : p = fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b) :=
    funext fun z => tendsto_nhds_unique (hp z) (hlim b z)
  rw [he] at hw
  refine ⟨(hw ν hν hν').1,?_⟩
  intro z hz hd B w roots
  have hs := (((hw ν hν hν').2 z hd).2 (l z b) (T z b) (hl z b) (hT z b)).2
  exact ⟨hs B w roots _ (fun _ _ => rfl), (theorem_A_iii_easyAxis hJ hΔ rfl hl hT B b hν hν').2 z hz hd _ (fun _ _ => rfl)⟩

#print axioms all_easyAxis

theorem all_easyPlane (h0 : 0 < α) (hα : α ≤ 1/2) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (neg : Bool) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (B n) (w n)) ∧ (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil α b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (turn neg (Real.cos (π * α))) e (turn neg b) z n) / (n+2 : ℕ)) atTop
              (𝓝 (pressP α b z (l b z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (turn neg (Real.cos (π * α))) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (B n) (w n)) → (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n, PresetRoots q s (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := rhoP α z (l b z) (T b z)
            (HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, ρ j x) ν ∧
                          -- the law conditioned on N = M_L
                          (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                            (hyperbolic α).RootsConverge (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
                                fun j => ρ j) ∧
                            ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector (turn neg b) z (M n)) (e.conv J neg M) w
                              (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => ρ j) S) ∧
                          -- the full Gibbs law
                          (hyperbolic α).RootsConverge (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
                              fun j => ρ j) ∧
                          ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs (turn neg b) z) (e.conv J neg 0) w
                            (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k) (fun j => ρ j) S) ∧
            (∀ l' T' H', Equil α b z l' T' H' → ∀ j, 1 ≤ j → Reached α j → l' j = l b z j ∧ T' j = T b z j ∧ H' j = H b z j) ∧
            -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = 4π sin(πα) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
            (∃ S en : ℝ, YYSumsP α (T b z) ρ S en ν ∧
              HasDerivAt (fun b => pressP α b z (l b z)) (-en) b ∧
              pressP α b z (l b z) = S - b * en + z * (ν - 1 / 2) ∧
              ChainLimits B (turn neg b) z ν (pressP α b z (l b z)) (turn neg en)) ∧
            -- the Yang–Yang principle
            CompetesP α (T b z) ρ ∧
            ∀ T' ρ', CompetesP α T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP α T' ρ' S' e' ν' ∧
              S' - b * e' + z * (ν' - 1 / 2) ≤ pressP α b z (l b z) ∧
              (S' - b * e' + z * (ν' - 1 / 2) = pressP α b z (l b z) ↔
                ∀ j, Listed α j → totP α T' j =ᵐ[volume] totP α (T b z) j ∧ ρ' j =ᵐ[volume] ρ j) := by
  have base := FieldZ.exists_basis h0 (by linarith) hJ h neg e
  refine ⟨base,?_⟩
  obtain ⟨l,T,H,hS,-,-,-⟩ := FieldZ.family h0 hα (Main.equil_lib h0 hα 0 0)
  have hlim := hP_easyPlane hJ (h:=h) h0 hα hS neg e
  refine ⟨l,T,H,hS,hlim,?_⟩
  intro b ν hν hν'
  obtain ⟨p,hp,hw⟩ := FieldZ.theorem_A h0 hα hJ h neg e b
  have he : p = fun z => pressP α b z (l b z) :=
    funext fun z => tendsto_nhds_unique (hp z) (hlim b z)
  rw [he] at hw
  refine ⟨(hw ν hν hν').1,?_⟩
  intro z hz hd B w roots pr
  have hs := (((hw ν hν hν').2 z hd).2 (l b z) (T b z) (H b z) (hS b z)).2
  exact ⟨hs B w roots pr, (theorem_A_iii_easyPlane hJ h0 hα hS B b hν hν').2 z hz hd _ rfl⟩

#print axioms all_easyPlane

theorem all_easyPlane_large (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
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
            let ρ : ℕ → ℝ → ℝ := rhoP (1-α) z (l (-b) z) (T (-b) z)
            (HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
                          -- the law conditioned on N = M_L
                          (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                            (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                              ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                                fun j => ρ j) ∧
                            ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                              (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => ρ j) S) ∧
                          -- the full Gibbs law
                          (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
                            ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                              fun j => ρ j) ∧
                          ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
                            (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => ρ j) S) ∧
            (∀ l' T' H', Equil (1-α) (-b) z l' T' H' →
              ∀ j, 1 ≤ j → Reached (1-α) j → l' j = l (-b) z j ∧ T' j = T (-b) z j ∧ H' j = H (-b) z j) ∧
            HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
            -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
            (∃ S en : ℝ, YYSumsP (1-α) (T (-b) z) ρ S (-en) ν ∧
              HasDerivAt (fun b => pressP (1-α) (-b) z (l (-b) z)) (-en) b ∧
              pressP (1-α) (-b) z (l (-b) z) = S - b * en + z * (ν - 1 / 2) ∧
              ChainLimits B b z ν (pressP (1-α) (-b) z (l (-b) z)) en) ∧
            -- the Yang–Yang principle
            CompetesP (1-α) (T (-b) z) ρ ∧
            ∀ T' ρ', CompetesP (1-α) T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP (1-α) T' ρ' S' (-e') ν' ∧
              S' - b * e' + z * (ν' - 1 / 2) ≤ pressP (1-α) (-b) z (l (-b) z) ∧
              (S' - b * e' + z * (ν' - 1 / 2) = pressP (1-α) (-b) z (l (-b) z) ↔
                ∀ j, Listed (1-α) j → totP (1-α) T' j =ᵐ[volume] totP (1-α) (T (-b) z) j ∧ ρ' j =ᵐ[volume] ρ j) := by
  have base := FieldZ.exists_basis_large (by linarith) h2 hJ h e
  refine ⟨base,?_⟩
  have ha : 0 < 1-α := by linarith
  have hb : 1-α ≤ 1/2 := by linarith
  obtain ⟨l,T,H,hS,-,-,-⟩ := FieldZ.family ha hb (Main.equil_lib ha hb 0 0)
  have hlim := hP_large hJ (h:=h) h1 h2 rfl hS e
  refine ⟨l,T,H,hS,hlim,?_⟩
  intro b ν hν hν'
  obtain ⟨p,hp,hw⟩ := FieldZ.theorem_A_large h1 h2 hJ h e b
  have he : p = fun z => pressP (1-α) (-b) z (l (-b) z) :=
    funext fun z => tendsto_nhds_unique (hp z) (hlim b z)
  rw [he] at hw
  refine ⟨(hw ν hν hν').1,?_⟩
  intro z hz hd B w roots pr
  have hs := (((hw ν hν hν').2 z hd).2 (l (-b) z) (T (-b) z) (H (-b) z) (hS (-b) z)).2
  exact ⟨hs B w roots pr, (theorem_A_iii_easyPlane_large hJ h1 h2 rfl hS B b hν hν').2 z hz hd _ rfl⟩

#print axioms all_easyPlane_large

end XXZ.AnnalsGibbs.TBA.Bridge.JointPaper
end
