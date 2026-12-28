import Original56.EndLaw
import Original56.OrbitsRat
import Original56.DiffPath

/-!
The line measures for the finite chains with Δ = cos πα, 0 < α ≤ 1/2, from the Laplacian (13_matching.tex:1-107).

μ is a weak limit of the root measures (rL)⁻¹ Σ_k δ_{w_k} along almost every sequence of samples (`WeakLimits`),
μ_θ = `lineM (mC μ) θ` its restriction to the height θ, a = πα.  The densities are those of the solution of (4.22) at (b,z).

* `linejumps_plane`: (5.29) at all exits below the terminal pair, by the kink of the potential difference (l. 1-39).
* `lineends_plane`: α = p/s; besides, (5.30) at t_J and μ_{π-a} = 0, by the zero line of G (l. 41-67, 84-85).
* `strings_lap_irrational`, `strings_lap_rational`: these equations determine all lines, by the differences on the orbits
  (l. 69-102), and positivity leaves no other mass (l. 103-107), which is (1.6).

The weak limits satisfy (5.3) by Lemma 5.1 along the path from b = z = 0 (`rows_path`, `ends_path`); 0 < ν ≤ 1/2 as in the text.
`Ang.eq_of_lines`, which gives the last step, compares measures on a line through their characteristic functions; these measures
are already known to be equal, no line measure is computed from a transform.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Bridge Bridge.Steps
open Axis (Cyl VC mC)
open Smooth (mulS)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)

/-! ### One measure -/

section One
variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} [IsFiniteMeasure μ]

/-- (1.6) at an irrational angle from the equations of the lines: l. 89-107. -/
theorem target_of_jumps (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (h : Jumps α ⊤ ρ (mC μ))
    (hm : μ.real univ ≤ nuS α ⊤ ρ τ) : μ = (Plane.target α ⊤ ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  have hf := strS_fin hL C
  have hν : (strS α ρ τ).real univ = nuS α ⊤ ρ τ := by
    unfold strS
    rw [measureReal_def, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    exact target_real hL C
  rw [eq_of_lines (countable_phases α) (strS_phases α ρ τ) (fun θ _ => lines_irr hL C h θ) (hm.trans hν.ge)]
  unfold strS
  rw [Measure.map_map measurable_inl measurable_swap]
  rfl

/-- The heights of the strings lie on the grid π ℤ/s. -/
theorem vtx_grid (hJ : Complete α J) {θ : Circ} (h : θ ∈ Ang.vtx α) :
    ∃ n : ℤ, θ = ((π * n / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) := by
  obtain ⟨i, r, rfl⟩ := vtx_angle h
  obtain ⟨hc, p, hp, -⟩ := hJ.rational
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by
    have := period_pos hJ
    exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have hα := (eq_div_iff hs0).1 hp
  have hc' := (eq_div_iff hs0).1 hc
  obtain ⟨k, hk | hk⟩ := angle_orbit hJ i r
  · refine ⟨((row α J).u + (row α J).v : ℕ) - p + k * (2 * p), ?_⟩
    rw [hk]
    congr 1
    rw [eq_div_iff hs0]
    push_cast at hα ⊢
    linear_combination (-π + 2 * π * k) * hα
  · refine ⟨((row α J).u + (row α J).v : ℕ) + 1 + p + k * (2 * p), ?_⟩
    rw [hk]
    congr 1
    rw [eq_div_iff hs0]
    push_cast at hα hc' ⊢
    linear_combination (π + 2 * π * k) * hα + π * hc'

/-- (1.6) at a rational angle from the equations of the lines: l. 79-87, 102-107. -/
theorem target_of_ends (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) (h : Jumps α J ρ (mC μ))
    (e : LineEnds α J ρ τ (mC μ)) (hm : μ.real univ ≤ nuS α J ρ τ) :
    μ = (Plane.target α J ρ τ).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  have hf := strJ_fin hJ C
  have hν : (strJ α J ρ τ).real univ = nuS α J ρ τ := by
    unfold strJ
    rw [measureReal_def, Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ]
    exact targetJ_real hJ C
  have h1 : ∀ θ ∈ Ang.vtx α, lineM (mC μ) θ = lineM (strJ α J ρ τ) θ := fun θ hθ => by
    obtain ⟨n, rfl⟩ := vtx_grid hJ hθ
    exact lines_rat hJ C h e n
  rw [eq_of_lines (vtx_countable α) (strJ_vtx α J ρ τ) h1 (hm.trans hν.ge)]
  unfold strJ
  rw [Measure.map_map measurable_inl measurable_swap]
  rfl
end One

/-! ### The chains -/

section Chain
variable {n : ℕ → ℕ} {V : ∀ L, Frame L (n L)} {f : Inversion.Reorder.Fusion.Ends.Values n} {q : ∀ L, Coeff L (n L)}
  {per : Bool} {α a g b z ν : ℝ} [∀ L, Nonempty (Sector L (n L))]
  {r : ∀ L (_ : Sector L (n L)), Fin ((ends per a g).r * n L) → ℂ ⊕ Bool}
  (hF : ∀ L, Fixed per L (n L) (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (h0 : 0 < α) (h1 : α ≤ 1/2) (hm : ∀ L, n L ≤ L) (hν : 0 < ν)
  (hn : Tendsto (fun L => (n L:ℝ)/L) atTop (𝓝 ν)) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hF hr h0 h1 hm hν hn hz

/-- **(5.29) for the finite chains from the Laplacian** (13_matching.tex:1-39): every weak limit μ of the root measures satisfies
μ_{t_r-a} = μ_{t_r+a} + ρ_r dx at the exits t_r of all rows with a successor, μ_{-θ} = μ_θ, and μ_{ϑ-a} = μ_{ϑ+a} where the
comparison in (5.28) is unchanged. -/
theorem linejumps_plane (hν' : ν ≤ 1/2) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      Jumps α (len α) (rhoE (len α) α b z) (mC μ) :=
  rows_path hF hr h0 h1 hm hν hν' hn hz fun _ _ hμ _ hD => jumps_of_rows h0 h1 b z hμ hD

/-- **(1.6) for the finite chains at an irrational angle from the Laplacian** (13_matching.tex:1-39, 69-77, 93-107): every weak
limit μ of the root measures has at every height θ the restriction Σ_{θ_{j,k}=θ} ρ_j dx, and is the measure of the strings. -/
theorem strings_lap_irrational (hν' : ν ≤ 1/2) (hi : Irrational α) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      (∀ θ : Circ, lineM (mC μ) θ = lineM (strS α (rhoE ⊤ α b z) (tauE ⊤ α b z)) θ) ∧
      μ = (Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  rows_path hF hr h0 h1 hm hν hν' hn hz fun μ _ hμ hm' hD => by
    have hN := (len_eq_top_iff h0 h1).2 hi
    have hL := inf_of_irrational h0 h1 hi
    have h2 := Bridge.Steps.mass_plane h0 h1 hν hν' hz
    have h3 := jumps_of_rows h0 h1 b z hμ hD
    simp only [hN] at h2 h3
    exact ⟨lines_irr hL (eqComp hL b z) h3, target_of_jumps hL (eqComp hL b z) h3 (hm'.trans h2.symm).le⟩
end Chain

section Rational
variable {n : ℕ → ℕ} {V : ∀ L, Frame L (n L)} {f : Inversion.Reorder.Fusion.Ends.Values n} {q : ∀ L, Coeff L (n L)}
  {per : Bool} {α a g b z ν : ℝ} {p s J : ℕ} [∀ L, Nonempty (Sector L (n L))]
  {r : ∀ L (_ : Sector L (n L)), Fin ((ends per a g).r * n L) → ℂ ⊕ Bool}
  (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
  (hF : ∀ L, Prescribed per L (n L) p s (π*α) a g (V L) (f L) (q L))
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
  (hm : ∀ L, n L ≤ L) (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun L => (n L:ℝ)/L) atTop (𝓝 ν))
  (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
include hps hα h0 h1 hJ hF hr hm hν hν' hn hz

/-- A property of all weak limits of the root measures at a rational angle from the mass, (5.29) and (5.30). -/
theorem weak_ends {S : Measure Cyl → Prop}
    (hS : ∀ (μ : Measure Cyl) [IsFiniteMeasure μ], μ.real univ = ν → Jumps α J (rhoE J α b z) (mC μ) →
      LineEnds α J (rhoE J α b z) (tauE J α b z) (mC μ) → S μ) :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) S := by
  have hL := hJ.isLen
  have hN := hL.eq_len
  have hI : ∀ j : ℕ, 1 ≤ j → j ≤ J → DataRow α b z j (JD α (Ang.hE J α b z) j) := fun j h2 h3 => by
    have h4 := data_plane h0 h1 b z j h2 (by rw [← hN]; exact_mod_cast h3)
    rwa [← hN] at h4
  have hI' : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (JD α (Ang.hE J α b z) j) := fun j h2 h3 =>
    hI j h2 (by exact_mod_cast h3)
  refine ends_path hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun N ω μ _ hw hμ hm' hD h5 => ?_
  have hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DRow α (Ang.hE J α b z) μ j := fun j h2 h3 =>
    dRow hL (eq_reg hL b z) (eq_prim_J hL b z) hD h2 h3
  have hj : Jumps α J (rhoE J α b z) (mC μ) := by
    have h6 := jumps_of_rows h0 h1 b z hμ (by rw [← hN]; exact hR)
    rwa [← hN] at h6
  obtain ⟨c, hc⟩ := Ang.terminal_pot hJ b z (fun j h2 h3 => (hI' j h2 h3).harm) (fun j h2 h3 => (hI' j h2 h3).zero)
    (fun j h2 h3 => (hI' j h2 h3).normal) (N := fun k => (ends per a g).r * N k) (fun k => r (N k) (ω k)) hw hμ h5 hD
  obtain ⟨c', hc'⟩ := Ang.edge_pot hJ b z (fun j h2 h3 => (hI' j h2 h3).harm) (fun j h2 h3 => (hI' j h2 h3).zero)
    (fun j h2 h3 => (hI' j h2 h3).normal) (N := fun k => (ends per a g).r * N k) (fun k => r (N k) (ω k)) hw hμ h5
  obtain ⟨e1, e2, -⟩ := terminal_lap hJ b z hc
  have e3 := (pi_lap hJ b z (hI J hJ.one_le le_rfl) hc' 0 (by
    rw [abs_zero]; exact mul_pos Real.pi_pos (hL.c_pos hJ.one_le le_rfl))).1
  rw [add_zero] at e3
  exact hS μ hm' hj ⟨e1, e2, e3⟩

/-- **(5.29) and (5.30) for the finite chains at a rational angle from the Laplacian** (13_matching.tex:1-67, 84-85): every weak
limit μ of the root measures satisfies the equations of `linejumps_plane` in the rows r < J, μ_{t_J-a} = ρ₊ dx,
μ_{t_J+a} = ρ₋ dx, and μ_{π-a} = 0. -/
theorem lineends_plane :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      Jumps α J (rhoE J α b z) (mC μ) ∧ LineEnds α J (rhoE J α b z) (tauE J α b z) (mC μ) :=
  weak_ends hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun _ _ _ hj he => ⟨hj, he⟩

/-- **(1.6) for the finite chains at a rational angle from the Laplacian** (13_matching.tex:1-87, 102-107): every weak limit μ of
the root measures has at every height πk/s, s = u_J + v_J, the restriction of the string measure, and is the measure of the
strings with the two terminal densities ρ₊ and ρ₋. -/
theorem strings_lap_rational :
    WeakLimits (gibbs per (π*α) a g V b) (fun L i => rootM ((ends per a g).r * L) (cylP ∘ r L i)) fun μ =>
      (∀ k : ℤ, lineM (mC μ) ((π * k / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ) =
        lineM (strJ α J (rhoE J α b z) (tauE J α b z)) ((π * k / ((row α J).u + (row α J).v : ℕ) : ℝ) : Circ)) ∧
      μ = (Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) :=
  weak_ends hps hα h0 h1 hJ hF hr hm hν hν' hn hz fun μ _ hm' hj he => by
    have h2 := Bridge.Steps.mass_plane h0 h1 hν hν' hz
    rw [← hJ.isLen.eq_len] at h2
    have C := eqComp hJ.isLen b z
    exact ⟨lines_rat hJ C hj he, target_of_ends hJ C hj he (hm'.trans h2.symm).le⟩
end Rational

#print axioms linejumps_plane
#print axioms lineends_plane
#print axioms strings_lap_irrational
#print axioms strings_lap_rational

end XXZ.AnnalsGibbs.TBA.Original
end
