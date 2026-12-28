import Original56.EdgeRat
import Original56.DiffPlaneB
import Bridge.StepsAngleLine
import Bridge.AxisSplitThm
import Bridge.ThmA
import Bridge.SixChainGood

/-!
13b_precision.tex:104-119 for every measure with the rows (5.3) at (b,z), Δ = cos πα with 0 < α ≤ 1/2, b real and z ≤ 0.

* `rows_diff`, `diff_unique`: the rows (5.3) determine V(x+i(s-a)) - V(x+i(s+a)) for almost every (x,s), hence all differences
  𝓛_k - 𝓛_l of the edges of a vertical line (13b_precision.tex:93-96).
* `margin_rows`: 𝓛_l ≤ 𝓛_k - γ near every point, k the strongest interior edge of a strict segment (13b_precision.tex:103-113).
* `period_rows`: the same for the closest edge of a rational rotation and its period (13b_precision.tex:117-119).

A chain with the density 0 < ν ≤ 1/2 that belongs to (b,z) has a weak limit μ' of its root measures with the rows at (b,z);
`margin_plane` and `margin_period` hold for μ', and `diff_unique` moves the inequalities to μ.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang
open Axis (Cyl VC)
variable {α : ℝ} {Λ : ℕ∞} {J : ℕ}

/-! ### The rows determine the differences -/

theorem ae_flip {P : ℝ × ℝ → Prop} (h : ∀ᵐ p, P p) : ∀ᵐ p : ℝ × ℝ, P (p.1, -p.2) :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).quasiMeasurePreserving.ae h

theorem ae_height_ne (c : ℝ) : ∀ᵐ p : ℝ × ℝ, p.2 ≠ c := by
  rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume c)

/-- The difference of the potential at the offsets s ∓ a, 0 < s < π. -/
theorem rows_diff_pos (hL : IsLen α Λ) {H : ℕ → ℝ → ℝ} {μ μ' : Measure Cyl} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r) (h' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ' r) :
    ∀ᵐ p : ℝ × ℝ, 0 < p.2 → p.2 < π →
      VP μ (p.2 - π*α) p.1 - VP μ (p.2 + π*α) p.1 = VP μ' (p.2 - π*α) p.1 - VP μ' (p.2 + π*α) p.1 := by
  have hπ := Real.pi_pos
  have last : ∀ᵐ p : ℝ × ℝ, ∀ J : ℕ, Λ = J → |p.2| < π * (row α J).c →
      VP μ (p.2 - π*α) p.1 - VP μ (p.2 + π*α) p.1 = VP μ' (p.2 - π*α) p.1 - VP μ' (p.2 + π*α) p.1 := by
    refine ae_all_iff.2 fun J => ?_
    by_cases hJ : Λ = J
    · obtain ⟨j1, j2⟩ := hL.last J hJ
      filter_upwards [(h J j1 hJ.ge).eD, (h' J j1 hJ.ge).eD] with p e1 e2 _ hp
      have e := (e1 hp).trans (e2 hp).symm
      rw [j2, mul_zero, sub_zero, add_zero] at e
      exact Complex.ofReal_injective e
    · exact Eventually.of_forall fun p e => absurd e hJ
  have ne : ∀ᵐ p : ℝ × ℝ, ∀ r : ℕ, p.2 ≠ π * (row α r).A := ae_all_iff.2 fun r => ae_height_ne _
  filter_upwards [off_eq hL h, off_eq hL h', last, ne] with p o o' hl hne h0 h1
  by_cases hcl : ∃ J : ℕ, Λ = J ∧ p.2 < π * (row α J).c
  · obtain ⟨J, hJ, h2⟩ := hcl
    exact hl J hJ (by rwa [abs_of_pos h0])
  · obtain ⟨r, r1, r2, r3, r4⟩ : ∃ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ ∧ π * (row α r).A ≤ p.2 ∧
        p.2 < π * ((row α r).A + (row α r).c) := by
      rcases eq_or_ne Λ ⊤ with rfl | hΛ
      · obtain ⟨r, hr⟩ := exists_A_lt hL (show 0 < p.2 / π by positivity)
        rw [lt_div_iff₀ hπ] at hr
        exact row_cover r le_top (by linarith) h1
      · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 hΛ
        obtain ⟨j1, j2⟩ := hL.last J hJ.symm
        have j3 := (row_data hL j1 hJ.le).2.2.1
        rw [j2, add_zero] at j3
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' j1
        refine row_cover k hJ.le ?_ h1
        rw [j3]
        exact not_lt.1 fun h5 => hcl ⟨k+1, hJ.symm, h5⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' r1
    have r3' := lt_of_le_of_ne r3 (hne (k+1)).symm
    exact Complex.ofReal_injective ((o k r2 r3' r4).trans (o' k r2 r3' r4).symm)

/-- The rows (5.3) determine V(x+i(π+s-a)) - V(x+i(π+s+a)) for almost every (x,s). -/
theorem rows_diff (hL : IsLen α Λ) {H : ℕ → ℝ → ℝ} {μ μ' : Measure Cyl} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hμ : μ.map reflCyl = μ) (hμ' : μ'.map reflCyl = μ') (h : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r)
    (h' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ' r) : ∀ᵐ p : ℝ × ℝ,
      VP μ (p.2 - π*α) p.1 - VP μ (p.2 + π*α) p.1 = VP μ' (p.2 - π*α) p.1 - VP μ' (p.2 + π*α) p.1 := by
  have hπ := Real.pi_pos
  have h1 := rows_diff_pos hL h h'
  have h2 : ∀ᵐ p : ℝ × ℝ, |p.2| < π → p.2 ≠ 0 →
      VP μ (p.2 - π*α) p.1 - VP μ (p.2 + π*α) p.1 = VP μ' (p.2 - π*α) p.1 - VP μ' (p.2 + π*α) p.1 := by
    filter_upwards [h1, ae_flip h1] with p a1 a2 h3 h4
    obtain ⟨h5, h6⟩ := abs_lt.1 h3
    rcases lt_or_gt_of_ne h4 with h7 | h7
    · have a3 := a2 (by simpa using h7) (show -p.2 < π by linarith)
      simp only [show -p.2 - π*α = -(p.2 + π*α) by ring, show -p.2 + π*α = -(p.2 - π*α) by ring, Tie.VP_even hμ,
        Tie.VP_even hμ'] at a3
      linarith
    · exact a1 h7 h6
  have h3 : ∀ᵐ p : ℝ × ℝ, ∀ m : ℤ, |p.2 + m * (2*π)| < π → p.2 + m * (2*π) ≠ 0 →
      VP μ (p.2 + m * (2*π) - π*α) p.1 - VP μ (p.2 + m * (2*π) + π*α) p.1 =
        VP μ' (p.2 + m * (2*π) - π*α) p.1 - VP μ' (p.2 + m * (2*π) + π*α) p.1 :=
    ae_all_iff.2 fun m => ae_sh (m * (2*π)) h2
  have h4 : ∀ᵐ p : ℝ × ℝ, ∀ m : ℤ, p.2 ≠ m * π := ae_all_iff.2 fun m => ae_height_ne _
  filter_upwards [h3, h4] with p a1 a2
  set m : ℤ := round (p.2 / (2*π)) with hm
  have b1 : p.2 + (-m : ℤ) * (2*π) = 2*π * (p.2 / (2*π) - m) := by push_cast; field_simp; ring
  have b2 : |p.2 + (-m : ℤ) * (2*π)| ≤ π := by
    rw [b1, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    have := abs_sub_round (p.2 / (2*π))
    rw [← hm] at this
    nlinarith
  have b3 : |p.2 + (-m : ℤ) * (2*π)| < π := by
    refine lt_of_le_of_ne b2 fun e => ?_
    rcases (abs_eq hπ.le).1 e with e | e
    · exact a2 (2*m + 1) (by push_cast at e ⊢; linarith)
    · exact a2 (2*m - 1) (by push_cast at e ⊢; linarith)
  have b4 : p.2 + (-m : ℤ) * (2*π) ≠ 0 := fun e => a2 (2*m) (by push_cast at e ⊢; linarith)
  have key := a1 (-m) b3 b4
  have s1 : ∀ (ρ : Measure Cyl) (c : ℝ), VP ρ (p.2 + (-m : ℤ) * (2*π) + c) p.1 = VP ρ (p.2 + c) p.1 := fun ρ c =>
    VP_per ρ (-m) (by ring) p.1
  simp only [sub_eq_add_neg (p.2 + ((-m : ℤ) : ℝ) * (2*π)) (π*α), s1] at key
  simpa only [← sub_eq_add_neg] using key

/-- The rows (5.3) determine the differences of the edges. -/
theorem diff_unique (hL : IsLen α Λ) {H : ℕ → ℝ → ℝ} {μ μ' : Measure Cyl} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hμ : μ.map reflCyl = μ) (hμ' : μ'.map reflCyl = μ') (h : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ r)
    (h' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α H μ' r) :
    ∀ᵐ p : ℝ × ℝ, ∀ k l : ℕ, edg α μ p.1 p.2 k - edg α μ p.1 p.2 l = edg α μ' p.1 p.2 k - edg α μ' p.1 p.2 l := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ k : ℕ, VP μ (p.2 + 2*k*(π*α) - π*α) p.1 - VP μ (p.2 + 2*k*(π*α) + π*α) p.1 =
      VP μ' (p.2 + 2*k*(π*α) - π*α) p.1 - VP μ' (p.2 + 2*k*(π*α) + π*α) p.1 :=
    ae_all_iff.2 fun k => ae_sh (2*k*(π*α)) (rows_diff hL hμ hμ' h h')
  filter_upwards [h1] with p hp k l
  have key : ∀ k : ℕ, edg α μ p.1 p.2 k - edg α μ p.1 p.2 0 = edg α μ' p.1 p.2 k - edg α μ' p.1 p.2 0 := fun k => by
    rw [edg_sum, edg_sum]
    unfold edgeSum
    exact congrArg (Th p.1 (p.2 + 2*k*(π*α)) - Th p.1 p.2 + ·)
      (Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) (hp j) (hp (j+1)))
  linarith [key k, key l]

/-! ### A chain at (b,z) -/

section Chains
open Bridge Bridge.Steps
open Gibbs.Bond (pressure)
open scoped LogQuad

/-- Numbers m_L of down spins with m_L/L → ν, 0 < ν ≤ 1/2, p_z(b,z) = ν - 1/2, for z ≤ 0 (01_statement.tex:126-127). -/
theorem exists_sectors (b Δ : ℝ) {z : ℝ} (z0 : z ≤ 0) : ∃ (ν : ℝ) (m : ℕ → ℕ), 0 < ν ∧ ν ≤ 1/2 ∧ (∀ L, m L ≤ L) ∧
    Tendsto (fun L => (m L : ℝ)/L) atTop (𝓝 ν) ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z := by
  obtain ⟨ν, m, n0, -, hm, hn, hz⟩ := AxPass.exists_density b z Δ
  obtain ⟨ν', -, h2, h3, -⟩ := Six.exists_density b Δ z0
  exact ⟨ν, m, n0, by linarith [hz.unique h3], hm, hn, hz⟩

/-- A weak limit of the root measures of a chain at (b,z), Δ = cos πα, with the rows (5.3) and the margins of
13b_precision.tex:103-113. -/
theorem limit_plane (h0 : 0 < α) (h1 : α ≤ 1/2) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) : ∃ (μ : Measure Cyl) (_ : IsFiniteMeasure μ),
    (μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) ∧
    ∀ (x₀ s₀ : ℝ) (i k j : ℕ), x₀ ≠ 0 → StrictSeg (hT α x₀ s₀) i j → MaxAt (hT α x₀ s₀) i k j → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
      ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, i < l → l < j → l ≠ k → edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 k - γ := by
  obtain ⟨ν, m, ν0, ν1, hm, hn, hz⟩ := exists_sectors b (Real.cos (π*α)) z0
  have _ : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hJ using fun L => exists_joint true L (m L) (π*α) 0 0
  choose q hF using fun L => (hJ L).fixed
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨ψ, hψ, h2⟩ := margin_plane hF hr h0 h1 hm ν0 ν1 hn hz id strictMono_id
  obtain ⟨ω, h3⟩ := h2.exists
  obtain ⟨χ, μ, hμ, hχ, h4, -⟩ := exists_weak hF hr hn (strictMono_id.comp hψ) ω
  exact ⟨μ, hμ, h3 χ μ hχ h4⟩

/-- The same at a rational angle for the closest edge and its period, 13b_precision.tex:117-119. -/
theorem limit_period (hJ : Complete α J) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) : ∃ (μ : Measure Cyl) (_ : IsFiniteMeasure μ),
    (μ.map reflCyl = μ ∧ ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → DRow α (Ang.hE (len α) α b z) μ j) ∧
    ∀ x₀ s₀ : ℝ, x₀ ≠ 0 → |s₀| < π * (row α J).c → ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧
      ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, 0 < l → l < (row α J).u + (row α J).v →
        edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 0 - γ := by
  obtain ⟨ν, m, ν0, ν1, hm, hn, hz⟩ := exists_sectors b (Real.cos (π*α)) z0
  have _ : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_joint true L (m L) (π*α) 0 0
  choose q hF using fun L => (hV L).fixed
  obtain ⟨r, hr⟩ := exists_roots hF
  obtain ⟨ψ, hψ, h2⟩ := margin_period hF hr hJ.pos hJ.le_half hm ν0 ν1 hn hz hJ id strictMono_id
  obtain ⟨ω, h3⟩ := h2.exists
  obtain ⟨χ, μ, hμ, hχ, h4, -⟩ := exists_weak hF hr hn (strictMono_id.comp hψ) ω
  exact ⟨μ, hμ, h3 χ μ hχ h4⟩
end Chains

section Rows
variable (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ] (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
include hL z0 hμ hR

/-- **13b_precision.tex:103-113** for every measure with the rows (5.3) at (b,z), z ≤ 0: near (x₀,s₀) the strongest
interior edge k of a strict segment (i,j) dominates the others with a margin γ. -/
theorem margin_rows {x₀ s₀ : ℝ} (hx : x₀ ≠ 0) {i k j : ℕ} (hs : StrictSeg (hT α x₀ s₀) i j) (hk : MaxAt (hT α x₀ s₀) i k j) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, i < l → l < j → l ≠ k →
      edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 k - γ := by
  obtain rfl := hL.eq_len
  obtain ⟨μ', _, ⟨h1, h2⟩, h3⟩ := limit_plane hL.pos hL.le_half b z0
  obtain ⟨ε, γ, h4, h5, h6⟩ := h3 x₀ s₀ i k j hx hs hk
  refine ⟨ε, γ, h4, h5, ?_⟩
  filter_upwards [h6, diff_unique hL hμ h1 hR h2] with p a1 a2 hp l l1 l2 l3
  linarith [a1 hp l l1 l2 l3, a2 l k]

/-- **13b_precision.tex:117-119** for every measure with the rows (5.3) at (b,z), z ≤ 0: the closest edge of a rational rotation,
|s₀| < πc_J, dominates its period with a margin γ. -/
theorem period_rows (hJ : Complete α J) {x₀ s₀ : ℝ} (hx : x₀ ≠ 0) (h0 : |s₀| < π * (row α J).c) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᵐ p : ℝ × ℝ, dist p (x₀, s₀) < ε → ∀ l, 0 < l → l < (row α J).u + (row α J).v →
      edg α μ p.1 p.2 l ≤ edg α μ p.1 p.2 0 - γ := by
  obtain rfl := hL.eq_len
  obtain ⟨μ', _, ⟨h1, h2⟩, h3⟩ := limit_period hJ b z0
  obtain ⟨ε, γ, h4, h5, h6⟩ := h3 x₀ s₀ hx h0
  refine ⟨ε, γ, h4, h5, ?_⟩
  filter_upwards [h6, diff_unique hL hμ h1 hR h2] with p a1 a2 hp l l1 l2
  linarith [a1 hp l l1 l2, a2 l 0]
end Rows

#print axioms diff_unique
#print axioms margin_rows
#print axioms period_rows
end XXZ.AnnalsGibbs.TBA.Original
