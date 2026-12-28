import Original56.EdgeBranch
import Original56.PathInst

/-!
The positive gaps of all rows for the finite chains from the selection of the root along the path (09_segments.tex:102-140).

* `Likely.diagonal`: countably many events of probability tending to one contain one common sequence of samples for large L.
* `point_path`: at almost every point and at every parameter τ of the path a sequence of samples along which (3.15) (`PtF`),
  Proposition 3.2 and ξ → 0 (Lemma 5.1 by the path) hold at all strict segments.
* `gap_path`: `Ang.Gap` for all rows of the solution of (4.22) at (b,z), 0 < ν = 1/2 + p_z ≤ 1/2, that is, the signs of [a_L] and
  [a_R].  The library proves the same statement (`XiP.gap_ae`) from the positivity of the densities; here it follows from the
  path, so that (5.4) and the insertion of 13b_precision.tex:97-120 rest on Lemma 5.1 as in the text.
* `pos_path`: the same for the segments at almost every point (`Ang.Pos`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Inv Bridge Bridge.Steps Sel
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Segment.Plane (Schedule)

/-! ### One sequence for countably many events -/

section Diagonal
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}

theorem Sel.Likely.imp {A : ∀ L, Ω L → Prop} {c : Prop} (h : c → Likely P A) : Likely P fun L ω => c → A L ω := by
  by_cases hc : c
  · exact (h hc).mono (Eventually.of_forall fun L ω hω _ => hω)
  · exact Likely.of_eventually (Eventually.of_forall fun L ω h2 => absurd h2 hc)

theorem Sel.Likely.exists_mem_univ [∀ L, IsProbabilityMeasure (P L)] {A : ∀ L, Ω L → Prop} (h : Likely P A) :
    ∃ L, ∃ ω, A L ω := by
  have h2 : ¬ Likely P fun L ω => ω ∉ (univ : Set (Ω L)) := fun h3 => by
    have h4 : ∀ L, (1 : ℝ≥0∞) ≤ P L {ω | ¬ ω ∉ (univ : Set (Ω L))} := fun L =>
      measure_univ.ge.trans (measure_mono fun ω _ => show ¬ ω ∉ (univ : Set (Ω L)) from fun h5 => h5 (mem_univ ω))
    have h7 : Tendsto (fun L => P L {ω | ¬ ω ∉ (univ : Set (Ω L))}) atTop (𝓝 0) := h3
    exact absurd (ge_of_tendsto' h7 h4) (by simp)
  obtain ⟨L, ω, -, hω⟩ := h.exists_mem h2
  exact ⟨L, ω, hω⟩

/-- Countably many events of probability tending to one: a sequence of lengths L_n ≥ n and samples such that each event holds for
all large n. -/
theorem Sel.Likely.diagonal [∀ L, IsProbabilityMeasure (P L)] {κ : Type*} [Countable κ] {F : κ → ∀ L, Ω L → Prop}
    (h : ∀ u, Likely P (F u)) :
    ∃ (l : ℕ → ℕ) (ω : ∀ n, Ω (l n)), (∀ n, n ≤ l n) ∧ ∀ u, ∀ᶠ n in atTop, F u (l n) (ω n) := by
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  have h1 : ∀ n : ℕ, Likely P fun L ω => n ≤ L ∧ ∀ u, f u ≤ n → F u L ω := fun n => by
    have hfin : {u | f u ≤ n}.Finite := (Set.finite_Iic n).preimage hf.injOn
    refine (Likely.of_eventually ((eventually_ge_atTop n).mono fun L hL _ => hL)).and ?_
    refine (Likely.finset hfin.toFinset fun u _ => h u).mono (Eventually.of_forall fun L ω hω u hu => ?_)
    exact hω u (hfin.mem_toFinset.2 hu)
  choose l ω hl using fun n => (h1 n).exists_mem_univ
  exact ⟨l, ω, fun n => (hl n).1, fun u => (eventually_ge_atTop (f u)).mono fun n hn => (hl n).2 u hn⟩

theorem tendsto_of_nears {u : ℕ → ℝ} {x : ℝ} (h : ∀ M : ℕ, ∀ᶠ n in atTop, |u n - x| < 1/((M:ℝ)+1)) :
    Tendsto u atTop (𝓝 x) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  exact (h M).mono fun n hn => by rw [Real.dist_eq]; exact hn.trans hM
end Diagonal

/-! ### The chains along the path -/

section Path
variable {per : Bool} {α a g : ℝ} (G : General.Frames per (π*α) a g) (h0 : 0 < α) (h1 : α ≤ 1/2) {T : Type} [TopologicalSpace T]
  [PreconnectedSpace T] {d : Schedule T} {r₀ : T} {zf νf : T → ℝ} (ht : General.Thermal d r₀ (π*α) zf νf)
include G h0 h1 ht

/-- **The data of Lemma 5.1 along one sequence of samples** at almost every point x + i(π+s) and every parameter τ of the path:
(3.15) at all strict segments, Proposition 3.2 with a rate γ > 0, and ξ → 0. -/
theorem point_path : ∀ᵐ p : ℝ × ℝ, ∀ τ : T, ∃ (l : ℕ → ℕ) (ω : ∀ n, XXZ.Sector (l n) (d.m τ (l n))), (∀ n, n ≤ l n) ∧
    let N := fun n => nA per a g (l n)
    let e := fun n => eA per α a g (l n) p
    let q := fun n => qA per α a g (G.Q (l n) (d.m τ (l n)) (ω n)) p
    PtF α (hE (len α) α (d.coupling τ) (zf τ)) (len α) p.1 p.2 N e q ∧
      (∀ i j, i + 1 < j → StrictSeg (hT α p.1 p.2) i j → ∃ γ : ℝ, 0 < γ ∧ NearOne N γ fun n => Seg.p (e n) (q n) i j) ∧
      ∀ i k j, StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
        Tendsto (fun n => Seg.xi (e n) (q n) i k j) atTop (𝓝 0) := by
  filter_upwards [regular_path G h0 h1 ht, pairs_path G h0 h1 ht, pair_value G h0 h1 ht, small_path G h0 h1 ht]
    with p hreg hp hv hs τ
  choose γ hγ kE kM hP using hp
  have hs' : ∀ i k j : ℕ, ∃ γ' : ℝ, 0 < γ' ∧ (StrictSeg (hT α p.1 p.2) i j → MaxAt (hT α p.1 p.2) i k j →
      Likely (pathLaw G d τ) fun L ω => SmallAt (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) i k j
        (42 * Real.exp (-(γ' * nA per a g L)))) := fun i k j => by
    by_cases hc : StrictSeg (hT α p.1 p.2) i j ∧ MaxAt (hT α p.1 p.2) i k j
    · obtain ⟨γ', h2, h3⟩ := hs i k j hc.1 hc.2
      exact ⟨γ', h2, fun _ _ => h3 τ⟩
    · exact ⟨1, one_pos, fun h2 h3 => absurd ⟨h2, h3⟩ hc⟩
  choose γ' hγ' hS using hs'
  -- the countable family of events
  let F : ℕ × ℕ × ℤ × ℕ × ℕ × ℕ → ∀ L, XXZ.Sector L (d.m τ L) → Prop := fun u L ω =>
    let e := eA per α a g L p
    let q := qA per α a g (G.Q L (d.m τ L) ω) p
    let y := p.2 + 2 * (u.1:ℝ) * (π*α) - (row α u.2.1).σ * π * (row α u.2.1).d - (u.2.2.1:ℝ) * (2*π)
    let I := JD α (hE (len α) α (d.coupling τ) (zf τ)) u.2.1 p.1 y
    |lg (nA per a g L) (e u.1) - hT α p.1 p.2 u.1| < 1/((u.2.2.2.1:ℝ)+1) ∧
    ((1 ≤ u.2.1 ∧ (u.2.1:ℕ∞) ≤ len α ∧ |y| < π * (row α u.2.1).c) →
      PairAt (nA per a g L) e q u.1 (u.1 + dimR α u.2.1) (hT α p.1 p.2 u.1 + I) (hT α p.1 p.2 (u.1 + dimR α u.2.1) - I)
        (1/((u.2.2.2.1:ℝ)+1))) ∧
    (StrictSeg (hT α p.1 p.2) u.1 u.2.2.2.2.2 → ‖Seg.p e q u.1 u.2.2.2.2.2 - 1‖ ≤ Real.exp (-(γ u.2.2.2.2.2 * nA per a g L))) ∧
    ((StrictSeg (hT α p.1 p.2) u.1 u.2.2.2.2.2 ∧ MaxAt (hT α p.1 p.2) u.1 u.2.2.2.2.1 u.2.2.2.2.2) →
      SmallAt e q u.1 u.2.2.2.2.1 u.2.2.2.2.2 (42 * Real.exp (-(γ' u.1 u.2.2.2.2.1 u.2.2.2.2.2 * nA per a g L))))
  have hF : ∀ u, Likely (pathLaw G d τ) (F u) := fun u => by
    have hM : (0:ℝ) < 1/((u.2.2.2.1:ℝ)+1) := by positivity
    refine (kE 0 τ u.1 _ hM).and ((Likely.imp fun hc => ?_).and ((Likely.imp fun hc => ?_).and (Likely.imp fun hc => ?_)))
    · exact hv u.1 u.2.1 hc.1 hc.2.1 _ hc.2.2 u.2.2.1 (by ring) τ _ hM
    · obtain ⟨_, _, _, h3⟩ := hP u.2.2.2.2.2 u.1 u.2.2.2.2.2 le_rfl hc
      exact (h3 τ).2
    · exact hS _ _ _ hc.1 hc.2
  have : ∀ L, IsProbabilityMeasure (pathLaw G d τ L) := fun L => by unfold pathLaw; infer_instance
  obtain ⟨l, ω, hl, hω⟩ := Likely.diagonal hF
  have hN : Tendsto (fun n => nA per a g (l n)) atTop atTop :=
    (nA_tendsto per a g).comp (tendsto_atTop_mono hl tendsto_id)
  refine ⟨l, ω, hl, ⟨hN, fun n i => hreg.1 _ i, fun n i => hreg.2 ⟨l n, d.m τ (l n), ω n⟩ i, fun i => ?_,
    fun r hr hr2 i n y hy hn => ?_⟩, fun i j hij hs => ?_, fun i k j hs hk => ?_⟩
  · exact tendsto_of_nears fun M => (hω (i, 0, 0, M, 0, 0)).mono fun n hn => hn.1
  · have ey : p.2 + 2 * (i:ℝ) * (π*α) - (row α r).σ * π * (row α r).d - (n:ℝ) * (2*π) = y := by linear_combination hn
    have key : ∀ M : ℕ, ∀ᶠ k in atTop, PairAt (nA per a g (l k)) (eA per α a g (l k) p)
        (qA per α a g (G.Q (l k) (d.m τ (l k)) (ω k)) p) i (i + dimR α r)
        (hT α p.1 p.2 i + JD α (hE (len α) α (d.coupling τ) (zf τ)) r p.1 y)
        (hT α p.1 p.2 (i + dimR α r) - JD α (hE (len α) α (d.coupling τ) (zf τ)) r p.1 y) (1/((M:ℝ)+1)) := fun M => by
      filter_upwards [hω (i, r, n, M, 0, 0)] with k hk
      have h2 := hk.2.1
      dsimp only at h2
      rw [ey] at h2
      exact h2 ⟨hr, hr2, hy⟩
    have e1 : hT α p.1 p.2 i = Th p.1 (y + (row α r).σ * π * (row α r).d) := by
      change Th p.1 (p.2 + 2 * i * (π*α)) = _
      rw [hn, Th_per]
    have e2 : hT α p.1 p.2 (i + dimR α r) = Th p.1 (y - (row α r).σ * π * (row α r).d) := by
      obtain ⟨n', hn'⟩ := (mid_iff α r (p.2 + 2 * i * (π*α)) y).1 ⟨n, hn⟩
      have hd : Ang.phD α r = π * (1 - (row α r).σ * (row α r).d) - ((row α r).u + (row α r).v) * (π * α) := rfl
      have e3 : p.2 + 2 * ((i + ((row α r).u + (row α r).v) : ℕ):ℝ) * (π*α) = y - (row α r).σ * π * (row α r).d + n' * (2*π) := by
        push_cast at hn' ⊢; linear_combination hn' + hd
      change Th p.1 (p.2 + 2 * ((i + ((row α r).u + (row α r).v) : ℕ):ℝ) * (π*α)) = _
      rw [e3, Th_per]
    rw [← e1, ← e2]
    exact ⟨⟨(key 0).mono fun k hk => hk.1.1, tendsto_of_nears fun M => (key M).mono fun k hk => hk.1.2⟩,
      (key 0).mono fun k hk => hk.2.1, tendsto_of_nears fun M => (key M).mono fun k hk => hk.2.2⟩
  · exact ⟨γ j, hγ j, 1, (hω (i, 0, 0, 0, 0, j)).mono fun n hn => by rw [one_mul]; exact hn.2.2.1 hs⟩
  · have h2 : ∀ᶠ n in atTop, ‖Seg.xi (eA per α a g (l n) p) (qA per α a g (G.Q (l n) (d.m τ (l n)) (ω n)) p) i k j‖ ≤
        42 * Real.exp (-(γ' i k j * nA per a g (l n))) := (hω (i, 0, 0, 0, k, j)).mono fun n hn => by
      have h3 := (hn.2.2.2 ⟨hs, hk⟩).2.2.2.2
      dsimp only at h3
      linarith [norm_nonneg (Seg.aL (eA per α a g (l n) p) (qA per α a g (G.Q (l n) (d.m τ (l n)) (ω n)) p) i k j),
        norm_nonneg (Seg.aR (eA per α a g (l n) p) (qA per α a g (G.Q (l n) (d.m τ (l n)) (ω n)) p) i k j)]
    exact squeeze_zero_norm' h2 (exp_small hN (hγ' i k j) 42)

/-- The gaps along the path. -/
theorem gap_param (τ : T) {r : ℕ} (hr : 1 ≤ r) (hr2 : (r:ℕ∞) ≤ len α) :
    Ang.Gap α (hE (len α) α (d.coupling τ) (zf τ)) r :=
  gap_of_branch (isLen_len h0 h1) ((point_path G h0 h1 ht).mono fun p hp => by
    obtain ⟨l, ω, -, h2⟩ := hp τ
    exact ⟨_, _, _, h2⟩) r hr hr2
end Path

/-- **The signs of [a_L] and [a_R] in all rows, by the path of Lemma 5.1**: 0 < α ≤ 1/2, every b, and the field z with
p_z(b,z) = ν - 1/2, 0 < ν ≤ 1/2. -/
theorem gap_path {α b z ν : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) {r : ℕ} (hr : 1 ≤ r) (hr2 : (r:ℕ∞) ≤ len α) :
    Ang.Gap α (hE (len α) α b z) r := by
  have hm : ∀ L : ℕ, ⌊ν * L⌋₊ ≤ L := fun L => Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)])
  have hn : Tendsto (fun L : ℕ => ((⌊ν * L⌋₊ : ℕ):ℝ)/L) atTop (𝓝 ν) :=
    (tendsto_nat_floor_mul_div_atTop hν.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨d, -, d2, d3⟩ := exists_path (b := b) hm (Rows.field_nonpos hν hν' hz) hz hν hν' hn
  obtain ⟨G⟩ := General.fixed_frames true (π*α) 0 0
  have hb : d.coupling o1 = b := by rw [d2]; norm_num [General.Route.coupling, General.Route.last]
  have hz' : General.Route.field z o1 = z := by norm_num [General.Route.field, General.Route.last]
  have h2 := gap_param G h0 h1 d3 o1 hr hr2
  rwa [hb, hz'] at h2

/-- The same at the segments of almost every point. -/
theorem pos_path {α b z ν : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z) :
    ∀ᵐ p : ℝ × ℝ, ∀ R : ℕ, (R:ℕ∞) ≤ len α → Ang.Pos α (hE (len α) α b z) (R+1) p.1 p.2 := by
  refine ae_all_iff.2 fun R => ?_
  by_cases hR : (R:ℕ∞) ≤ len α
  · filter_upwards [Pos_ae (R := R+1) fun j h5 h6 => gap_path h0 h1 hν hν' hz h5
      (le_trans (by exact_mod_cast Nat.lt_succ_iff.1 h6) hR)] with p hp _ using hp
  · exact ae_of_all _ fun p h => absurd h hR

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.Sel.Likely.diagonal
#print axioms XXZ.AnnalsGibbs.TBA.Original.point_path
#print axioms XXZ.AnnalsGibbs.TBA.Original.gap_path
#print axioms XXZ.AnnalsGibbs.TBA.Original.pos_path
