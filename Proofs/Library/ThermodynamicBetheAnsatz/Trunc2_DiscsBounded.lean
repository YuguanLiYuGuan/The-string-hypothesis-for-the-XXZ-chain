import AnnalsGibbs.ClaudeTBATrunc
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The discs of 13b_precision.tex:231-242 and the smaller discs of 13b_precision.tex:335-350.  The set E is the union of the fivefold
dilations of the selected heavy discs, enlarged by an amount in [2δ, 3δ), and of discs of radii in [δ, 2δ) about all points.  On
its boundary the hypotheses of the estimate of the cost hold.  Its connected components are estimated by the sum of the diameters
of the discs in them.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc

/-! ### Connected sets covered by discs -/

/-- Two points of a connected set covered by finitely many discs have a distance at most the sum of the diameters. -/
theorem dist_le_sum {X κ : Type*} [PseudoMetricSpace X] {C : Set X} (hC : IsPreconnected C) {A : Finset κ} {c : κ → X} {r : κ → ℝ}
    (h : C ⊆ ⋃ k ∈ A, closedBall (c k) (r k)) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (h0 : ∀ k ∈ A, 0 ≤ r k) :
    dist x y ≤ ∑ k ∈ A, 2 * r k := by
  have h1 : Icc 0 (dist x y) ⊆ (fun w => dist x w) '' C := by
    have hc : Continuous fun w => dist x w := by fun_prop
    have h2 := (hC.image _ hc.continuousOn).ordConnected
    exact h2.out ⟨x, hx, dist_self x⟩ ⟨y, hy, rfl⟩
  have h2 : Icc 0 (dist x y) ⊆ ⋃ k ∈ A, Icc (dist x (c k) - r k) (dist x (c k) + r k) := fun t ht => by
    obtain ⟨w, hw, rfl⟩ := h1 ht
    obtain ⟨k, hk, hw'⟩ := mem_iUnion₂.1 (h hw)
    refine mem_iUnion₂.2 ⟨k, hk, ?_⟩
    rw [mem_closedBall] at hw'
    have t1 := dist_triangle x w (c k)
    have t2 := dist_triangle x (c k) w
    rw [dist_comm (c k) w] at t2
    constructor <;> linarith
  have h3 := (measure_mono h2).trans (measure_biUnion_finset_le (μ := volume) A _)
  rw [Real.volume_Icc, sub_zero] at h3
  have h4 : ∑ k ∈ A, volume (Icc (dist x (c k) - r k) (dist x (c k) + r k)) = ENNReal.ofReal (∑ k ∈ A, 2 * r k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk => by have := h0 k hk; positivity]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_Icc]; congr 1; ring
  rw [h4] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k hk => by have := h0 k hk; positivity)).1 h3

section Cover
variable {κ : Type*} {T : Finset κ} {c : κ → ℂ} {r : κ → ℝ}

/-- The union of finitely many closed discs. -/
def discs (T : Finset κ) (c : κ → ℂ) (r : κ → ℝ) : Set ℂ := ⋃ k ∈ T, closedBall (c k) (r k)

theorem discs_closed : IsClosed (discs T c r) := T.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

theorem discs_bounded : Bornology.IsBounded (discs T c r) :=
  (Bornology.isBounded_biUnion_finset T).2 fun _ _ => isBounded_closedBall

/-- A disc that meets a component of the union lies in it. -/
theorem disc_subset {k : κ} (hk : k ∈ T) {z w : ℂ} (hw : w ∈ closedBall (c k) (r k))
    (hw' : w ∈ connectedComponentIn (discs T c r) z) : closedBall (c k) (r k) ⊆ connectedComponentIn (discs T c r) z := by
  rw [connectedComponentIn_eq hw']
  exact (convex_closedBall (c k) (r k)).isPreconnected.subset_connectedComponentIn hw
    (subset_biUnion_of_mem (u := fun k => closedBall (c k) (r k)) hk)

variable (h0 : ∀ k ∈ T, 0 ≤ r k)
include h0

open Classical in
/-- A component of the union is covered by the discs with centre in it. -/
theorem comp_cover (z : ℂ) : connectedComponentIn (discs T c r) z ⊆
    ⋃ k ∈ T.filter fun k => c k ∈ connectedComponentIn (discs T c r) z, closedBall (c k) (r k) := fun w hw => by
  obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hw)
  exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, disc_subset hk hwk hw (mem_closedBall_self (h0 k hk))⟩, hwk⟩

open Classical in
/-- The diameter of a component of the union is at most the sum of the diameters of the discs in it. -/
theorem comp_diam (z : ℂ) : diam (connectedComponentIn (discs T c r) z) ≤
    ∑ k ∈ T.filter fun k => c k ∈ connectedComponentIn (discs T c r) z, 2 * r k := by
  have h1 : ∀ k ∈ T.filter fun k => c k ∈ connectedComponentIn (discs T c r) z, 0 ≤ r k :=
    fun k hk => h0 k (Finset.mem_filter.1 hk).1
  refine diam_le_of_forall_dist_le (Finset.sum_nonneg fun k hk => by have := h1 k hk; positivity) fun x hx y hy => ?_
  exact dist_le_sum isPreconnected_connectedComponentIn (comp_cover h0 z) hx hy h1

/-- The sum of the diameters of finitely many different components is at most the sum of the diameters of all discs. -/
theorem comp_diam_sum {𝒞 : Finset (Set ℂ)} (h𝒞 : ∀ C ∈ 𝒞, ∃ z, C = connectedComponentIn (discs T c r) z) :
    ∑ C ∈ 𝒞, diam C ≤ ∑ k ∈ T, 2 * r k := by
  classical
  calc ∑ C ∈ 𝒞, diam C ≤ ∑ C ∈ 𝒞, ∑ k ∈ T.filter fun k => c k ∈ C, 2 * r k := by
        refine Finset.sum_le_sum fun C hC => ?_
        obtain ⟨z, rfl⟩ := h𝒞 C hC
        exact comp_diam h0 z
    _ = ∑ k ∈ 𝒞.biUnion fun C => T.filter fun k => c k ∈ C, 2 * r k := by
        rw [Finset.sum_biUnion]
        intro A hA B hB hAB
        refine Finset.disjoint_left.2 fun k hk hk' => hAB ?_
        obtain ⟨z, rfl⟩ := h𝒞 A hA
        obtain ⟨z', rfl⟩ := h𝒞 B hB
        rw [connectedComponentIn_eq (Finset.mem_filter.1 hk).2, connectedComponentIn_eq (Finset.mem_filter.1 hk').2]
    _ ≤ ∑ k ∈ T, 2 * r k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ => by have := h0 k hk; positivity
        obtain ⟨C, _, hk⟩ := Finset.mem_biUnion.1 hk
        exact (Finset.mem_filter.1 hk).1

/-- If the sum of the diameters is less than λ, every interval of length λ contains the real part of a vertical line, and the
height of a horizontal line, that avoids all discs. -/
theorem exists_line {lam : ℝ} (h1 : ∑ k ∈ T, 2 * r k < lam) (a : ℝ) :
    (∃ x ∈ Ioo a (a + lam), ∀ z ∈ discs T c r, z.re ≠ x) ∧ ∃ y ∈ Ioo a (a + lam), ∀ z ∈ discs T c r, z.im ≠ y := by
  have key : ∀ f : ℂ → ℝ, (∀ z w, |f z - f w| ≤ ‖z - w‖) → ∃ x ∈ Ioo a (a + lam), ∀ z ∈ discs T c r, f z ≠ x := fun f hf => by
    by_contra hcon
    push Not at hcon
    have h2 : Ioo a (a + lam) ⊆ ⋃ k ∈ T, Icc (f (c k) - r k) (f (c k) + r k) := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hcon x hx
      obtain ⟨k, hk, hz'⟩ := mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨k, hk, ?_⟩
      have h3 := abs_le.1 ((hf z (c k)).trans (mem_closedBall_iff_norm.1 hz'))
      constructor <;> linarith [h3.1, h3.2]
    have h3 := (measure_mono h2).trans (measure_biUnion_finset_le (μ := volume) T _)
    have h4 : ∑ k ∈ T, volume (Icc (f (c k) - r k) (f (c k) + r k)) = ENNReal.ofReal (∑ k ∈ T, 2 * r k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k hk => by have := h0 k hk; positivity]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.volume_Icc]; congr 1; ring
    rw [h4, Real.volume_Ioo, add_sub_cancel_left] at h3
    have h5 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k hk => by have := h0 k hk; positivity)).1 h3
    linarith
  exact ⟨key Complex.re fun z w => by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _,
    key Complex.im fun z w => by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _⟩

end Cover

/-! ### The discs about the points -/

/-- The discs of 13b_precision.tex:231-239 for the points p_i, i ∈ ι, in the plane: pairwise disjoint heavy discs `sel`, given by
centre and radius, whose fivefold dilations cover all heavy discs; the radii 5r + 2δ ≤ R < 5r + 3δ of the enlarged dilations; the
radii δ ≤ ρ_i < 2δ of the discs about the points. -/
structure Discs {ι : Type*} [Fintype ι] (p : ι → ℂ) (L m δ r₀ : ℝ) where
  sel : Finset (ℂ × ℝ)
  sel_heavy : ∀ b ∈ sel, b ∈ heavy p L m δ r₀
  sel_disj : (sel : Set (ℂ × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2
  cover : ∀ a ∈ heavy p L m δ r₀, ∃ b ∈ sel, closedBall a.1 a.2 ⊆ closedBall b.1 (5 * b.2)
  R : ℂ × ℝ → ℝ
  R_mem : ∀ b ∈ sel, R b ∈ Ico (5 * b.2 + 2 * δ) (5 * b.2 + 3 * δ)
  ρ : ι → ℝ
  ρ_mem : ∀ i, ρ i ∈ Ico δ (2 * δ)

namespace Discs
variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {L m δ r₀ : ℝ}

/-- Such discs exist. -/
theorem nonempty (hL : 0 < L) (hm : 0 ≤ m) (hδ : 0 < δ) (p : ι → ℂ) (r₀ : ℝ) : Nonempty (Discs p L m δ r₀) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_sel hL hm p δ r₀
  exact ⟨⟨D, h1, h2, h3, fun b => 5 * b.2 + 2 * δ, fun b _ => ⟨le_rfl, by linarith⟩, fun _ => δ, fun _ => ⟨le_rfl, by linarith⟩⟩⟩

variable (S : Discs p L m δ r₀)

/-- The union of the fivefold dilations. -/
def dil : Set ℂ := ⋃ b ∈ S.sel, closedBall b.1 (5 * b.2)

/-- The union E of the enlarged dilations and of the discs about the points. -/
def E : Set ℂ := (⋃ b ∈ S.sel, closedBall b.1 (S.R b)) ∪ ⋃ i, closedBall (p i) (S.ρ i)

/-- The centres and the radii of all discs, indexed by the disjoint union of the two kinds. -/
def cen (p : ι → ℂ) : (ℂ × ℝ) ⊕ ι → ℂ := Sum.elim Prod.fst p
def rad : (ℂ × ℝ) ⊕ ι → ℝ := Sum.elim S.R S.ρ
def idx : Finset ((ℂ × ℝ) ⊕ ι) := S.sel.disjSum Finset.univ

theorem E_eq : S.E = discs S.idx (cen p) S.rad := by
  ext z
  simp only [E, discs, idx, mem_union, mem_iUnion, Finset.mem_disjSum, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨i, h⟩)
    · exact ⟨.inl b, Or.inl ⟨b, hb, rfl⟩, h⟩
    · exact ⟨.inr i, Or.inr ⟨i, rfl⟩, h⟩
  · rintro ⟨k, ⟨b, hb, rfl⟩ | ⟨i, rfl⟩, h⟩
    · exact Or.inl ⟨b, hb, h⟩
    · exact Or.inr ⟨i, h⟩

theorem isClosed_E : IsClosed S.E := by rw [S.E_eq]; exact discs_closed
theorem isBounded_E : Bornology.IsBounded S.E := by rw [S.E_eq]; exact discs_bounded

/-- The number of the selected discs is at most N/m. -/
theorem card_le (hL : 0 ≤ L) : (S.sel.card : ℝ) * m ≤ Fintype.card ι := card_sel_le hL S.sel_heavy S.sel_disj

section
variable (hδ : 0 < δ)
include hδ

theorem rad_nonneg : ∀ k ∈ S.idx, 0 ≤ S.rad k := fun k hk => by
  rcases Finset.mem_disjSum.1 hk with ⟨b, hb, rfl⟩ | ⟨i, _, rfl⟩
  · have h1 := (S.R_mem b hb).1
    have h2 := (S.sel_heavy b hb).1
    change 0 ≤ S.R b
    linarith
  · exact hδ.le.trans (S.ρ_mem i).1

/-- **The total diameter of the enlarged dilations** is at most 16 (N/L) r₀ log²(1/r₀). -/
theorem dil_diam (hL : 0 < L) (hm : 0 ≤ m) (h0 : δ ≤ r₀) (hr : r₀ < Real.exp (-2)) :
    ∑ b ∈ S.sel, 2 * S.R b ≤ 16 * (Fintype.card ι / L) * (r₀ * Real.log (1 / r₀) ^ 2) := by
  have h1 := sum_radii_le hL hm hδ h0 hr S.sel_heavy S.sel_disj
  calc ∑ b ∈ S.sel, 2 * S.R b ≤ ∑ b ∈ S.sel, 16 * b.2 := Finset.sum_le_sum fun b hb => by
        have h2 := (S.R_mem b hb).2
        have h3 := (S.sel_heavy b hb).1
        linarith
    _ = 16 * ∑ b ∈ S.sel, b.2 := by rw [Finset.mul_sum]
    _ ≤ 16 * (Fintype.card ι / L * (r₀ * Real.log (1 / r₀) ^ 2)) := by gcongr
    _ = _ := by ring

/-- The total diameter of the discs about the points is at most 4Nδ. -/
theorem pts_diam : ∑ i, 2 * S.ρ i ≤ 4 * Fintype.card ι * δ := by
  calc ∑ i, 2 * S.ρ i ≤ ∑ _i : ι, 4 * δ := Finset.sum_le_sum fun i _ => by have := (S.ρ_mem i).2; linarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

/-- The sum of the diameters of all discs of E. -/
theorem all_diam (hL : 0 < L) (hm : 0 ≤ m) (h0 : δ ≤ r₀) (hr : r₀ < Real.exp (-2)) :
    ∑ k ∈ S.idx, 2 * S.rad k ≤ 16 * (Fintype.card ι / L) * (r₀ * Real.log (1 / r₀) ^ 2) + 4 * Fintype.card ι * δ := by
  unfold idx
  rw [Finset.sum_disjSum]
  exact add_le_add (S.dil_diam hδ hL hm h0 hr) (S.pts_diam hδ)

/-- **Outside the interior of E** no point p_i is closer than δ, and z lies in no fivefold dilation and in no heavy disc. -/
theorem off {z : ℂ} (hz : z ∉ interior S.E) :
    (∀ i, δ ≤ dist z (p i)) ∧ z ∉ S.dil ∧ ∀ a ∈ heavy p L m δ r₀, z ∉ closedBall a.1 a.2 := by
  have h1 : ∀ i, δ ≤ dist z (p i) := fun i => by
    by_contra h
    refine hz (mem_interior.2 ⟨ball (p i) (S.ρ i),
      fun w hw => Or.inr (mem_iUnion.2 ⟨i, ball_subset_closedBall hw⟩), isOpen_ball, ?_⟩)
    exact mem_ball.2 ((not_le.1 h).trans_le (S.ρ_mem i).1)
  have h2 : z ∉ S.dil := fun h => by
    obtain ⟨b, hb, hw⟩ := mem_iUnion₂.1 h
    refine hz (mem_interior.2 ⟨ball b.1 (S.R b),
      fun w hw => Or.inl (mem_iUnion₂.2 ⟨b, hb, ball_subset_closedBall hw⟩), isOpen_ball, ?_⟩)
    exact mem_ball.2 ((mem_closedBall.1 hw).trans_lt (by have := (S.R_mem b hb).1; linarith))
  refine ⟨h1, h2, fun a ha h => h2 ?_⟩
  obtain ⟨b, hb, hab⟩ := S.cover a ha
  exact mem_iUnion₂.2 ⟨b, hb, hab h⟩

/-- A point outside the dilations is the centre of no heavy disc. -/
theorem not_heavy {z : ℂ} (hz : z ∉ S.dil) (r : ℝ) : (z, r) ∉ heavy p L m δ r₀ := fun h => by
  obtain ⟨b, hb, hab⟩ := S.cover _ h
  exact hz (mem_iUnion₂.2 ⟨b, hb, hab (mem_closedBall_self (hδ.le.trans h.1))⟩)

/-- **On the boundary of E** the hypotheses of the estimate of the cost hold. -/
theorem on_frontier {z : ℂ} (hz : z ∈ frontier S.E) :
    (∀ i, δ ≤ dist z (p i)) ∧ (∀ r, (z, r) ∉ heavy p L m δ r₀) ∧ ∀ a ∈ heavy p L m δ r₀, z ∉ closedBall a.1 a.2 := by
  have h := S.off hδ hz.2
  exact ⟨h.1, S.not_heavy hδ h.2.1, h.2.2⟩

open Classical in
/-- **A component of E that meets no dilation** is covered by the discs about the points in it.  Its diameter is at most 4δ times
their number, hence at most 4Nδ. -/
theorem comp_small {z : ℂ} (hz : Disjoint (connectedComponentIn S.E z) S.dil) :
    connectedComponentIn S.E z ⊆ ⋃ i ∈ Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z, closedBall (p i) (S.ρ i) ∧
    diam (connectedComponentIn S.E z) ≤ 4 * (Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z).card * δ ∧
    diam (connectedComponentIn S.E z) ≤ 4 * Fintype.card ι * δ := by
  have h1 : ∀ b ∈ S.sel, b.1 ∉ connectedComponentIn S.E z := fun b hb h => by
    refine disjoint_left.1 hz h (mem_iUnion₂.2 ⟨b, hb, mem_closedBall_self ?_⟩)
    have := hδ.trans_le (S.sel_heavy b hb).1
    positivity
  have h2 : connectedComponentIn S.E z ⊆ ⋃ i ∈ Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z,
      closedBall (p i) (S.ρ i) := fun w hw => by
    have h3 := comp_cover (S.rad_nonneg hδ) z (S.E_eq ▸ hw)
    obtain ⟨k, hk, hw'⟩ := mem_iUnion₂.1 h3
    obtain ⟨hk, hk'⟩ := Finset.mem_filter.1 hk
    rw [← S.E_eq] at hk'
    rcases Finset.mem_disjSum.1 hk with ⟨b, hb, rfl⟩ | ⟨i, _, rfl⟩
    · exact absurd hk' (h1 b hb)
    · exact mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩, hw'⟩
  have h3 : diam (connectedComponentIn S.E z) ≤ 4 * (Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z).card * δ := by
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    refine (dist_le_sum isPreconnected_connectedComponentIn h2 hx hy fun i _ => hδ.le.trans (S.ρ_mem i).1).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z, 4 * δ :=
          Finset.sum_le_sum fun i _ => by have := (S.ρ_mem i).2; linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  refine ⟨h2, h3, h3.trans ?_⟩
  gcongr
  exact Finset.card_le_univ _

end

open Classical in
/-- The marked components of E, those of the centres of the selected discs. -/
def marked : Finset (Set ℂ) := S.sel.image fun b => connectedComponentIn S.E b.1

/-- The marked components are the components that meet the dilations. -/
theorem mem_marked (hδ : 0 < δ) {z : ℂ} :
    connectedComponentIn S.E z ∈ S.marked ↔ ¬ Disjoint (connectedComponentIn S.E z) S.dil := by
  classical
  have hb0 : ∀ b ∈ S.sel, 0 < b.2 := fun b hb => hδ.trans_le (S.sel_heavy b hb).1
  have hsub : ∀ b ∈ S.sel, closedBall b.1 (S.R b) ⊆ S.E := fun b hb w hw => Or.inl (mem_iUnion₂.2 ⟨b, hb, hw⟩)
  have hR : ∀ b ∈ S.sel, 5 * b.2 ≤ S.R b := fun b hb => by have := (S.R_mem b hb).1; linarith
  constructor
  · intro h hd
    obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h
    have h1 : b.1 ∈ connectedComponentIn S.E z := by
      rw [← h]
      exact mem_connectedComponentIn (hsub b hb (mem_closedBall_self (by have := hR b hb; have := hb0 b hb; linarith)))
    exact disjoint_left.1 hd h1 (mem_iUnion₂.2 ⟨b, hb, mem_closedBall_self (by have := hb0 b hb; positivity)⟩)
  · intro h
    obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.1 h
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 hw'
    refine Finset.mem_image.2 ⟨b, hb, ?_⟩
    have h1 : closedBall b.1 (S.R b) ⊆ connectedComponentIn S.E z := by
      rw [connectedComponentIn_eq hw]
      exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
        (closedBall_subset_closedBall (hR b hb) hwb) (hsub b hb)
    exact (connectedComponentIn_eq (h1 (mem_closedBall_self (by have := hR b hb; have := hb0 b hb; linarith)))).symm

/-- **The marked components**: at most N/m in number, with projections to the real axis in intervals of total length at most
16 (N/L) r₀ log²(1/r₀) + 4Nδ. -/
theorem marked_le (hL : 0 < L) (hm : 0 ≤ m) (hδ : 0 < δ) (h0 : δ ≤ r₀) (hr : r₀ < Real.exp (-2)) :
    (S.marked.card : ℝ) * m ≤ Fintype.card ι ∧
    ∑ C ∈ S.marked, diam C ≤ 16 * (Fintype.card ι / L) * (r₀ * Real.log (1 / r₀) ^ 2) + 4 * Fintype.card ι * δ ∧
    ∃ a : Set ℂ → ℝ, ∀ C ∈ S.marked, Complex.re '' C ⊆ Icc (a C) (a C + diam C) := by
  classical
  refine ⟨?_, ?_, fun C => sInf (Complex.re '' C), fun C hC => ?_⟩
  · refine le_trans ?_ (S.card_le hL.le)
    gcongr
    exact Finset.card_image_le
  · refine (comp_diam_sum (T := S.idx) (c := cen p) (r := S.rad) (S.rad_nonneg hδ) fun C hC => ?_).trans
      (S.all_diam hδ hL hm h0 hr)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨b.1, by rw [S.E_eq]⟩
  · have hbd : Bornology.IsBounded C := by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hC
      exact S.isBounded_E.subset (connectedComponentIn_subset _ _)
    have h1 : ∀ x ∈ C, ∀ y ∈ C, x.re - y.re ≤ diam C := fun x hx y hy => by
      refine le_trans ?_ (dist_le_diam_of_mem hbd hx hy)
      rw [dist_eq_norm, ← Complex.sub_re]
      exact Complex.re_le_norm _
    rintro _ ⟨x, hx, rfl⟩
    have hbb : BddBelow (Complex.re '' C) := ⟨x.re - diam C, by rintro _ ⟨y, hy, rfl⟩; linarith [h1 x hx y hy]⟩
    refine ⟨csInf_le hbb ⟨x, hx, rfl⟩, ?_⟩
    have : x.re - diam C ≤ sInf (Complex.re '' C) :=
      le_csInf ⟨_, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; linarith [h1 x hx y hy])
    linarith

/-- Lines that avoid all discs (13b_precision.tex:312-314): each interval longer than 16 (N/L) r₀ log²(1/r₀) + 4Nδ contains the
real part of a vertical line and the height of a horizontal line that do not meet E. -/
theorem exists_line (hL : 0 < L) (hm : 0 ≤ m) (hδ : 0 < δ) (h0 : δ ≤ r₀) (hr : r₀ < Real.exp (-2)) {lam : ℝ}
    (h1 : 16 * (Fintype.card ι / L) * (r₀ * Real.log (1 / r₀) ^ 2) + 4 * Fintype.card ι * δ < lam) (a : ℝ) :
    (∃ x ∈ Ioo a (a + lam), ∀ z ∈ S.E, z.re ≠ x) ∧ ∃ y ∈ Ioo a (a + lam), ∀ z ∈ S.E, z.im ≠ y := by
  rw [S.E_eq]
  exact Trunc.exists_line (S.rad_nonneg hδ) ((S.all_diam hδ hL hm h0 hr).trans_lt h1) a

/-! ### The second scale -/

theorem disc_sub (hδ : 0 < δ) {i : ι} {z w : ℂ} (hw : w ∈ closedBall (p i) (S.ρ i)) (hw' : w ∈ connectedComponentIn S.E z) :
    p i ∈ connectedComponentIn S.E z ∧ closedBall (p i) (S.ρ i) ⊆ connectedComponentIn S.E z := by
  have hk : Sum.inr i ∈ S.idx := Finset.mem_disjSum.2 (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  have h1 : closedBall (p i) (S.ρ i) ⊆ connectedComponentIn S.E z := by
    rw [S.E_eq] at hw' ⊢
    exact disc_subset (c := cen p) (r := S.rad) hk hw hw'
  exact ⟨h1 (mem_closedBall_self (hδ.le.trans (S.ρ_mem i).1)), h1⟩

open Classical in
/-- The indices of the points in the component of z₀. -/
def inC (z₀ : ℂ) : Finset ι := Finset.univ.filter fun i => p i ∈ connectedComponentIn S.E z₀

/-- The union of discs of new radii ρ' about the points in the component of z₀. -/
def small (z₀ : ℂ) (ρ' : ι → ℝ) : Set ℂ := ⋃ i ∈ S.inC z₀, closedBall (p i) (ρ' i)

/-- **The second scale** (13b_precision.tex:335-350).  Let C be a component of E that meets no dilation, with s of the points.
Shrink the discs about these points to radii in [ε, 2ε), 2ε ≤ δ.  The new discs lie in C.  At the points of C outside their
interiors, in particular on the boundary of the new union, no point p_i is closer than ε, at most s points are closer than δ, and
such a point is the centre of no heavy disc.  The components of the new union have diameters at most 4sε. -/
theorem second (hδ : 0 < δ) {z₀ : ℂ} (hz₀ : Disjoint (connectedComponentIn S.E z₀) S.dil) {ε : ℝ} (hε : 0 < ε) (h2 : 2 * ε ≤ δ)
    {ρ' : ι → ℝ} (hρ : ∀ i, ρ' i ∈ Ico ε (2 * ε)) :
    S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ ∧
    frontier (S.small z₀ ρ') ⊆ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') ∧
    (∀ z ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ'), (∀ i, ε ≤ dist z (p i)) ∧
      (∀ r, (z, r) ∉ heavy p L m δ r₀) ∧ ∀ r < δ, cnt p z r ≤ (S.inC z₀).card) ∧
    ∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ 4 * (S.inC z₀).card * ε := by
  classical
  have hin : ∀ i, i ∈ S.inC z₀ ↔ p i ∈ connectedComponentIn S.E z₀ := fun i => by simp [inC]
  have hsub : S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ := iUnion₂_subset fun i hi => by
    have h3 := (S.disc_sub hδ (mem_closedBall_self (hδ.le.trans (S.ρ_mem i).1)) ((hin i).1 hi)).2
    exact (closedBall_subset_closedBall (((hρ i).2.le.trans h2).trans (S.ρ_mem i).1)).trans h3
  have hcl : IsClosed (S.small z₀ ρ') := (S.inC z₀).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  -- the points outside C are farther than δ from all points of C
  have hfar : ∀ z ∈ connectedComponentIn S.E z₀, ∀ i, p i ∉ connectedComponentIn S.E z₀ → δ ≤ dist z (p i) := fun z hz i hi => by
    by_contra h
    exact hi (S.disc_sub hδ (mem_closedBall.2 ((not_le.1 h).le.trans (S.ρ_mem i).1)) hz).1
  refine ⟨hsub, fun z hz => ⟨hsub (hcl.frontier_subset hz), hz.2⟩, fun z hz => ⟨fun i => ?_, ?_, fun r hr => ?_⟩, fun z => ?_⟩
  · by_cases hi : p i ∈ connectedComponentIn S.E z₀
    · by_contra h
      refine hz.2 (mem_interior.2 ⟨ball (p i) (ρ' i), fun w hw => mem_iUnion₂.2 ⟨i, (hin i).2 hi, ball_subset_closedBall hw⟩,
        isOpen_ball, ?_⟩)
      exact mem_ball.2 ((not_le.1 h).trans_le (hρ i).1)
    · exact le_trans (by linarith) (hfar z hz.1 i hi)
  · exact S.not_heavy hδ fun h => disjoint_left.1 hz₀ hz.1 h
  · refine Finset.card_le_card fun i hi => (hin i).2 ?_
    by_contra h
    exact absurd ((hfar z hz.1 i h).trans (Finset.mem_filter.1 hi).2) (not_le.2 hr)
  · have h3 := comp_diam (T := S.inC z₀) (c := p) (r := ρ') (fun i _ => hε.le.trans (hρ i).1) z
    refine h3.trans ?_
    calc _ ≤ ∑ _i ∈ S.inC z₀, 4 * ε := (Finset.sum_le_sum fun i _ => by have := (hρ i).2; linarith).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Discs

#print axioms Discs.nonempty
#print axioms Discs.dil_diam
#print axioms Discs.on_frontier
#print axioms Discs.comp_small
#print axioms Discs.marked_le
#print axioms Discs.exists_line
#print axioms Discs.second

end XXZ.AnnalsGibbs.TBA.Trunc
end
