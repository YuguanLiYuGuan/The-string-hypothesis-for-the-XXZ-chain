import Original56.PathEvents
import Bridge.CluLink
import AnnalsGibbs.ClaudeTBAGapC25

/-!
A point x + iy of the ClaudeTBA coordinates as a point of StringsIX, the edges and the Baxter polynomials at it, and the
inputs of the path argument for the chains (09_segments.tex:102-106, 131-137).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.Sel
open Bridge Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Coeff Fixed)
open Gibbs.Bond (pressure)
open XXZ.StringsIX (Prob.Weights Prob.large)
open XXZ.StringsIX.Resonance.Opp
open XXZ.StringsIX.Resonance.Model (BergamaschiChen linkTemperature linkTemperature_pos)
open XXZ.StringsIX.Segment.Plane (Schedule Index spectral)
open Step61.Site.Fusion.Spin.MetricForm
open Product.ScalarQuotient (Interior)

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩


section Point
variable (per : Bool) (α a g : ℝ)

/-- h_l of (eq:edge) at w = x + i(π+s), where the edge l has the height π + s + 2lπα. -/
def eA (L : ℕ) (p : ℝ × ℝ) (l : ℕ) : ℂ :=
  (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL (p.1, π + p.2))

/-- Q_l at the same point for the Baxter polynomial with the coefficients c. -/
def qA {N : ℕ} (c : Fin (N+1) → ℂ) (p : ℝ × ℝ) (l : ℕ) : ℂ :=
  Bax.poly Complex.sinh Complex.cosh c (ends per a g) (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)

/-- The number rL. -/
def nA (L : ℕ) : ℝ := (((ends per a g).r * L : ℕ) : ℝ)

theorem nA_tendsto : Tendsto (nA per a g) atTop atTop := tendsto_natCast_atTop_atTop.comp (ends per a g).tendsto_rL

end Point

/-- The point (x, π + s) of ℝ × ℝ/2πℤ. -/
def ptOf (p : ℝ × ℝ) : Rows.Pt := (p.1, ((p.2 + π : ℝ) : AddCircle (2 * π)))

theorem height_pt (α : ℝ) (p : ℝ × ℝ) (l : ℕ) : StringsIX.Segment.Plane.H (π*α) (ptOf p) l = hT α p.1 p.2 l := by
  have e1 : ptOf p = Primitive.cylindrical (wL (p.1, π + p.2)) := by
    have h1 : (wL (p.1, π + p.2)).re = p.1 := by simp [wL]
    have h2 : (wL (p.1, π + p.2)).im = p.2 + π := by simp [wL, add_comm]
    unfold ptOf Primitive.cylindrical
    rw [h1, h2]
  have e2 : wL (p.1, π + p.2) / 2 + l * ((π * α : ℝ) * Complex.I) =
      (p.1 + (π + (p.2 + 2 * l * (π*α)) : ℝ) * Complex.I) / 2 := by
    unfold wL; push_cast; ring
  rw [e1, Rows.height_eq']
  unfold Ang.edgeH Ang.hT
  rw [e2, Ang.log_sinh_Th]

theorem shifted_pt (α : ℝ) (p : ℝ × ℝ) :
    StringsIX.Segment.shifted (StringsIX.Segment.Plane.H (π*α) (ptOf p)) 0 = hT α p.1 p.2 := by
  funext l
  rw [StringsIX.Segment.shifted, Nat.cast_zero, sub_zero, height_pt]

/-- Functions that get a sign under w ↦ w + u get a common sign under w ↦ w + nu. -/
theorem zshift {ι : Type*} {f : ι → ℂ → ℂ} {ε u : ℂ} (hε : ε * ε = 1) (h : ∀ i w, f i (w + u) = ε * f i w) (n : ℤ) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ i w, f i (w + n * u) = c * f i w := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, one_mul 1, fun i w => by rw [Int.cast_zero, zero_mul, add_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc, h2⟩ := ih
    refine ⟨ε * c, by linear_combination (c * c) * hε + hc, fun i w => ?_⟩
    rw [show w + (((n : ℤ) + 1 : ℤ) : ℂ) * u = w + ((n : ℤ) : ℂ) * u + u by push_cast; ring, h, h2, mul_assoc]
  | pred n ih =>
    obtain ⟨c, hc, h2⟩ := ih
    refine ⟨ε * c, by linear_combination (c * c) * hε + hc, fun i w => ?_⟩
    have h3 := h i (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * u)
    rw [show w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * u + u = w + ((-(n : ℤ) : ℤ) : ℂ) * u by push_cast; ring, h2] at h3
    linear_combination (-(f i (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * u))) * hε - ε * h3

theorem poly_sign (e : Lim.Ends) {M : ℕ} (c : Fin (M+1) → ℂ) : ∃ ε : ℂ, ε * ε = 1 ∧ ∀ w,
    Bax.poly Complex.sinh Complex.cosh c e (w + 2 * (π * Complex.I)) = ε * Bax.poly Complex.sinh Complex.cosh c e w := by
  have h1 : ∀ w : ℂ, (w + 2 * (π * Complex.I))/2 = w/2 + π * Complex.I := fun w => by ring
  cases e with
  | per tw h =>
    refine ⟨(-1) ^ M, by rw [← mul_pow]; norm_num, fun w => ?_⟩
    simp only [Bax.poly, h1, Bax.sh_pi, Bax.ch_pi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : (j:ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
    have h4 : (-1:ℂ) ^ M = (-1) ^ (j:ℕ) * (-1) ^ (M - (j:ℕ)) := by rw [← pow_add, Nat.add_sub_cancel' h3]
    rw [h4, neg_pow (Complex.sinh _), neg_pow (Complex.cosh _)]; ring
  | op gm gp =>
    refine ⟨1, one_mul 1, fun w => ?_⟩
    simp only [Bax.poly, h1, Bax.sh_pi, neg_sq, one_mul]

theorem spectral_lift (p : ℝ × ℝ) : ∃ n : ℤ, 2 * spectral (ptOf p) = wL (p.1, π + p.2) + n * (2 * (π * Complex.I)) := by
  have h2 := StringsIX.Segment.Plane.spectral_im (ptOf p)
  have h3 : ((2 * (spectral (ptOf p)).im - (p.2 + π) : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [AddCircle.coe_sub, h2]; exact sub_self _
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).1 h3
  rw [zsmul_eq_mul] at hn
  have h5 : 2 * (spectral (ptOf p)).im = π + p.2 + n * (2 * π) := by linarith
  have h6 : 2 * (spectral (ptOf p)).re = p.1 := StringsIX.Segment.Plane.spectral_re (ptOf p)
  have h7 := congrArg (fun r : ℝ => (r : ℂ)) h5
  have h8 := congrArg (fun r : ℝ => (r : ℂ)) h6
  push_cast at h7 h8
  refine ⟨n, ?_⟩
  rw [← Complex.re_add_im (spectral (ptOf p)),
    show wL (p.1, π + p.2) = (p.1 : ℂ) + ((π + p.2 : ℝ) : ℂ) * Complex.I from rfl]
  push_cast
  linear_combination h8 + Complex.I * h7

section Sample
variable {per : Bool} {α a g : ℝ} (G : General.Frames per (π*α) a g) {T : Type} [TopologicalSpace T] (d : Schedule T) (r₀ : T)

theorem sample_pt (τ : T) (y : Sigma Index) (p : ℝ × ℝ) : ∃ c ς : ℂ, c * c = 1 ∧ ς * ς = 1 ∧ ∀ l : ℕ,
    (G.chain d r₀).h y.1 (spectral (ptOf p)) l = c * eA per α a g y.1 p l ∧
    (G.chain d r₀).q τ y (spectral (ptOf p)) l = ς * qA per α a g (G.Q y.1 y.2.1 y.2.2) p l := by
  obtain ⟨n, hn⟩ := spectral_lift p
  obtain ⟨c, hc, h1⟩ := zshift
    (f := fun (l : ℕ) w => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) y.1 l w)
    (Bax.sgn_sq y.1 (ends per a g)) (fun l w => Bax.h_pi (ends per a g) _ l w) n
  obtain ⟨ε, hε, h2⟩ := poly_sign (ends per a g) (G.Q y.1 y.2.1 y.2.2)
  obtain ⟨ς, hς, h3⟩ := zshift
    (f := fun _ : Unit => Bax.poly Complex.sinh Complex.cosh (G.Q y.1 y.2.1 y.2.2) (ends per a g)) hε (fun _ w => h2 w) n
  refine ⟨c, ς, hc, hς, fun l => ⟨?_, ?_⟩⟩
  · have e1 : (G.chain d r₀).h y.1 (spectral (ptOf p)) l =
        (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) y.1 l (2 * spectral (ptOf p)) := by
      cases per
      · exact edge_op (π*α) a g y.1 _ l
      · exact edge_per (π*α) a y.1 _ l
    rw [e1, hn]
    exact h1 l _
  · have e2 : (G.chain d r₀).q τ y (spectral (ptOf p)) l = Bax.poly Complex.sinh Complex.cosh (G.Q y.1 y.2.1 y.2.2)
        (ends per a g) (2 * spectral (ptOf p) + General.Frames.displacement (π*α) l) := by
      refine (G.plane_samples d r₀ τ y (ptOf p) l).trans ?_
      unfold General.Frames.qSample
      cases per <;> rfl
    have e3 : 2 * spectral (ptOf p) + General.Frames.displacement (π*α) l =
        (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I) + n * (2 * (π * Complex.I)) := by
      rw [hn]; unfold General.Frames.displacement; push_cast; ring
    rw [e2, e3]
    exact h3 () _

variable (p : ℝ × ℝ) (hz : (ptOf p).1 ≠ 0) {γ : ℝ} (hγ : 0 < γ)

/-- The data of `StringsIX.Segment.Data.select_small` for the chain at the point p. -/
abbrev dat : StringsIX.Segment.Data T (Sigma Index) := (G.chain d r₀).data (ptOf p) hz 0 γ hγ

theorem dat_start : (dat G d r₀ p hz hγ).start = r₀ := by cases per <;> rfl

theorem dat_H : (dat G d r₀ p hz hγ).H = hT α p.1 p.2 := by
  change StringsIX.Segment.shifted (StringsIX.Segment.Plane.H (G.chain d r₀).e.α (ptOf p)) 0 = _
  rw [G.plane_angle d r₀, shifted_pt]

theorem sample_data (τ : T) (y : Sigma Index) : ∃ c ς : ℂ, c * c = 1 ∧ ς * ς = 1 ∧
    (dat G d r₀ p hz hγ).h τ y = (fun l => c * eA per α a g y.1 p l) ∧
    (dat G d r₀ p hz hγ).q τ y = (fun l => ς * qA per α a g (G.Q y.1 y.2.1 y.2.2) p l) ∧
    (dat G d r₀ p hz hγ).s τ y = nA per a g y.1 := by
  obtain ⟨c, ς, hc, hς, h⟩ := sample_pt G d r₀ τ y p
  have e : StringsIX.Segment.Plane.initial (G.chain d r₀).e.α (ptOf p) 0 = spectral (ptOf p) :=
    StringsIX.Segment.Plane.start_zero _ _
  refine ⟨c, ς, hc, hς, funext fun l => ?_, funext fun l => ?_, ?_⟩
  · change (G.chain d r₀).h y.1 (StringsIX.Segment.Plane.initial (G.chain d r₀).e.α (ptOf p) 0) l = _
    rw [e]; exact (h l).1
  · change (G.chain d r₀).q τ y (StringsIX.Segment.Plane.initial (G.chain d r₀).e.α (ptOf p) 0) l = _
    rw [e]; exact (h l).2
  · change (((G.chain d r₀).m y.1 : ℕ) : ℝ) = _
    rw [G.plane_scale d r₀ y.1]
    unfold nA
    cases per <;> rfl

variable {p hz hγ}

/-- From the abstract data to the chain, for properties that do not depend on the signs of all h_l and all Q_l. -/
theorem transfer (τ : T) {R : ℝ → (ℕ → ℂ) → (ℕ → ℂ) → Prop}
    (hR : ∀ (N : ℝ) (h Q : ℕ → ℂ) (c ς : ℂ), c * c = 1 → ς * ς = 1 → R N (fun l => c * h l) (fun l => ς * Q l) → R N h Q)
    (h : ∀ᶠ y in (dat G d r₀ p hz hγ).law τ,
      R ((dat G d r₀ p hz hγ).s τ y) ((dat G d r₀ p hz hγ).h τ y) ((dat G d r₀ p hz hγ).q τ y)) :
    Likely (pathLaw G d τ) fun L ω => R (nA per a g L) (eA per α a g L p) (qA per α a g (G.Q L (d.m τ L) ω) p) := by
  refine (likely_iff G d τ
    (P := fun y => R (nA per a g y.1) (eA per α a g y.1 p) (qA per α a g (G.Q y.1 y.2.1 y.2.2) p))).1 ?_
  have e : (dat G d r₀ p hz hγ).law τ = Prob.large (G.activeWeights d τ) := congrArg Prob.large (G.chain_w d r₀ τ)
  rw [← e]
  filter_upwards [h] with y hy
  obtain ⟨c, ς, hc, hς, e1, e2, e3⟩ := sample_data G d r₀ p hz hγ τ y
  rw [e1, e2, e3] at hy
  exact hR _ _ _ c ς hc hς hy

end Sample

section Generic
open StringsIX.Segment StringsIX.Segment.Plane

/-- The inputs of the path argument at one point of a family of samples. -/
theorem forward_point {T : Type} [TopologicalSpace T] {ι : ℕ → Type} [∀ L, Fintype (ι L)] {J : ℕ → T → Point → ℝ}
    {f : Family T ι} {S R : Sigma ι → ℂ → ℕ → ℂ} {z : Point} (hS : f.Represents S) (hR : f.RepresentsRight R)
    (hs : f.Strips) (hz : z.1 ≠ 0) (hq : f.Regular z)
    (hv : ∀ x : Point, x.1 ≠ 0 → ∀ M, StringsIX.Segment.Plane.test f.e.α (M+2) x → f.Vertical S R J x M) :
    f.InversionAt z ∧ ∃ I, f.Forward f.start 1 I z := by
  have hf (n : ℤ) : f.Single (StringsIX.Segment.Plane.normalized J) (StringsIX.Segment.Plane.slide f.e.α n z) :=
    Family.single_point hS hR hs hz (hs.move.regular hz hq n) (hv _ hz)
  exact ⟨hs.inversion hz hq, _, hs.move.forward hz hf f.start 1⟩

end Generic

theorem sinh_ne {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := by
  rw [mul_comm, Complex.sinh_mul_I]
  refine mul_ne_zero ?_ Complex.I_ne_zero
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h1), Real.pi_pos])).ne'

section Path
variable {per : Bool} {α a g : ℝ} (G : General.Frames per (π*α) a g) (h0 : 0 < α) (h1 : α ≤ 1/2) {T : Type} [TopologicalSpace T]
  [PreconnectedSpace T] {d : Schedule T} {r₀ : T} {zf νf : T → ℝ} (ht : General.Thermal d r₀ (π*α) zf νf)
include h0 h1 ht

/-- At almost every point no edge h_l and no Q_l vanishes, for all lengths, sectors and joint eigenvectors. -/
theorem regular_path : ∀ᵐ p : ℝ × ℝ, (∀ L l, eA per α a g L p l ≠ 0) ∧
    ∀ (y : Sigma Index) (l : ℕ), qA per α a g (G.Q y.1 y.2.1 y.2.2) p l ≠ 0 := by
  have hp0 : 0 ≤ π * α := (mul_pos Real.pi_pos h0).le
  have a1 := Rows.ae_plane (G.plane_regular d r₀ (μ := General.horizontal) (η := General.angular)) π
  have a3 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  filter_upwards [a1, a3] with p p1 p3
  have hz : (ptOf p).1 ≠ 0 := p3
  have hq : (G.chain d r₀).Regular (ptOf p) := p1
  have hs : (G.chain d r₀).Strips := by
    cases per
    · exact G.table.open_strips d r₀ G.opens hp0
    · exact G.table.periodic_strips d r₀ G.twisted
  refine ⟨fun L l h => ?_, fun y l h => ?_⟩
  · obtain ⟨c, ς, -, -, e⟩ := sample_pt G d r₀ r₀ ⟨L, d.m r₀ L, Classical.arbitrary _⟩ p
    exact hs.edge L _ (StringsIX.Segment.Plane.spectral_off hz) l
      ((e l).1.trans ((congrArg (fun u => c * u) h).trans (mul_zero c)))
  · obtain ⟨c, ς, -, -, e⟩ := sample_pt G d r₀ r₀ y p
    have h2 := hq r₀ y 0 l
    rw [StringsIX.Segment.Plane.start_zero] at h2
    exact h2 ((e l).2.trans ((congrArg (fun u => ς * u) h).trans (mul_zero ς)))

/-- At almost every point all inputs of the path argument hold, with one exponent for all parameters. -/
theorem comparisons_path : ∀ᵐ p : ℝ × ℝ, ∀ J : ℕ, ∃ (hz : (ptOf p).1 ≠ 0) (γ : ℝ) (hγ : 0 < γ), ∀ i j, j ≤ J →
    StrictSeg (hT α p.1 p.2) i j → StringsIX.Segment.Data.Comparisons (dat G d r₀ p hz hγ) i j := by
  have hn := sinh_ne h0 h1
  have hp0 : 0 ≤ π * α := (mul_pos Real.pi_pos h0).le
  have hc : ∀ r, BergamaschiChen (linkTemperature (d.coupling r) (zf r) (Real.cos (π*α))) :=
    fun r => Clu.bergamaschiChen _ (linkTemperature_pos _ _ _)
  have a1 := Rows.ae_plane (G.plane_regular d r₀ (μ := General.horizontal) (η := General.angular)) π
  have a2 := Rows.ae_plane (StringsIX.Segment.Plane.periodic_heights General.horizontal General.angular (π*α)) π
  have a3 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))
  filter_upwards [a1, a2, a3] with p p1 p2 p3 J
  have hz : (ptOf p).1 ≠ 0 := p3
  have hq : (G.chain d r₀).Regular (ptOf p) := p1
  have hs : ∃ s : ℤ, ∀ i j : ℤ,
      StringsIX.Segment.Plane.H (π*α) (ptOf p) i = StringsIX.Segment.Plane.H (π*α) (ptOf p) j ↔ s ∣ i - j := ⟨_, p2⟩
  obtain ⟨s, hs⟩ := hs
  have key : (G.chain d r₀).InversionAt (ptOf p) ∧ ∃ I, (G.chain d r₀).Forward (G.chain d r₀).start 1 I (ptOf p) := by
    cases per
    · exact forward_point (G.table.open_represents d r₀ G.opens) (G.table.open_right d r₀ G.opens)
        (G.table.open_strips d r₀ G.opens hp0) hz hq (fun _ hu _ hv => G.open_integral hn hp0 ht (.inl hc) hu hv)
    · exact forward_point (G.table.periodic_represents d r₀ G.twisted) (G.table.periodic_right d r₀ G.twisted)
        (G.table.periodic_strips d r₀ G.twisted) hz hq (fun _ hu _ hv => G.periodic_integral hn hp0 ht (.inl hc) hu hv)
  obtain ⟨k1, I, k2⟩ := key
  obtain ⟨γ, hγ, -, h⟩ := (G.chain d r₀).combine hz k1 k2 0 J one_pos
  have e := dat_H G d r₀ p hz hγ
  refine ⟨hz, γ, hγ, fun i j hj hij => ⟨?_, ?_, fun x y _ hy hxy => ⟨(h x y (hy.trans hj) hxy).choose⟩⟩⟩
  · rw [e]; exact hij
  · have h6 : StringsIX.Segment.Strict
        (StringsIX.Segment.shifted (StringsIX.Segment.Plane.H (π*α) (ptOf p)) 0) i j := by rw [shifted_pt]; exact hij
    have h7 := StringsIX.Segment.Plane.interior_distinct hs h6
    rw [shifted_pt] at h7
    rw [e]; exact h7

end Path

end XXZ.AnnalsGibbs.TBA.Original.Sel
end
