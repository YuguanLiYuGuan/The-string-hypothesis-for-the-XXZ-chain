import StringsIX.PathUniform
import StringsIX.OpSegResult

/-! The inversion estimate determines the growth of B once the
growth of A/h_i is known. There is one exponent for each finite
collection of strict subsegments. The rates need not be uniform
in the path parameter. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Filter Finset
open scoped Topology
set_option maxHeartbeats 550000

namespace Data
variable {T α : Type} [TopologicalSpace T] (d : Data T α) {i j : ℕ}
  (hp : ∀ t, ∀ᶠ y in d.law t,
    ‖p (d.q t y) (d.h t y) i j - 1‖ ≤ Real.exp (-d.γ*d.s t y))

include hp in
theorem norm_rates (t : T) {x : ℝ}
    (hr : Rate (d.law t) (d.s t) (fun y => A (d.q t y) (d.h t y) i j / d.h t y i) x) :
    Rate (d.law t) (d.s t) (fun y => A (d.q t y) (d.h t y) i j) (d.H i + x) ∧
    Rate (d.law t) (d.s t) (fun y => B (d.q t y) (d.h t y) i j) (d.H j - x) := by
  have ht : Tendsto (fun y => p (d.q t y) (d.h t y) i j) (d.law t) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hp t) (d.tolerance t)
  have hn := ht.eventually_ne one_ne_zero
  have hz := (ht.norm.log (by simp)).div_atTop (d.scale t)
  have he := d.edge t i
  have hf := d.edge t j
  unfold Rate at *
  constructor
  · refine (he.add hr).congr' ?_
    filter_upwards [hn] with y hy
    obtain ⟨⟨hA,_⟩,hi,_⟩ := factors_ne hy
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi),sub_div]
    ring
  rw [← zero_add (d.H j-x)]
  refine (hz.add (hf.sub hr)).congr' ?_
  filter_upwards [hn] with y hy
  obtain ⟨⟨hA,hB⟩,hi,hj⟩ := factors_ne hy
  simp only [p,norm_div,norm_mul]
  rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB))
    (mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)),
    Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB),
    Real.log_mul (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj),
    Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi)]
  ring

include hp in
theorem pair_of_rate (hij : i < j) {R : T → ℝ} (hc : Continuous R)
    (h₀ : R d.start = weight (j-i) * (d.H j - d.H i))
    (hr : ∀ t, Rate (d.law t) (d.s t)
      (fun y => A (d.q t y) (d.h t y) i j / d.h t y i) (R t)) :
    ∃ e : d.Pair i j, ∀ t, e.a t - d.H i = R t := by
  refine ⟨⟨hij,fun t => d.H i + R t,fun t => d.H j - R t,
    continuous_const.add hc,continuous_const.sub hc,?_,?_,
    fun t => (d.norm_rates hp t (hr t)).1,fun t => (d.norm_rates hp t (hr t)).2,hp⟩,
    fun t => add_sub_cancel_left _ _⟩
  · rw [h₀,origin]; ring
  rw [h₀,origin]; ring

end Data

namespace Plane.Family
variable {T : Type} [TopologicalSpace T] {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  (f : Family T ι) {z : Point} {D b N : ℕ} {I : Point → ℝ} {t : T}

def Forward (t : T) (D : ℕ) (I : Point → ℝ) (z : Point) : Prop :=
  (D = 1 → I z = 0) ∧
  ∀ b i j : ℕ, i+1 < j → Strict (shifted (H f.e.α z) b) i j →
    ∃ R : T → ℝ, Continuous R ∧
      R f.start = weight (j-i) * (shifted (H f.e.α z) b j - shifted (H f.e.α z) b i) ∧
      (∀ u, Rate (Prob.large (f.w u)) f.scale (fun y =>
        A (f.q u y (initial f.e.α z b)) (f.h y.1 (initial f.e.α z b)) i j /
          f.h y.1 (initial f.e.α z b) i) (R u)) ∧
      (i = b → j = b+D → R t = I z)

def CloseAt (z : Point) (b i j : ℕ) (γ : ℝ) : Prop :=
  ∀ u, ∀ᶠ y in Prob.large (f.w u),
    ‖p (f.q u y (initial f.e.α z b)) (f.h y.1 (initial f.e.α z b)) i j - 1‖ ≤
      Real.exp (-γ*f.scale y)

def InversionAt (z : Point) : Prop :=
  ∀ b i j : ℕ, Strict (shifted (H f.e.α z) b) i j →
    ∃ γ, 0 < γ ∧ f.CloseAt z b i j γ

def TerminalAt (n : ℕ) (z : Point) : Prop :=
  ∀ b : ℕ, Strict (shifted (H f.e.α z) b) 0 n →
    ∃ γ : ℝ, 0 < γ ∧ ∀ u, ∀ᶠ y in Prob.large (f.w u),
      let q := f.q u y (initial f.e.α z b)
      let h := f.h y.1 (initial f.e.α z b)
      ‖C q h 0 n / h 0‖ + ‖C q h 0 n / h n‖ ≤ 28*Real.exp (-γ*f.scale y)

theorem combine (hz : z.1 ≠ 0) (h : f.InversionAt z) (hr : f.Forward t D I z)
    (b N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (γ : ℝ) (hγ : 0 < γ), γ ≤ δ ∧ Estimates t D b N (I z) (f.data z hz b γ hγ) := by
  classical
  let K := (range (N+1) ×ˢ range (N+1)).filter fun u =>
    Strict (shifted (H f.e.α z) b) u.1 u.2
  have hs (u : ℕ × ℕ) : ∃ γ : ℝ, 0 < γ ∧ (u ∈ K → f.CloseAt z b u.1 u.2 γ) := by
    by_cases hu : u ∈ K
    · obtain ⟨γ,hγ,hp⟩ := h b u.1 u.2 (mem_filter.mp hu).2
      exact ⟨γ,hγ,fun _ => hp⟩
    exact ⟨1,one_pos,fun hu' => (hu hu').elim⟩
  choose c hc hc' using hs
  obtain ⟨a,ha,ha'⟩ := positive_finite K c (fun u _ => hc u)
  let γ := min δ a
  have hγ : 0 < γ := lt_min hδ ha
  let d := f.data z hz b γ hγ
  refine ⟨γ,hγ,min_le_left _ _,?_⟩
  intro i j hj hij
  have hlt := hij.1
  have hm : (i,j) ∈ K := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hij⟩
  have hp (u : T) : ∀ᶠ y in d.law u,
      ‖p (d.q u y) (d.h u y) i j - 1‖ ≤ Real.exp (-d.γ*d.s u y) := by
    filter_upwards [hc' (i,j) hm u] with y hy
    exact hy.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg ((min_le_right _ _).trans (ha' _ hm))) (Nat.cast_nonneg _)))
  by_cases he : j=i+1
  · have hl (u : T) : Rate (d.law u) (d.s u)
        (fun y => A (d.q u y) (d.h u y) i j / d.h u y i) 0 := by
      unfold Rate
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp u,(d.tolerance u).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
        with y hy hδ'
      have hn := p_near hy hδ'.le
      obtain ⟨⟨hq,_⟩,hq',_⟩ := endpoints_ne hn
      rw [A,he,F_edge _ hq hq',div_self (factors_ne hn).2.1,norm_one,Real.log_one,zero_div]
    obtain ⟨e,hE⟩ := d.pair_of_rate hp hlt (R:=fun _ => 0) continuous_const
      (by simp [he,weight]) hl
    refine ⟨e,?_⟩
    intro hi hk
    subst i
    exact (hE t).trans (hr.1 (by omega)).symm
  obtain ⟨R,hc,h0,hl,hi⟩ := hr.2 b i j (by omega) hij
  obtain ⟨e,hE⟩ := d.pair_of_rate hp hlt hc h0 hl
  refine ⟨e,?_⟩
  intro h₁ h₂
  subst i
  exact (hE t).trans (hi rfl h₂)

theorem along_of_inversion (h : f.InversionAt z) (hr : f.Forward t D I z) :
    f.Along t D I z := by
  intro hz b j _ _ _
  obtain ⟨γ,hγ,_,he⟩ := f.combine hz h hr b j one_pos
  exact ⟨γ,hγ,he⟩

theorem around_of_inversion (h : f.InversionAt z) (hx : f.TerminalAt N z)
    (hr : f.Forward t D I z) : f.Around t N D I z := by
  intro hz b _ _ hs
  obtain ⟨δ,hδ,hc⟩ := hx b hs
  obtain ⟨γ,hγ,hle,he⟩ := f.combine hz h hr b N hδ
  refine ⟨γ,hγ,he,?_⟩
  filter_upwards [hc t] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hle) (Nat.cast_nonneg _))) (by norm_num))

#print axioms XXZ.StringsIX.Segment.Data.pair_of_rate
#print axioms XXZ.StringsIX.Segment.Plane.Family.combine
#print axioms XXZ.StringsIX.Segment.Plane.Family.along_of_inversion
#print axioms XXZ.StringsIX.Segment.Plane.Family.around_of_inversion
end Plane.Family
end XXZ.StringsIX.Segment
end
