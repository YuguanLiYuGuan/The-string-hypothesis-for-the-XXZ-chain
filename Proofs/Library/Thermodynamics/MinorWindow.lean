import XXZ.PhaseFourMinorRate
import XXZ.PhaseFourGAngleWindowLargest
import XXZ.PhaseFourDetGramBalance

/-! Step70_det (12) on an arbitrary subsequence. The two lists of
endpoint weights may be in unrelated orders. -/
noncomputable section
open Matrix Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume
open Angles

variable {n q b p a : ℕ → ℕ} {τ : ℕ → Measure ℝ} {x : ∀ i, Fin (q i) → ℝ}
  {l M α t β C : ℝ} {k : ℕ}

/-- n may be a subsequence of the lengths. -/
structure Centers (α : ℝ) (k : ℕ) (l M : ℝ) (τ : ℕ → Measure ℝ)
    (n : ℕ → ℕ) {q : ℕ → ℕ} (x : ∀ i, Fin (q i) → ℝ) : Prop where
  lower : 0 < l
  ordered : l ≤ M
  limit_mem : ∀ j < k, ∀ᵐ y ∂τ j, y ∈ Icc l M
  dominated : ∀ j < k, τ j ≤ (ordinaryRow α j).positive
  centers_mem : ∀ᶠ i in atTop, ∀ y, x i y ∈ Icc l M
  weak : ∀ g : ℝ →ᵇ ℝ,
    Tendsto (fun i => (∑ j, g (x i j))/n i) atTop
      (𝓝 (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, g y ∂(τ j)))

theorem Centers.tail (h : Centers α k l M τ n x) (ht : 0 ≤ t) :
    Tendsto (fun i => (∑ j, endpointTail t (x i j))/n i) atTop
      (𝓝 (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, endpointTail t y ∂(τ j))) := by
  obtain ⟨g,hg⟩ := endpointTail_bounded_extension h.lower h.ordered ht
  have he : (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, endpointTail t y ∂(τ j)) =
      ∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, g y ∂(τ j) := by
    refine Finset.sum_congr rfl fun j hj => congrArg (fun v : ℝ => (ordinaryRow α j).len*v) ?_
    refine integral_congr_ae ?_
    filter_upwards [h.limit_mem j (Finset.mem_range.mp hj)] with y hy
    exact (hg y hy).symm
  rw [he]
  refine (h.weak g).congr' ?_
  filter_upwards [h.centers_mem] with i hi
  exact congrArg (fun v : ℝ => v/n i) (Finset.sum_congr rfl fun j _ => hg _ (hi j))

theorem Centers.largest (h : Centers α k l M τ n x)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hβ : β ∈ Icc (0:ℝ) 1)
    (hb : Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (D : Finset (Fin (2*q i))) (e : Fin (2*q i) ≃ Fin (q i) × Bool),
      D.card ≤ 2*b i →
      (∑ j ∈ D, endpointWeight (x i (e j).1)) / n i < (8+20*C)*detOmega β + ε := by
  obtain ⟨t,ht,hcut⟩ := choose_endpoint_cut hC hβ hε
  have hs := prefix_endpointTail hα hρ hC ht τ h.dominated
  have he : 2*β*(1+2*t) + 2*(∑ j ∈ Finset.range k, (ordinaryRow α j).len *
      ∫ y, endpointTail t y ∂(τ j)) < (8+20*C)*detOmega β + ε := by linarith
  have hh := ((hb.const_mul 2).mul_const (1+2*t)).add ((h.tail ht).const_mul 2)
  filter_upwards [hh.eventually (gt_mem_nhds he)] with i hi D e hd
  have he' : D.map e.toEmbedding ⊆ Finset.univ ×ˢ Finset.univ := by
    intro j _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  have hx := endpoint_sublist Finset.univ (x i) ht he' (by simpa using hd : (D.map e.toEmbedding).card ≤ 2*b i)
  simp only [Finset.sum_map,Equiv.coe_toEmbedding] at hx
  refine lt_of_le_of_lt ?_ hi
  exact (div_le_div_of_nonneg_right hx (Nat.cast_nonneg (n i))).trans_eq (by ring)

def both (x : ∀ i, Fin (q i) → ℝ)
    (e f : ∀ i, Fin (2*q i) ≃ Fin (q i) × Bool) (i : ℕ) (j : Fin (2*q i)) :=
  endpointWeight (x i (e i j).1) + endpointWeight (x i (f i j).1)

theorem window_rate (h : Centers α k l M τ n x)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hβ : β ∈ Icc (0:ℝ) 1)
    (hb : Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β))
    (hn : Tendsto n atTop atTop)
    {A B : ℝ} (hA : 2 ≤ A) (hB : A ≤ B)
    (e f : ∀ i, Fin (2*q i) ≃ Fin (q i) × Bool)
    (w : ∀ i, Window (n i) (q i) (b i) (p i) (a i))
    (J : ∀ i, Matrix (Fin (n i + n i)) (Fin (n i + n i)) ℂ)
    (hc : ∀ᶠ i in atTop, Conditions (n i) (b i) A B (both x e f i)
      (J i) (w i).sourceMatrix (w i).targetMatrix)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, |log ‖(J i).det‖ + log (columns (w i).sourceMatrix) +
      log (rows (w i).targetMatrix)| / (n i:ℝ)^2 ≤
        (24*A+24*A*(8+20*C))*detOmega β + δ := by
  have hΩ : β ≤ detOmega β := by
    rcases hβ.1.eq_or_lt with h|h
    · rw [←h,detOmega_zero]
    exact le_mul_of_one_le_right h.le (le_add_of_nonneg_right (log_nonneg ((one_le_div h).mpr hβ.2)))
  have hsize (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop,
      ∀ D : Finset (Fin (2*q i)), D.card ≤ 2*b i →
        (∑ j ∈ D, both x e f i j)/n i ≤ 2*((8+20*C)*detOmega β) + ε := by
    filter_upwards [h.largest hα hC hρ hβ hb (half_pos he)] with i hi D hD
    simp only [both,Finset.sum_add_distrib,add_div]
    linarith only [hi D (e i) hD,hi D (f i) hD]
  filter_upwards [rate hn hA hB hc hb hsize hd] with i hi
  exact hi.trans (by linarith only [mul_le_mul_of_nonneg_left hΩ (show 0 ≤ A by linarith)])

end XXZ.Step70.Volume
end

