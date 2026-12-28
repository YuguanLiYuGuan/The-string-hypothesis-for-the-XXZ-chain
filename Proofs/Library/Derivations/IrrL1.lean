import AFOIrrFull
import AFOIrrFourier

/-! Uniform convergence on a compact set controls the integral over that set.
Outside it we use tightness of the explicit probability densities. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α : ℝ} {a : ℕ → ℝ}

theorem tail {f : ℝ → ℝ} (hf : Den f) {K : Set ℝ} (hk : MeasurableSet K) {ε : ℝ}
    (he : 0 < ε) (ht : dens f Kᶜ ≤ ENNReal.ofReal ε) :
    (∫ x in Kᶜ, f x) ≤ ε := by
  rw [dens, withDensity_apply _ hk.compl,
    ← ofReal_integral_eq_lintegral_ofReal hf.int.integrableOn (.of_forall hf.nonneg)] at ht
  exact (ENNReal.ofReal_le_ofReal_iff he.le).mp ht

theorem l1_mj (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) {j : ℕ} (hj : 1 ≤ j) {F : ℕ → BInt} {f : BInt}
    (hc : ConvOnCompacts (fun n => (F n).fn) f.fn)
    (hF : ∀ n x, |(F n).fn x| ≤ (mj (ha0 n) (ha2 n) j).fn x)
    (hf : ∀ x, |f.fn x| ≤ (mj hL.pos hL.le_half j).fn x) :
    Tendsto (fun n => ∫ x, |(F n).fn x - f.fn x|) atTop (𝓝 0) := by
  obtain ⟨μ, ht, heq⟩ := tight_mj hL ha0 ha2 ha hj
  have h₀ := den_mj hL.pos hL.le_half j
  have := h₀.finite
  have ht' := ht.union (isTightMeasureSet_singleton (μ := dens (mj hL.pos hL.le_half j).fn))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht'
    _ (ENNReal.ofReal_pos.mpr h4)
  have htk := tail h₀ hK.measurableSet h4 (hμ _ (.inr rfl))
  have hvol : 0 < volume.real K + 1 := by positivity
  let δ := (ε / 4) / (volume.real K + 1)
  have hd : 0 < δ := div_pos h4 hvol
  have hδ : δ * volume.real K ≤ ε/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
      (div_mul_cancel₀ _ hvol.ne').le
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc K hK
  filter_upwards [heq, Metric.tendstoUniformlyOn_iff.mp hu δ hd] with n hn h
  have hn' := hμ (μ n) (.inl (mem_range_self n))
  rw [hn] at hn'
  have h₁ := den_mj (ha0 n) (ha2 n) j
  have htn := tail h₁ hK.measurableSet h4 hn'
  let D := fun x => |(F n).fn x - f.fn x|
  have hi : Integrable D := ((F n).integrable.sub f.integrable).abs
  have hsmall : (∫ x in K, D x) ≤ ε / 4 := by
    refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      (f := D) (C := δ) ?_).trans hδ)
    intro x hx
    rw [Real.norm_of_nonneg (abs_nonneg _ : 0 ≤ D x)]
    have hx' := h x hx
    rw [dist_comm, Real.dist_eq] at hx'
    exact hx'.le
  have htail : (∫ x in Kᶜ, D x) ≤ ε/4 + ε/4 := by
    refine (integral_mono hi.integrableOn (h₁.int.integrableOn.add h₀.int.integrableOn)
      (fun x => (abs_sub _ _).trans (add_le_add (hF n x) (hf x)))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h₁.int.integrableOn h₀.int.integrableOn]
    exact add_le_add htn htk
  change dist (∫ x, D x) 0 < ε
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => abs_nonneg _),
    ← integral_add_compl hK.measurableSet hi]
  linarith

def particles (α b z : ℝ) (j : ℕ) : BInt := tot α b z j - hole α b z j

theorem particle_majorant (h0 : 0 < α) (h2 : α ≤ 1/2) (b z : ℝ) (j : ℕ) (x : ℝ) :
    |(particles α b z j).fn x| ≤ (mj h0 h2 j).fn x := by
  change |(tot α b z j).fn x - (hole α b z j).fn x| ≤ _
  exact abs_le.mpr ⟨by linarith [hole_le h0 h2 b z j x, tot_nonneg h0 h2 b z j x],
    by linarith [tot_le h0 h2 b z j x, hole_nonneg h0 h2 b z j x]⟩

theorem local_and_l1 (hL : IsLen α ⊤) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    ConvOnCompacts (fun n => (dev (a n) b z j).fn) (dev α b z j).fn ∧
    ConvOnCompacts (fun n => (tot (a n) b z j).fn) (tot α b z j).fn ∧
    ConvOnCompacts (fun n => (hole (a n) b z j).fn) (hole α b z j).fn ∧
    ConvOnCompacts (fun n => (particles (a n) b z j).fn) (particles α b z j).fn ∧
    Tendsto (fun n => ∫ x, |(tot (a n) b z j).fn x - (tot α b z j).fn x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |(hole (a n) b z j).fn x - (hole α b z j).fn x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |(particles (a n) b z j).fn x - (particles α b z j).fn x|) atTop (𝓝 0) := by
  obtain ⟨hl,ht,hh⟩ := full_local hL ha0 ha2 ha b z hj
  have hp : ConvOnCompacts (fun n => (particles (a n) b z j).fn) (particles α b z j).fn := by
    unfold ConvOnCompacts at ht hh ⊢
    exact ht.sub hh
  have hT {c : ℝ} (h0 : 0 < c) (h2 : c ≤ 1/2) (x : ℝ) :
      |(tot c b z j).fn x| ≤ (mj h0 h2 j).fn x := by
    rw [abs_of_nonneg (tot_nonneg h0 h2 b z j x)]; exact tot_le h0 h2 b z j x
  have hH {c : ℝ} (h0 : 0 < c) (h2 : c ≤ 1/2) (x : ℝ) :
      |(hole c b z j).fn x| ≤ (mj h0 h2 j).fn x := by
    rw [abs_of_nonneg (hole_nonneg h0 h2 b z j x)]; exact hole_le h0 h2 b z j x
  exact ⟨hl,ht,hh,hp,
    l1_mj hL ha0 ha2 ha hj (F := fun n => tot (a n) b z j) ht
      (fun n => hT (ha0 n) (ha2 n)) (hT hL.pos hL.le_half),
    l1_mj hL ha0 ha2 ha hj (F := fun n => hole (a n) b z j) hh
      (fun n => hH (ha0 n) (ha2 n)) (hH hL.pos hL.le_half),
    l1_mj hL ha0 ha2 ha hj (F := fun n => particles (a n) b z j) hp
      (fun n => particle_majorant (ha0 n) (ha2 n) b z j)
      (particle_majorant hL.pos hL.le_half b z j)⟩

#print axioms tail
#print axioms l1_mj
#print axioms particle_majorant
#print axioms local_and_l1
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
