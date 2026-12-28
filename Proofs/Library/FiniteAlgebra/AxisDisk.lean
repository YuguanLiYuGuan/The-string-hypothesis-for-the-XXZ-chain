import XXZ.PhaseThreeAxisGram
import XXZ.PhaseThreeNearTight
import XXZ.PhaseThreeAxis
import XXZ.PhaseThreeRadiusResult
import Mathlib.Analysis.Complex.JensenFormula

/-! Step 67 §1, Step 31 T1–T3 and exterior D.6.
    Work on a parameter disk and count all multiplicities of the
    saturated polynomial. The coordinate X=2Δ need only be analytic
    near a counted point. It may have a pole at the anchor.
    Mathlib's AnalyticOnNhd.sum_divisor_le replaces the reflected
    finite product proof of Step22Jensen.finite_jensen. -/

noncomputable section
open Polynomial Filter MeasureTheory Metric MeromorphicOn
open scoped Topology ENNReal Classical
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Near

variable {n : ℕ} {G : Set ℂ} {r R b : ℝ} {x f : ℂ → ℂ}

def sites (n : ℕ) (G : Set ℂ) : Finset ℂ :=
  (zeros n).toFinset.filter (fun z => z/2 ∈ G)

theorem joint_count (k : ℕ) (hg : MeasurableSet G) :
    (jointLaw k : Measure ℂ).real G =
      (∑ z ∈ sites (k+2) G, ((polyC (xxzPoly (k+2))).rootMultiplicity z : ℝ)) /
        (xxzPoly (k+2)).natDegree := by
  rw [jointLaw_real k hg,Finset.sum_multiset_map_count,sites,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : z/2 ∈ G <;> simp [zeros,nsmul_eq_mul,h]

/-- A subdisk in the parameter covers the part of the Δ-plane under
    consideration. Neither injectivity nor a nonzero derivative is
    needed for the upper bound. -/
def Covers (x : ℂ → ℂ) (r : ℝ) (G : Set ℂ) : Prop :=
  ∀ z : ℂ, z/2 ∈ G → ∃ t ∈ closedBall (0:ℂ) r, t ≠ 0 ∧ x t = z ∧ AnalyticAt ℂ x t

/-- The function here is normalized to one after removal of its
    leading power at the anchor. -/
structure Interpolant (n : ℕ) (x : ℂ → ℂ) (r R b : ℝ) where
  f : ℂ → ℂ
  anchor : f 0 = 1
  analytic : AnalyticOnNhd ℂ f (closedBall 0 R)
  bound : ∀ t ∈ sphere (0:ℂ) R, ‖f t‖ ≤ Real.exp b
  localData : ∀ t ∈ closedBall (0:ℂ) r, t ≠ 0 → Nonempty (Observations n x f t)

private theorem order_to_divisor {a : ℂ} {m : ℕ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h₀ : f 0 = 1)
    (ha : a ∈ closedBall (0:ℂ) r) (hm : (m : ℕ∞) ≤ analyticOrderAt f a) :
    (m : ℤ) ≤ divisor f (closedBall 0 r) a := by
  have h : (0:ℂ) ∈ closedBall (0:ℂ) r := mem_closedBall_self hr.le
  have hn := hf.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall (0:ℂ) r).isPreconnected h ha (by
      rw [(hf _ h).analyticOrderAt_eq_zero.mpr (by rw [h₀];exact one_ne_zero)]
      exact WithTop.zero_ne_top)
  rw [hf.divisor_apply ha]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hn
  rw [←hk] at hm ⊢
  have hmk : m ≤ k := by exact_mod_cast hm
  simpa using (Int.ofNat_le.mpr hmk)

private theorem sum_le_all (s : Finset ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    (∑ z ∈ s, divisor f (closedBall 0 r) z) ≤ ∑ᶠ z, divisor f (closedBall 0 r) z := by
  let v := divisor f (closedBall 0 r)
  have hv := v.finiteSupport (isCompact_closedBall _ _)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hv.toFinset)
    (by intro z hz;exact Finset.mem_union_right _ (hv.mem_toFinset.mpr hz))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun i _ _ => hf.divisor_nonneg i)

theorem Interpolant.count (d : Interpolant n x r R b)
    (hr : 0 < r) (hR : r < R) (hb : 0 ≤ b) (cover : Covers x r G) :
    ∑ z ∈ sites n G, ((polyC (xxzPoly n)).rootMultiplicity z : ℝ) ≤
      b / Real.log (R/r) := by
  have h0 : d.f 0 ≠ 0 := by rw [d.anchor];exact one_ne_zero
  have jr : 0 < |r| := by rwa [abs_of_pos hr]
  have jR : |r| < |R| := by rwa [abs_of_pos hr,abs_of_pos (hr.trans hR)]
  have j := AnalyticOnNhd.sum_divisor_le jr jR (Real.one_le_exp_iff.mpr hb)
    (f := d.f) (c := 0) (by rw [abs_of_pos (hr.trans hR)];exact d.analytic) h0
    (by rw [abs_of_pos (hr.trans hR)];exact d.bound)
  rw [abs_of_pos hr,d.anchor,norm_one,div_one,Real.log_exp] at j
  have small := d.analytic.mono (closedBall_subset_closedBall hR.le)
  have point (z) (hz : z ∈ sites n G) := cover z (Finset.mem_filter.mp hz).2
  choose! a ha hn eq hol using point
  have inj : Set.InjOn a (sites n G) := by
    intro z hz w hw e
    exact (eq z hz).symm.trans ((congrArg x e).trans (eq w hw))
  have atSite (z) (hz : z ∈ sites n G) :
      ((polyC (xxzPoly n)).rootMultiplicity z : ℤ) ≤ divisor d.f (closedBall 0 r) (a z) := by
    obtain ⟨o⟩ := d.localData (a z) (ha z hz) (hn z hz)
    have e := o.order_le (hol z hz) (small _ (ha z hz))
    rw [eq z hz] at e
    exact order_to_divisor hr small d.anchor (ha z hz) e
  have c := sum_le_all ((sites n G).image a) small
  rw [Finset.sum_image inj] at c
  have h := (Finset.sum_le_sum atSite).trans c
  refine le_trans ?_ j
  exact_mod_cast h

theorem Interpolant.mass {k : ℕ} {e : ℝ} (d : Interpolant (k+2) x r R (e*W (k+2)))
    (hr : 0 < r) (hR : r < R) (he : 0 ≤ e) (cover : Covers x r G) (hg : MeasurableSet G) :
    (jointLaw k : Measure ℂ).real G ≤ 8*e / Real.log (R/r) := by
  have w : 0 < W (k+2) := mul_pos (states_pos _) (by positivity)
  have dp : 0 < ((xxzPoly (k+2)).natDegree:ℝ) := by
    exact_mod_cast (xxzPoly_pos (n:=k+2) (by omega))
  have p := Real.log_pos ((one_lt_div hr).mpr hR)
  rw [joint_count k hg,div_le_iff₀ dp]
  apply (d.count hr hR (mul_nonneg he w.le) cover).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [mul_le_mul_of_nonneg_left (W_le_degree (k+2) (by omega)) he]) p.le

def DiskEstimate (G : Set ℂ) : Prop :=
  ∃ (x : ℂ → ℂ) (r R : ℝ) (e : ℕ → ℝ), 0 < r ∧ r < R ∧ Covers x r G ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 ≤ e n ∧
      Nonempty (Interpolant n x r R (e n * W n))

theorem DiskEstimate.vanishing (d : DiskEstimate G) (hg : MeasurableSet G) :
    Tendsto (fun k => (jointLaw k : Measure ℂ) G) atTop (𝓝 0) := by
  obtain ⟨x,r,R,e,hr,hR,cover,ht,ev⟩ := d
  have h := tendsto_add_atTop_nat 2
  have small : Tendsto (fun k => 8*e (k+2) / Real.log (R/r)) atTop (𝓝 0) := by
    simpa using ((ht.comp h).const_mul (8:ℝ)).div_const (Real.log (R/r))
  have real : Tendsto (fun k => (jointLaw k : Measure ℂ).real G) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => measureReal_nonneg)
    filter_upwards [h.eventually ev] with k hk
    exact hk.2.some.mass hr hR hk.1 cover hg
  simpa [Measure.real_def] using ENNReal.tendsto_ofReal real

theorem exclusion (h : ∀ z : ℂ, z.im = 0 → 1 < ‖z‖ → ‖z‖ ≤ coarseRadius →
    ∃ G : Set ℂ, IsOpen G ∧ z ∈ G ∧ DiskEstimate G) : AxisExclusion := by
  intro z hz h₁
  by_cases h₂ : ‖z‖ ≤ coarseRadius
  · obtain ⟨G,ho,hm,hd⟩ := h z hz h₁ h₂
    exact ⟨G,ho,hm,hd.vanishing ho.measurableSet⟩
  let G := {w : ℂ | coarseRadius < ‖w‖}
  have op : IsOpen G := isOpen_lt continuous_const continuous_norm
  refine ⟨G,op,lt_of_not_ge h₂,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with k
  change 0 = (((xxzPoly (k+2)).natDegree:ℝ≥0∞)⁻¹ •
    rootSum (zeros (k+2)) : Measure ℂ) G
  rw [smul_apply,rootSum_null op.measurableSet
    (fun y hy => not_lt.mpr (radiusBound (k+2) (by omega) y hy)),smul_zero]

end XXZ.Arithmetic.Axis
end
