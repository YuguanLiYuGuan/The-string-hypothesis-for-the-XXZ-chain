import XXZ.PhaseFourGAnglePotentialCentres

/-! Step 70, step70_assignment.md §§4–5. Pass from a family of
good centres at any given accuracy to a single finite choice per
physical character. This choice uses only the chain at that length.
The error incurred by minimizing the floor of the rescaled discrepancy
is at most one centre. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Assignment.Discs Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M c δ ε a : ℝ} {n j : ℕ} {t : Contour.Extension α}
  {β : ℕ → ℝ} (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem approximate (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l-2*δ) (hM : l ≤ M) (hδ : 0 < δ)
    (hf : Fusion.Band.Small d w α) (he : 0 < ε) :
    let t := atRow hα hi j
    ∀ᶠ n in atTop, ∃ I : Finset ℝ,
      (∀ x ∈ I, GoodCentre d w t n (l-2*δ) (M+2*δ) x) ∧
      |(I.card:ℝ)/n - targetRow α l M j| < ε := by
  let t := atRow hα hi j
  have hlocal := localError_of_small d w hf
  obtain ⟨D,_,hcover⟩ := actual_cover d w hα hi j hβ hm hi' hc ht ho hl hM hδ hlocal
  have hM' : l-2*δ ≤ M+2*δ := by linarith
  obtain ⟨ρ,c',C,hρ,hc',hC,hband⟩ := band_actual d w hα hi j hβ hm hi' hl hM' hlocal ho
  have hw := sample_roots d w hα hi hβ hm hi' hc ht ho
  let b := min (ρ/2) δ
  have hb : 0 < b := lt_min (half_pos hρ) hδ
  have hb' : b ≤ δ := min_le_right _ _
  have hb'' : b < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  let h := min b (c'*b/C)
  have hh : 0 < h := lt_min hb (div_pos (mul_pos hc' hb) hC)
  have hd : 0 < ε/3 := by positivity
  have hsmall (x : ℝ) (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*r ≤ x := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hx))]
      with r hr
    have hr' : r < x/2 := hr
    linarith
  obtain ⟨r,hmain,hr,hh',hL,hH⟩ := (hcover.and ((hsmall δ hδ).and ((hsmall h hh).and
    ((rectangle_squeeze hα hi hw l M (leftLine α j) hd).and
      (rectangle_squeeze hα hi hw l M (rightLine α j) hd))))).exists
  have hradius : Tendsto (fun R => 20*(2*C)*Family.bigCoeff D*radiusCost R)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using radiusCost_limit.const_mul (20*(2*C)*Family.bigCoeff D)
  obtain ⟨R,hR,hR'⟩ := (hmain.and (hradius.eventually_lt_const hd)).exists
  have h₀ := ComponentTable.coverError_limit (Family.bigCoeff D) (Family.smallCoeff D) (2*C) R
  filter_upwards [hR,hL,hH,h₀.eventually_lt_const hR',hband,
    small_diameter 0 (2*C) (by positivity),component_size (2*Family.smallCoeff D)]
    with n hcov hl' hh'' he' hband' hsmall' hsize
  obtain ⟨I,L,H,hI,hL',hH',hdiff⟩ := hcov.centres d w hband' hr hh' hb hb' hb''
    (by linarith) hsize
  refine ⟨I,hI,?_⟩
  have h₁ := abs_lt.mp (hl' L hL'.1 hL'.2)
  have h₂ := abs_lt.mp (hh'' H hH'.1 hH'.2)
  have h₃ := abs_lt.mp (hdiff.trans_lt he')
  rw [←candidate_line_targetRow hα hi,abs_lt]
  constructor <;> linarith

theorem choose_centres (P : ℝ → Prop) (q : ℝ) (n : ℕ) :
    ∃ I : Finset ℝ, (∀ x ∈ I, P x) ∧
      ∀ J : Finset ℝ, (∀ x ∈ J, P x) →
        |(I.card:ℝ) - n*q| < |(J.card:ℝ) - n*q| + 1 := by
  let f := fun I : Finset ℝ => |(I.card:ℝ) - n*q|
  let A := fun k : ℕ => ∃ I : Finset ℝ, (∀ x ∈ I, P x) ∧ ⌊f I⌋₊ = k
  have ha : ∃ k, A k := ⟨_,∅,by simp,rfl⟩
  obtain ⟨I,hI,hi⟩ := Nat.find_spec ha
  refine ⟨I,hI,?_⟩
  intro J hJ
  have hu : ⌊f I⌋₊ ≤ ⌊f J⌋₊ := hi.trans_le (Nat.find_min' ha ⟨J,hJ,rfl⟩)
  exact (Nat.lt_floor_add_one (f I)).trans_le (add_le_add_left
    ((Nat.cast_le.mpr hu).trans (Nat.floor_le (abs_nonneg _))) _)

def SingleCentre (t : Contour.Extension α) (s : Step65.Physical.Data n a) (v : Word n)
    (l M x : ℝ) : Prop :=
  x ∈ Icc l M ∧ Booking.Numbered (realPhase t.σ n l (actualFactors t s v).psi) n x ∧
  ∀ k : ℕ, 0 < k → k ≤ t.u → ∃ z : ℂ, (Q n (s.w v)).eval (Phase.X z) = 0 ∧
    dist z ((x:ℂ) + memberAngle t a k*Complex.I) ≤ assignmentError n

def rowCentres (t : Contour.Extension α) (s : Step65.Physical.Data n a) (v : Word n)
    (l M δ q : ℝ) : Finset ℝ :=
  (choose_centres (SingleCentre t s v (l-2*δ) (M+2*δ)) q n).choose

theorem rowCentres_spec (t : Contour.Extension α) (s : Step65.Physical.Data n a) (v : Word n)
    (l M δ q : ℝ) :
    ∀ x ∈ rowCentres t s v l M δ q, SingleCentre t s v (l-2*δ) (M+2*δ) x :=
  (choose_centres _ _ _).choose_spec.1

theorem rowCentres_tendsto (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l-2*δ) (hM : l ≤ M) (hδ : 0 < δ)
    (hf : Fusion.Band.Small d w α) :
    let t := atRow hα hi j
    let q := targetRow α l M j
    Tendsto (fun n => ((rowCentres t (d n) (w n) l M δ q).card:ℝ)/n) atTop (𝓝 q) := by
  let t := atRow hα hi j
  let q := targetRow α l M j
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hzero : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [approximate d w hα hi j hβ hm hi' hc ht ho hl hM hδ hf (half_pos he),
    hzero.eventually_lt_const (half_pos he),eventually_gt_atTop 0] with n hn hsmall hn'
  obtain ⟨J,hJ,hq⟩ := hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  let I := rowCentres t (d n) (w n) l M δ q
  have hd : |(I.card:ℝ) - n*q| < |(J.card:ℝ) - n*q| + 1 :=
    (choose_centres (SingleCentre t (d n) (w n) (l-2*δ) (M+2*δ)) q n).choose_spec.2 J hJ
  have hu := div_lt_div_of_pos_right hd hp
  have hx (m : ℕ) : |(m:ℝ)-n*q|/n = |(m:ℝ)/n-q| := by
    rw [←abs_of_pos hp,←abs_div]
    simp only [abs_of_pos hp,sub_div,mul_div_cancel_left₀ _ hp.ne']
  rw [hx,add_div,hx] at hu
  rw [Real.dist_eq]
  change |(I.card:ℝ)/n - q| < ε
  change |(J.card:ℝ)/n - q| < ε/2 at hq
  linarith

end XXZ.Step70.Angles.Potential
end
