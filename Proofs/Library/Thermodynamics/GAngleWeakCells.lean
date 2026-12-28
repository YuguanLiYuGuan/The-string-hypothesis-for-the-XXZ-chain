import XXZ.PhaseFourGAnglePotentialObserved
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Step 70, step70_assignment.md §§3,5–6. A further deletion
based only on real parts allows the boundary comparison to be
used on small circles about the selected centres. The discarded
fraction tends to zero because the number and total radius of
the large discs obey the Vitali estimates. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M C R x b : ℝ} {t : Contour.Extension α} {β : ℕ → ℝ} {n j : ℕ}
  {I : Finset ℝ} {B : Finset (Cylinder × ℝ)} {s : Multiset Cylinder}

def NearProjection (I : Finset ℝ) (n : ℕ) (B : Finset (Cylinder × ℝ)) : Finset ℝ :=
  B.biUnion (fun d => I.filter (fun x => |x-d.1.1| ≤ 5*d.2+1/(n:ℝ)))

theorem nearProjection_subset : NearProjection I n B ⊆ I := by
  intro x hx
  obtain ⟨d,_,hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp hx).1

theorem nearProjection_card (hn : 0 < n) (hC : 0 < C)
    (hs : Spaced I (fun _ => ()) id (n*C))
    (hr : ∀ d ∈ B, 0 ≤ d.2)
    (hb : (B.card:ℝ) ≤ 2*(log n)^4) (hc : ∑ d ∈ B, d.2 ≤ 2*radiusCost R) :
    ((NearProjection I n B).card:ℝ)/n ≤ 20*C*radiusCost R+
      (2*(2*C+1))*((log n)^4/(n:ℝ)) := by
  let U := fun d : Cylinder × ℝ => I.filter (fun x => |x-d.1.1| ≤ 5*d.2+1/(n:ℝ))
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ (d) (hd : d ∈ B) : ((U d).card:ℝ) ≤ 10*(n*C)*d.2+(2*C+1) := by
    have h := (hs.subset (Finset.filter_subset _ _ : U d ⊆ I)).count
      (a:=d.1.1) (mul_pos hp hC).le (r:=5*d.2+1/(n:ℝ))
      (add_nonneg (mul_nonneg (by norm_num) (hr d hd)) (by positivity))
      (fun _ hx => (Finset.mem_filter.mp hx).2)
    simp only [Fintype.card_unit,Nat.cast_one,one_mul] at h
    exact h.trans_eq (by field_simp;ring)
  have h₁ : ((NearProjection I n B).card:ℝ) ≤ ∑ d ∈ B, ((U d).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=B) (t:=U))
  have h₂ := h₁.trans (Finset.sum_le_sum h₀)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at h₂
  have h₃ := h₂.trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity)))
  exact (div_le_div_of_nonneg_right h₃ hp.le).trans_eq (by field_simp;ring)

theorem away_projection (hx : x ∈ I \ NearProjection I n B) {z : ℂ}
    (hz : dist z (x:ℂ) ≤ 1/(n:ℝ)) (θ : CircleAngle) :
    ∀ d ∈ B, (z.re,θ) ∉ closedBall d.1 (5*d.2) := by
  intro d hd hmem
  obtain ⟨hxI,hn⟩ := Finset.mem_sdiff.mp hx
  apply hn
  refine Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hxI,?_⟩⟩
  have h₁ : |z.re - d.1.1| ≤ 5*d.2 := by
    rw [←Real.dist_eq]
    exact le_trans (le_max_left _ _) (mem_closedBall.mp hmem)
  rw [dist_eq_norm] at hz
  have h₂ := (Complex.abs_re_le_norm _).trans hz
  rw [Complex.sub_re,Complex.ofReal_re,abs_sub_comm] at h₂
  exact (abs_sub_le x z.re _).trans (by linarith)

def Clear (s : Multiset Cylinder) (n : ℕ) (p : Cylinder) :=
  ∀ i, minRadius n ≤ dist (atom s i) p

def Beside (s : Multiset Cylinder) (n : ℕ) (a x : ℝ) (θ : CircleAngle) :=
  Clear s n (x,θ-((π*a:ℝ):CircleAngle)) ∧ Clear s n (x,θ+((π*a:ℝ):CircleAngle))

/-- A conditional comparison for any contour within distance 1/n
of the centre. The lower bound on the distances to the roots must
still be checked for the particular contour being used. -/
def Boundary (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a x : ℝ) : Prop :=
  ∀ K : Set ℂ, ∀ D : Contour.Segment K 0 (t.u+2*t.v), Matches D t n P a →
    (∀ z ∈ frontier K, dist z (x:ℂ) ≤ 1/(n:ℝ) ∧ ∀ i ≤ t.u+2*t.v,
      Beside (lifts P) n a z.re (base t a z.im + (i:ℤ) • turn a)) →
      D.Dominates t.H (fusionError n)

theorem near_uncovered (hx : x ∈ I \ NearProjection I n B)
    (hu : ∀ d ∈ exceptionalDiscs Finset.univ (atom s) n R, ∃ b ∈ B,
      closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2))
    {z : ℂ} (hz : dist z (x:ℂ) ≤ 1/(n:ℝ)) {a : ℝ} {θ : CircleAngle}
    (h : Beside s n a z.re θ) : Usable s n R z.re a θ :=
  ⟨⟨h.1,B,hu,away_projection hx hz _⟩,⟨h.2,B,hu,away_projection hx hz _⟩⟩

variable {c ε : ℝ} (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem boundary_delete (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l) (hM : l ≤ M) (t : Contour.Extension α) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℝ, (∀ x ∈ I, x ∈ Icc l M) →
      Spaced I (fun _ => ()) id (n*C) →
      ∃ T ⊆ I, ((I.card:ℝ)/n - (T.card:ℝ)/n < ε) ∧
        ∀ x ∈ T, Boundary t n (polynomials d w n) (β n) x := by
  have hw := sample_roots d w hα hi hβ hm hi' hc ht ho
  have hs := Step65.Station.strict_of_orders d w hα hi hβ hm hi' hc ht ho
  obtain ⟨c₀,hmap⟩ := Angular.shadow_candidate hα hi
  have hQ (n) : (polynomials d w n).Monic := (Q_leading _ _).1
  obtain ⟨κ,b,hκ,hb,hdom⟩ := dominance t (half_pos hl) (by linarith : l/2 ≤ M+l)
    hQ hβ hw hmap (heights_order t hs (half_pos hl))
  have hR : Tendsto (fun R => 20*C*radiusCost R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using radiusCost_limit.const_mul (20*C)
  have hu : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧ R < exp (-2) := by
    exact (Ioo_mem_nhdsGT (exp_pos (-2)))
  obtain ⟨R,hR,hR',hmain⟩ := (hu.and ((hR.eventually_lt_const (half_pos he)).and hdom)).exists
  have h₀ : Tendsto (fun n : ℕ => (2*(2*C+1))*((log n)^4/(n:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using log_four_limit.const_mul (2*(2*C+1))
  have h₁ : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hmain,h₀.eventually_lt_const (half_pos he),h₁.eventually_lt_const (half_pos hl),
    h₁.eventually_lt_const hb,exp_le_fusionError hκ,eventually_gt_atTop 0]
    with n hn hcost hδ hb' hκ' hn' I hI hsep
  let P := polynomials d w n
  let s := lifts P
  have hs : ((Finset.univ : Finset (Fin s.toList.length)).card:ℝ) ≤ 2*n := by
    have hd : P.natDegree = n := (Q_leading _ _).2
    simp [s,card_lifts,hd]
  obtain ⟨B,hB,_,hu,hcard,htot⟩ := select_discs _ (atom s) (Nat.cast_pos.mpr hn') hR.1 hR.2.le hs
  let U := NearProjection I n B
  refine ⟨I \ U,Finset.sdiff_subset,?_,?_⟩
  · have hcard' : (I.card:ℝ) = ((I \ U).card:ℝ) + U.card := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card
        (nearProjection_subset : U ⊆ I)).symm
    have hbound := nearProjection_card hn' hC hsep (fun _ hz => (exp_pos _).le.trans (hB hz).1)
      hcard htot
    rw [hcard',add_div]
    unfold U
    linarith
  intro x hx K D hmatch hloc
  have hdom' : D.Dominates t.H (exp (-κ*n)) := by
    apply hn K D hmatch
    intro z hz
    obtain ⟨hd,hq⟩ := hloc z hz
    have hz' := (Complex.abs_im_le_norm (z-(x:ℂ))).trans_lt
      (show ‖z-(x:ℂ)‖ < b by rw [←dist_eq_norm];exact hd.trans_lt hb')
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hz'
    exact ⟨tube_mem hl (hI x (Finset.sdiff_subset hx)) (mem_ball.mpr (hd.trans_lt hδ)),
      hz',fun i hi => near_uncovered hx hu hd (hq i hi)⟩
  exact fun i j hi hi' hj hj' hlt z hz => (hdom' i j hi hi' hj hj' hlt z hz).trans hκ'

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5. Select within an arbitrary
subinterval, with no ambiguity at a shared endpoint. The logarithms
used to number the local and global centres have the same exponential,
so their imaginary parts differ by an integer multiple of 2π. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical ENNReal
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a b l M C R x ε δ σ : ℝ} {t : Contour.Extension α} {β : ℕ → ℝ} {n j : ℕ}

theorem positive_mass (hα : α ∈ Ioo (0:ℝ) 1) (j : ℕ) (ha : 0 < a) (b : ℝ) :
    (ordinaryRow α j).positive.real (Ioc a b) = targetRow α a b j := by
  obtain ⟨h1,h2,_⟩ := Pair.row_data _ (state_active hα j)
  have hi : Integrable (ordinaryRow α j).density := h1
  have hp : ∀ x, 0 ≤ (ordinaryRow α j).density x := h2
  have h : Ioc a b ⊆ Ioi (0:ℝ) := fun _ hx => ha.trans hx.1
  rw [measureReal_def,DetRow.positive,withDensity_apply _ measurableSet_Ioc,positiveAxis,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr h,
    ←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hp),
    ENNReal.toReal_ofReal (integral_nonneg hp),targetRow,integral_Icc_eq_integral_Ioc]

theorem positive_finite (hα : α ∈ Ioo (0:ℝ) 1) (j : ℕ) :
    IsFiniteMeasure (ordinaryRow α j).positive := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  exact (ordinaryRow_bounded hα h0 (by linarith) h2.le j).positive_finite

theorem inner_target (hα : α ∈ Ioo (0:ℝ) 1) (j : ℕ) (hab : a < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ a+3*δ < b-3*δ ∧
      |targetRow α (a+3*δ) (b-3*δ) j - targetRow α a b j| < ε := by
  let f := (ordinaryRow α j).density
  have hi : Integrable f := (Pair.row_data _ (state_active hα j)).1
  let F := fun y => ∫ x in (0:ℝ)..y, f x
  have hc : Continuous F := hi.continuous_primitive 0
  have hb (u v : ℝ) (huv : u ≤ v) : targetRow α u v j = F v - F u := by
    rw [targetRow,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le huv]
    rw [eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  have ht : Continuous (fun δ : ℝ => F (b-3*δ) - F (a+3*δ)) :=
    (hc.comp (by fun_prop : Continuous (fun δ : ℝ => b-3*δ))).sub
      (hc.comp (by fun_prop : Continuous (fun δ : ℝ => a+3*δ)))
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, dist (F (b-3*δ)-F (a+3*δ)) (F b-F a) < ε := by
    apply eventually_nhdsWithin_of_eventually_nhds
    simpa only [mul_zero,sub_zero,add_zero] using Metric.tendsto_nhds.mp (ht.tendsto 0) ε he
  obtain ⟨δ,hδ,hv⟩ := (hδ.and (Ioo_mem_nhdsGT (show 0 < (b-a)/8 by linarith))).exists
  have hv' : δ ∈ Ioo 0 ((b-a)/8) := hv
  have h₁ : a+3*δ < b-3*δ := by linarith [hv'.2]
  exact ⟨δ,hv'.1,h₁,by rw [hb _ _ h₁.le,hb _ _ hab.le,←Real.dist_eq];exact hδ⟩

theorem numbered_change {f : ℂ → ℂ}
    (h : OnSegment f l M) (hx : x ∈ Icc l M)
    (h' : OnSegment f a b) (hx' : x ∈ Icc a b) (hs : σ = 1 ∨ σ = -1)
    (hn : 0 < n) (hz : Booking.Numbered (realPhase σ n a f) n x) :
    Booking.Numbered (realPhase σ n l f) n x := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((h.exp_lift hx).trans (h'.exp_lift hx').symm)
  have he : (realAxisLog f l x).im = (realAxisLog f a x).im + k*(2*π) := by
    rw [hk,show (k:ℂ)*(2*π*Complex.I) = ((k*(2*π):ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
  obtain ⟨m,hm⟩ := hz
  have ht : (n:ℝ)*realPhase σ n l f x = n*realPhase σ n a f x + σ*k := by
    unfold realPhase
    have hp : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [he]
    field_simp
  rcases hs with rfl|rfl
  · refine ⟨m+k,?_⟩
    push_cast
    linarith
  refine ⟨m-k,?_⟩
  push_cast
  linarith

variable {c : ℝ} (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)
  {E : ∀ n, Finset (Word n)}

def Suitable (t : Contour.Extension α) (n : ℕ) (l M x : ℝ) :=
  GoodCentre d w t n l M x ∧ Boundary t n (polynomials d w n) (β n) x

theorem on_segment (t : Contour.Extension α) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hf : Fusion.Band.Small d w α)
    (hl : 0 < l) (hM : l ≤ M) :
    ∀ᶠ n in atTop, OnSegment (sampleFactors d w t n).psi l M := by
  obtain ⟨r,_,hr,_,hb⟩ := psi_bounds d w t hi hβ hm hi' (localError_of_small d w hf) hl hM
  filter_upwards [hb] with n hn x hx
  have he := (hn x hx).2.2 _ (mem_ball_self hr)
  exact ⟨he.1,he.2.1⟩

theorem one_cell (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (h : RegularCharacters d α E) (hw : ∀ᶠ n in atTop, w n ∉ E n)
    (hl : 0 < l) (ha : l ≤ a) (hab : a < b) (hb : b ≤ M) (he : 0 < ε) :
    let t := atRow hα hi j
    ∀ᶠ n in atTop, ∃ T : Finset ℝ,
      (∀ x ∈ T, x ∈ Ioc a b ∧ Suitable d w t n (l/2) (M+l/2) x) ∧
        |(T.card:ℝ)/n - (ordinaryRow α j).positive.real (Ioc a b)| ≤ ε := by
  let t := atRow hα hi j
  obtain ⟨hf,ho⟩ := h w hw
  have hM : l ≤ M := by linarith
  have hM' : l/2 ≤ M+l/2 := by linarith
  have hd : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hδ',h₀⟩ := inner_target hα j hab hd
  have h₁ := approximate d w hα hi j hβ hm hi' hc ht ho
    (show 0 < a+3*δ-2*δ by linarith) hδ'.le hδ hf hd
  obtain ⟨_,C,hc',hC,h₂⟩ := phaseDerivative_bounds hα hi j hM'
    (phase_limit d w hα hi hβ hm hi' h hw hl hM j)
  have h₃ := boundary_delete d w hα hi hβ hm hi' hc ht ho (half_pos hl) hM' t hC hd
  filter_upwards [h₁,h₂,h₃,on_segment d w t hi hβ hm hi' hf (half_pos hl) hM',
    eventually_gt_atTop 0] with n hn hp hguard hseg hn'
  obtain ⟨I,hI,hcount⟩ := hn
  have hlocal : OnSegment (sampleFactors d w t n).psi (a+3*δ-2*δ) (b-3*δ+2*δ) :=
    fun _ hx => hseg _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hgood (x : ℝ) (hx : x ∈ I) : x ∈ Ioc a b ∧ GoodCentre d w t n (l/2) (M+l/2) x := by
    obtain ⟨hx',hnum,hroots⟩ := hI x hx
    have hx'' : x ∈ Icc (l/2) (M+l/2) := ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    exact ⟨⟨by linarith [hx'.1],by linarith [hx'.2]⟩,hx'',
      numbered_change hseg hx'' hlocal hx' t.sign hn' hnum,hroots⟩
  have hsp : Spaced I (fun _ => ()) id (n*C) := by
    exact phase_spaced hn' (fun x hx => ⟨hc'.trans (hp x hx).1,(hp x hx).2⟩)
      (fun x hx => (hgood x hx).2.1) (injOn_id _) (fun x hx => (hgood x hx).2.2.1)
  obtain ⟨T,hT,hcost,hboundary⟩ := hguard I (fun x hx => (hgood x hx).2.1) hsp
  refine ⟨T,fun x hx => ⟨(hgood x (hT hx)).1,(hgood x (hT hx)).2,hboundary x hx⟩,?_⟩
  rw [positive_mass hα j (hl.trans_le ha),abs_le]
  rw [abs_lt] at hcount h₀
  have h₄ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hT))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  constructor <;> linarith

end XXZ.Step70.Angles.Potential
end
