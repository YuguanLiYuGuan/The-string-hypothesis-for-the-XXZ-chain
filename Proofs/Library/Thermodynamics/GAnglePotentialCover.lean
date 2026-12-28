import XXZ.PhaseFourGAnglePotentialDiscs
import XXZ.PhaseFourGAnglePotentialNormal

/-! Step 70, step70_assignment.md §§3–5. A single band estimate
controls the number of zeros needed for the extra discs. Every
finite set injects into the real phase levels on the enlarged
interval. The boundary has no role in this estimate. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {n : ℕ} {f : ℂ → ℂ} {l M b d r c C σ : ℝ}

theorem extra_card (h : Phase.Band f σ n (l-2*d) (M+2*d) r c C)
    (hM : l ≤ M) (hd : 0 < d) (hb : 0 < b) (hb' : b ≤ d) (hr : b < r) :
    ∃ E : Finset ℂ,
      (↑E : Set ℂ) = extraZeros f l M d (min b (c*b/C)) ∧
      (E.card:ℝ) ≤ (2*C*(M-l+4*d)+1)*n := by
  refine exists_extra ?_
  intro I hI
  have hs (z : ℂ) (hz : z ∈ I) :
      ∃ x ∈ Icc (l-2*d) (M+2*d),
        Booking.Numbered (realPhase σ n (l-2*d) f) n x ∧ dist z (x:ℂ) ≤ fusionError n := by
    obtain ⟨hm,he⟩ := hI hz
    obtain ⟨a,ha,_,hz'⟩ := enlarged_iff.mp hm
    have ha' : a ∈ Icc (l-2*d+b) (M+2*d-b) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
    exact (h.cover hb hr ha' hz' he).2.exists
  choose! x hx using hs
  have hi : InjOn x (↑I : Set ℂ) := by
    intro z hz w hw he
    obtain ⟨h1,h2,h3⟩ := hx z hz
    obtain ⟨_,_,_,_,hu⟩ := h.zero_near_center h1 h2
    have h4 := (hx w hw).2.2
    rw [←he] at h4
    exact (hu z (h3.trans h.error) (hI hz).2).trans (hu w (h4.trans h.error) (hI hw).2).symm
  have hn := Nat.cast_pos.mp h.size
  have hh := phase_spaced hn h.interval (fun z hz => (hx z hz).1) hi (fun z hz => (hx z hz).2.1)
  have h1 := hh.count (a:=l-2*d) (r:=M-l+4*d) (mul_pos h.size h.upper).le (by linarith)
    (fun z hz => by
      obtain ⟨hu,hv⟩ := (hx z hz).1
      rw [abs_le];constructor <;> linarith)
  simp only [Fintype.card_unit,Nat.cast_one,one_mul] at h1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Assignment.Discs Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M δ c : ℝ} {β : ℕ → ℝ} {j : ℕ}
  (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem band_actual (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hl : 0 < l) (hM : l ≤ M)
    (hf : LocalError d w α) (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α) :
    let t := atRow hα hi j
    ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Phase.Band (sampleFactors d w t n).psi t.σ n l M r c C := by
  let t := atRow hα hi j
  obtain ⟨r,C,hr,hC,hb⟩ := psi_bounds d w t hi hβ hm hi' hf hl hM
  have h := limits_of_adjacent d w t hi hβ hm hi' hl hM hf ho
  obtain ⟨ρ,c,hρ,hc,hb'⟩ := h.band_of_inversion hα hi hM hr hC
    (show (0:ℝ) ≤ 1 from zero_le_one)
    (hb.mono (fun _ hn x hx => (hn x hx).2.2))
    (by
      filter_upwards [hb] with n hn x hx
      rw [one_mul]
      exact ⟨(hn x hx).1,(hn x hx).2.1⟩)
  exact ⟨ρ,c,C,hρ,hc,hC,hb'⟩

theorem cost_eventually (D : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, 2*cost D n R ≤ r/4 := by
  let C := Family.bigCoeff D
  let B := Family.smallCoeff D
  have h : Tendsto (fun R => 20*(1:ℝ)*C*radiusCost R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using radiusCost_limit.const_mul (20*1*C)
  filter_upwards [h.eventually_lt_const (show 0 < r/4 by positivity)] with R hR
  have h₀ := ComponentTable.coverError_limit C B 1 R
  filter_upwards [h₀.eventually_le_const hR] with n hn
  rw [ComponentTable.coverError] at hn
  have hp : 0 ≤ C := by unfold C Family.bigCoeff; positivity
  have ht : 0 ≤ C*(log n)^4/(n:ℝ) := by positivity
  change 2 * ComponentTable.coverRadius C B n R ≤ r/4
  linarith

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §§3–5. For the physical
characters with the local error and the adjacent-order limits,
construct the common compact components for every sufficiently
small rectangle width and cutoff, taking the chain length limit
last. Count the left and right polynomial roots on those same
components. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Assignment.Discs Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M δ c : ℝ} {β : ℕ → ℝ} {j : ℕ}
  (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

def componentTotal (t : Contour.Extension α) (n i : ℕ) (V : Finset (Set ℂ)) :=
  ∑ K ∈ V, (Rouche.count (vertices t n (polynomials d w n) (β n) i) K).toNat

def ActualCover (α : ℝ) (j : ℕ) (t : Contour.Extension α)
    (n : ℕ) (l M δ r D R : ℝ) : Prop :=
  let s := lifts (polynomials d w n)
  let e := t.u+t.v
  ∃ (B : Finset (Cylinder × ℝ)) (E : Finset ℂ),
    let F := discs s t (β n) n B E
    let V := F.chosen l M r
    Selected s t (β n) n B E D R ∧ F.short r ∧
      RectangleBounds (empirical n s) l M (leftLine α j) r
        ((componentTotal d w t n e V:ℝ)/n) ∧
      RectangleBounds (empirical n s) l M (rightLine α j) r
        ((componentTotal d w t n (e+1) V:ℝ)/n) ∧
      ∀ K ∈ V, (∀ z ∈ frontier K, 1+(sampleFactors d w t n).psi z ≠ 0) ∧
        ActualCounts d w t n K (l-2*δ) (M+2*δ) (2*Family.smallCoeff D)

theorem actual_cover (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l-2*δ) (hM : l ≤ M) (hδ : 0 < δ)
    (hf : LocalError d w α) :
    let t := atRow hα hi j
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ R in 𝓝[>] (0:ℝ),
      ∀ᶠ n in atTop, ActualCover d w α j t n l M δ r D R := by
  let t := atRow hα hi j
  let e := t.u+t.v
  have hM' : l-2*δ ≤ M+2*δ := by linarith
  obtain ⟨s,c',C,hs,hc',hC,hband⟩ := band_actual d w hα hi j hβ hm hi' hl hM' hf ho
  let b := min (s/2) δ
  have hb : 0 < b := lt_min (half_pos hs) hδ
  have hb' : b ≤ δ := min_le_right _ _
  have hb'' : b < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  let h := min b (c'*b/C)
  have hh : 0 < h := lt_min hb (div_pos (mul_pos hc' hb) hC)
  let D := max (2*C*(M-l+4*δ)+1) ((t.u:ℝ)+2*t.v+2)
  have hD : 2 ≤ D := by
    refine le_trans ?_ (le_max_right _ _)
    linarith [Nat.cast_nonneg (α:=ℝ) t.u,Nat.cast_nonneg (α:=ℝ) t.v]
  obtain ⟨ρ,hρ,hcomp⟩ := components_of_adjacent d w (j:=j) hα hi hβ hm hi' hc ht ho
    hl hM' hδ (2*Family.smallCoeff D) hf
  refine ⟨D,zero_lt_two.trans_le hD,?_⟩
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall (x : ℝ) (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < x :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)
  filter_upwards [hp,hsmall (h/2) (half_pos hh),hsmall (δ/2) (half_pos hδ),
    hsmall ρ hρ,hsmall (2*π/8) (by positivity)] with r hr hrh hrδ hrρ hrπ
  filter_upwards [hcomp,cost_eventually D hr,hp,hsmall (exp (-2)) (exp_pos _),
    hsmall (2*π/40) (by positivity)] with R hR hcost hpos hR1 hR2
  have hη : Tendsto (fun n : ℕ => minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using minRadius_power_limit 0
  have hl' : r/4 < l := by linarith
  filter_upwards [hband,hcost,hR,hη.eventually_le_const hr,eventually_gt_atTop 0,
    vertex_near t e hβ hr,vertex_near t (e+1) hβ hr] with n hn hcost' hmain hm' hpos' hL hR'
  obtain ⟨E,hE,he⟩ := extra_card hn hM hδ hb hb' hb''
  let P := polynomials d w n
  have hP : P.Monic ∧ P.natDegree = n := Q_leading _ _
  have hc' : ((lifts P).card:ℝ) ≤ D*n := by
    rw [card_lifts,hP.2,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg n)
  obtain ⟨B,hB⟩ := select_actual (t:=t) hpos' (hm'.trans hrπ.le) hpos hR1.le (by linarith)
    hc' (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)))
    (le_max_right _ _) (β n)
  have hshort := hB.short hcost'
  rw [show (vertexAngle t α e:CircleAngle) = leftLine α j from vertex_left hα hi j] at hL
  rw [show (vertexAngle t α (e+1):CircleAngle) = rightLine α j from vertex_right hα hi j] at hR'
  refine ⟨B,E,hB,hshort,
    vertex_rectangle (i:=e) hP.1.ne_zero hB.valid hshort hrπ.le hl' (by unfold e;omega) hL,
    vertex_rectangle (i:=e+1) hP.1.ne_zero hB.valid hshort hrπ.le hl' (by unfold e;omega) hR',?_⟩
  intro K hK
  refine ⟨fun _ hz => hB.valid.frontier_nonzero hshort
    (show 2*r ≤ δ by linarith) (show 2*r ≤ h by linarith) hK hE hm' hz,?_⟩
  refine hmain K (hB.valid.compact (Family.chosen_subset hK)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := hshort.location hK hz
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by linarith⟩
  · exact fun _ hz _ hi => hB.usable hrπ.le hshort hK hz hi
  exact fun _ hz _ hw => hB.valid.frontier_separated hshort
    (show 2*r ≤ δ by linarith) (show 2*r ≤ h by linarith) hK hE hm' hz hw

end XXZ.Step70.Angles.Potential
end
