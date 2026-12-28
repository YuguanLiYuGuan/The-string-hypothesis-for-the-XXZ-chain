import XXZ.PhaseFourGAngleLightMultiplicity
import XXZ.PhaseFourGAngleLightPhaseExtra
import XXZ.PhaseFourGAnglePotentialData
import XXZ.Step36Pencil

/-! Step 70, step70_assignment.md §§3–5. One family for all
vertex shifts of one row. Its polynomial counts with multiplicity
are squeezed by the empirical measure of fixed rectangles. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension Rouche
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α b r l M R : ℝ} {s : Multiset Cylinder} {n j : ℕ}
  {P : ℂ[X]} {t : Contour.Extension α} {a : ℝ} {i : ℕ}
  {B : Finset (Cylinder × ℝ)} {E : Finset ℂ}

def vertexAngle (t : Contour.Extension α) (a : ℝ) (i : ℕ) : ℝ :=
  Phase.evalAngle t a i - π*a

def shifts (t : Contour.Extension α) (a : ℝ) : Finset CircleAngle :=
  (Finset.range (t.u+2*t.v+2)).image (fun i => (vertexAngle t a i:CircleAngle))

theorem angle_mem (t : Contour.Extension α) (a : ℝ) {i : ℕ} (hi : i ≤ t.u+2*t.v+1) :
    (vertexAngle t a i:CircleAngle) ∈ shifts t a :=
  Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩

theorem vertex_eq (t : Contour.Extension α) (a : ℝ) (i n : ℕ) (P : ℂ[X]) :
    vertices t n P a i = fun z => P.eval (coordinate (vertexAngle t a i) z) := by
  funext z
  unfold vertices edgeData
  rw [physical_l,shifted,←AddCircle.coe_sub,add_sub_assoc,
    single_coe,Complex.ofReal_add,add_mul,←add_assoc,Complex.re_add_im]
  rfl

theorem shifted_left (t : Contour.Extension α) (a : ℝ) (i : ℕ) (z : ℂ) :
    (z.re,base t a z.im + (i:ℤ) • turn a - ((π*a:ℝ):CircleAngle)) =
      project (vertexAngle t a i:CircleAngle) z := by
  rw [project,shifted,←AddCircle.coe_sub,←AddCircle.coe_add,vertexAngle,add_sub_assoc]

theorem shifted_right (t : Contour.Extension α) (a : ℝ) (i : ℕ) (z : ℂ) :
    (z.re,base t a z.im + (i:ℤ) • turn a + ((π*a:ℝ):CircleAngle)) =
      project (vertexAngle t a (i+1):CircleAngle) z := by
  rw [project,shifted,←AddCircle.coe_add,←AddCircle.coe_add]
  congr 2
  unfold vertexAngle Phase.evalAngle
  push_cast
  ring

theorem cylinder_iff (x y : ℝ) (θ ψ : CircleAngle) :
    cylinder x θ = cylinder y ψ ↔ (x,θ) = (y,ψ) ∨ (x,θ) = (-y,-ψ) := by
  have h4 : (4:ℂ)*wave x θ ≠ 0 := mul_ne_zero (by norm_num) (wave_ne _ _)
  rw [←sub_eq_zero,factors,div_eq_zero_iff,or_iff_left h4,
    mul_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · exact Or.imp wave_injective_prod wave_injective_prod
  simp only [Prod.mk.injEq]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr rfl

theorem points_iff (b : ℝ) (z y : ℂ) :
    coordinate b z = y ↔ project (b:AddCircle (2*π)) z = pointOf y ∨
      project (b:AddCircle (2*π)) z = -pointOf y := by
  let θ : CircleAngle := ((z.im+b:ℝ):CircleAngle)
  have hc : coordinate b z = cylinder z.re θ := by
    unfold θ
    rw [cylinder_coe,Complex.ofReal_add,add_mul,←add_assoc,Complex.re_add_im]
    rfl
  change coordinate b z = y ↔ (z.re,θ) = pointOf y ∨ (z.re,θ) = -pointOf y
  have he := cylinder_iff z.re (pointOf y).1 θ (pointOf y).2
  rw [point_spec,←hc] at he
  exact he

def discs (s : Multiset Cylinder) (t : Contour.Extension α) (a : ℝ) (n : ℕ)
    (B : Finset (Cylinder × ℝ)) (E : Finset ℂ) :
    Family (2*π) (Fin s.toList.length) where
  shifts := shifts t a
  large := B
  small := Finset.univ
  atom := atom s
  extra := E
  pad := 2/(n:ℝ)^2
  eta := minRadius n

theorem discs_lifted (hp : P ≠ 0) :
    (discs (lifts P) t a n B E).Lifted P pointOf := by
  refine ⟨?_,points_iff,?_,?_,fun _ h => Step61.Site.Fusion.sinh_off h⟩
  · intro g
    change ((lifts P).map g).sum = ∑ i, g (atom (lifts P) i)
    rw [← Fin.sum_ofFn]
    unfold atom
    rw [List.ofFn_getElem_eq_map]
    change _ = (Multiset.map g (↑(lifts P).toList)).sum
    rw [Multiset.coe_toList]
  · intro x
    simpa using Pencil.order_eval_comp (𝕜:=ℂ) (φ:=fun y => y) (u₀:=x) (a:=x)
      (show (1:ℕ) ≠ 0 from one_ne_zero) analyticAt_id (by intro u; simp) hp
  exact fun b z => Pencil.analyticAt_eval_comp P (coordinate_analytic b z)

theorem empirical_real (n : ℕ) (s : Multiset Cylinder) {S : Set Cylinder}
    (hm : MeasurableSet S) :
    (empirical n s:Measure Cylinder).real S =
      ((Finset.univ.filter fun i => atom s i ∈ S).card:ℝ)/n := by
  rw [←MeasureTheory.integral_indicator_one hm,empirical_integral]
  congr 1
  simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]

theorem vertex_rectangle (hp : P ≠ 0)
    (hv : (discs (lifts P) t a n B E).Valid) (hs : (discs (lifts P) t a n B E).short r)
    (hr : r ≤ 2*π/8) (hl : r/4 < l) (hi : i ≤ t.u+2*t.v+1)
    {θ : CircleAngle} (ht : dist (vertexAngle t a i:CircleAngle) θ ≤ r/4) :
    RectangleBounds (empirical n (lifts P)) l M θ r
      (((∑ K ∈ (discs (lifts P) t a n B E).chosen l M r,
        (count (vertices t n P a i) K).toNat : ℕ):ℝ)/n) := by
  obtain ⟨h1,h2⟩ := (discs_lifted hp).bounds hv hs hr hl (angle_mem t a hi) ht M
  rw [RectangleBounds,empirical_real _ _ (show MeasurableSet (innerRectangle l M θ r) from
    (isOpen_Ioo.prod isOpen_ball).measurableSet),empirical_real _ _
    (show MeasurableSet (outerRectangle l M θ r) from
      (isClosed_Icc.prod isClosed_closedBall).measurableSet),vertex_eq]
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n),
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)⟩
  unfold Rouche.count
  · convert h1 using 1
    congr 1
    ext k
    simp [discs,innerRectangle]
  · unfold Rouche.count
    convert h2 using 1
    congr 1
    ext k
    simp [discs,outerRectangle]

theorem vertex_left (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    let t := atRow hα hi j
    (vertexAngle t α (t.u+t.v):CircleAngle) = leftLine α j := by
  let t := atRow hα hi j
  have h := atRow_data hα hi j
  have hu : t.u = (state α j).rowLength α := h.1
  have hm : π*t.m = (state α j).phase α := h.2.1
  change (vertexAngle t α (t.u+t.v):CircleAngle) = _
  rw [vertexAngle,leftLine,lineEdge,←AddCircle.coe_sub,Pair.endEdge,←hu,←hm]
  congr 1
  unfold Phase.evalAngle
  push_cast
  ring

theorem vertex_right (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    let t := atRow hα hi j
    (vertexAngle t α (t.u+t.v+1):CircleAngle) = rightLine α j := by
  let t := atRow hα hi j
  have h := atRow_data hα hi j
  have hu : t.u = (state α j).rowLength α := h.1
  have hm : π*t.m = (state α j).phase α := h.2.1
  change (vertexAngle t α (t.u+t.v+1):CircleAngle) = _
  rw [vertexAngle,rightLine,lineEdge,←AddCircle.coe_add,Pair.endEdge,←hu,←hm]
  congr 1
  unfold Phase.evalAngle
  push_cast
  ring

theorem vertex_near (t : Contour.Extension α) (i : ℕ) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 α)) (hr : 0 < r) :
    ∀ᶠ n in atTop, dist (vertexAngle t (β n) i:CircleAngle)
      (vertexAngle t α i:CircleAngle) ≤ r/4 := by
  have hc : Continuous (fun a => (vertexAngle t a i:CircleAngle)) :=
    (AddCircle.continuous_mk' (2*π)).comp (by unfold vertexAngle Phase.evalAngle; fun_prop)
  exact (Metric.tendsto_nhds.mp (hc.continuousAt.tendsto.comp hβ) (r/4) (by positivity)).mono
    (fun _ h => h.le)

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §§3–5. Use the chosen Vitali
family for the actual multiset of lifted roots. Its radius cost
makes all components small on the fixed rectangle scale, and
nonexceptional components have diameter O(n exp(−log² n)). -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension Rouche
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α b r l M R D : ℝ} {s : Multiset Cylinder} {n j : ℕ}
  {P : ℂ[X]} {t : Contour.Extension α} {a : ℝ} {i : ℕ}
  {B : Finset (Cylinder × ℝ)} {E : Finset ℂ} {K : Set ℂ}

def cost (D n R : ℝ) :=
  ComponentTable.coverRadius (Family.bigCoeff D) (Family.smallCoeff D) n R

structure Selected (s : Multiset Cylinder) (t : Contour.Extension α) (a : ℝ) (n : ℕ)
    (B : Finset (Cylinder × ℝ)) (E : Finset ℂ) (D R : ℝ) : Prop where
  valid : (discs s t a n B E).Valid
  sizes : (discs s t a n B E).Sizes D ((log n)^4) n (radiusCost R)
  cover : ∀ d ∈ exceptionalDiscs Finset.univ (atom s) n R, ∃ b ∈ B,
    closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2)

theorem select_actual (hn : 0 < n) (hη : minRadius n ≤ 2*π/8)
    (hr : 0 < R) (hR : R ≤ exp (-2)) (hR' : 5*R ≤ 2*π/8)
    (hs : (s.card:ℝ) ≤ D*n) (he : (E.card:ℝ) ≤ D*n)
    (ht : (t.u:ℝ)+2*t.v+2 ≤ D) (a : ℝ) :
    ∃ B, Selected s t a n B E D R := by
  have hc : ((Finset.univ : Finset (Fin s.toList.length)).card:ℝ) ≤ D*n := by
    simpa using hs
  obtain ⟨B,hB,_,hu,hb,htot⟩ := select_discs _ (atom s) (Nat.cast_pos.mpr hn) hr hR hc
  refine ⟨B,⟨by positivity,exp_pos _,?_,hη,?_⟩,⟨?_,hc,he,hb,htot,rfl⟩,hu⟩
  · change 0 < 2/(n:ℝ)^2
    positivity
  · intro d hd
    have h := hB hd
    exact ⟨(exp_pos _).le.trans h.1,by linarith [h.2.1]⟩
  change ((shifts t a).card:ℝ) ≤ D
  refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
  rw [Finset.card_range]
  push_cast
  exact ht

variable (h : Selected s t a n B E D R)
include h

theorem Selected.total : (∑ i ∈ (discs s t a n B E).indices, (discs s t a n B E).radius i) ≤
    cost D n R := h.sizes.radius_sum h.valid

theorem Selected.short (hu : 2*cost D n R ≤ r/4) : (discs s t a n B E).short r := by
  intro K hK z hz w hw
  have hp := (Discs.connected h.valid.radius_nonneg hK).isPreconnected
  have hc := fun (q : ℂ) (hq : q ∈ K) => mem_carrier_iff.mp (subset_carrier hK hq)
  exact (connected_diameter hp hc h.valid.radius_nonneg hz hw).trans
    ((mul_le_mul_of_nonneg_left h.total zero_le_two).trans hu)

theorem Selected.ordinary (hK : K ∈ (discs s t a n B E).pieces)
    (he : ¬ (discs s t a n B E).Exceptional K) :
    ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ (2*Family.smallCoeff D)*n*minRadius n := by
  intro z hz w hw
  have hp := (Discs.connected h.valid.radius_nonneg hK).isPreconnected
  have hc := fun (q : ℂ) (hq : q ∈ K) => Discs.cover h.valid.radius_nonneg hK hq
  have hd := connected_diameter hp hc
    (fun _ hi => h.valid.radius_nonneg _ (labels_subset hi)) hz hw
  exact hd.trans ((mul_le_mul_of_nonneg_left
    (h.sizes.ordinary_sum h.valid.positive.le he) zero_le_two).trans_eq (by
      change 2*(Family.smallCoeff D*n*minRadius n) = _
      ring))

theorem Selected.uncovered (hK : K ∈ (discs s t a n B E).pieces)
    {z : ℂ} (hz : z ∈ frontier K) (hi : |z.im| ≤ 2*π/8) {θ : CircleAngle}
    (ht : θ ∈ shifts t a) : Uncovered s n R (project θ z) := by
  exact ⟨fun _ => h.valid.frontier_atom hK hz hi ht (Finset.mem_univ _),
    B,h.cover,fun _ hd => h.valid.frontier_large hK hz hi ht hd⟩

theorem Selected.usable (hr : r ≤ 2*π/8) (hs : (discs s t a n B E).short r)
    (hK : K ∈ (discs s t a n B E).chosen l M r)
    {z : ℂ} (hz : z ∈ frontier K) (hi : i ≤ t.u+2*t.v) :
    Usable s n R z.re a (base t a z.im + (i:ℤ) • turn a) := by
  have hK' := Family.chosen_subset hK
  have hh := (hs.location hK ((h.valid.compact hK').isClosed.frontier_subset hz)).2
  have hh' : |z.im| ≤ 2*π/8 := by linarith [pi_pos]
  rw [Usable,shifted_left,shifted_right]
  exact ⟨h.uncovered hK' hz hh' (angle_mem t a (by omega)),
    h.uncovered hK' hz hh' (angle_mem t a (by omega))⟩

end XXZ.Step70.Angles.Potential
end
