import XXZ.PhaseFourGAngleWeakQuotient
import XXZ.PhaseFourGAnglePhaseBound
import XXZ.PhaseFourGAngleWeakCells
import XXZ.PhaseFourGAngleWeakCross

/-! Step 70, step70_assignment.md §6. A comparison on a small
disc follows from two facts about polynomial roots. On the boundary
all shifted arguments avoid the roots. In the disc each end vertex
has one simple root, and the two exterior vertices have no roots. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Fusion Contour Phase Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a x δ : ℝ} {n : ℕ} {A B z : ℂ} {P : ℂ[X]}
  {t : Contour.Extension α} {K : Set ℂ}

def circleRadius (n : ℕ) : ℝ := 1/(n:ℝ)^5

theorem clear_single {x : ℝ} {θ : CircleAngle} (hu : Clear (lifts P) n (x,θ))
    (hp : P ≠ 0) : single P x θ ≠ 0 := by
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Multiset.mem_toList.mpr (lift_mem hp h))
  have hh := hu ⟨i,hi⟩
  rw [atom,he,dist_self] at hh
  exact (not_lt_of_ge hh) (exp_pos _)

structure DiscVertices (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a x : ℝ)
    (A B : ℂ) : Prop where
  first : ‖A-x‖ ≤ assignmentError n
  second : ‖B-x‖ ≤ assignmentError n
  rootA : vertices t n P a (t.u+t.v) A = 0
  rootB : vertices t n P a (t.v+1) B = 0
  exterior : ∀ z ∈ closedBall (x:ℂ) (circleRadius n), z.re ≠ 0 ∧
    vertices t n P a t.v z ≠ 0 ∧ vertices t n P a (t.u+t.v+1) z ≠ 0
  interior : ∀ z ∈ closedBall (x:ℂ) (circleRadius n),
    dslope (vertices t n P a (t.u+t.v)) A z ≠ 0 ∧
    dslope (vertices t n P a (t.v+1)) B z ≠ 0
  clear : ∀ z ∈ sphere (x:ℂ) (circleRadius n), ∀ i ≤ t.u+2*t.v,
    Beside (lifts P) n a z.re (base t a z.im + (i:ℤ) • turn a)

theorem DiscVertices.good (h : DiscVertices t n P a x A B)
    (hz : z ∈ closedBall (x:ℂ) (circleRadius n)) :
    AnalyticAt ℂ (smoothed t n P a A B) z ∧ smoothed t n P a A B z ≠ 0 := by
  obtain ⟨he,hv,hu⟩ := h.exterior z hz
  obtain ⟨h₁,h₂⟩ := h.interior z hz
  have hh (i : ℕ) : sites t n P a i z ≠ 0 := source_ne he _ _
  have hs (i : ℕ) := sites_analytic t n P a i he
  have hr (i : ℕ) := vertices_analytic t n P a i z
  have hn := mul_ne_zero (mul_ne_zero (hh (t.u+t.v)) hv) h₂
  exact ⟨(((hs t.v).mul ((hr _).dslope A)).mul (hr _)).div
    (((hs (t.u+t.v)).mul (hr _)).mul ((hr _).dslope B)) hn,
    div_ne_zero (mul_ne_zero (mul_ne_zero (hh t.v) h₁) hu) hn⟩

theorem DiscVertices.regular (h : DiscVertices t n P a x A B) (hp : P ≠ 0)
    (hz : z ∈ sphere (x:ℂ) (circleRadius n)) :
    bandRegular t n P a z := by
  intro i hi
  have hx := (h.exterior z (sphere_subset_closedBall hz)).1
  obtain ⟨hu,hv⟩ := h.clear z hz i hi
  exact ⟨clear_single hu hp,clear_single hv hp,source_ne hx _ _⟩

theorem DiscVertices.compare (d : Step65.Physical.Data n a) (u : Word n)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (hα : Irrational α)
    (h : DiscVertices t n (Q n (d.w u)) a x A B)
    (hb : Boundary t n (Q n (d.w u)) a x)
    (hf : ∀ z ∈ closedBall (x:ℂ) (circleRadius n), AnalyticAt ℂ (actualFactors t d u).psi z)
    (he : assignmentError n < circleRadius n) (hr : circleRadius n ≤ 1/(n:ℝ))
    (hδ : (((t.u+2*t.v:ℕ):ℝ)+1)*fusionError n ≤ 1/32)
    (hδ' : 32*((((t.u+2*t.v:ℕ):ℝ)+1)*fusionError n) ≤ assignmentError n/circleRadius n) :
    CircleComparison n x (actualFactors t d u).psi (smoothed t n (Q n (d.w u)) a A B) A B := by
  let K := closedBall (x:ℂ) (circleRadius n)
  have h₀ : (x:ℂ) ∈ K := mem_closedBall_self (by unfold circleRadius; positivity)
  have hx (z) (hz : z ∈ K) := (h.exterior z hz).1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hk' : frontier K = sphere (x:ℂ) (circleRadius n) := frontier_closedBall' _ _
  have hq := (Q_leading n (d.w u)).1.ne_zero
  have ht (z) (hz : z ∈ frontier K) := h.regular hq (hk' ▸ hz)
  let D := physicalSegment t d ha hi u hk hx ht
  have hm : Matches D t n (Q n (d.w u)) a := by
    intro z _ i _
    refine ⟨rfl,?_,rfl⟩
    change (physical n (Q n (d.w u)) z.re a (base t a z.im)).l ((i+1:ℕ):ℤ) =
      (physical n (Q n (d.w u)) z.re a (base t a z.im)).r i
    rw [physical_next,Nat.cast_add,Nat.cast_one]
  have hd : D.Dominates t.H (fusionError n) := by
    refine hb K D hm ?_
    intro z hz
    rw [hk'] at hz
    exact ⟨(mem_sphere.mp hz).trans_le hr,h.clear z hz⟩
  have hg := h.good h₀
  refine ⟨h.first,h.second,⟨hg.2,hg.1.differentiableAt⟩,?_,?_⟩
  · refine DifferentiableOn.diffContOnCl_ball (U:=K) ?_ subset_rfl
    intro z hz
    exact ((hf z hz).div (h.good hz).1 (h.good hz).2).differentiableAt.differentiableWithinAt
  intro z hz
  have hfront : z ∈ frontier K := hk'.symm ▸ hz
  obtain ⟨_,hbnd⟩ := endpoint_close d ha hi u hα hk hx ht hd le_rfl hδ hfront
  refine ⟨_,hbnd.trans hδ',?_⟩
  have hn (v : ℂ) (hv : ‖v-x‖ ≤ assignmentError n) : z ≠ v := by
    intro heq
    have hv' : dist z (x:ℂ) < circleRadius n := by rw [heq,dist_eq_norm]; exact hv.trans_lt he
    exact hv'.ne (mem_sphere.mp hz)
  rw [Pi.div_apply,endpointRatio_eq h.rootA h.rootB (hn A h.first) (hn B h.second)]
  have h₁ := div_ne_zero (sub_ne_zero.mpr (hn A h.first)) (sub_ne_zero.mpr (hn B h.second))
  rw [←div_div,div_mul_cancel₀ _ h₁]

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §6. A root over a disc of twice
the comparison radius must be the member with exactly the vertex
under consideration. This also excludes the two exterior vertices
and shows that the entire boundary misses the lifted discs. -/
noncomputable section
open Set Filter Metric Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a l : ℝ} {n k i : ℕ} {Z : ℕ → Finset ℝ} {R : ℕ → DetRow}
  {P : ℂ[X]} {z : Member R k Z → ℂ} {t : Contour.Extension α}

theorem vertex_member (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (j r : ℕ) (a : ℝ) :
    let t := atRow hα hi j
    vertexAngle t a (t.v+(r+1)) = (ordinaryRow α j).member a r := by
  rw [←member_period hα hi j r a]
  dsimp only
  unfold vertexAngle memberAngle Phase.tAngle Phase.evalAngle
  push_cast
  ring

theorem vertex_dist (t : Contour.Extension α) (a : ℝ) (i j : ℕ) :
    dist (vertexAngle t a i:CircleAngle) (vertexAngle t a j:CircleAngle) =
      ‖angleShift i j a‖ := by
  rw [dist_eq_norm,← AddCircle.coe_sub,angleShift]
  unfold vertexAngle Phase.evalAngle
  congr 2
  push_cast
  ring

def VertexSeparated (n : ℕ) (t : Contour.Extension α) (a : ℝ) :=
  ∀ i ≤ t.u+2*t.v+1, ∀ j ≤ t.u+2*t.v+1, i ≠ j →
    10/(n:ℝ)^4 < dist (vertexAngle t a i:CircleAngle) (vertexAngle t a j:CircleAngle)

theorem vertex_separated (hi : Irrational α) {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 α))
    (t : Contour.Extension α) : ∀ᶠ n in atTop, VertexSeparated n t (β n) := by
  let J := (Finset.range (t.u+2*t.v+2)).image (fun x : ℕ => (x:ℤ))
  have hJ (i : ℕ) (h : i ≤ t.u+2*t.v+1) : (i:ℤ) ∈ J :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  filter_upwards [external_separation hi hβ J] with n hn i hi' j hj hne
  have he := hn _ (hJ i hi') _ (hJ j hj) (fun e => hne (Int.ofNat_inj.mp e)) (state α 0)
  rw [dist_eq_norm,Pair.extendedAngle_sub] at he
  rw [vertex_dist]
  exact he

def displaced (a : ℝ) (z : Member R k Z → ℂ) (i : Member R k Z) : ℂ :=
  z i - ((R i.1.1).member a i.2.val:ℂ)*Complex.I

theorem Lifted.displaced (h : Lifted n R k Z a P z) (i : Member R k Z) :
    ‖Potential.displaced a z i - i.1.2.val‖ ≤ assignmentError n := by
  have ht := (h i).2
  rw [dist_eq_norm,ideal,add_comm,← sub_sub] at ht
  exact ht

theorem Isolated.simple (h : Isolated n R k Z P z)
    (hz : Lifted n R k Z a P z) (hs : Separated n R k Z a l) (hp : P ≠ 0)
    (i : Member R k Z) : P.roots.count (Phase.X (z i)) = 1 := by
  have h₁ : Phase.X (z i) ∉ residual P z := by
    intro hi
    have he := h i.1 _ hi
    rw [abscissa_X (hz.pos hs _),abs_sub_comm] at he
    exact he.not_ge ((hz.re i).trans hs.square.le)
  have hu : (listed z).Nodup := Multiset.Nodup.map (hz.injective hs) Finset.univ.nodup
  have hm : Phase.X (z i) ∈ listed z := Multiset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have ht : P.roots = residual P z + listed z :=
    (Multiset.sub_add_cancel (hz.listed_le hs hp)).symm
  rw [ht,Multiset.count_add,Multiset.count_eq_zero_of_notMem h₁,zero_add]
  exact Multiset.nodup_iff_count_eq_one.mp hu _ hm

structure SmallRadius (n : ℕ) (l : ℝ) : Prop where
  lower : 2*circleRadius n < l
  half : 2*circleRadius n < π/2
  square : 2*circleRadius n < 1/(n:ℝ)^2
  fourth : circleRadius n ≤ 1/(n:ℝ)^4
  real : circleRadius n ≤ 1/(n:ℝ)
  approx : assignmentError n < circleRadius n
  minimal : 2*minRadius n < circleRadius n
  margin : 2*minRadius n + assignmentError n < circleRadius n

theorem smallRadius (hl : 0 < l) : ∀ᶠ n in atTop, SmallRadius n l := by
  have ht : Tendsto circleRadius atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (5:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  filter_upwards [ht.eventually_lt_const (half_pos hl),ht.eventually_lt_const (by positivity :
    0 < π/4),radius_comparison,he.eventually_lt_const zero_lt_one,eventually_ge_atTop 3]
    with n h₁ h₂ h₃ h₄ hn
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (1:ℝ) ≤ n := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hu : 0 < assignmentError n := exp_pos _
  change 12*assignmentError n ≤ circleRadius n at h₃
  refine ⟨by linarith,by linarith,?_,?_,?_,by linarith,?_,?_⟩
  · have hq : 2 < (n:ℝ)^3 := by
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hp 3]
    rw [circleRadius,show (5:ℕ) = 2+3 by rfl,pow_add]
    field_simp
    exact hq
  · exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ hp' (by norm_num : (4:ℕ) ≤ 5))
  · exact div_le_div_of_nonneg_left zero_le_one hn' (le_self_pow₀ hp' (by norm_num : (5:ℕ) ≠ 0))
  all_goals rw [←assignmentError_sq]; nlinarith

theorem near_real {u : StringIndex k Z} {w : ℂ}
    (hr : SmallRadius n l) (hs : Separated n R k Z a l)
    (hw : w ∈ closedBall (u.2.val:ℂ) (2*circleRadius n)) :
    0 < w.re ∧ |w.re-u.2.val| ≤ 2*circleRadius n ∧ |w.im| ≤ 2*circleRadius n := by
  rw [mem_closedBall,dist_eq_norm] at hw
  have h₁ := (Complex.abs_re_le_norm (w-u.2.val)).trans hw
  have h₂ := (Complex.abs_im_le_norm (w-u.2.val)).trans hw
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
  exact ⟨by linarith [hr.lower,hs.lower u,(abs_le.mp h₁).1],h₁,h₂⟩

theorem Isolated.member_of_root (h : Isolated n R k Z P z)
    (hz : Lifted n R k Z a P z) (hs : Separated n R k Z a l) (hp : P ≠ 0)
    (hr : SmallRadius n l) (u : StringIndex k Z) {w : ℂ}
    (hw : w ∈ closedBall (u.2.val:ℂ) (2*circleRadius n))
    (b : ℝ) (hy : P.eval (coordinate b w) = 0) :
    ∃ r : Fin (stringSize R u), coordinate b w = Phase.X (z ⟨u,r⟩) := by
  obtain ⟨hx,h₁,_⟩ := near_real (u:=u) hr hs hw
  have he : abscissa (coordinate b w) = w.re := by
    change abscissa (Phase.X (w + b*Complex.I)) = _
    have hv : (w + (b:ℂ)*Complex.I).re = w.re := by simp
    rw [abscissa_X (by rwa [hv]),hv]
  have ht : P.roots = residual P z + listed z :=
    (Multiset.sub_add_cancel (hz.listed_le hs hp)).symm
  have hm : coordinate b w ∈ P.roots := (mem_roots hp).mpr hy
  rw [ht,Multiset.mem_add] at hm
  rcases hm with h₂ | h₂
  · have hu := h u _ h₂
    rw [he,abs_sub_comm] at hu
    exact (hu.not_ge (h₁.trans hr.square.le)).elim
  obtain ⟨⟨j,r⟩,_,hr'⟩ := Multiset.mem_map.mp h₂
  have hj : j = u := by
    by_contra hne
    have hh := hz.re ⟨j,r⟩
    change Phase.X (z ⟨j,r⟩) = coordinate b w at hr'
    rw [←hr',abscissa_X (hz.pos hs _)] at he
    change |(z ⟨j,r⟩).re-j.2.val| ≤ assignmentError n at hh
    rw [he,abs_sub_comm] at hh
    have hd := hs.real _ _ hne
    rw [show 2/(n:ℝ)^2 = 2*(1/(n:ℝ)^2) by ring] at hd
    linarith [hr.square,hs.square,abs_sub_le j.2.val w.re u.2.val]
  subst j
  exact ⟨r,hr'.symm⟩

end XXZ.Step70.Angles.Potential
end
