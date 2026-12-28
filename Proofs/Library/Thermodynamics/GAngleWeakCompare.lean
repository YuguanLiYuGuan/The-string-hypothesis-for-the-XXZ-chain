import XXZ.PhaseFourGAngleWeakProbe
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Step 70, step70_assignment.md §6. Detect the member of one
selected string from any zero in a small disc. Use positivity of
the real part to fix the sheet and the angular separation of the
extended segment to identify the exact vertex. -/
noncomputable section
open Set Filter Metric Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a l : ℝ} {n k i : ℕ} {Z : ℕ → Finset ℝ}
  {P : ℂ[X]} {z : Member (ordinaryRow α) k Z → ℂ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

theorem same_point {w y : ℂ} {b : ℝ} (hw : 0 < w.re) (hy : 0 < y.re)
    (he : coordinate b w = Phase.X y) :
    w.re = y.re ∧ (w.im:CircleAngle) + (b:CircleAngle) = (y.im:CircleAngle) := by
  have hc : cylinder w.re ((w.im+b:ℝ):CircleAngle) = cylinder y.re y.im := by
    rw [cylinder_coe,cylinder_coe,Complex.re_add_im,Complex.ofReal_add,
      add_mul,←add_assoc,Complex.re_add_im]
    exact he
  rw [cylinder_iff,Prod.mk.injEq,Prod.mk.injEq,AddCircle.coe_add] at hc
  exact hc.resolve_right (fun h => by linarith [h.1])

theorem Isolated.locate (h : Isolated n (ordinaryRow α) k Z P z)
    (hz : Lifted n (ordinaryRow α) k Z a P z)
    (hs : Separated n (ordinaryRow α) k Z a l) (hp : P ≠ 0)
    (hr : SmallRadius n l) (u : StringIndex k Z)
    (hv : VertexSeparated n (atRow hα hi u.1) a)
    (hi' : i ≤ (atRow hα hi u.1).u+2*(atRow hα hi u.1).v+1) {w : ℂ}
    (hw : w ∈ closedBall (u.2.val:ℂ) (2*circleRadius n))
    (hy : vertices (atRow hα hi u.1) n P a i w = 0) :
    ∃ r : Fin (stringSize (ordinaryRow α) u),
      i = (atRow hα hi u.1).v+(r.val+1) ∧ w = displaced a z ⟨u,r⟩ := by
  let t := atRow hα hi u.1
  rw [vertex_eq] at hy
  obtain ⟨r,hq⟩ := h.member_of_root hz hs hp hr u hw (vertexAngle t a i) hy
  let p : Member (ordinaryRow α) k Z := ⟨u,r⟩
  let j := t.v+(r.val+1)
  have hj : j ≤ t.u+2*t.v+1 := by
    have hu : t.u = (ordinaryRow α u.1).len := (atRow_data hα hi u.1).1
    have hlen : r.val < (ordinaryRow α u.1).len := r.isLt
    unfold j
    omega
  have hm : vertexAngle t a j = (ordinaryRow α u.1).member a r.val :=
    vertex_member hα hi _ _ _
  obtain ⟨hx,_,hw'⟩ := near_real (u:=u) hr hs hw
  obtain ⟨he,hb⟩ := same_point hx (hz.pos hs p) hq
  have h₁ : dist (vertexAngle t a i:CircleAngle) ((z p).im:CircleAngle) ≤
      2*circleRadius n := by
    rw [←hb,dist_comm,dist_eq_norm,add_sub_cancel_right,
      norm_small two_pi_pos (show |w.im| ≤ 2*π/2 by linarith [hr.half,pi_pos])]
    exact hw'
  have h₂ : dist ((z p).im:CircleAngle) (vertexAngle t a j:CircleAngle) ≤ assignmentError n :=
    hm.symm ▸ hz.dist_angle hs p
  have hij : i = j := by
    by_contra hn
    have hd := hv i hi' j hj hn
    have h₃ := dist_triangle (vertexAngle t a i:CircleAngle) ((z p).im:CircleAngle)
      (vertexAngle t a j:CircleAngle)
    rw [show 10/(n:ℝ)^4 = 10*(1/(n:ℝ)^4) by ring] at hd
    linarith [hr.approx,hr.fourth,show 0 < assignmentError n from exp_pos _]
  refine ⟨r,hij,?_⟩
  rw [hij,hm] at hb
  let b := (ordinaryRow α u.1).member a r.val
  have hu : |(z p).im - b| ≤ assignmentError n := hz.im p
  have he' : (w.im:CircleAngle) = (((z p).im - b:ℝ):CircleAngle) := by
    rw [AddCircle.coe_sub,eq_sub_iff_add_eq]
    exact hb
  have h₃ : |w.im - ((z p).im-b)| ≤ 2*π/2 := by
    linarith [abs_sub w.im ((z p).im-b),hr.approx,hr.half,pi_pos]
  have hi'' : w.im = (z p).im-b := by
    rw [←sub_eq_zero,←abs_eq_zero,← norm_small two_pi_pos h₃,AddCircle.coe_sub,
      he',sub_self,norm_zero]
  change w = z p - (b:ℂ)*Complex.I
  apply Complex.ext
  · simpa using he
  simpa using hi''

theorem Isolated.clear (h : Isolated n (ordinaryRow α) k Z P z)
    (hz : Lifted n (ordinaryRow α) k Z a P z)
    (hs : Separated n (ordinaryRow α) k Z a l) (hp : P ≠ 0)
    (hr : SmallRadius n l) (u : StringIndex k Z)
    (hv : VertexSeparated n (atRow hα hi u.1) a)
    (hi' : i ≤ (atRow hα hi u.1).u+2*(atRow hα hi u.1).v+1) {w : ℂ}
    (hw : w ∈ sphere (u.2.val:ℂ) (circleRadius n)) :
    Clear (lifts P) n (project (vertexAngle (atRow hα hi u.1) a i:CircleAngle) w) := by
  let t := atRow hα hi u.1
  let b := vertexAngle t a i
  intro s
  let y := atom (lifts P) s
  have hy : y ∈ lifts P := Multiset.mem_toList.mp (List.getElem_mem s.isLt)
  obtain ⟨v,hv',hmem⟩ := Multiset.mem_bind.mp hy
  let w' := center (b:CircleAngle) y
  have hf : coordinate b w' = v := by
    rw [points_iff,project_center]
    simpa using hmem
  have hq : vertices t n P a i w' = 0 := by
    rw [vertex_eq]
    change P.eval (coordinate b w') = 0
    rw [hf]
    exact (mem_roots hp).mp hv'
  by_contra! hclose
  have hw' : |w.im| ≤ circleRadius n := by
    have hb := Complex.abs_im_le_norm (w - u.2.val)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,←dist_eq_norm,mem_sphere.mp hw] at hb
    exact hb
  have hd : dist (project (b:CircleAngle) w) y < minRadius n := by
    rw [dist_comm]
    exact hclose
  have ha : dist w w' ≤ 2 * dist (project (b:CircleAngle) w) y :=
    project_distance two_pi_pos (by linarith [hr.half,pi_pos]) (by linarith [hr.half,hr.minimal,pi_pos])
  have hk : w' ∈ closedBall (u.2.val:ℂ) (2*circleRadius n) := by
    rw [mem_closedBall]
    have he := dist_triangle_left w' (u.2.val:ℂ) w
    linarith [mem_sphere.mp hw,hr.minimal]
  obtain ⟨r,_,he⟩ := h.locate hz hs hp hr u hv hi' hk hq
  have htmp : dist w' (u.2.val:ℂ) ≤ assignmentError n := by
    rw [he,dist_eq_norm]
    exact hz.displaced ⟨u,r⟩
  have hh := dist_triangle w w' (u.2.val:ℂ)
  have hsize := hr.margin
  linarith [mem_sphere.mp hw]

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §6. Removing a simple linear
factor is analytic on the entire comparison disc. This proves the
input to the logarithmic derivative estimate on the actual string. -/
noncomputable section
open Set Filter Metric Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Assignment.Discs Harmonic Fusion Contour Contour.Extension
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a l : ℝ} {n k i : ℕ} {Z : ℕ → Finset ℝ}
  {P : ℂ[X]} {z : Member (ordinaryRow α) k Z → ℂ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

def firstMark (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (u : StringIndex k Z) :
    Member (ordinaryRow α) k Z := ⟨u,⟨0,size_pos hα hi u⟩⟩

def lastMark (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (u : StringIndex k Z) :
    Member (ordinaryRow α) k Z := ⟨u,⟨stringSize (ordinaryRow α) u-1,by
      have := size_pos hα hi u; omega⟩⟩

theorem coordinate_simple {b : ℝ} {w : ℂ} (hw : 0 < w.re) (hp : P ≠ 0)
    (h : P.eval (coordinate b w) = 0) (hc : P.roots.count (coordinate b w) = 1) :
    deriv (fun y => P.eval (coordinate b y)) w ≠ 0 := by
  have hd : P.derivative.eval (coordinate b w) ≠ 0 := by
    intro he
    rw [Polynomial.count_roots] at hc
    have h₂ : 1 < P.rootMultiplicity (coordinate b w) := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hp
      intro m hm
      interval_cases m
      · exact h
      exact he
    omega
  have hc' := (coordinate_analytic b w).differentiableAt.hasDerivAt
  have ht := (P.hasDerivAt _).comp w hc'
  change deriv ((fun y => P.eval y) ∘ coordinate b) w ≠ 0
  rw [ht.deriv,coordinate_deriv]
  exact mul_ne_zero hd (div_ne_zero (Step61.Site.Fusion.sinh_off (by simpa using hw.ne')) two_ne_zero)

theorem Isolated.vertex_simple (h : Isolated n (ordinaryRow α) k Z P z)
    (hz : Lifted n (ordinaryRow α) k Z a P z)
    (hs : Separated n (ordinaryRow α) k Z a l) (hp : P ≠ 0)
    (hr : SmallRadius n l) (u : StringIndex k Z)
    (hv : VertexSeparated n (atRow hα hi u.1) a)
    (r : Fin (stringSize (ordinaryRow α) u)) :
    let t := atRow hα hi u.1
    let F := vertices t n P a (t.v+(r.val+1))
    let A := displaced a z ⟨u,r⟩
    F A = 0 ∧ ∀ w ∈ closedBall (u.2.val:ℂ) (circleRadius n), dslope F A w ≠ 0 := by
  let t := atRow hα hi u.1
  let F := vertices t n P a (t.v+(r.val+1))
  let p : Member (ordinaryRow α) k Z := ⟨u,r⟩
  let A := displaced a z p
  let b := vertexAngle t a (t.v+(r.val+1))
  have he : F = fun y => P.eval (coordinate b y) := vertex_eq _ _ _ _ _
  have hA : coordinate b A = Phase.X (z p) := by
    have hm : b = (ordinaryRow α u.1).member a r.val := vertex_member hα hi _ _ _
    change Phase.X (z p - ((ordinaryRow α u.1).member a r.val:ℂ)*Complex.I + b*Complex.I) = _
    rw [hm,sub_add_cancel]
  have h₀ : F A = 0 := by rw [he]; dsimp only; rw [hA]; exact (hz p).1
  refine ⟨h₀,?_⟩
  intro w hw
  change dslope F A w ≠ 0
  rcases eq_or_ne w A with rfl | hne
  · rw [dslope_same,he]
    refine coordinate_simple ?_ hp (by rw [hA]; exact (hz p).1) ?_
    · exact (near_real (u:=u) hr hs (closedBall_subset_closedBall (by
        linarith [show 0 ≤ circleRadius n by unfold circleRadius; positivity]) hw)).1
    rw [hA]
    exact h.simple hz hs hp p
  rw [divided_eq h₀ hne]
  refine div_ne_zero ?_ (sub_ne_zero.mpr hne)
  intro hy
  have ht : r.val < t.u := by
    rw [(atRow_data hα hi u.1).1]
    exact r.isLt
  have hu : w ∈ closedBall (u.2.val:ℂ) (2*circleRadius n) :=
    closedBall_subset_closedBall (by linarith [show 0 ≤ circleRadius n by unfold circleRadius; positivity]) hw
  obtain ⟨s,heq,hw'⟩ := h.locate hz hs hp hr u hv
    (i:=t.v+(r.val+1)) (by change _ ≤ t.u+2*t.v+1; omega) hu hy
  have hsr : s = r := Fin.ext (by change t.v+(r.val+1) = t.v+(s.val+1) at heq;omega)
  subst s
  exact hne hw'

theorem Isolated.disc (h : Isolated n (ordinaryRow α) k Z P z)
    (hz : Lifted n (ordinaryRow α) k Z a P z)
    (hs : Separated n (ordinaryRow α) k Z a l) (hp : P ≠ 0)
    (hr : SmallRadius n l) (u : StringIndex k Z)
    (hv : VertexSeparated n (atRow hα hi u.1) a) :
    DiscVertices (atRow hα hi u.1) n P a u.2.val
      (displaced a z (lastMark hα hi u)) (displaced a z (firstMark hα hi u)) := by
  let t := atRow hα hi u.1
  have hu : t.u = stringSize (ordinaryRow α) u := (atRow_data hα hi u.1).1
  have he : t.v+((lastMark hα hi u).2.val+1) = t.u+t.v := by
    change t.v+(stringSize (ordinaryRow α) u-1+1) = _
    rw [Nat.sub_add_cancel (size_pos hα hi u),hu,add_comm]
  have ha := h.vertex_simple hz hs hp hr u hv (lastMark hα hi u).2
  have hb := h.vertex_simple hz hs hp hr u hv (firstMark hα hi u).2
  dsimp only at ha hb
  rw [he] at ha
  refine ⟨hz.displaced _,hz.displaced _,ha.1,hb.1,?_,fun y hy => ⟨ha.2 y hy,hb.2 y hy⟩,?_⟩
  · intro w hw
    have hw' : w ∈ closedBall (u.2.val:ℂ) (2*circleRadius n) :=
      closedBall_subset_closedBall (by linarith [show 0 ≤ circleRadius n by unfold circleRadius; positivity]) hw
    refine ⟨(near_real (u:=u) hr hs hw').1.ne',?_,?_⟩
    · intro he'
      obtain ⟨s,heq,_⟩ := h.locate hz hs hp hr u hv (i:=t.v)
        (by change _ ≤ t.u+2*t.v+1; omega) hw' he'
      change t.v = t.v+(s.val+1) at heq
      omega
    intro he'
    obtain ⟨s,heq,_⟩ := h.locate hz hs hp hr u hv (i:=t.u+t.v+1)
      (by change _ ≤ t.u+2*t.v+1; omega) hw' he'
    change t.u+t.v+1 = t.v+(s.val+1) at heq
    have hs : s.val < stringSize (ordinaryRow α) u := s.isLt
    omega
  intro w hw i hi'
  rw [Beside,shifted_left,shifted_right]
  exact ⟨h.clear hz hs hp hr u hv hi'.step hw,h.clear hz hs hp hr u hv (by omega) hw⟩

end XXZ.Step70.Angles.Potential
end
