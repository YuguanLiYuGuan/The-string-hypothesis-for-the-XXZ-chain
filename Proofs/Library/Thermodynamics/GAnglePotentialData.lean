import XXZ.PhaseFourGAnglePotentialDominance
import XXZ.PhaseFourLineOrder
import XXZ.PhaseFourGAnglePotentialReal

/-! Step 70, step70_assignment.md (1). A positive count difference
on a small component supplies one zero at every required shift of
the physical polynomial. The common scale comes from the real
center assigned to the unique zero of 1+Ψ in that component. -/
noncomputable section
open Set Metric Filter Real MeasureTheory Polynomial
open scoped Topology
namespace XXZ.Step70.Angles.Potential
open Fusion Harmonic Contour Contour.Extension Assignment Rouche
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α : ℝ} {t : Contour.Extension α} {K : Set ℂ}

open StringAngles

theorem score_cos (t : Contour.Extension α) (i : ℕ) :
    cos (score α (base t α 0) i) = -cos (Phase.evalAngle t α i) := by
  have he : (base t α 0-(π:CircleAngle)) + (i:ℤ) • turn α =
      ((Phase.evalAngle t α i-π:ℝ):CircleAngle) := by
    rw [sub_add_eq_add_sub,shifted,zero_add,← AddCircle.coe_sub]
  rw [score,he,cos_norm,cos_sub_pi]

theorem height_eval (t : Contour.Extension α) (i : ℕ) :
    t.H i = |principal (Phase.evalAngle t α i)| := by
  unfold Contour.Extension.H Contour.height StringAngles.node Phase.evalAngle
  push_cast
  congr 2
  ring

theorem score_eq_pi_sub_H (t : Contour.Extension α) (i : ℕ) :
    score α (base t α 0) i = π-t.H i := by
  have hh : t.H i ∈ Icc 0 π := by
    rw [height_eval]
    exact ⟨abs_nonneg _,principal_abs_le _⟩
  apply injOn_cos ⟨norm_nonneg _,norm_angle (0,_)⟩
    ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
  change cos (score α (base t α 0) i) = cos (π-t.H i)
  rw [score_cos,cos_pi_sub,height_eval,cos_abs]
  have he := congrArg cos (principal_add (Phase.evalAngle t α i))
  rw [cos_add_int_mul_two_pi] at he
  rw [he]

theorem heights_eq_level (t : Contour.Extension α) (μ : Measure Cylinder) (i : ℕ) (x : ℝ) :
    heights t μ i x = Angular.level μ x α (base t α 0) i := by
  rw [heights,level,Angular.level,Fusion.field,score_cos,shifted,zero_add,
    ←sub_eq_add_neg,cos_norm,U_eq_angular,U_eq_angular]
  rfl

theorem higher_imp_score (t : Contour.Extension α) {i j : ℕ} (h : Higher t.H i j) :
    (i:ℤ) ≠ (j:ℤ) ∧ ∀ k ∈ uIcc (i:ℤ) (j:ℤ), k ≠ (j:ℤ) →
      score α (base t α 0) j < score α (base t α 0) k := by
  refine ⟨by exact_mod_cast h.1,?_⟩
  intro k hk hk'
  rw [mem_uIcc] at hk
  obtain ⟨k,rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat,by omega⟩
  rw [score_eq_pi_sub_H,score_eq_pi_sub_H]
  exact sub_lt_sub_left (h.2 k (by rw [mem_uIcc]; omega) (by omega)) _

theorem heights_order (t : Contour.Extension α) {μ : Measure Cylinder}
    (ho : Angular.StrictComparison μ α) {l M : ℝ} (hl : 0 < l) :
    ∀ i ≤ t.u+2*t.v, ∀ j ≤ t.u+2*t.v, Higher t.H i j →
      ∀ x ∈ Icc l M, heights t μ i x < heights t μ j x := by
  intro i _ j _ hj x hx
  obtain ⟨hne,hlt⟩ := higher_imp_score t hj
  obtain ⟨c,hc,hgap⟩ := ho (base t α 0) i j hne hlt
  rw [heights_eq_level,heights_eq_level]
  exact sub_pos.mp ((div_pos hc (cosh_pos x)).trans_le (hgap x (hl.trans_le hx.1).ne'))

def memberAngle (t : Contour.Extension α) (β : ℝ) (r : ℕ) :=
  -Phase.tAngle t β+(2*(r:ℝ)-1)*(π*β)

theorem member_angle (t : Contour.Extension α) (β y : ℝ) (r : ℕ) :
    base t β y+((t.v+r:ℕ):ℤ) • turn β - ((π*β:ℝ):CircleAngle) =
      ((y+memberAngle t β r:ℝ):CircleAngle) := by
  rw [shifted,← AddCircle.coe_sub]
  have he : y+Phase.evalAngle t β (t.v+r:ℕ)-π*β =
      (y+memberAngle t β r)+t.m*(2*π) := by
    unfold memberAngle Phase.tAngle Phase.evalAngle
    push_cast
    ring
  rw [he,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,
    smul_zero,add_zero]

theorem single_member (t : Contour.Extension α) (β : ℝ) (r n : ℕ) (P : ℂ[X]) (w : ℂ) :
    (physical n P w.re β (base t β w.im)).l (t.v+r:ℕ) =
      P.eval (Phase.X (w + memberAngle t β r*Complex.I)) := by
  rw [physical_l,member_angle,single_coe,Complex.ofReal_add,add_mul,← add_assoc,
    Complex.re_add_im]
  rfl

theorem lifted_members {n : ℕ} {P : ℂ[X]} {β x ε : ℝ}
    {D : Contour.Segment K 0 (t.u+2*t.v)}
    (hQ : ∀ z ∈ K, ∀ i ≤ t.u+2*t.v+1,
      D.Q i z = (physical n P z.re β (base t β z.im)).l i)
    (hs : ∀ i, t.v < i → i ≤ t.u+t.v →
      ∃ w ∈ K, D.Q i w = 0 ∧ dist w (x:ℂ) ≤ ε) :
    ∀ r, 0 < r → r ≤ t.u → ∃ w ∈ K,
      P.eval (Phase.X (w + memberAngle t β r*Complex.I)) = 0 ∧
        dist (w + memberAngle t β r*Complex.I) ((x:ℂ) + memberAngle t β r*Complex.I) ≤ ε := by
  intro r hr hr'
  obtain ⟨w,hw,hz,hd⟩ := hs (t.v+r) (by omega) (by omega)
  rw [hQ w hw _ (by omega),single_member] at hz
  exact ⟨w,hw,hz,by rwa [dist_add_right]⟩

open Phase

variable {l M r C δ : ℝ} {j : ℕ} {P : ℕ → ℂ[X]} {β : ℕ → ℝ} {F : ℕ → Factors}

/-- A common contour with a positive endpoint count difference
in the physical model yields all u members of (1), provided it
is small. Inputs include (18), strict order (15), inversion and
analytic estimates, weak convergence, and the contour conditions.
There is no input about the numbers of zeros of the fusion sums. -/
theorem physical_components (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hl : 0 < l) (hM : l ≤ M) (hr : 0 < r) (hC : 0 < C) (hδ : 0 < δ) (A : ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ n, (P n).Monic) (hβ : Tendsto β atTop (𝓝 α))
    (hw : Tendsto (fun n => empirical n (lifts (P n))) atTop (𝓝 (irrationalMeasure hα hi)))
    (ho : Angular.StrictComparison (candidate α) α)
    (h : Limits (atRow hα hi j) F (Icc l M))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖Phase.scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ B*fusionError n ∧
      ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ B*fusionError n) :
    let t := atRow hα hi j
    let N := t.u+2*t.v
    let b := t.v
    let e := t.u+t.v
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ (K : Set ℂ) (D : Contour.Segment K 0 N),
      (∀ z ∈ frontier K, ∀ i ≤ N,
        D.h i z = (physical n (P n) z.re (β n) (base t (β n) z.im)).h i) →
      (∀ z ∈ K, ∀ i ≤ N+1,
        D.Q i z = (physical n (P n) z.re (β n) (base t (β n) z.im)).l i) →
      (∀ z ∈ K, z.re ∈ Icc (l+δ) (M-δ) ∧ |z.im| < ρ) →
      (∀ z ∈ frontier K, ∀ i ≤ N, Usable (lifts (P n)) n R z.re (β n)
        (base t (β n) z.im + (i:ℤ) • turn (β n))) →
      (∀ w ∈ frontier K, D.psi b e w = (F n).psi w) →
      (∀ w ∈ frontier K, ∀ z : ℂ, 1+(F n).psi z = 0 → minRadius n ≤ dist z w) →
      let k := (Rouche.count (fun z => 1+(F n).psi z) K).toNat
      D.q (e+1) ≤ D.q e ∧ D.q e ≤ D.q (e+1)+k ∧
        ((∀ z ∈ K, ∀ w ∈ K, dist z w ≤ A*n*minRadius n) →
          k ≤ 1 ∧ (D.q (e+1) < D.q e → ∃ x ∈ Icc l M,
            Booking.Numbered (realPhase t.σ n l (F n).psi) n x ∧
            ∀ k : ℕ, 0 < k → k ≤ t.u → ∃ w ∈ K,
              (P n).eval (Phase.X (w + memberAngle t (β n) k*Complex.I)) = 0 ∧
              dist (w + memberAngle t (β n) k*Complex.I)
                ((x:ℂ) + memberAngle t (β n) k*Complex.I) ≤ assignmentError n)) := by
  let t := atRow hα hi j
  obtain ⟨c,hmap⟩ := Angular.shadow_candidate hα hi
  obtain ⟨κ,b,hκ,hb,hdom⟩ := dominance t hl hM hp hβ hw hmap (heights_order t ho hl)
  obtain ⟨ρ,hρ,hcomp⟩ := h.components hα hi hM hr hC hκ hδ A hB hd hinv
  refine ⟨min b ρ,lt_min hb hρ,?_⟩
  filter_upwards [hdom] with R hR
  filter_upwards [hcomp,hR] with n hn hv K D hsite hQ hloc hu heq hsep
  have hm : Matches D t n (P n) (β n) := by
    intro z hz i hi'
    have hz' := D.compact.isClosed.frontier_subset hz
    refine ⟨hQ z hz' i (by omega),?_,hsite z hz i hi'⟩
    rw [hQ z hz' _ (by omega),physical_next,Nat.cast_add,Nat.cast_one]
  have h1 := hv K D hm (by
    intro z hz
    obtain ⟨hx,hy⟩ := hloc z (D.compact.isClosed.frontier_subset hz)
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,(lt_min_iff.mp hy).1,hu z hz⟩)
  have h2 := hn K D (by
    intro z hz
    obtain ⟨hx,hy⟩ := hloc z hz
    refine ⟨z.re,hx,?_⟩
    have h0 : z-(z.re:ℂ) = (z.im:ℂ)*Complex.I := by
      rw [sub_eq_iff_eq_add',Complex.re_add_im]
    rw [mem_closedBall,dist_eq_norm,h0,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs]
    exact (lt_min_iff.mp hy).2.le) heq hsep h1
  refine ⟨h2.1,h2.2.1,?_⟩
  intro hsmall
  refine ⟨(h2.2.2 hsmall).1,?_⟩
  intro hsel
  obtain ⟨x,hx,hnum,hs⟩ := (h2.2.2 hsmall).2 hsel
  exact ⟨x,hx,hnum,lifted_members (D:=D) (t:=t) hQ hs⟩

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §§2–4. Construct the finite
analytic functions on a compact contour from one physical
character. A point outside the discs avoids all relevant zeros of
Q. The transfer identity is used only there. -/
noncomputable section
open Set Real Polynomial
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Step65.Ray
open Harmonic Fusion Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {a α : ℝ} {n : ℕ} {P : ℂ[X]} {z : ℂ}
  {t : Contour.Extension α} {K : Set ℂ} {R : ℝ}

theorem wave_injective_prod {x y : ℝ} {θ ψ : CircleAngle} (h : wave x θ = wave y ψ) :
    (x,θ) = (y,ψ) := by
  have he := congrArg norm h
  rw [wave_size,wave_size] at he
  obtain rfl := Real.exp_injective he
  rw [wave_injective x h]

theorem lift_mem {x : ℝ} {θ : CircleAngle} (hp : P ≠ 0) (hz : single P x θ = 0) :
    (x,θ) ∈ lifts P := by
  let v := cylinder x θ
  have hv : v ∈ P.roots := (mem_roots hp).mpr hz
  refine Multiset.mem_bind.mpr ⟨v,hv,?_⟩
  have he := factors x (pointOf v).1 θ (pointOf v).2
  rw [point_spec,show cylinder x θ = v from rfl,sub_self] at he
  have h0 := (div_eq_zero_iff.mp he.symm).resolve_right (mul_ne_zero (by norm_num) (wave_ne x θ))
  rcases mul_eq_zero.mp h0 with h|h
  · exact Multiset.mem_cons.mpr (.inl (wave_injective_prod (sub_eq_zero.mp h)))
  exact Multiset.mem_cons.mpr (.inr (Multiset.mem_singleton.mpr
    (wave_injective_prod (sub_eq_zero.mp h))))

theorem uncovered_single {x : ℝ} {θ : CircleAngle}
    (hu : Uncovered (lifts P) n R (x,θ)) (hp : P ≠ 0) : single P x θ ≠ 0 := by
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (Multiset.mem_toList.mpr (lift_mem hp h))
  have hh := hu.1 ⟨i,hi⟩
  rw [atom,he,dist_self] at hh
  exact (not_lt_of_ge hh) (exp_pos _)

theorem usable_regular {x : ℝ} {θ : CircleAngle} {i : ℤ}
    (hu : Usable (lifts P) n R x a (θ+i • turn a)) (hp : P ≠ 0) (hx : x ≠ 0) :
    (physical n P x a θ).Regular i :=
  ⟨uncovered_single hu.1 hp,uncovered_single hu.2 hp,source_ne hx _ _⟩

def edgeData (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (z : ℂ) :=
  physical n P z.re a (base t a z.im)

def edgeArg (t : Contour.Extension α) (a : ℝ) (i : ℕ) (z : ℂ) :=
  initial z.re a (z.im+Phase.evalAngle t a 0) i

def vertices (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ) (z : ℂ) :=
  (edgeData t n P a z).l i

def sites (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ) (z : ℂ) :=
  (edgeData t n P a z).h i

def transferSum (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (r : Word n) (b e : ℕ) (z : ℂ) :=
  probe d r (e-b-1) (edgeArg t a b z)

theorem edgeArg_eq (t : Contour.Extension α) (a : ℝ) (i : ℕ) (z : ℂ) :
    edgeArg t a i z = (z+Phase.evalAngle t a i*Complex.I)/2 := by
  unfold edgeArg initial Phase.evalAngle atAngle
  push_cast
  rw [add_mul (z.im:ℂ),←add_assoc (z.re:ℂ),Complex.re_add_im]
  ring

theorem edgeArg_off (hx : z.re ≠ 0) (t : Contour.Extension α) (a : ℝ) (i : ℕ) :
    (edgeArg t a i z).re ≠ 0 := initial_off hx _ _ _

theorem edgeArg_analytic (t : Contour.Extension α) (a : ℝ) (i : ℕ) (z : ℂ) :
    AnalyticAt ℂ (edgeArg t a i) z := by
  rw [show edgeArg t a i = fun y => (y+Phase.evalAngle t a i*Complex.I)/2 from
    funext (edgeArg_eq t a i)]
  fun_prop

theorem vertices_eq (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ) (z : ℂ) :
    vertices t n P a i z = P.eval (s (edgeArg t a i z-atAngle a/2)) :=
  left_coe n P z.re a (z.im+Phase.evalAngle t a 0) i

theorem vertices_analytic (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ)
    (z : ℂ) : AnalyticAt ℂ (vertices t n P a i) z := by
  rw [show vertices t n P a i = fun y => P.eval (s (edgeArg t a i y-atAngle a/2))
    from funext (vertices_eq t n P a i)]
  have h : AnalyticAt ℂ (fun y => s (edgeArg t a i y-atAngle a/2)) z := by
    have he := edgeArg_analytic t a i z
    unfold s
    fun_prop
  exact (Step65.Det.eval_analytic _ _).comp h

theorem sites_eq (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ) (z : ℂ) :
    sites t n P a i z = Phase.actualSite n (Phase.evalAngle t a i) z := by
  have he : sites t n P a i z =
      Complex.tanh (edgeArg t a i z) * s (edgeArg t a i z)^(2*n) :=
    physical_h_coe n P z.re a (z.im+Phase.evalAngle t a 0) i
  rw [he,edgeArg_eq]
  rfl

theorem sites_analytic (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (i : ℕ)
    (hx : z.re ≠ 0) : AnalyticAt ℂ (sites t n P a i) z := by
  rw [show sites t n P a i = Phase.actualSite n (Phase.evalAngle t a i) from
    funext (sites_eq t n P a i)]
  have h := Step61.Site.Fusion.cosh_off (edgeArg_off hx t a i)
  rw [edgeArg_eq] at h
  unfold Phase.actualSite Phase.siteH Phase.X
  simp only [Complex.tanh_eq_sinh_div_cosh]
  fun_prop (disch:=assumption)

theorem transferSum_analytic (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (r : Word n) (b e : ℕ) (hx : z.re ≠ 0) : AnalyticAt ℂ (transferSum t d r b e) z :=
  (analytic_probe d r _ (edgeArg_off hx t a b)).comp (edgeArg_analytic t a b z)

def bandRegular (t : Contour.Extension α) (n : ℕ) (P : ℂ[X]) (a : ℝ) (z : ℂ) : Prop :=
  ∀ i : ℕ, i ≤ t.u+2*t.v → (edgeData t n P a z).Regular i

theorem regular_of_usable (hx : z.re ≠ 0) (hp : P ≠ 0)
    (hu : ∀ i ≤ t.u+2*t.v, Usable (lifts P) n R z.re a
      (base t a z.im + (i:ℤ) • turn a)) : bandRegular t n P a z :=
  fun i hi => usable_regular (hu i hi) hp hx

theorem vertices_ne (hr : bandRegular t n P a z) {i : ℕ} (hi : i ≤ t.u+2*t.v+1) :
    vertices t n P a i z ≠ 0 := by
  by_cases h : i ≤ t.u+2*t.v
  · exact (hr i h).1
  have h0 := (hr (t.u+2*t.v) le_rfl).2.1
  unfold edgeData at h0
  rw [physical_next,show ((t.u+2*t.v:ℕ):ℤ)+1 = i by omega] at h0
  exact h0

theorem transferSum_formula (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n) (hx : z.re ≠ 0)
    (hr : bandRegular t n (Q n (d.w r)) a z)
    {b e : ℕ} (hb : b < e) (he : e ≤ t.u+2*t.v+1) :
    let P := Q n (d.w r)
    transferSum t d r b e z = vertices t n P a b z * vertices t n P a e z *
      ∑ i ∈ Finset.Ico b e, sites t n P a i z /
        (vertices t n P a i z * vertices t n P a (i+1) z) := by
  let M := e-b-1
  have h0 := probe_sum d ha hi r M hx (z.im+Phase.evalAngle t a 0) b (by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j=k := ⟨j.toNat,by omega⟩
    exact hr k (by unfold M at hj;omega))
  rw [show (b:ℤ)+((M+1:ℕ):ℤ) = e by unfold M;omega] at h0
  refine h0.trans (congrArg (fun v => vertices t n (Q n (d.w r)) a b z *
    vertices t n (Q n (d.w r)) a e z * v) ?_)
  refine Finset.sum_bij' (fun k _ => b+k) (fun i _ => i-b) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    unfold M at hk
    omega
  · intro i hi'
    rw [Finset.mem_Ico] at hi'
    rw [Finset.mem_range]
    unfold M
    omega
  · exact fun _ _ => by omega
  · intro i hi'
    rw [Finset.mem_Ico] at hi'
    omega
  · intro k _
    unfold sites vertices edgeData base
    simp only [Data.Y,physical_next,Nat.cast_add,Nat.cast_one]

def physicalSegment (t : Contour.Extension α) (d : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (r : Word n)
    (hc : IsCompact K) (hx : ∀ z ∈ K, z.re ≠ 0)
    (hr : ∀ z ∈ frontier K, bandRegular t n (Q n (d.w r)) a z) :
    Contour.Segment K 0 (t.u+2*t.v) where
  Q := vertices t n (Q n (d.w r)) a
  h := sites t n (Q n (d.w r)) a
  T := transferSum t d r
  compact := hc
  vertex i _ _ z _ := vertices_analytic _ _ _ _ i z
  vertex_ne _ _ h z hz := vertices_ne (hr z hz) h
  site i _ _ z hz := sites_analytic _ _ _ _ i (hx z hz)
  site_ne _ _ _ z hz := source_ne (hx z hz) _ _
  analytic b e _ _ _ z hz := transferSum_analytic _ d r b e (hx z hz)
  formula _ _ _ hb he z hz := transferSum_formula d ha hi r
    (hx z (hc.isClosed.frontier_subset hz)) (hr z hz) hb he

end XXZ.Step70.Angles.Potential
end
