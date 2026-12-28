import XXZ.PhaseFourDetFixedOnto

/-! The weights S in the division estimate may grow polynomially in n.
The price of a constant number of divisions in degrees ≤ 2n is
exp(O(n log n)). -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Orbits.Rational
open Annulus
variable {S : ℝ} {N : ℕ} {P Q : ℂ[X]}

theorem monic_size (hs : 1 ≤ S) (hm : Q.Monic) (hd : Q.natDegree ≤ N)
    (hr : ∀ a, Q.IsRoot a → ‖a‖+1 ≤ S) : coeffSum Q ≤ cost N S := by
  apply (coeffSum_le hd).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply euclidean_le (by positivity)
  intro z hz
  have hh := IsAlgClosed.splits Q
  rw [hh.eval_eq_prod_roots_of_monic hm]
  apply le_trans _ (pow_le_pow_right₀ hs hd)
  rw [hh.natDegree_eq_card_roots]
  have hb (t : Multiset ℂ) (ht : ∀ a ∈ t, ‖a‖+1 ≤ S) :
      ‖(t.map (z-·)).prod‖ ≤ S^t.card := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
      have ha := (norm_sub_le z a).trans (by linarith [ht a (by simp)] : ‖z‖+‖a‖ ≤ S)
      exact mul_le_mul ha (ih (fun _ hu => ht _ (Multiset.mem_cons_of_mem hu)))
        (norm_nonneg _) (by positivity)
  exact hb _ (fun a ha => hr _ ((mem_roots hm.ne_zero).mp ha))

def reduction (N : ℕ) (S : ℝ) := ((N:ℝ)+1)*(1+cost N S ^2)

theorem reduction_pos (N : ℕ) (S : ℝ) : 0 ≤ reduction N S := by unfold reduction;positivity

theorem reduce_size (hd : P.natDegree ≤ N) (hs : 1 ≤ S)
    (hm : Q.Monic) (he : Q.natDegree ≤ N) (hr : ∀ a, Q.IsRoot a → ‖a‖+1 ≤ S) :
    coeffSum (P %ₘ Q) ≤ reduction N S * coeffSum P := by
  apply (mod_bound hd hs hm hr).trans
  have hn := coeffSum_nonneg P
  have hp := monic_size hs hm he hr
  have h₀ : 0 ≤ cost N S := (coeffSum_nonneg _).trans hp
  rw [reduction,pow_two]
  gcongr

end XXZ.Step65.Orbits.Rational
end

noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step61.Site.Node.Fine Annulus Step65.Orbits.Rational
variable (f : Frame)

def logScale := 1 + Real.log f.n
def growth := f.scale * f.logScale
def localRadius := ((f.M₀:ℝ)+1)*(2*Step61.Site.Node.Fine.base f.n+1)
def budget := 4*f.localRadius+3
def red := reduction (2*f.n) f.budget

theorem log_scale : Scale logScale := by
  intro g
  apply le_add_of_nonneg_right
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ g.n from le_trans g.positive g.hn))

theorem growth_scale : Scale growth := fun g => one_le_mul_of_one_le_of_one_le
  (scale_one g) (log_scale g)

theorem level {F : Frame → ℝ} (h : Controlled scale F) : Controlled growth F := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,fun g => ⟨(h g).1,(h g).2.trans (Real.exp_le_exp.mpr ?_)⟩⟩
  rw [growth,←mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg ha (zero_le_one.trans (scale_one _))) (log_scale _)

theorem log_n : Controlled logScale (fun g => (g.n:ℝ)) := by
  refine ⟨1,by norm_num,fun g => ⟨by positivity,?_⟩⟩
  have hp : 0 < g.n := g.positive.trans_le g.hn
  rw [one_mul]
  exact (Real.exp_log (by positivity : 0 < (g.n:ℝ))).symm.trans_le
    (Real.exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one))

theorem budget_control : Controlled logScale budget := by
  have hb : Controlled logScale (fun g => Step61.Site.Node.Fine.base g.n) :=
    (log_scale.const 1000 (by norm_num)).mul (((log_scale.const 100 (by norm_num)).mul
      (log_n.pow 2)).pow 4)
  have hm : Controlled logScale (fun g => (g.M₀:ℝ)) :=
    log_n.of_bound (fun _ => by positivity) (fun g => Nat.cast_le.mpr (Nat.sub_le _ _))
  have hu := log_scale.const 1 zero_le_one
  have hl : Controlled logScale localRadius := (hm.add hu log_scale).mul
    (((log_scale.const 2 (by norm_num)).mul hb).add hu log_scale)
  exact ((log_scale.const 4 (by norm_num)).mul hl).add (log_scale.const 3 (by norm_num)) log_scale

theorem budget_power : Controlled growth (fun g => g.budget ^ (2*g.n)) := by
  obtain ⟨a,ha,h⟩ := budget_control
  refine ⟨2*a,by positivity,fun g =>
    ⟨pow_nonneg (h g).1 _,(pow_le_pow_left₀ (h g).1 (h g).2 _).trans ?_⟩⟩
  rw [←Real.exp_nat_mul,Real.exp_le_exp,growth]
  push_cast
  have hp := zero_le_one.trans (log_scale g)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.le
    (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg ha hp)).trans_eq (by ring)

theorem red_control : Controlled growth red := by
  have hc : Controlled growth (fun g => ((2*g.n:ℕ):ℝ)+1) := by
    simpa using level (count.add one scale_one)
  exact hc.mul ((level one).add ((hc.mul budget_power).pow 2) growth_scale)

theorem local_pos : 0 ≤ f.localRadius := by unfold localRadius Step61.Site.Node.Fine.base;positivity

theorem budget_ge : 1 ≤ f.budget := by unfold budget;linarith [f.local_pos]

end XXZ.Step65.Orbits.Nodes.Frame

end

noncomputable section
open Polynomial Complex Metric
namespace XXZ.Step65.Orbits.Nodes.Frame
open Annulus Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Auxiliary
  Step65.Orbits.Rational
variable (f : Frame)

def bounded : Prop := ∀ a, f.R.IsRoot a → ‖a‖ ≤ 2*Step61.Site.Node.Fine.base f.n

theorem nearby (hb : f.bounded) {x : Fin f.M₀ → ℂ}
    (hx : ∀ i, ‖x i-f.u.1 i‖ ≤ 1) :
    ∀ a, (Step61.Chart.monic x).IsRoot a → ‖a‖ ≤ f.localRadius := by
  have ht := congrArg Prod.fst f.lift.initial
  change f.u.1=f.x.1 at ht
  have hR : Step61.Chart.monic f.u.1=f.R := by rw [ht];rfl
  apply nearby_root hx
  · unfold Step61.Site.Node.Fine.base;positivity
  change ∀ a, (Step61.Chart.monic f.u.1).IsRoot a → ‖a‖ ≤ 2*Step61.Site.Node.Fine.base f.n
  rw [hR]
  exact hb

theorem near_budget (hb : f.bounded) {x : Fin f.M₀ → ℂ}
    (hx : ∀ i, ‖x i-f.u.1 i‖ ≤ 1) :
    ∀ a, (Step61.Chart.monic x).IsRoot a → ‖a‖+1 ≤ f.budget := by
  intro a ha
  unfold budget
  linarith [f.nearby hb hx a ha,f.local_pos]

theorem norm_budget (hb : f.bounded) {x : Fin f.M₀ → ℂ}
    (hx : ∀ i, ‖x i-f.u.1 i‖ ≤ 1) :
    ∀ a, (normPoly f.α (Step61.Chart.monic x)).IsRoot a → ‖a‖+1 ≤ f.budget := by
  intro a ha
  have hh := prod_root (angle_re f.d f.m) (f.nearby hb hx) ha
  unfold budget
  linarith

def top := f.height + (2*f.n:ℝ)*f.height
def high := (2:ℝ)*(((f.n+1:ℝ)*f.top)^2*2^f.n)
def highSum := (((2*f.n:ℕ):ℝ)+1)*f.high
def selectPrice := f.height+f.red*f.highSum

theorem top_control : Controlled growth top :=
  level (height_control.add (count.mul height_control) scale_one)

theorem high_control : Controlled growth high :=
  (level two).mul ((((level (n_size.cast.add one scale_one)).mul top_control).pow 2).mul
    (level (n_size.power 2 (by norm_num))))

theorem highSum_control : Controlled growth highSum := by
  have hc : Controlled growth (fun g => ((2*g.n:ℕ):ℝ)+1) := by
    simpa using level (count.add one scale_one)
  exact hc.mul high_control

theorem select_control : Controlled growth selectPrice :=
  (level height_control).add (red_control.mul highSum_control) growth_scale

theorem vector_size {x : Param f.n f.m f.k 0} (hx : ‖x‖ ≤ f.height) :
    (vector f.w f.d x).natDegree ≤ 2*f.n ∧ coeffSum (vector f.w f.d x) ≤ f.highSum := by
  let a := leftMap f.w x.2.2
  let b := rightMap f.w x.2.2
  let p := first x.2.1
  let q := companion f.d x
  have ha : a.degree < f.n := left_degree _ _
  have hb : b.degree < f.n := right_degree _ _
  have ha' := natDegree_le_of_degree_le ha.le
  have hb' := natDegree_le_of_degree_le hb.le
  have hp : p.natDegree ≤ f.k := (Step61.Nearby.first_monic x.2.1).2.le
  have hq : q.natDegree ≤ f.k := companion_deg f.d x
  have ht (P : ℂ[X]) (hP : P.natDegree ≤ f.k) :
      (P.comp (orbitLambda f.m f.d)).natDegree ≤ f.n := by
    rw [natDegree_comp,lambda_deg]
    exact (Nat.mul_le_mul_right _ hP).trans f.base.bound
  have hd : (vector f.w f.d x).natDegree ≤ 2*f.n := by
    rw [two_mul]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (ht _ hp) hb'))
      (natDegree_mul_le.trans (Nat.add_le_add (ht _ hq) ha')))
  have hH : 1 ≤ f.height := by unfold height;linarith [central_control.nonneg f]
  have hh : f.height ≤ f.top := le_add_of_nonneg_right (by positivity)
  have hh' : (2*f.n:ℝ)*f.height ≤ f.top := le_add_of_nonneg_left (by positivity)
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hx
  have hm : ‖low f.n a b‖ ≤ f.top :=
    (f.project.1 _).trans ((mul_le_mul_of_nonneg_left hx.2.2 (by positivity)).trans hh')
  have h₁ (i : ℕ) : ‖a.coeff i‖ ≤ f.top := by
    by_cases hi : i<f.n
    · exact (norm_le_pi_norm (low f.n a b) (.inl ⟨i,hi⟩)).trans hm
    rw [(degree_lt_iff_coeff_zero _ _).mp ha i (not_lt.mp hi),norm_zero]
    exact top_control.nonneg _
  have h₂ (i : ℕ) : ‖b.coeff i‖ ≤ f.top := by
    by_cases hi : i<f.n
    · exact (norm_le_pi_norm (low f.n a b) (.inr ⟨i,hi⟩)).trans hm
    rw [(degree_lt_iff_coeff_zero _ _).mp hb i (not_lt.mp hi),norm_zero]
    exact top_control.nonneg _
  have h₃ (i : ℕ) : ‖p.coeff i‖ ≤ f.top := by
    unfold p
    rw [first_eq]
    apply (Nodes.monic_size hH _ _ _).trans hh
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hH)).mpr
    exact fun j => (norm_le_pi_norm x.2.1 (.inl j)).trans hx.2.1
  have h₄ (i : ℕ) : ‖q.coeff i‖ ≤ f.top := by
    unfold q
    rw [companion_half f.positive f.base.bound,coeff_C_mul,lower_coeff,norm_mul,sign_norm,one_mul]
    split
    · rename_i hi
      exact (norm_le_pi_norm x.2.1 (.inr ⟨i,hi⟩)).trans (hx.2.1.trans hh)
    rw [norm_zero]
    exact top_control.nonneg _
  refine ⟨hd,sum_of_coeff hd fun i => ?_⟩
  unfold vector high
  rw [mul_comm _ (rightMap _ _),mul_comm _ (leftMap _ _),coeff_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (comp_size f.positive f.base.bound f.d hb' hp h₂ h₃ i)
    (comp_size f.positive f.base.bound f.d ha' hq h₁ h₄ i))

end XXZ.Step65.Orbits.Nodes.Frame
