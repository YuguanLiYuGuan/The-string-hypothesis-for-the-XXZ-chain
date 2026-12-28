import XXZ.PhaseFourDetNodeNonsingular
import XXZ.PhaseFourDetNodeCore
import XXZ.PhaseFourSiteUniversal
import XXZ.PhaseFourDetOrbitDisks
import XXZ.PhaseFourDetActual

/-! A single quantitative local inverse constructs a meromorphic
continuation of one solution. Its Jacobian is required to be
nonzero only at nonreal X. -/
noncomputable section
open Complex Polynomial Metric Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {w : Normal n m k 0} {p : Param n m k 0}
    {a : ℂ → Param n m k 0} {A B : ℂ → ℂ[X]} {v : ℂ → Index n → ℂ} {K : ℝ}

def Branch (m d : ℕ) (r : ℝ) (v : ℂ → Index n → ℂ) : Prop :=
  ∃ g : ℂ → Index n → ℂ, (∀ᶠ z in 𝓝[≠] angle d m, g (2*cosh z) = v z) ∧
    ∀ y ∈ ball (xi m d) r, (∀ i, MeromorphicAt (fun z => g z i) y) ∧
      (y.im ≠ 0 → AnalyticAt ℂ g y ∧ (Step65.Det.J (y/2) (g y)).det ≠ 0)

theorem ordinary_match (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Lift d A B w p a)
    (he : ∀ᶠ z in 𝓝[≠] angle d m, A z=Q n (v z) ∧ B z=C (δ m z)*FcWronskian.T n (v z)) :
    ∀ᶠ z in 𝓝[≠] angle d m, ordinary w d (2*cosh z,a z) = v z := by
  filter_upwards [Jac.delta_event hm hd,h.decoded.filter_mono nhdsWithin_le_nhds,he]
    with z hz h₀ h₁
  rw [ordinary,shift_eq hz.1,pair_eq hz.1,h₀]
  funext i
  rw [unscaled_apply,data,h₁.1,h₁.2]
  rcases i with j|j
  · rw [coord,Sum.elim_inl,Sum.elim_inl,one_mul,Q,input_low];rfl
  rw [coord,Sum.elim_inr,Sum.elim_inr,ite_eq_right (show j.val ≠ n from j.isLt.ne),
    coeff_C_mul,inv_mul_cancel_left₀ hz.2,FcWronskian.T,input_low];rfl

theorem total_zero {z : ℂ} {q : Param n m k 0} (h : transverse w d (z,q) = 0) :
    total w d (z,q) = (z,0) := congrArg (Prod.mk z) h

theorem total_at (p : Param n m k 0) (h : atChart w d (angle d m,p) = 0) :
    total w d (xi m d,p) = (xi m d,0) := by
  apply total_zero
  simp only [transverse,ite_true,h,smul_zero]

theorem total_off {z : ℂ} (p : Param n m k 0)
    (hk : k*m ≤ n) (hm : 0 < m) (hx : 2*cosh z ≠ xi m d)
    (hs : sinh z ≠ 0) (hδ : δ m z ≠ 0) (h : atChart w d (z,p) = 0) :
    total w d (2*cosh z,p) = (2*cosh z,0) := by
  have hh : shift m (2*cosh z) ≠ 0 := by rw [shift_eq hs];exact hδ
  have hz := chart_eq hm hk hs hδ w d p
  apply total_zero
  rw [transverse_eq hx hh,mul_div_cancel_left₀ _ two_ne_zero,←hz,h,smul_zero]

theorem chart_zero (h : Lift d A B w p a) :
    ∀ᶠ z in 𝓝 (angle d m), atChart w d (z,a z) = 0 := by
  filter_upwards [h.solved] with z hz
  rw [atChart,hz,sub_self,map_zero]

theorem away {f : ℂ → ℂ} {x c : ℂ} (h : HasDerivAt f c x) (hc : c ≠ 0) :
    ∀ᶠ z in 𝓝[≠] x, f z ≠ f x :=
  (tendsto_nhdsWithin_iff.mp (h.tendsto_nhdsNE hc)).2

theorem xi_event (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ z in 𝓝[≠] (angle d m), 2*cosh z ≠ xi m d := by
  unfold xi
  exact away ((hasDerivAt_cosh (angle d m)).const_mul (2:ℂ))
    (mul_ne_zero two_ne_zero (xi_sinh hm hd))

theorem total_solved (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (h : Lift d A B w p a) :
    ∀ᶠ z in 𝓝[≠] (angle d m), total w d (2*cosh z,a z) = (2*cosh z,0) := by
  have hm' : 0 < m := by omega
  filter_upwards [(chart_zero h).filter_mono nhdsWithin_le_nhds,xi_event hm hd,
    Jac.delta_event hm hd] with z hz hu hh
  exact total_off (w:=w) (d:=d) (z:=z) (a z) hk hm' hu hh.1 hh.2 hz

theorem branch (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hK : 1 ≤ K)
    (h : Lift d A B w p a)
    (he : ∀ᶠ z in 𝓝[≠] angle d m, A z=Q n (v z) ∧ B z=C (δ m z)*FcWronskian.T n (v z))
    (hb : ∀ u ∈ closedBall (xi m d,a (angle d m)) 3, ‖total w d u‖ ≤ K)
    (hl : ∀ y, ‖y‖ ≤ K*‖Jac.partialMap (atChart w d) (angle d m,a (angle d m)) y‖) :
    Branch m d (1/(8*inversePrice K^3)) v := by
  let q := (xi m d,a (angle d m))
  have hh := total_solved hm hd hk h
  have h₀ : total w d q = (xi m d,0) := total_at (a (angle d m)) (chart_zero h).self_of_nhds
  have hn : K ≤ inversePrice K := by unfold inversePrice;nlinarith
  obtain ⟨G,hg,ht⟩ := inverse_disk (param_size (by omega : 0 < m) hk)
    (total_analytic hm hd hk w) (hK.trans hn) (fun y hy => (hb y hy).trans hn)
    (total_lower hm hd hk hK hb hl)
  rw [h₀] at ht
  let b (y : ℂ) := (G (y,0)).2
  let g (y : ℂ) := ordinary w d (y,b y)
  refine ⟨g,?_,?_⟩
  · have hv : Tendsto (fun z => (2*cosh z,a z)) (𝓝 (angle d m)) (𝓝 q) :=
      (show ContinuousAt (fun z => 2*cosh z) (angle d m) by fun_prop).prodMk h.analytic.continuousAt
    filter_upwards [(hv.eventually hg).filter_mono nhdsWithin_le_nhds,
      hh,ordinary_match hm hd h he] with z hz h₁ h₂
    rw [h₁] at hz
    change ordinary w d (2*cosh z,(G (2*cosh z,0)).2) = _
    rw [hz];exact h₂
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := ht (y,0) (by
    simpa only [mem_ball,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hy)
  have h₅ : (G (y,0)).1 = y := congrArg Prod.fst h₂
  have h₄ : G (y,0) = (y,b y) := Prod.ext h₅ rfl
  rw [h₄] at h₃
  have ha : AnalyticAt ℂ (fun z => (z,b z)) y :=
    analyticAt_id.prod (analyticAt_snd.comp (h₁.comp (f:=fun z => (z,0))
      (analyticAt_id.prod analyticAt_const)))
  constructor
  · intro i
    have h₅ := analyticAt_pi_iff.mp ((pair_analytic (by omega : 0 < m) w d (y,b y)).comp (f:=fun t => (t,b t)) ha) i
    simp only [g,ordinary,unscaled_apply]
    rcases i with j|j
    · exact (MeromorphicAt.const _ _).mul h₅.meromorphicAt
    exact (shift_analytic m y).meromorphicAt.inv.mul h₅.meromorphicAt
  intro hi
  have hs := shift_nonreal (by omega : 0 < m) hi
  have hv : y ≠ xi m d := fun e => hs (e.symm ▸ shift_zero hm hd)
  exact ⟨(ordinary_analytic (by omega) w d (y,b y) hs).comp (f:=fun t => (t,b t)) ha,nonsingular hm hk hv hs h₃⟩

end XXZ.Step65.Orbits.Nodes

end

/-! Continue the actual determinant identity across the other
zeros of h. They cause at worst finite poles in the unscaled
coordinate system. -/
noncomputable section
open Complex Polynomial Filter Matrix
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step33 Step37 FcWronskian Step61.Site Step65.Det
variable {n : ℕ} {z : ℂ} {v : ℂ → Index n → ℂ}

theorem expr_meromorphic {κ : Type*} {x : ℂ → κ → ℂ}
    (h : ∀ i, MeromorphicAt (fun y => x y i) z) (p : FcExpr κ) :
    MeromorphicAt (fun y => p.eval (x y)) z := by
  induction p with
  | const => exact MeromorphicAt.const _ _
  | var i => exact h i
  | add _ _ hp hq => exact hp.add hq
  | mul _ _ hp hq => exact hp.mul hq

theorem map_meromorphic (h : ∀ i, MeromorphicAt (fun y => v y i) z)
    (i : Index n) : MeromorphicAt (fun y => mapCoeff n (y/2) (v y) i) z := by
  simp only [Universal.fixed_eval,fcValues,Universal.fixed,FcExpr.eval_subst]
  apply expr_meromorphic
  rintro (_|j)
  · exact (show AnalyticAt ℂ (fun y => y/2) z by fun_prop).meromorphicAt
  exact h j

theorem det_meromorphic {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, MeromorphicAt (fun y => D y i j) z) :
    MeromorphicAt (fun y => (D y).det) z := by
  simp only [Matrix.det_apply']
  refine MeromorphicAt.fun_sum fun σ _ => (MeromorphicAt.const _ _).mul ?_
  exact MeromorphicAt.fun_prod (fun i _ => h (σ i) i)

theorem J_meromorphic (h : ∀ i, MeromorphicAt (fun y => v y i) z) :
    MeromorphicAt (fun y => (J (y/2) (v y)).det) z := by
  apply det_meromorphic
  intro i j
  have hv (u : ℂ → Index n → ℂ) (hu : ∀ l, MeromorphicAt (fun y => u y l) z) :
      MeromorphicAt (fun y => (site n (y/2) (u y)).coeff i.val) z := by
    simpa only [mapCoeff,Equiv.apply_symm_apply] using
      map_meromorphic hu (finSumFinEquiv.symm i)
  simp only [centered_J]
  exact ((hv (fun y => v y+direction j) (fun i => (h i).add (MeromorphicAt.const _ _))).sub
    (hv (fun y => v y-direction j) (fun i => (h i).sub (MeromorphicAt.const _ _)))).mul
      (MeromorphicAt.const _ _)

theorem input_meromorphic {f : ℂ → Fin n → ℂ}
    (h : ∀ i, MeromorphicAt (fun y => f y i) z) (a : ℂ) (j : ℕ) :
    MeromorphicAt (fun y => (input n a (f y)).coeff j) z := by
  rcases lt_trichotomy j n with hj|rfl|hj
  · exact (h ⟨j,hj⟩).congr (Eventually.of_forall fun y => (input_low n a (f y) ⟨j,hj⟩).symm)
  · simp only [input_top];exact MeromorphicAt.const _ _
  simp only [input_high _ _ _ j hj]
  exact MeromorphicAt.const _ _

theorem B_meromorphic (h : ∀ i, MeromorphicAt (fun y => v y i) z) :
    MeromorphicAt (fun y => (B (v y)).det) z := by
  apply det_meromorphic
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    split
    · exact (input_meromorphic (f:=fun y => v y ∘ Sum.inr) (fun l => h (.inr l)) 0 _).neg
    exact MeromorphicAt.const _ _
  | right j =>
    simp only [B,sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · exact input_meromorphic (f:=fun y => v y ∘ Sum.inl) (fun l => h (.inl l)) 1 _
    exact MeromorphicAt.const _ _

end XXZ.Step65.Orbits.Nodes

end

/-! Apply the continued determinant identity to exclude every nonreal
zero of the actual trace polynomial on the common disk. The identity
holds at a punctured neighbourhood of ξ by the η-parametrization. -/
noncomputable section
open Complex Polynomial Filter Matrix Metric
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step33 Step37 FcWronskian Step60.Fusion Step61.Orbit Step65.Det
variable {n m d : ℕ} {r : ℝ} {H : ℂ → FcMat n}
    {A T₁ : Word n → ℂ → ℂ[X]} {v : Word n → ℂ → Index n → ℂ} {b j : Word n → ℤ}

theorem disk (hm : 2 ≤ m) (hd : d.Coprime m) (h : AtNode n m d H A T₁ v b j)
    (hg : ∀ i, Branch m d r (v i)) (y : ℂ) (hy : y ∈ Arithmetic.Near.zeros n) :
    r ≤ ‖xi m d-y‖ := by
  by_contra! hlt
  have hr : 0 < r := (norm_nonneg _).trans_lt hlt
  choose g he hb using hg
  let L (t : ℂ) := (poly n).eval t * ∏ i, (B (g i t)).det
  let R (t : ℂ) := nu (t/2)^((2*n)*Fintype.card (Word n)) * ∏ i, (J (t/2) (g i t)).det
  let S := ball (xi m d) r
  have hN (u : ℂ) : AnalyticAt ℂ (fun t => nu (t/2)^((2*n)*Fintype.card (Word n))) u := by
    unfold nu;fun_prop
  have hL : MeromorphicOn L S := fun u hu =>
    (eval_analytic _ u).meromorphicAt.mul
      (MeromorphicAt.fun_prod fun i _ => B_meromorphic (hb i u hu).1)
  have hR : MeromorphicOn R S := fun u hu =>
    (hN u).meromorphicAt.mul (MeromorphicAt.fun_prod fun i _ => J_meromorphic (hb i u hu).1)
  have ht : Tendsto (fun t => 2*cosh t) (𝓝[≠] angle d m) (𝓝[≠] xi m d) :=
    ((hasDerivAt_cosh _).const_mul (2:ℂ)).tendsto_nhdsNE
      (mul_ne_zero two_ne_zero (xi_sinh hm hd))
  have hs : xi m d ∈ S := mem_ball_self hr
  have htop : meromorphicOrderAt (L-R) (xi m d) = ⊤ := by
    by_contra hne
    have hz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      ((hL.sub hR) _ hs)).mp hne
    obtain ⟨z,h₁,h₂,h₃⟩ := ((ht.eventually hz).and
      (h.product.and (eventually_all.mpr he))).exists
    apply h₁
    rw [Pi.sub_apply,sub_eq_zero]
    simp only [L,R,h₃,show 2*cosh z/2 = cosh z by ring,←value_eq]
    exact h₂
  have hu : y ∈ S := by
    rw [show S = ball (xi m d) r by rfl,mem_ball,dist_comm,dist_eq_norm]
    exact hlt
  have hy' : (Arithmetic.polyC (Arithmetic.xxzPoly n)).eval y = 0 :=
    (mem_roots (Angle.poly_ne n)).mp hy
  have hi : y.im ≠ 0 := by
    intro hz
    apply Arithmetic.Near.center_ne n y.re
    rwa [show (y.re:ℂ)=y by apply Complex.ext <;> simp [hz]]
  have hpoly : (poly n).eval y = 0 := by
    obtain ⟨P,hP⟩ := trace_dvd n
    rw [hP,eval_mul,hy',zero_mul]
  have hne : nu (y/2) ≠ 0 := by
    intro hzero
    have hz : y/2 = 1 ∨ y/2 = -1 := sq_eq_one_iff.mp (sub_eq_zero.mp hzero)
    rcases hz with hz|hz
    · exact hi (by rw [show y = 2 by linear_combination 2*hz];norm_num)
    exact hi (by rw [show y = -2 by linear_combination 2*hz];norm_num)
  have ha (i) := (hb i y hu).2 hi
  have h₁ : AnalyticAt ℂ L y :=
    (eval_analytic _ y).mul (Finset.univ.analyticAt_fun_prod fun i _ => analytic_B (ha i).1)
  have h₂ : AnalyticAt ℂ R y :=
    (hN y).mul (Finset.univ.analyticAt_fun_prod fun i _ => analytic_J (ha i).1)
  have hz := meromorphicOrderAt_eq_top_iff.mp
    ((hL.sub hR).meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_ball _ _).isPreconnected hs hu htop)
  have eq : L y = R y := tendsto_nhds_unique_of_eventuallyEq
    h₁.continuousAt.continuousWithinAt h₂.continuousAt.continuousWithinAt
    (hz.mono fun _ h => sub_eq_zero.mp h)
  unfold L R at eq
  rw [hpoly,zero_mul] at eq
  exact mul_ne_zero (pow_ne_zero _ hne)
    (Finset.prod_ne_zero_iff.mpr fun i _ => (ha i).2) eq.symm

end XXZ.Step65.Orbits.Nodes
