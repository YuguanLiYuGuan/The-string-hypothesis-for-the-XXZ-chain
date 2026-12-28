import XXZ.PhaseFourSiteRegular
import XXZ.PhaseThreeFreePhysical

/-! Step 61 resolve §§4–5. Recover the Baxter identity on a common
neighbourhood for every spectral value. The neighbourhood is chosen
using only the finitely many vector and polynomial coefficients. -/
noncomputable section
open Matrix Polynomial Complex Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step37 FcWronskian Step60.Fusion Orbit Chart Fixed.Comparison

variable {n d m : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ}
  {w : ℂ → Index n → ℂ} {A B : ℂ → ℂ[X]} {i : Word n}

def value (i : Word n) (v : ℂ → Word n → ℂ) (z u : ℂ) :=
  (Step60.Fusion.T n z u *ᵥ v z) i / v z i

theorem Eigenline.eigen (h : Eigenline n α v) (hi : v α i ≠ 0) (hs : sinh α ≠ 0) :
    ∀ᶠ z in 𝓝 α, ∀ u, Step60.Fusion.T n z u *ᵥ v z = value i v z u • v z := by
  filter_upwards [h.action,(h.regular i).continuousAt.eventually_ne hi,
    continuous_sinh.continuousAt.eventually_ne hs] with z hz hn hs' u
  obtain ⟨b,hb⟩ := hz _ (fc_homogeneous_complex_mem n hs' u)
  change Step60.Fusion.T n z u *ᵥ v z = b • v z at hb
  simp only [value,hb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

theorem analytic_value {η u : ℂ → ℂ} {x : ℂ}
    (hη : AnalyticAt ℂ η x) (hu : AnalyticAt ℂ u x) (h : sinh (η x) ≠ 0)
    (hv : ∀ j, AnalyticAt ℂ (fun t => v (η t) j) x) (hi : v (η x) i ≠ 0) :
    AnalyticAt ℂ (fun t => value i v (η t) (u t)) x := by
  unfold value
  apply AnalyticAt.div _ (hv i) hi
  simp only [Matrix.mulVec,dotProduct]
  exact univ.analyticAt_fun_sum fun k _ =>
    (Step60.Free.Physical.entry n hη h (δ:=fun _ => (0 : FcSite n)) analyticAt_const
      hu i k).mul (hv k)

def row (n : ℕ) (z u b : ℂ) (j : Fin (n+1)) :=
  rowValue z u (normDen n z u * b) (numeratorA (n:=n) 0 z u)
    (numeratorD (n:=n) 0 z u) j.val

theorem analytic_row {η u b : ℂ → ℂ} {x : ℂ} (hη : AnalyticAt ℂ η x)
    (hu : AnalyticAt ℂ u x) (hb : AnalyticAt ℂ b x) (j : Fin (n+1)) :
    AnalyticAt ℂ (fun t => row n (η t) (u t) (b t) j) x := by
  have h0 (y : ℂ) : sitePower (0 : FcSite n) y = sinh y ^ (2*(2*n)) := by
    simp [sitePower,s,←pow_mul]
  simp only [row,rowValue,normDen,numeratorA,numeratorD,h0,s,div_eq_mul_inv]
  fun_prop

theorem Eigenline.row (h : Eigenline n α v) (hi : v α i ≠ 0) (hs : sinh α ≠ 0)
    (u : FcParameter) (j : Fin (n+1)) :
    Related α v (fun p => Site.row n p.η u.val (p.τ u) j)
      (fun z => Site.row n z u.val (value i v z u.val) j) := by
  have ht := analytic_value (η:=id) (u:=fun _ => (u.val:ℂ)) analyticAt_id
    analyticAt_const hs h.regular hi
  refine ⟨(analytic_row (η:=id) analyticAt_id analyticAt_const ht j).meromorphicAt,
    fun z => rawRow n z u.val j,?_,?_,?_⟩
  · intro k l z
    exact (((Matrix.entryLinearMap ℂ ℂ k l).toContinuousLinearMap.analyticAt _).comp
      (rawRow_analytic n j (u:=fun _ => (u.val:ℂ)) analyticAt_const)).meromorphicAt
  · intro p
    have hne : sinh (p.η:ℂ) ≠ 0 := by
      rw [←ofReal_sinh,ofReal_ne_zero];exact (Real.sinh_pos_iff.mpr p.pos).ne'
    simp only [raw_eq n hne,siteRow]
    exact rowOp_eigen _ _ _ _ _ _ _ (by
      rw [smul_mulVec]; exact (congrArg (_ • ·) (p.eigen u)).trans (smul_smul ..)) _
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [h.eigen hi hs,continuous_sinh.continuousAt.eventually_ne hs] with z hz hn
  rw [raw_eq n hn,siteRow]
  exact rowOp_eigen _ _ _ _ _ _ _ (by
    rw [smul_mulVec]; exact (congrArg (_ • ·) (hz u.val)).trans (smul_smul ..)) _

theorem Coordinates.q_low (hw : Coordinates α v w) (j : Fin (n+1)) :
    Related α v (fun p => (Q n p.w).coeff j.val) (fun z => (Q n (w z)).coeff j.val) := by
  simp only [← qExpr_eval, qExpr]
  split
  · exact hw _
  exact Related.const _

def residual (n : ℕ) (z u b : ℂ) (P : ℂ[X]) :=
  ∑ j : Fin (n+1), row n z u b j * P.coeff j.val

theorem residual_eq {z u b : ℂ} {P : ℂ[X]} (hd : P.natDegree = n) :
    residual n z u b P =
      b * normDen n z u * P.eval (s (u+z/2)) -
        (numeratorA (n:=n) 0 z u * P.eval (s (u-z/2)) +
          numeratorD (n:=n) 0 z u * P.eval (s (u+3*z/2))) := by
  let c := fun j : Fin (n+1) => P.coeff j.val
  have hc (t : ℂ) : evalCoeffs c t = P.eval t := by
    rw [eval_eq_sum_range' (show P.natDegree < n+1 by omega),←Fin.sum_univ_eq_sum_range];rfl
  rw [residual]
  simp only [row]
  rw [row_sum _ _ _ _ _ c,hc,hc,hc,mul_comm b]

theorem Coordinates.baxter_ray (hw : Coordinates α v w)
    (h : Eigenline n α v) (hi : v α i ≠ 0) (hs : sinh α ≠ 0)
    (u : FcParameter) : ∀ᶠ z in 𝓝[≠] α,
      residual n z u.val (value i v z u.val) (Q n (w z)) = 0 := by
  have hr : Related α v (fun p => residual n p.η u.val (p.τ u) (Q n p.w))
      (fun z => residual n z u.val (value i v z u.val) (Q n (w z))) :=
    Related.sum _ fun j _ => (h.row hi hs u j).mul (hw.q_low j)
  exact hr.eq (Related.const _) h.nonzero (fun p => by
    rw [residual_eq (Q_leading n p.w).2];exact sub_eq_zero.mpr (p.solves u))

theorem zero_of_ray {F : ℂ → ℂ} (h : AnalyticOnNhd ℂ F Set.univ)
    (hr : ∀ u : FcParameter, F (u.val:ℂ) = 0) : F = fun _ => 0 := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
      fun e => hx (ofReal_eq_one.mp e))
  apply h.eq_of_frequently_eq analyticOnNhd_const
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))]
    with x hx using hr ⟨x,hx⟩

theorem Coordinates.branch (hw : Coordinates α v w)
    (h : Eigenline n α v) (hi : v α i ≠ 0) (hs : sinh α ≠ 0)
    (hp : Family A α) (hm : ∀ᶠ z in 𝓝 α, (A z).IsMonicOfDegree n)
    (he : ∀ᶠ z in 𝓝[≠] α, A z = Q n (w z)) :
    FirstOrder.Branch n α A (value i v) := by
  refine ⟨hp,hm,fun u => analytic_value (η:=id) (u:=fun _ => u) analyticAt_id
    analyticAt_const hs h.regular hi,?_⟩
  let F (z u : ℂ) := residual n z u (value i v z u) (A z)
  have hn : ∀ᶠ z in 𝓝 α, sinh z ≠ 0 ∧ v z i ≠ 0 ∧
      (∀ j, AnalyticAt ℂ (fun t => v t j) z) ∧
      ∀ j : Fin (n+1), AnalyticAt ℂ (fun t => (A t).coeff j.val) z :=
    (continuous_sinh.continuousAt.eventually_ne hs).and
      (((h.regular i).continuousAt.eventually_ne hi).and
      ((eventually_all.mpr fun j => (h.regular j).eventually_analyticAt).and
      (eventually_all.mpr fun j => (hp.coeff j.val).eventually_analyticAt)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  have hf (u : FcParameter) : Set.EqOn (fun z => F z u.val) (fun _ => 0) (Metric.ball α r) := by
    have ha : AnalyticOnNhd ℂ (fun z => F z u.val) (Metric.ball α r) := by
      intro z hz
      obtain ⟨hz1,hz2,hz3,hz4⟩ := hb hz
      have ht := analytic_value (η:=id) (u:=fun _ => (u.val:ℂ)) analyticAt_id
        analyticAt_const hz1 hz3 hz2
      exact univ.analyticAt_fun_sum fun j _ =>
        (analytic_row (η:=id) (u:=fun _ => (u.val:ℂ)) analyticAt_id analyticAt_const ht j).mul
          (hz4 j)
    apply ha.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball α r).isPreconnected (Metric.mem_ball_self hr)
    apply Eventually.frequently
    filter_upwards [he,hw.baxter_ray h hi hs u] with z hz hz'
    exact (congrArg (residual n z u.val (value i v z u.val)) hz).trans hz'
  filter_upwards [Metric.ball_mem_nhds α hr,hn,hm] with z hz hnz hmz
  have hg : AnalyticOnNhd ℂ (F z) Set.univ := by
    intro u _
    have ht := analytic_value (v:=v) (η:=fun _ => z) (u:=id) (x:=u) analyticAt_const
      analyticAt_id hnz.1 (fun _ => analyticAt_const) hnz.2.1
    exact univ.analyticAt_fun_sum fun j _ =>
      (analytic_row (η:=fun _ => z) (u:=id) analyticAt_const analyticAt_id ht j).mul
        analyticAt_const
  have hzero := zero_of_ray hg (fun u => hf u hz)
  intro u
  exact sub_eq_zero.mp ((residual_eq hmz.natDegree_eq).symm.trans (congrFun hzero u))

end XXZ.Step61.Site

