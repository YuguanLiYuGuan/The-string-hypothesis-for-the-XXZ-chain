import XXZ.PhaseFourSiteCircleTransport
import XXZ.PhaseFourSiteFusionCircle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A common neighbourhood on the parameter disc. Its radius
is a positive absolute multiple of ‖sinh η‖, independent of
the number of sites or the coefficient direction. -/
noncomputable section
open Complex Metric Filter
open scoped ComplexConjugate Topology
namespace XXZ.Step61.Site.Station
open Step37

theorem shift_star : ∀ᶠ z in 𝓝 (0:ℂ), fcDirectionShift (conj z) = conj (fcDirectionShift z) := by
  have hinv := (hasStrictDerivAt_sinh (0:ℂ)).eventually_left_inverse (by simp)
  have h : Tendsto fcDirectionShift (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa [fcDirectionShift_zero] using fcDirectionShift_analytic.continuousAt.tendsto
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_conj.tendsto (0:ℂ))
  filter_upwards [(h.comp hc).eventually hinv,(hc.comp h).eventually hinv] with z ha hb
  simp only [Function.comp_apply,sinh_conj,fcDirectionShift_sinh] at ha hb
  exact ha.symm.trans hb

theorem linear_disc {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    {Q : ℂ → Prop} (hq : ∀ᶠ z in 𝓝 (0:ℂ), Q z) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ c*σ →
      ‖f z‖ < a*σ ∧ Q z := by
  obtain ⟨D,hD⟩ := hf.differentiableAt.isBigO_sub.bound
  simp only [h0,sub_zero] at hD
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hD.and hq)
  let E := max 1 D
  have hE : 0 < E := lt_of_lt_of_le one_pos (le_max_left _ _)
  let c := min (min d (a/2/E)) 1
  refine ⟨c,by unfold c; positivity,min_le_right _ _,?_⟩
  intro σ hσ hσ' z hz
  have hm : c ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hl : c ≤ a/2/E := (min_le_left _ _).trans (min_le_right _ _)
  have hdz : ‖z‖ ≤ d := hz.trans ((mul_le_mul_of_nonneg_right hm hσ.le).trans
    (mul_le_of_le_one_right hd.le hσ'))
  obtain ⟨ht,hz'⟩ := hd' (show z ∈ closedBall (0:ℂ) d by simpa using hdz)
  refine ⟨ht.trans_lt ?_,hz'⟩
  calc
    D * ‖z‖ ≤ E * (c*σ) := mul_le_mul (le_max_right _ _) hz (norm_nonneg _) hE.le
    _ ≤ a/2*σ := by
      rw [← mul_assoc,mul_comm E]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hE).mp hl) hσ.le
    _ < a*σ := mul_lt_mul_of_pos_right (half_lt_self ha) hσ

structure Domain (η : ℂ) (r R : ℝ) : Prop extends Radius η r where
  size : r ≤ 1/8
  positive : 0 < R
  shift : ∀ z : ℂ, ‖z‖ ≤ R →
    ‖fcDirectionShift z‖ < r ∧ AnalyticAt ℂ fcDirectionShift z ∧
    fcDirectionShift (-z) = -fcDirectionShift z ∧
    fcDirectionShift (conj z) = conj (fcDirectionShift z)

theorem domain : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ η : ℂ, η.re = 0 → sinh η ≠ 0 →
    ∃ r, Domain η r (c*‖sinh η‖) := by
  obtain ⟨b,hb,-,hB⟩ := linear_disc analyticAt_sinh sinh_zero
    (Q:=fun _ => True) (Eventually.of_forall fun _ => trivial) one_pos
  let a := min (b/2) (1/8)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨c,hc,hc1,hC⟩ := linear_disc fcDirectionShift_analytic fcDirectionShift_zero
    (fcDirectionShift_analytic.eventually_analyticAt.and (fcDirectionShift_neg.and shift_star)) ha
  refine ⟨c,hc,hc1,?_⟩
  intro η hi hs
  have hp := norm_pos_iff.mpr hs
  have h1 := Fusion.pure_sinh_le hi
  refine ⟨a*‖sinh η‖,⟨⟨mul_pos ha hp,hs,?_,?_⟩,?_,mul_pos hc hp,hC _ hp h1⟩⟩
  · apply Complex.ext <;> simp [hi]
  · intro v hv he
    have hh : ‖v‖ ≤ b*‖sinh η‖ := by
      rw [←mul_assoc] at hv
      exact hv.le.trans (mul_le_mul_of_nonneg_right
        (show 2*a ≤ b by linarith [show a ≤ b/2 from min_le_left _ _]) hp.le)
    have hu := (hB _ hp h1 _ hh).1
    rw [one_mul] at hu
    have ht := Step60.Fusion.diff_s η v
    rw [add_comm η v,he,mul_zero,sub_eq_zero] at ht
    unfold FcWronskian.s at ht
    have hm := congrArg norm ht
    simp only [norm_pow] at hm
    nlinarith [norm_nonneg (sinh v)]
  exact (mul_le_of_le_one_right ha.le h1).trans (min_le_right _ _)

end XXZ.Step61.Site.Station

end

/-! The torus parameter on the terminal block. The signed reversal
fixes its first coordinate and negates and reverses the remaining
ones. On the parameter disc this is conjugation. -/
noncomputable section
open Complex Metric
open scoped ComplexConjugate Topology
namespace XXZ.Step61.Site.Station
open Step37

variable {L : ℕ} {η ζ : ℂ} {r R : ℝ} {p : Fin L}

theorem zeta (hζ : IsPrimitiveRoot ζ (2*(L-p.val))) :
    ‖ζ‖ = 1 ∧ ζ ^ (L-p.val) = -1 := by
  have h : IsPrimitiveRoot (ζ ^ (L - p.val)) 2 := hζ.pow (by omega) (Nat.mul_comm _ _)
  exact ⟨norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega),h.eq_neg_one_of_two_right⟩

theorem Domain.curve (h : Domain η r R) (hζ : IsPrimitiveRoot ζ (2*(L-p.val)))
    {t : ℂ} (ht : ‖t‖ ≤ R) :
    Small r (fcDirectionCurve p ζ t) ∧ AnalyticAt ℂ (fcDirectionCurve p ζ) t := by
  have hn (j : ℕ) : ‖ζ^j*t‖ ≤ R := by simpa [norm_mul,norm_pow,(zeta hζ).1] using ht
  constructor
  · intro i
    rw [fcDirectionCurve]
    split
    · simpa using h.pos
    exact (h.shift _ (hn _)).1
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i<p
  · simp only [fcDirectionCurve,ite_eq_left hi]
    exact analyticAt_const
  simp only [fcDirectionCurve,ite_eq_right hi]
  exact (h.shift _ (hn _)).2.1.comp (analyticAt_const.mul analyticAt_id)

theorem Domain.rotate (h : Domain η r R) (hζ : IsPrimitiveRoot ζ (2*(L-p.val)))
    {t : ℂ} (ht : ‖t‖ ≤ R) :
    fcDirectionCurve p ζ (ζ*t) = fcShiftCycle p (fcDirectionCurve p ζ t) := by
  funext j
  by_cases hj : j < p
  · simp [fcShiftCycle,fcDirectionCurve,hj]
  rw [fcShiftCycle,ite_eq_right hj,fcDirectionCurve,ite_eq_right hj,←mul_assoc,←pow_succ]
  by_cases ht' : j.val + 1 < L
  · have h' : ¬ (⟨j.val + 1,ht'⟩ : Fin L) < p := by
      change ¬ j.val + 1 < p.val
      omega
    rw [dite_eq_left ht',fcDirectionCurve,ite_eq_right h']
    rw [show j.val - p.val + 1 = j.val + 1 - p.val by omega]
  rw [dite_eq_right ht',fcDirectionCurve,ite_eq_right (lt_irrefl p),
    show j.val - p.val + 1 = L - p.val by omega,(zeta hζ).2,neg_one_mul,
    (h.shift _ ht).2.2.1,Nat.sub_self,pow_zero,one_mul]

theorem Domain.reverse (h : Domain η r R) (M : ℕ)
    (hζ : IsPrimitiveRoot ζ (2*(L-p.val))) {t : ℂ} (ht : ‖t‖ ≤ R) :
    act (Signed.reverse (gen L M h.toRadius) (L-p.val-1)) (fcDirectionCurve p ζ t) =
      starSites (fcDirectionCurve p ζ (conj t)) := by
  obtain ⟨hn,hp⟩ := zeta hζ
  have hh (j : ℕ) : ‖ζ^j*conj t‖ ≤ R := by simpa [norm_mul,norm_pow,hn] using ht
  funext i
  rw [act_reverse M h.toRadius (by omega)]
  unfold starSites
  by_cases hi : i<p
  · rw [dite_eq_left (by omega)]
    simp [fcDirectionCurve,hi]
  conv_rhs => rw [fcDirectionCurve,ite_eq_right hi]
  rw [←(h.shift _ (hh _)).2.2.2,
    map_mul,map_pow,starRingEnd_self_apply]
  by_cases he : i=p
  · subst i
    rw [dite_eq_left (by omega)]
    simp [fcDirectionCurve]
  have hx : ¬i.val + (L-p.val-1) < L := by omega
  rw [dite_eq_right hx]
  let j : Fin L := ⟨2*L-(L-p.val-1)-1-i.val,by omega⟩
  have hj : ¬j<p := by simp only [j,Fin.lt_def]; omega
  have heq : conj ζ ^ (i.val-p.val) = -(ζ ^ (j.val-p.val)) := by
    rw [←inv_eq_conj hn,inv_pow]
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    apply (mul_eq_one_iff_inv_eq₀ (pow_ne_zero (i.val-p.val) hζ0)).mp
    rw [mul_neg,←pow_add,show i.val-p.val+(j.val-p.val) = L-p.val by
      simp only [j]; omega,hp,neg_neg]
  change -fcDirectionCurve p ζ t j = _
  rw [fcDirectionCurve,ite_eq_right hj,heq,neg_mul,(h.shift _ (show ‖ζ^(j.val-p.val)*t‖ ≤ R by
    simpa [norm_mul,norm_pow,hn] using ht)).2.2.1]

end XXZ.Step61.Site.Station

end
/-! Matrix forms of the two group equations. -/
noncomputable section
open Complex Matrix Equiv
open scoped ComplexConjugate Matrix.Norms.Operator
namespace XXZ.Step61.Site.Station
open Step37 Step37.FcWronskian

variable {L M : ℕ} {η : ℂ} {r : ℝ} {G J : Perm (Space L M)} {x : Nodes L}

theorem Good.unit (h : Good η r G) (hx : Small r x) : IsUnit (mat G x) :=
  ⟨⟨mat G x,(mat G (starSites x))ᴴ,mul_eq_one_comm.mp (h.adj x hx),h.adj x hx⟩,rfl⟩

theorem star_star_sites (x : Nodes L) : starSites (starSites x) = x := by
  funext i
  simp [starSites]

theorem Good.self (h : Good η r J) (hJ : J*J=1) (hx : Small r x) :
    (mat J (starSites (act J x)))ᴴ = mat J x := by
  have he : mat J (act J x) * mat J x = 1 := by rw [←h.mat_mul,hJ]; rfl
  rw [←mul_one (mat J _ )ᴴ,← he,←mul_assoc,h.adj _ (h.small _ hx),one_mul]

theorem Good.compatible (g : Good η r G) (h : Good η r J) (hg : G*(J*G)=J)
    (hx : Small r x) :
    mat J (act G x) * mat G x = (mat G (starSites (act J (act G x))))ᴴ * mat J x := by
  have he : mat G (act J (act G x)) * (mat J (act G x) * mat G x) = mat J x := by
    rw [←h.mat_mul,←h.act_mul,←g.mat_mul,hg]
  rw [←he,←mul_assoc _ (mat G (act J (act G x))),g.adj _ (h.small _ (g.small _ hx)),one_mul]

theorem signed_equations (h : Radius η r) (M : ℕ) (p : Fin L) :
    let G := Signed.cycle (gen L M h) (L-p.val)
    let J := Signed.reverse (gen L M h) (L-p.val-1)
    G ^ (2*(L-p.val)) = 1 ∧ J*J = 1 ∧ G*(J*G) = J := by
  have hr := relations L M h
  obtain ⟨ha,hb⟩ := hr.twin (L-p.val-1)
  rw [show L-p.val-1+1=L-p.val by omega] at hb
  dsimp only
  refine ⟨hr.period (by omega),?_,?_⟩
  · conv_lhs => lhs; rw [← ha]
    exact inv_mul_cancel _
  rw [←mul_assoc,←hb,mul_assoc,inv_mul_cancel,mul_one]

variable {n : ℕ}

theorem Good.intertwine {F : Perm (Space (2*n) n)} (h : Good η r F) (P : Formula n)
    (θ : FcSite n) (hθ : Small r θ)
    (hc : fcSiteCoordinates n (act F θ) = fcSiteCoordinates n θ) (j : Index n) :
    recovered P (η,act F θ) j * mat F θ = mat F θ * recovered P (η,θ) j := by
  apply (P j).intertwine (A:=operators n (η,act F θ)) (B:=operators n (η,θ))
  rintro (f|i|u)
  · simp [operators]
  · simp only [operators,inputs,Sum.elim_inr,Sum.elim_inl,hc,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  exact h.comm _ hθ u

theorem Good.steps {F : Perm (Space (2*n) n)} (h : Good η r F) {ζ : ℂ} {R : ℝ}
    (hn : ‖ζ‖ = 1) {θ : ℂ → FcSite n} (hc : ∀ t : ℂ, ‖t‖ ≤ R → act F (θ t) = θ (ζ*t))
    {t : ℂ} (ht : ‖t‖ ≤ R) (d : ℕ) :
    act (F^d) (θ t) = θ (ζ^d*t) ∧
    mat (F^d) (θ t) = step ζ (fun z => mat F (θ z)) d t := by
  induction d with
  | zero => simp [act,mat,step]
  | succ d ih =>
    have he : ‖ζ^d*t‖ ≤ R := by simpa [norm_mul,norm_pow,hn] using ht
    rw [pow_succ',h.act_mul,h.mat_mul,ih.1,ih.2,step,hc _ he,pow_succ',mul_assoc]
    exact ⟨rfl,rfl⟩

end XXZ.Step61.Site.Station

end
/-! Step65_station §2.1, actual ordered site curves for all
coefficient directions, including the common radius in (9). -/
noncomputable section
open Complex Matrix Metric
open scoped ComplexConjugate Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Station
open Step37 Step37.FcWronskian Bethe

variable {n : ℕ} {η ζ : ℂ} {r R : ℝ} {P : Formula n}

theorem Domain.realize (h : Domain η r R) (hP : UnscaledRead P)
    (he : ∀ θ, Eligible P η θ) (hp : Step65.Det.Pivots n η) (k : Index n)
    (hζ : IsPrimitiveRoot ζ (fcDirectionDegree k)) :
    let θ := fcDirectionCurve (fcDirectionStart k) ζ
    (∀ t ∈ closedBall (0:ℂ) R, ∀ i, ‖θ t i‖ ≤ 1/8) ∧
    ∃ V B : ℂ → FcMat n,
      Circle (fcDirectionDegree k) ζ R (fun t => recovered P (η,θ t)) V B := by
  let p := fcDirectionStart k
  let θ := fcDirectionCurve p ζ
  let G := Signed.cycle (gen (2*n) n h.toRadius) (2*n-p.val)
  let J := Signed.reverse (gen (2*n) n h.toRadius) (2*n-p.val-1)
  have hG : Good η r G := good_cycle _ _ _ _
  have hJ : Good η r J := good_reverse _ _ _ _
  obtain ⟨hper,hself,hrel⟩ := signed_equations h.toRadius n p
  have hz : IsPrimitiveRoot ζ (2*(2*n-p.val)) := hζ
  have hn := (zeta hz).1
  have ht' {t : ℂ} (ht : t ∈ closedBall (0:ℂ) R) : ‖t‖ ≤ R := by simpa using ht
  have hθ (t : ℂ) (ht : t ∈ closedBall (0:ℂ) R) : Small r (θ t) ∧ AnalyticAt ℂ θ t :=
    h.curve hz (ht' ht)
  have g (t : ℂ) (ht : ‖t‖ ≤ R) : act G (θ t) = θ (ζ*t) :=
    (act_cycle_start n h.toRadius p (θ t)).trans (h.rotate hz ht).symm
  have j (t : ℂ) (ht : ‖t‖ ≤ R) : act J (θ t) = starSites (θ (conj t)) :=
    h.reverse n hz ht
  have h0 : θ 0 = 0 := fcDirectionCurve_zero p ζ
  have hc (t : ℂ) : fcSiteCoordinates n (θ t) = Pi.single k (-(t ^ fcDirectionDegree k)) :=
    fcDirectionCurve_coordinates k hζ t
  have hj (t : ℂ) (ht : ‖t‖ ≤ R) :
      fcSiteCoordinates n (act J (θ t)) = fcSiteCoordinates n (θ t) := by
    rw [j t ht]
    funext i
    change fcSiteCoordinates n (bar (θ (conj t))) i = _
    rw [bar_coordinates,hc,hc,Pi.single_apply,Pi.single_apply]
    split <;> simp
  have hg (t : ℂ) (ht : ‖t‖ ≤ R) :
      fcSiteCoordinates n (act G (θ t)) = fcSiteCoordinates n (θ t) := by
    rw [g t ht,hc,hc,mul_pow,hζ.pow_eq_one,one_mul]
  refine ⟨fun t ht i => ((hθ t ht).1 i).le.trans h.size,
    fun t => mat G (θ t),fun t => mat J (θ t),hζ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i t ht
    exact (applied_sites (P i) η _ trivial).comp (f:=θ) (hθ t ht).2
  · intro t ht
    exact (hG.analytic θ t (hθ t ht).1 (hθ t ht).2).2
  · intro t ht
    exact (hJ.analytic θ t (hθ t ht).1 (hθ t ht).2).2
  · exact (congrArg (mat G) h0).trans hG.zero.2
  · exact (congrArg (mat J) h0).trans hJ.zero.2
  · exact fun t ht => hG.unit (hθ t ht).1
  · exact fun t ht => hJ.unit (hθ t ht).1
  · intro t ht
    have hh := (hG.steps hn g (ht' ht) (fcDirectionDegree k)).2
    change G ^ fcDirectionDegree k = 1 at hper
    rw [←hh,hper]
    rfl
  · intro t ht
    have hh := hJ.self hself (hθ t ht).1
    rw [j _ (ht' ht),star_star_sites] at hh
    exact hh
  · intro t ht i
    have hh := hJ.intertwine P _ (hθ t ht).1 (hj t (ht' ht)) i
    rw [j t (ht' ht)] at hh
    have had := adjoint hP he (pivot_all hp) h.imag (bar (θ (conj t))) i
    rw [show bar (bar (θ (conj t))) = θ (conj t) from star_star_sites _] at had
    rw [had]
    exact hh
  · intro t ht i
    have hh := hG.intertwine P _ (hθ t ht).1 (hg t (ht' ht)) i
    rw [g _ (ht' ht)] at hh
    exact hh
  intro t ht
  have hh := hG.compatible hJ hrel (hθ t ht).1
  have hu : ‖ζ*t‖ ≤ R := by simpa [norm_mul,hn] using ht' ht
  rw [g _ (ht' ht),j _ hu,star_star_sites] at hh
  exact hh

theorem curves : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {n : ℕ} {P : Formula n} {η : ℂ},
    UnscaledRead P → (∀ θ, Eligible P η θ) → Step65.Det.Pivots n η → η.re=0 →
    Curves P η (c*‖sinh η‖) := by
  obtain ⟨c,hc,h1,hd⟩ := domain
  refine ⟨c,hc,h1,?_⟩
  intro n P η hP he hp hi k
  obtain ⟨r,hr⟩ := hd η hi hp.sinh_ne
  have hζ := Complex.isPrimitiveRoot_exp _ (fcDirectionDegree_pos k).ne'
  obtain ⟨hθ,V,B,hb⟩ := hr.realize hP he hp k hζ
  exact ⟨_,_,V,B,fcDirectionCurve_zero _ _,fcDirectionCurve_coordinates k hζ,hθ,hb⟩

end XXZ.Step61.Site.Station

end

