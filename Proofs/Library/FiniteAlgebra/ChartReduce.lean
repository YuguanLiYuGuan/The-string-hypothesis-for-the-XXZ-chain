import XXZ.PhaseThreeChartExact
import XXZ.PhaseThreeChartSlope
noncomputable section
section
-- Reduce
/-! Equation (1) of Step 61. Eliminate the powers R Z^j in order
of decreasing degree. This gives an analytic choice of coefficients
even as R varies, with no choices of individual roots. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k a : ℕ} {R H : ℂ[X]}

def dropAt (a m d j : ℕ) (R H : ℂ[X]) :=
  H - C (H.coeff (a+j*m)) * (R*(orbitLambda m d)^j)

def reduce (a m d : ℕ) : ℕ → ℂ[X] → ℂ[X] → ℂ[X]
  | 0, _, H => H
  | j+1, R, H => reduce a m d j R (dropAt a m d j R H)

theorem drop_at (hm : 2 ≤ m) (hd : d.Coprime m) (j : ℕ) (R H : ℂ[X]) :
    W (angle d m) (dropAt a m d j R H) R = W (angle d m) H R := by
  have hmp : 0 < m := by omega
  · have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hmp hd 1 (by omega) hm
    apply positive_ext
    intro v hv
    have hh : s (v+angle d m/2)-s (v-angle d m/2) ≠ 0 := by
      rw [two_shifts,←sinh_two_mul]
      exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
    apply mul_left_cancel₀ hh
    rw [W_eval,W_eval]
    simp only [dropAt,eval_sub,eval_mul,eval_C,eval_pow,
      (orbit_values (angle_eq hmp d) v).1,(orbit_values (angle_eq hmp d) v).2]
    ring

theorem reduce_W (hm : 2 ≤ m) (hd : d.Coprime m) (K : ℕ) (R H : ℂ[X]) :
    W (angle d m) (reduce a m d K R H) R = W (angle d m) H R := by
  induction K generalizing H with
  | zero => rfl
  | succ j ih => rw [reduce,ih,drop_at hm hd]

theorem drop_coeff (hm : 0 < m) (hr : R.Monic) (ha : R.natDegree=a)
    (j i : ℕ) (hi : a+j*m ≤ i) :
    (dropAt a m d j R H).coeff i = if i=a+j*m then 0 else H.coeff i := by
  have hz := (lambda_lead hm d).1
  have hp := hr.mul (hz.pow j)
  have he : (R*(orbitLambda m d)^j).natDegree=a+j*m := by
    rw [natDegree_mul hr.ne_zero (hz.pow j).ne_zero,natDegree_pow,ha,lambda_deg]
  rw [dropAt,coeff_sub,coeff_C_mul]
  rcases hi.eq_or_lt with hi|hi
  · subst i
    rw [ite_eq_left rfl,←he,coeff_natDegree,hp.leadingCoeff,mul_one,sub_self]
  rw [ite_eq_right hi.ne',coeff_eq_zero_of_natDegree_lt (he.trans_lt hi),mul_zero,sub_zero]

theorem reduce_high (hm : 0 < m) (hr : R.Monic) (ha : R.natDegree=a)
    (K i : ℕ) (hi : a+K*m ≤ i) :
    (reduce a m d K R H).coeff i = H.coeff i := by
  induction K generalizing H with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_mul] at hi
    rw [reduce,ih (by omega),drop_coeff hm hr ha j i (by omega),ite_eq_right (by omega)]

theorem reduce_gap (hm : 0 < m) (hr : R.Monic) (ha : R.natDegree=a)
    {K j : ℕ} (hj : j < K) :
    (reduce a m d K R H).coeff (a+j*m) = 0 := by
  induction K generalizing H with
  | zero => omega
  | succ l ih =>
    rw [reduce]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hj|hj
    · subst l
      rw [reduce_high hm hr ha j _ le_rfl,drop_coeff hm hr ha j _ le_rfl,ite_eq_left rfl]
    · exact ih hj

theorem Family.reduce_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R H : E → ℂ[X]} {x : E} (hR : Family R x) (hH : Family H x) (a m d K : ℕ) :
    Family (fun v => reduce a m d K (R v) (H v)) x := by
  induction K generalizing H with
  | zero => exact hH
  | succ j ih =>
    simp only [reduce]
    exact ih (hH.sub (Family.constMul (hH.coeff _) (hR.mul (Family.const _))))

end XXZ.Step61.Chart

end
section
-- Encode
/-! The three coordinate ranges of Step 61 (1). -/
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k : ℕ} {R f H : ℂ[X]}

def encode (n m k : ℕ) (R f H : ℂ[X]) : Limit.Point n := fun i =>
  if i.val < 2*k then f.coeff i.val else
  if i.val < 2*k+(n-k*m) then R.coeff (i.val-2*k) else
  if h : i.val-(2*k+(n-k*m)) < (Limit.slots n m k).card then
    H.coeff (((Limit.slots n m k).orderIsoOfFin rfl ⟨_,h⟩).val)
  else 0

theorem encode_R (hm : 0 < m) (hk : k*m ≤ n) (hr : R.Monic) (he : R.natDegree=n-k*m)
    (f H : ℂ[X]) :
    Limit.monicValue (2*k) (n-k*m) (encode n m k R f H) = R := by
  have hs := Limit.slots_card hm hk
  ext i
  rw [Limit.monic_coeff,Limit.monicVar]
  rcases lt_trichotomy i (n-k*m) with h|h|h
  · simp [h,Limit.variableAt,show 2*k+i < 2*n by omega,encode]
  · subst i
    rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,map_one,←he,coeff_natDegree,hr.leadingCoeff]
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne',map_zero,coeff_eq_zero_of_natDegree_lt (he.trans_lt h)]

theorem encode_f (hk : k ≤ n) (m : ℕ) (hf : f.Monic) (he : f.natDegree=2*k) (R H : ℂ[X]) :
    Limit.monicValue 0 (2*k) (encode n m k R f H) = f := by
  ext i
  rw [Limit.monic_coeff,Limit.monicVar]
  rcases lt_trichotomy i (2*k) with h|h|h
  · simp [h,Limit.variableAt,show i < 2*n by omega,encode]
  · subst i
    rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,map_one,←he,coeff_natDegree,hf.leadingCoeff]
  · rw [ite_eq_right h.not_gt,ite_eq_right h.ne',map_zero,coeff_eq_zero_of_natDegree_lt (he.trans_lt h)]

theorem encode_h (hm : 0 < m) (hk : k*m ≤ n)
    (hc : ∀ i, i ∉ Limit.slots n m k → H.coeff i = 0) (R f : ℂ[X]) :
    Limit.hValue m k (encode n m k R f H) = H := by
  ext i
  rw [Limit.h_coeff,Limit.hVar]
  split
  next hi =>
    let e := (Limit.slots n m k).orderIsoOfFin rfl
    let j := e.symm ⟨i,hi⟩
    have hs := Limit.slots_card hm hk
    have hj : 2*k+(n-k*m)+j.val < 2*n := by have := j.isLt;omega
    change MvPolynomial.eval _ (Limit.variableAt n (2*k+(n-k*m)+j.val)) = _
    rw [Limit.variableAt,dite_eq_left hj,MvPolynomial.eval_X]
    dsimp only [encode]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),dite_eq_left (show
      2*k+(n-k*m)+j.val-(2*k+(n-k*m)) < (Limit.slots n m k).card by have := j.isLt;omega)]
    have ha : (⟨2*k+(n-k*m)+j.val-(2*k+(n-k*m)),by have := j.isLt;omega⟩ :
      Fin (Limit.slots n m k).card) = j := Fin.ext (by simp)
    rw [ha]
    exact congrArg (fun t : Index n m k => H.coeff t.val) (e.apply_symm_apply ⟨i,hi⟩)
  next hi => rw [map_zero,hc i hi]

theorem encode_reduced (hm : 0 < m) (hk : k*m ≤ n) (hr : R.Monic)
    (he : R.natDegree=n-k*m) (hH : H.degree < (high n m k : WithBot ℕ)) (d : ℕ)
    (f : ℂ[X]) :
    Limit.hValue m k (encode n m k R f (reduce (n-k*m) m d (2*k) R H)) =
      reduce (n-k*m) m d (2*k) R H := by
  apply encode_h hm hk
  intro i hi
  by_cases h : i < high n m k
  · have hs : i ∈ Limit.gaps (n-k*m) m k := by
      by_contra hn
      exact hi (mem_sdiff.mpr ⟨mem_range.mpr h,hn⟩)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    rw [Nat.mul_comm m j]
    exact reduce_gap hm hr he (mem_range.mp hj)
  · rw [reduce_high hm hr he _ _ (by rw [Nat.mul_assoc];unfold high at h;omega)]
    exact (degree_lt_iff_coeff_zero _ _).mp hH i (not_lt.mp h)

theorem Family.encode_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R f H : E → ℂ[X]} {x : E} (hR : Family R x) (hf : Family f x) (hH : Family H x)
    (n m k : ℕ) :
    AnalyticAt ℂ (fun v => encode n m k (R v) (f v) (H v)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [encode]
  split
  · exact hf.coeff _
  split
  · exact hR.coeff _
  split
  · exact hH.coeff _
  · exact analyticAt_const

end XXZ.Step61.Chart

end
section
-- Data
/-! A polynomial in the normal directions of the limiting site map.
R, B and the companion V are the ones of the actual variables. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {U : ℂ[X]}

def companion (d : ℕ) (x : Param n m k r) := v0 d (angle d m) x

theorem companion_eq (hm : 0 < m) (hr : r ≤ k) (d : ℕ) (x : Param n m k r) :
    companion d x = centerV (n-r*m) m d (monic x.1) x.2.1 := by
  rw [companion,v0,moveV,deform_origin hm hr];rfl

theorem companion_deg (d : ℕ) (x : Param n m k r) :
    (companion d x).natDegree ≤ k+r := moveV_bound _ _ _ _ _ _

theorem companion_coprime (hm : 0 < m) (hr : r ≤ k) (d : ℕ) (x : Param n m k r)
    (h : IsCoprime (first x.2.1) (second ordinary x.2.1)) :
    IsCoprime (first x.2.1) (companion d x) := by
  rw [companion_eq hm hr,centerV,restore,fixCoeff]
  obtain ⟨a,b,he⟩ := h
  generalize (monic x.1 * _).coeff (n-r*m) = c
  let u := (-(-1:ℂ)^d)
  have h₁ : C u * C u = 1 := by
    rw [←map_mul,show u*u=1 by unfold u;rw [neg_mul_neg,←pow_add,←two_mul,pow_mul];norm_num,map_one]
  refine ⟨a+b*C u*C c,b*C u,?_⟩
  change _ + b*C u*(C u*_ - C c*_) = 1
  linear_combination he + (b * second ordinary x.2.1) * h₁

theorem size_encode (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (d : ℕ) (x : Param n m k r) :
    Size (monic x.1) ((first x.2.1).comp (orbitLambda m d))
      ((companion d x).comp (orbitLambda m d)) (n-r*m) (n+r*m) (high n m k) := by
  obtain ⟨hb,hb'⟩ := Nearby.first_monic x.2.1
  have hv := companion_deg d x
  have hu := Nat.mul_le_mul_right m hv
  have ha := (Nat.mul_le_mul_right m hr).trans hk
  have hmul := Nat.mul_le_mul_right m hr
  rw [Nat.add_mul] at hu
  refine ⟨(monic_degree _).1,hb.comp (lambda_lead hm d).1 (lambda_pos hm d).ne',?_,?_,?_,by omega⟩
  · rw [natDegree_comp,hb',lambda_deg,(monic_degree _).2]; change n-k*m+(k-r)*m = n-r*m; rw [Nat.sub_mul];omega
  · rw [natDegree_comp,hb',lambda_deg];change (k-r)*m+(n+r*m) = high n m k;rw [Nat.sub_mul];unfold high;omega
  · rw [natDegree_comp,lambda_deg];unfold high;omega

theorem sum_le (hk : k*m ≤ n) (hr : r ≤ k) (d : ℕ) (x : Param n m k r) :
    (monic x.1).natDegree+((first x.2.1).natDegree+(companion d x).natDegree)*m ≤
      high n m k := by
  have h := Nat.mul_le_mul_right m (companion_deg d x)
  rw [Nat.add_mul] at h
  have := Nat.mul_le_mul_right m hr
  rw [(monic_degree _).2,(Nearby.first_monic _).2,Nat.add_mul,Nat.sub_mul]
  unfold high
  omega

def preH (w : Normal n m k r) (d : ℕ) (U : ℂ[X]) (x : Param n m k r) :=
  (first x.2.1).comp (orbitLambda m d) * rightMap w x.2.2 -
    (companion d x).comp (orbitLambda m d) * leftMap w x.2.2 -
    corr m d (monic x.1) (first x.2.1) (companion d x) U

def harm (w : Normal n m k r) (d : ℕ) (U : ℂ[X]) (x : Param n m k r) :=
  reduce (n-k*m) m d (2*k) (monic x.1) (preH w d U x)

def encodeInput (w : Normal n m k r) (d : ℕ) (U : ℂ[X]) (x : Param n m k r) :=
  encode n m k (monic x.1) (centerPolynomial x.2.1) (harm w d U x)

theorem preH_bound (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (hu : U.degree < m)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r) :
    (preH w d U x).degree < (high n m k : WithBot ℕ) := by
  exact (degree_sub_le _ _).trans_lt (max_lt
    ((size_encode hm hk hr d x).bound (w x.2.2))
    ((small_corr hu le_rfl _ _).trans_le (WithBot.coe_le_coe.mpr (sum_le hk hr d x))))

theorem encoded (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (hu : U.degree < m)
    (w : Normal n m k r) (d : ℕ) (x : Param n m k r) :
    Limit.monicValue (2*k) (n-k*m) (encodeInput w d U x) = monic x.1 ∧
    Limit.monicValue 0 (2*k) (encodeInput w d U x) = centerPolynomial x.2.1 ∧
    Limit.hValue m k (encodeInput w d U x) = harm w d U x := by
  obtain ⟨hR,ha⟩ := monic_degree x.1
  obtain ⟨hf,hf'⟩ := coord_top (show k-r ≤ k+r by omega) (x:=x.2.1)
  exact ⟨encode_R hm hk hR ha _ _,
    encode_f ((Nat.le_mul_of_pos_right k hm).trans hk) m hf (by omega) _ _,
    encode_reduced hm hk hR ha (preH_bound hm hk hr hu w d x) d _⟩

end XXZ.Step61.Chart

end
section
-- Form
/-! Exact identification of the scaled map at the root of unity. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {U : ℂ[X]}

def Corrects (m : ℕ) (d : ℕ) (U : ℂ[X]) :=
  orbitZ m - C ((orbitZ m).eval (-1)) = (1+X) * orbitB m + W (angle d m) U 1

theorem reduced_leading (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : r ≤ k) (he : Corrects m d U) (w : Normal n m k r) (x : Param n m k r) :
    leading m d (Auxiliary.scalar x.2.1) (monic x.1) (first x.2.1) (companion d x)
      (w x.2.2) =
      Limit.prodForm (cosh (angle d m)) (n-k*m) (monic x.1) *
        (centerPolynomial x.2.1).comp (orbitEll m d) +
      W (angle d m) (harm w d U x) (monic x.1) := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  have hf : rhs d (Auxiliary.scalar x.2.1) (first x.2.1) (companion d x) =
      centerPolynomial x.2.1 := by
    rw [companion_eq hm' hr]
    exact restore_center _ _ _ _ _
  have hp := correct_value hm' hs he (Auxiliary.scalar x.2.1) (monic x.1)
    (first x.2.1) (companion d x)
  rw [hf,(monic_degree _).2] at hp
  rw [leading,linear_term hm' hs,← hp,harm,reduce_W hm hd,add_assoc,←w_add hs]
  unfold preH
  rw [add_comm (corr _ _ _ _ _ _),sub_add_cancel]
  rfl

def siteMap (n m k d : ℕ) (x : Limit.Point n) : Limit.Point n :=
  fun i => MvPolynomial.eval x (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k i)

theorem eqn_site (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (z : Limit.Point n) :
    Limit.equation (cosh (angle d m)) (orbitEll m d) m k z =
      Limit.monicValue 0 (2*n) (siteMap n m k d z) :=
  (Limit.site_equation hm hd hk z _).mp (fun _ => rfl)

theorem site_eq_W (hm : 2 ≤ m) (hd : d.Coprime m) (k : ℕ) (z : Limit.Point n) :
    let R := Limit.monicValue (2*k) (n-k*m) z
    Limit.equation (cosh (angle d m)) (orbitEll m d) m k z =
      Limit.prodForm (cosh (angle d m)) (n-k*m) R *
        (Limit.monicValue 0 (2*k) z).comp (orbitEll m d) +
      W (angle d m) (Limit.hValue m k z) R := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  dsimp only [Limit.equation]
  congr 1
  apply positive_ext
  intro u hu
  apply mul_left_cancel₀ (shifted_ne hs hu)
  rw [Limit.diff_eval (argSum_eval u _) (argProd_eval u _) _ (Limit.monic_deg _ _ z).2,
    W_eval]

theorem output_origin (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : r ≤ k) (w : Normal n m k r) (x : Param n m k r) :
    output w d (angle d m,x) =
      sample n (leading m d (Auxiliary.scalar x.2.1) (monic x.1) (first x.2.1)
        (companion d x) (w x.2.2)) := by
  have hB := (Nearby.first_monic x.2.1).2.trans_lt (show k-r < k+r+1 by omega)
  have hV := Nat.lt_succ_of_le (companion_deg d x)
  funext i
  exact normEval_origin (R:=monic x.1) (by omega) hB hV d _ (w x.2.2) (node i)

theorem output_site (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hr : r ≤ k)
    (hu : U.degree < m) (he : Corrects m d U) (w : Normal n m k r) (x : Param n m k r) :
    output w d (angle d m,x) = target (siteMap n m k d (encodeInput w d U x)) := by
  obtain ⟨ha,hb,hc⟩ := encoded (by omega) hk hr hu w d x
  rw [output_origin hm hd hr, target, ←eqn_site hm hd hk,site_eq_W hm hd,
    ha,hb,hc,reduced_leading hm hd hr he]

end XXZ.Step61.Chart

end
