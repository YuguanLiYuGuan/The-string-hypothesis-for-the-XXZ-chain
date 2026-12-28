import XXZ.PhaseThreeRadiusAngularRow
/-! Ported from ../lean/XXZ/ (4.19). The relative error in
    FusionPhysicalWidePhaseModulus, with StepElevenTransfer lines 3–121.
    Apply rowLog_chord to a singleton for the one-term logarithm bound. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.FusionPhysicalWidePhaseModulus
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalAngularInverse (Angular logarithm tail)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalSmallerEndpoint (d nums dens)
open FusionPhysicalShallowShift (Xi)
open FusionPhysicalFirstUniform (markAt)
open FusionAngularInverse (atoms rowLog phase)
open PhysicalFusionAngularPhase (coefficients)
open FusionPhysicalAngularInverse (finite_data)
open PhysicalFusionAngularPhase (signed)

private theorem one_log {a z w : ℂ} (ha : ‖a‖≤1/4) (hz : ‖z‖≤2) (hw : ‖w‖≤2) :
    ‖log (1-a*z)-log (1-a*w)‖≤2*‖a‖*‖z-w‖ := by
  simpa [rowLog, atoms, FusionAngularInverse.mass] using
    FusionAngularInverse.rowLog_chord (d:=1) (by decide) [(1,a)] (by simpa using ha) hz hw
private def coeffs (q:ℂ) (r:ℕ) (xs:Layers) (J:ℂ[X]) :=
  coefficients q (nums J) (dens q r xs) (tail q r xs)

private theorem weight (q:ℂ) (r:ℕ) (xs:Layers) (J:ℂ[X]) (v:ℂ × ℂ) (hv:v∈coeffs q r xs J) :
    ‖v.1‖=1 := by
  simp only [coeffs,coefficients,signed,List.mem_append,List.mem_map] at hv
  rcases hv with ⟨b,_,rfl⟩|⟨b,_,rfl⟩ <;> simp
private theorem atoms_chord (cs:List (ℂ × ℂ)) {z w:ℂ} {b:ℝ}
    (h:∀a∈cs,‖a.1*(log (1-a.2*z)-log (1-a.2*w))‖≤b) :
    ‖atoms cs z-atoms cs w‖≤(cs.length:ℝ)*b := by
  induction cs with
  | nil => simp [atoms]
  | cons a xs ih =>
    have top:=h a (by simp)
    have rest:=ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))
    rw [show atoms (a::xs) z-atoms (a::xs) w=
        a.1*(log (1-a.2*z)-log (1-a.2*w))+(atoms xs z-atoms xs w) by simp [atoms];ring]
    exact (norm_add_le _ _).trans ((add_le_add top rest).trans_eq (by simp;ring))

private theorem scaled {R:ℝ} (p:0<R) {z:ℂ} (sz:‖z‖≤R/2) :
    ‖z/((R/4:ℝ):ℂ)‖≤2 := by
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (show 0<R/4 by linarith),
    div_le_iff₀ (show 0<R/4 by linarith)]
  linarith
open FusionWidePhysical (V)
open FusionPhysicalAngularInverse (middleRoots)
open FusionWideEndpoint (shellFactor)

/-- The same preceding-row polynomial determines the exact wide phase
and the quantitative relative estimate at every point of the annulus. -/
def WideRows (L D:ℕ) (q:ℂ) (R:ℝ) (A:ℂ[X]) (xs:Layers) : Prop :=
  ∀r:ℕ,r+1≤D → ∃J:ℂ[X],∃E:ℂ→ℂ,Prior L r q A xs (1/R) J E ∧ Angular L r q A xs J ∧
    ∀y:ℂ,2/R≤‖y‖ → ‖y‖≤R/2 →
      V L q A (-((r:ℤ)+1)) y/V L q A ((r:ℤ)+1) y=
        -(phase (logarithm L r q xs J) y)^(d q r xs)*((middleRoots q r xs).map (shellFactor y)).prod ∧
      ‖phase (logarithm L r q xs J) y/y-1‖≤1/256
theorem numberEleven {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (qs:‖q‖≤1) (large:R=256)
    (prior:Prior L r q A xs (1/R) J E) (act:0<d q r xs) :
    (coeffs q r xs J).length≤7*d q r xs := by
  have full:=(finite_data prior nq qs src.shell (by linarith) act).1
  have tails:(tail q r xs).length≤d q r xs := by
    unfold tail d FusionWidePhysical.count
    simp only [List.length_append]
    omega
  change (coefficients q (nums J) (dens q r xs) (tail q r xs)).length≤_
  simp only [coefficients,signed,List.length_map,List.length_append]
  omega
theorem logarithm_boundEleven {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (tiny:65536*‖q‖*R^2≤1)
    (row:PhysicalRow L r q A P xs (1/R) (1/16))
    (prior:Prior L r q A xs (1/R) J E) (act:0<d q r xs) {z w:ℂ} (zs:‖z‖≤R/2) (ws:‖w‖≤R/2) :
    ‖logarithm L r q xs J z-logarithm L r q xs J w‖≤8*(‖q‖*R^2) := by
  let k:ℂ:=((R/4:ℝ):ℂ)
  have p:0<R:=by linarith
  have nk:‖k‖=R/4:=by change ‖((R/4:ℝ):ℂ)‖=R/4; rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have kn:k≠0:=norm_pos_iff.mp (by rw [nk];linarith)
  have qs:‖q‖≤1:=by
    have t:1≤R^2:=by nlinarith [sq_nonneg (R-1)]
    nlinarith only [tiny,mul_le_mul_of_nonneg_left t (norm_nonneg q)]
  have c (a y:ℂ):a*k*(y/k)=a*y := by field_simp [kn]
  have dz:‖z/k-w/k‖≤4 := (norm_sub_le _ _).trans (by linarith [scaled p zs,scaled p ws])
  have b1 : ‖rowLog (d q r xs) (coeffs q r xs J) z - rowLog (d q r xs) (coeffs q r xs J) w‖≤7*(‖q‖*R^2) := by
    have all:=atoms_chord (coeffs q r xs J) (z:=z) (w:=w) (b:=‖q‖*R^2) (by
      intro v hv
      have b:=XXZ.FusionPhysicalWidePhase.coefficient_boundEleven src nq qs large prior act _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
      have sk:‖v.2*k‖≤‖q‖*R^2/8 := by
        rw [norm_mul,nk]; nlinarith only [mul_le_mul_of_nonneg_right b (show 0≤R/4 by linarith)]
      have lg:=one_log (a:=v.2*k) (by nlinarith : ‖v.2*k‖≤1/4) (scaled p zs) (scaled p ws)
      change ‖log (1-v.2*k*(z/k))-log (1-v.2*k*(w/k))‖≤2*‖v.2*k‖*‖z/k-w/k‖ at lg
      rw [c,c] at lg
      rw [norm_mul,weight _ _ _ _ v hv,one_mul]
      nlinarith only [lg,mul_le_mul sk dz (norm_nonneg _) (by positivity)])
    rw [rowLog,rowLog,←sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast act)]
    have len:( (coeffs q r xs J).length:ℝ)≤7*(d q r xs:ℝ) := by exact_mod_cast XXZ.FusionPhysicalWidePhaseModulus.numberEleven src nq qs large prior act
    exact all.trans ((mul_le_mul_of_nonneg_right len (by positivity)).trans_eq (by ring))
  let T:=fun v:ℂ=>Xi L q v r xs J
  have clos (v:ℂ) (hv:v∈closedBall 0 (2*(1/R))) : ‖T v-1‖≤5/16 :=
    (prior.inner v (by simpa [mem_closedBall] using hv)).1
  have reg : 2*‖q*k‖≤1/R := by
    rw [norm_mul,nk,le_div_iff₀ p]
    nlinarith only [tiny,mul_nonneg (norm_nonneg q) (sq_nonneg R)]
  have xi : ‖log (T (q*k*(z/k)))-log (T (q*k*(w/k)))‖≤
      (10*(1/16:ℝ)*‖q*k‖/(1/R))*‖z/k-w/k‖ := by
    dsimp only [T] at clos ⊢
    simp_rw [FusionPhysicalInnerComparison.xi_eq L r q _ xs J prior.origin] at clos ⊢
    apply FusionInnerLogarithm.row_log row prior.monic (fun y h=>(prior.location y h).1) reg _ (scaled p zs) (scaled p ws)
    exact fun u hu=>(clos u hu).trans_eq (by norm_num)
  rw [c,c,norm_mul,nk,div_div_eq_mul_div,div_one] at xi
  have xx : ‖log (T (q*z))-log (T (q*w))‖≤5/8*(‖q‖*R^2) := by
    nlinarith only [xi,mul_le_mul_of_nonneg_left dz (show 0≤10*(1/16:ℝ)*(‖q‖*(R/4))*R by positivity)]
  have dp:1≤(d q r xs:ℝ):=by exact_mod_cast act
  have nn:0≤‖q‖*R^2 := by positivity
  let g:=rowLog (d q r xs) (coeffs q r xs J)
  change ‖(g z+log (T (q*z))/(d q r xs:ℂ))-(g w+log (T (q*w))/(d q r xs:ℂ))‖≤_
  rw [show (g z+log (T (q*z))/(d q r xs:ℂ))-(g w+log (T (q*w))/(d q r xs:ℂ))=
    (g z-g w)+(log (T (q*z))-log (T (q*w)))/(d q r xs:ℂ) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_div,Complex.norm_natCast]
  have dv : ‖log (T (q*z))-log (T (q*w))‖/(d q r xs:ℝ) ≤ 5/8*(‖q‖*R^2) := by
    rw [div_le_iff₀ (by linarith)]
    exact xx.trans (by nlinarith only [mul_le_mul_of_nonneg_left dp (show 0≤5/8*(‖q‖*R^2) by positivity)])
  change ‖g z-g w‖≤_ at b1
  linarith only [b1,dv,nn]
theorem modulusEleven {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (tiny:65536*‖q‖*R^2≤1)
    (row:PhysicalRow L r q A P xs (1/R) (1/16))
    (prior:Prior L r q A xs (1/R) J E) (act:0<d q r xs) {y:ℂ}
    (ny:y≠0) (uy:‖y‖≤R/2) (iy:‖y⁻¹‖≤R/2) : ‖phase (logarithm L r q xs J) y/y-1‖≤1/256 := by
  have b:=XXZ.FusionPhysicalWidePhaseModulus.logarithm_boundEleven src nq large tiny row prior act iy uy
  have e:=norm_exp_sub_one_le (x:=logarithm L r q xs J y⁻¹-logarithm L r q xs J y) (by nlinarith)
  rw [phase,mul_div_cancel_left₀ _ ny]
  nlinarith only [e,b,tiny]
theorem allEleven {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ} (src:Source L q A P xs)
    (nq:q≠0) (large:R=256) (tiny:65536*‖q‖*R^2≤1) (active:Active xs D) : WideRows L D q R A xs := by
  have thin:‖q‖*R^2≤1/65536 := by nlinarith only [tiny]
  intro r hr
  obtain ⟨J,E,prior,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin active r hr
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin active r (by omega)
  have act : 0<d q r xs := by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,h⟩:=active
    exact ⟨a,ha,by omega⟩
  refine ⟨J,E,prior,ang,?_⟩
  intro y lo hi
  have rp:0<R:=by linarith
  have yp:0<‖y‖:=(div_pos (by norm_num : (0:ℝ)<2) rp).trans_le lo
  have inv:‖y⁻¹‖≤R/2 := by
    rw [norm_inv,←one_div,div_le_iff₀ yp];rw [div_le_iff₀ rp] at lo;nlinarith
  exact ⟨XXZ.FusionPhysicalWidePhase.identityEleven src nq large thin prior act (norm_pos_iff.mp yp) hi inv,
    XXZ.FusionPhysicalWidePhaseModulus.modulusEleven src nq large tiny row prior act (norm_pos_iff.mp yp) hi inv⟩
end XXZ.FusionPhysicalWidePhaseModulus
end
