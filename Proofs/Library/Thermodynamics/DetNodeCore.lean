import XXZ.PhaseFourDetNodeData
import XXZ.PhaseFourDetOrbitMignotte
import XXZ.PhaseFourDetUnit
import XXZ.PhaseFourDetOrbitDiff
import XXZ.PhaseFourSiteJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Step 63 resonance §2. Work globally in X. The polynomial
h(X)=U_{m-1}(X/2) has a simple zero at the selected node and
does not vanish at a nonreal X. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {m d : ℕ} {x z : ℂ}

def shift (m : ℕ) (x : ℂ) := (Chebyshev.U ℂ ((m:ℤ)-1)).eval (x/2)
def xi (m d : ℕ) := 2*cosh (angle d m)

theorem shift_analytic (m : ℕ) (x : ℂ) : AnalyticAt ℂ (shift m) x := by
  unfold shift
  exact (eval_analytic _ _).comp (show AnalyticAt ℂ (fun t => t/2) x by fun_prop)

theorem shift_eq (hz : sinh z ≠ 0) (m : ℕ) : shift m (2*cosh z) = δ m z := by
  rw [shift,mul_div_cancel_left₀ _ two_ne_zero,δ,eq_div_iff hz,Chebyshev.U_complex_cosh]
  push_cast
  ring_nf

theorem xi_sinh (hm : 2 ≤ m) (hd : d.Coprime m) : sinh (angle d m) ≠ 0 := by
  simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm

theorem shift_zero (hm : 2 ≤ m) (hd : d.Coprime m) : shift m (xi m d) = 0 := by
  rw [xi,shift_eq (xi_sinh hm hd),delta_zero (by omega)]

theorem shift_nonreal (hm : 0 < m) (hx : x.im ≠ 0) : shift m x ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := Pivots.nonreal hx
  have hp := Pivots.positive_re m hz
  rw [shift_eq hp.sinh_ne,δ]
  exact div_ne_zero (sinh_right (by simpa using (mul_pos (show 0 < (m:ℝ) by exact_mod_cast hm) hz))) hp.sinh_ne

theorem shift_deriv (hm : 2 ≤ m) (hd : d.Coprime m) :
    deriv (shift m) (xi m d) * (2*sinh (angle d m)) = deriv (δ m) (angle d m) := by
  have ht := (shift_analytic m (xi m d)).differentiableAt.hasDerivAt.comp_of_eq
    (angle d m) ((hasDerivAt_cosh (angle d m)).const_mul (2:ℂ)) rfl
  exact (ht.congr_of_eventuallyEq
    ((continuous_sinh.continuousAt.eventually_ne (xi_sinh hm hd)).mono
      fun w hw => (shift_eq hw m).symm)).deriv.symm

theorem shift_inv (hm : 2 ≤ m) (hd : d.Coprime m) :
    ‖deriv (shift m) (xi m d)‖⁻¹ ≤ 2 := by
  have he := congrArg norm (shift_deriv hm hd)
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Annulus.delta_norm hm hd] at he
  have ha := (Annulus.imaginary_hyp (angle_re d m)).1
  have hb := norm_pos_iff.mpr (xi_sinh hm hd)
  have hc : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hi : 1 ≤ ‖sinh (angle d m)‖⁻¹ := (one_le_inv₀ hb).mpr ha
  have hl := one_le_mul_of_one_le_of_one_le hc hi
  have hx := left_ne_zero_of_mul ((shift_deriv hm hd).trans_ne (delta_deriv hm hd))
  apply (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hx)).mpr
  rw [←he] at hl
  nlinarith [norm_nonneg (deriv (shift m) (xi m d))]

theorem shift_bound (hx : ‖x‖ ≤ 6) (m : ℕ) : ‖shift m x‖ ≤ 8^m := by
  have h (k : ℕ) : shift (k+2) x = x*shift (k+1) x-shift k x := by
    unfold shift
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      show (k:ℤ)+2-1=(k:ℤ)+1 by ring,show (k:ℤ)+1-1=(k:ℤ) by ring,
      Chebyshev.U_add_one,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]
    ring
  induction m using Nat.twoStepInduction with
  | zero => simp [shift,Chebyshev.U_neg_one]
  | one => norm_num [shift,Chebyshev.U_zero]
  | more m h₀ h₁ =>
    rw [h]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (mul_le_mul hx h₁ (norm_nonneg _) (by norm_num)) h₀).trans
    rw [pow_succ (8:ℝ) (m+1),pow_succ (8:ℝ) m]
    linarith [show 0 ≤ (8:ℝ)^m by positivity]

end XXZ.Step65.Orbits.Nodes

end

/-! Step 63 resonance (2). In ordinary coefficients the scaled
equation is entire. Write it as the sum of two evaluations of
the original quadratic map to reuse the established bounds. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m : ℕ} {H : ℝ} {x : ℂ} {w : Values n 0}

theorem reduce_scaled (z c : ℂ) (u : Fin n → ℂ) :
    reduce z n 0 (c • u) =
      (C c*(reduce z n 0 u).1,C c*(reduce z n 0 u).2) := by
  induction n with
  | zero => simp [FcWronskian.reduce]
  | succ n ih =>
    rw [FcWronskian.reduce,show (fun i : Fin n => (c • u) i.succ) =
      c • (fun i : Fin n => u i.succ) from rfl,ih,FcWronskian.reduce]
    apply Prod.ext <;> simp only [Pi.smul_apply,smul_eq_mul,map_mul] <;> ring

theorem affine (z c : ℂ) (w : Values n 0) :
    mapCoeff n z (unscaled n c w) =
      c • mapCoeff n z w + (1-c) • mapCoeff n z (unscaled n 0 w) := by
  have hu (a : ℂ) : (unscaled n a w ∘ Sum.inl) = w ∘ Sum.inl := by
    funext i
    simp only [Function.comp_apply,unscaled_apply,Sum.elim_inl,one_mul]
  have hv (a : ℂ) : (unscaled n a w ∘ Sum.inr) = a • (w ∘ Sum.inr) := by
    funext i
    simp only [Function.comp_apply,unscaled_apply,Sum.elim_inr,Pi.smul_apply,smul_eq_mul]
  have he : FcWronskian.site n z (unscaled n c w) =
      C c*FcWronskian.site n z w + C (1-c)*FcWronskian.site n z (unscaled n 0 w) := by
    simp only [FcWronskian.site,hu,hv,reduce_scaled,divided,map_zero,map_sub,map_one]
    ring
  funext i
  simp only [mapCoeff,he,coeff_add,coeff_C_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

def scaled (m : ℕ) (x : ℂ) (w : Values n 0) : Values n 0 :=
  mapCoeff n (x/2) w + (shift m x-1) • mapCoeff n (x/2) (unscaled n 0 w)

theorem scaled_eq (h : shift m x ≠ 0) (w : Values n 0) :
    scaled m x w = shift m x • mapCoeff n (x/2) (unscaled n (shift m x)⁻¹ w) := by
  rw [scaled,affine _ (shift m x)⁻¹,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ h,one_smul,
    mul_sub,mul_one,mul_inv_cancel₀ h]

theorem scaled_analytic (m n : ℕ) (p : ℂ × Values n 0) :
    AnalyticAt ℂ (fun z : ℂ × Values n 0 => scaled m z.1 z.2) p := by
  have ha := (shift_analytic m p.1).comp
    (show AnalyticAt ℂ (fun z : ℂ × Values n 0 => z.1) p from analyticAt_fst)
  have he : AnalyticAt ℂ (fun z : ℂ × Values n 0 => unscaled n 0 z.2) p :=
    ((unscaled n 0).toContinuousLinearMap.analyticAt _).comp analyticAt_snd
  have hu : AnalyticAt ℂ (fun z : ℂ × Values n 0 => (z.1,unscaled n 0 z.2)) p :=
    analyticAt_fst.prod he
  have hc := (equation_analytic n _).comp hu
  have hd := (ha.sub (analyticAt_const (v:=(1:ℂ)))).smul hc
  exact (equation_analytic n p).add hd

theorem scaled_bound (hx : ‖x‖ ≤ 6) (hH : 1 ≤ H) (hw : ‖w‖ ≤ H) (m : ℕ) :
    ‖scaled m x w‖ ≤ (8^m+2)*(24*(16^n*H)^2) := by
  have hh : 0 ≤ H := by linarith
  have hz : ‖x/2‖ ≤ 3 := by rw [norm_div,Complex.norm_ofNat];linarith
  have h (u : Values n 0) (hu : ∀ i, ‖u i‖ ≤ H) :
      ‖mapCoeff n (x/2) u‖ ≤ 24*(16^n*H)^2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact Arithmetic.Near.coeff_le_of_circle _ (by positivity)
      (fun y hy => site_bound hz hy hH hu) _
  have ho := (pi_norm_le_iff_of_nonneg hh).mp hw
  have hv : ∀ i, ‖unscaled n 0 w i‖ ≤ H := by
    rintro (i|i)
    · simpa [unscaled_apply] using ho (.inl i)
    simp [unscaled_apply,hh]
  have ht : ‖shift m x-1‖ ≤ 8^m+1 :=
    (norm_sub_le _ _).trans (by rw [norm_one];exact add_le_add (shift_bound hx m) le_rfl)
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  apply (add_le_add (h _ ho) (mul_le_mul ht (h _ hv) (norm_nonneg _) (by positivity))).trans
  exact le_of_eq (by ring)

end XXZ.Step65.Orbits.Nodes

end

/-! Step 63 resonance §4 and Step 61 (14). Pull the polynomial
pair back to the fixed affine coefficient space. At half filling
the unscaled coordinates of the chart are independent of η. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {x z : ℂ} {w : Normal n m k 0}

theorem stationary (w : Normal n m k 0) (d : ℕ) (p : Param n m k 0) (u v : ℂ) :
    baseRaw w d (u,p) = baseRaw w d (v,p) := by
  simp only [baseRaw,raw,tMove,t0,v0,moveV,deform,↓reduceIte]

def pairAt (w : Normal n m k 0) (d : ℕ) (p : ℂ × Param n m k 0) :=
  baseRaw w d (angle d m,scaleParam (shift m p.1) p.2)

theorem pair_eq (hz : sinh z ≠ 0) (w : Normal n m k 0) (d : ℕ) (p : Param n m k 0) :
    pairAt w d (2*cosh z,p) = baseRaw w d (z,scaleParam (δ m z) p) := by
  rw [pairAt,shift_eq hz,stationary w d _ _ z]

theorem pair_analytic (hm : 0 < m) (w : Normal n m k 0) (d : ℕ)
    (p : ℂ × Param n m k 0) : AnalyticAt ℂ (pairAt w d) p := by
  have ha : AnalyticAt ℂ (fun t : ℂ × Param n m k 0 => t.2) p := analyticAt_snd
  have hδ : AnalyticAt ℂ (fun t : ℂ × Param n m k 0 => shift m t.1) p :=
    (shift_analytic m _).comp analyticAt_fst
  have hu : AnalyticAt ℂ (fun t : ℂ × Param n m k 0 =>
      (angle d m,scaleParam (shift m t.1) t.2)) p :=
    analyticAt_const.prod ((analyticAt_fst.comp ha).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp ha)).prod
        (hδ.smul (analyticAt_snd.comp (analyticAt_snd.comp ha)))))
  exact (baseRaw_at w hm d _).comp (f:=fun t : ℂ × Param n m k 0 =>
    (angle d m,scaleParam (shift m t.1) t.2)) hu

def ordinary (w : Normal n m k 0) (d : ℕ) (p : ℂ × Param n m k 0) :=
  unscaled n (shift m p.1)⁻¹ (pairAt w d p)

theorem ordinary_analytic (hm : 0 < m) (w : Normal n m k 0) (d : ℕ)
    (p : ℂ × Param n m k 0) (hp : shift m p.1 ≠ 0) :
    AnalyticAt ℂ (ordinary w d) p := by
  have hδ : AnalyticAt ℂ (fun t : ℂ × Param n m k 0 => (shift m t.1)⁻¹) p :=
    ((shift_analytic m _).comp analyticAt_fst).inv hp
  apply analyticAt_pi_iff.mpr
  intro i
  have hi := analyticAt_pi_iff.mp (pair_analytic hm w d p) i
  rw [show (fun t => ordinary w d t i) =
      (fun t => Sum.elim (fun _ => 1) (fun _ => (shift m t.1)⁻¹) i*pairAt w d t i)
      from funext fun _ => unscaled_apply _ _ _]
  rcases i with j|j
  · exact analyticAt_const.mul hi
  exact hδ.mul hi

def atChart (w : Normal n m k 0) (d : ℕ) (p : ℂ × Param n m k 0) :=
  (baseEquiv n).symm (output w d p-baseOffset n)

theorem chart_analytic (hm : 2 ≤ m) (hd : d.Coprime m)
    (w : Normal n m k 0) (p : Param n m k 0) :
    AnalyticAt ℂ (atChart w d) (angle d m,p) :=
  ((baseEquiv n).symm.toLinearMap.toContinuousLinearMap.analyticAt _).comp
    ((output_at w hm hd p).sub analyticAt_const)

theorem chart_eq (hm : 0 < m) (hk : k*m ≤ n)
    (hz : sinh z ≠ 0) (he : δ m z ≠ 0) (w : Normal n m k 0) (d : ℕ) (p : Param n m k 0) :
    atChart w d (z,p) = mapCoeff n (cosh z) (ordinary w d (2*cosh z,p)) := by
  rw [atChart,output_regular hm hz he hk,add_sub_cancel_right,
    LinearEquiv.symm_apply_apply,original_eq _ hz,ordinary,pair_eq hz,shift_eq hz]

def transverse (w : Normal n m k 0) (d : ℕ) (p : ℂ × Param n m k 0) :=
  if p.1=xi m d then deriv (shift m) (xi m d) • atChart w d (angle d m,p.2)
  else (p.1-xi m d)⁻¹ • scaled m p.1 (pairAt w d p)

theorem transverse_eq (hx : x ≠ xi m d) (hs : shift m x ≠ 0) (w : Normal n m k 0)
    (p : Param n m k 0) :
    transverse w d (x,p) = ((x-xi m d)⁻¹ * shift m x) •
      mapCoeff n (x/2) (ordinary w d (x,p)) := by
  rw [transverse,ite_eq_right hx,scaled_eq hs,smul_smul]
  rfl

end XXZ.Step65.Orbits.Nodes

end

/-! Step 63 resonance §4. Dividing the scaled equation by X−ξ
gives an entire map. In the centre chart this differs from the
equation divided by δ only by a scalar unit. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {x z : ℂ} {w : Normal n m k 0}

theorem xi_inverse (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (xi m d) ∧ g (xi m d) = angle d m ∧
      ∀ᶠ y in 𝓝 (xi m d), 2*cosh (g y) = y := by
  have ha : AnalyticAt ℂ (fun z => 2*cosh z) (angle d m) := by fun_prop
  have hn : deriv (fun z => 2*cosh z) (angle d m) ≠ 0 := by
    rw [((hasDerivAt_cosh (angle d m)).const_mul (2:ℂ)).deriv]
    exact mul_ne_zero two_ne_zero (xi_sinh hm hd)
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hn
  exact ⟨_,ha.analyticAt_localInverse hn,hl.self_of_nhds,
    ha.hasStrictDerivAt.eventually_right_inverse hn⟩

theorem transverse_centre (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (p : Param n m k 0) :
    AnalyticAt ℂ (transverse w d) (xi m d,p) := by
  obtain ⟨g,hg,hg₀,hg₁⟩ := xi_inverse hm hd
  have ha : AnalyticAt ℂ (fun u : ℂ × Param n m k 0 => g u.1) (xi m d,p) :=
    hg.comp (f:=Prod.fst) analyticAt_fst
  have hb : AnalyticAt ℂ (atChart w d) (g (xi m d),p) := by
    rw [hg₀];exact chart_analytic hm hd w p
  have hc : AnalyticAt ℂ (fun u : ℂ × Param n m k 0 => dslope (shift m) (xi m d) u.1)
      (xi m d,p) := ((shift_analytic m _).dslope _).comp (f:=Prod.fst) analyticAt_fst
  apply (hc.smul (hb.comp (f:=fun t : ℂ × Param n m k 0 => (g t.1,t.2)) (ha.prod analyticAt_snd))).congr
  have h₀ : ∀ᶠ y in 𝓝 (xi m d), ∀ v : Param n m k 0,
      transverse w d (y,v) =
        dslope (shift m) (xi m d) y • atChart w d (g y,v) := by
    have ht : Tendsto g (𝓝 (xi m d)) (𝓝 (angle d m)) := hg₀ ▸ hg.continuousAt.tendsto
    filter_upwards [hg₁,ht.eventually (eventually_nhdsWithin_iff.mp (Jac.delta_event hm hd))]
      with y hy hz
    intro v
    by_cases he : y=xi m d
    · subst y
      simp only [transverse,ite_true,dslope_same,hg₀]
    have hne : g y ≠ angle d m := by
      intro h
      rw [h] at hy
      exact he hy.symm
    obtain ⟨hs,hδ⟩ := hz hne
    have hδ' : shift m y ≠ 0 := by
      rw [←hy,shift_eq hs];exact hδ
    rw [transverse_eq he hδ',chart_eq (by omega) hk hs hδ,dslope_of_ne _ he,
      slope_def_module,shift_zero hm hd,sub_zero,smul_eq_mul,hy,
      show y/2 = cosh (g y) by linear_combination -hy/2]
  have hf : ContinuousAt (Prod.fst : ℂ × Param n m k 0 → _) (xi m d,p) := continuous_fst.continuousAt
  filter_upwards [hf.eventually h₀] with y hy
  exact (hy y.2).symm

theorem transverse_analytic (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (p : ℂ × Param n m k 0) :
    AnalyticAt ℂ (transverse w d) p := by
  rcases p with ⟨x,v⟩
  by_cases he : x=xi m d
  · subst x
    exact transverse_centre hm hd hk w v
  have h : AnalyticAt ℂ (fun y : ℂ × Param n m k 0 => (y.1-xi m d)⁻¹) (x,v) :=
    (analyticAt_fst.sub analyticAt_const).inv (sub_ne_zero.mpr he)
  apply (h.smul ((scaled_analytic m n _).comp
    (analyticAt_fst.prod (pair_analytic (by omega) w d (x,v))))).congr
  have hf : ContinuousAt (Prod.fst : ℂ × Param n m k 0 → _) (x,v) := continuous_fst.continuousAt
  filter_upwards [hf.eventually_ne he] with y hy
  exact (ite_eq_right hy).symm

end XXZ.Step65.Orbits.Nodes
