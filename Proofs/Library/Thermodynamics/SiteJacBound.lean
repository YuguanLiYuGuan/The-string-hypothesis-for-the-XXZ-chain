import XXZ.PhaseFourSiteJacSlope

/-! Move the observation point only. Its displacement is measured
in the half-rapidity used in Window. Every exterior root stays at its
actual coordinate, including every occurrence of an omitted root. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Smooth
open Volume Volume.Window Angles.Phase
variable {n q b p a : ℕ} {w : Window n q b p a} {l H K D : ℝ}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ} {A : w.Arrangement d}

theorem scatter_move (r : w.Strip l H K) {u v z : ℂ}
    (hl : l ≤ u.re) (hu : u.re ≤ H)
    (he : 2*D ≤ 1) (hK : 8*(K^2)^2*D ≤ 1)
    (h : ‖u-v‖ ≤ D) (hz : (K^2)⁻¹ ≤ ‖Step68.Shift.base u-z‖) :
    ‖scatter (2*u) z-scatter (2*v) z‖ ≤ displacementCost (K^2)*D := by
  have hk := le_self_pow₀ r.one (show (2:ℕ) ≠ 0 by decide)
  have hd := (norm_nonneg _).trans h
  obtain ⟨ha,hb⟩ := position_move (r.low.le.trans hl) hu r.size he h
  have hc : ‖(Step68.Shift.base u-z)-(Step68.Shift.base v-z)‖ ≤ 4*K^2*D := by
    rw [sub_sub_sub_cancel_right]
    apply ha.trans
    gcongr <;> linarith only [r.one,hk]
  have hv : ‖sinh (2*u)/2-sinh (2*v)/2‖ ≤ 2*K^2*D := by
    apply hb.trans
    gcongr
  rw [norm_sub_rev,scatter,scatter,Angles.Phase.X,Angles.Phase.X,
    mul_div_cancel_left₀ _ (two_ne_zero' ℂ),mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  exact (ratio_move (r.one.trans hk) hK hz hc ((r.moved_speed hl hu).trans hk) hv).2

theorem source_away (r : w.Strip l H K) (i : Fin q) (e : Bool) :
    (K^2)⁻¹ ≤ ‖Step68.Shift.base (w.leftArg i e)-0‖ := by
  have hl : l ≤ (w.leftArg i e).re := by rw [r.left_real];exact r.lower i
  have hp : 0 < ‖sinh (w.leftArg i e)‖ := by
    linarith only [r.low,hl,Real.add_one_le_exp (w.leftArg i e).re,
      (hyperbolic (r.low.le.trans hl)).1]
  have h : ‖(Step68.Shift.base (w.leftArg i e))⁻¹‖ ≤ K^2 := (r.y_bound i e).2
  rw [norm_inv] at h
  rw [sub_zero]
  have hf : 0 < ‖Step68.Shift.base (w.leftArg i e)‖ := by
    rw [Step68.Shift.base,norm_pow];positivity
  simpa using inv_anti₀ (inv_pos.mpr hf) h

def moveCost (n q b : ℕ) (K D : ℝ) :=
  let L := displacementCost (K^2)*D
  (2*n)*L+b*L+q*L

theorem force_move (r : w.Strip l H K) (s : A.Shifted K) (he : 2*D ≤ 1)
    (hK : 8*(K^2)^2*D ≤ 1) (x : Mark d) (e : Bool) {z : ℂ}
    (h : ‖w.v (A.member x)-z/2‖ ≤ D) :
    ‖force A x.1 n (2*w.v (A.member x)) w.η e-force A x.1 n z w.η e‖ ≤
      moveCost n q b K D := by
  let k := A.member x
  let η := if e then w.η else -w.η
  let L := displacementCost (K^2)*D
  have hd := (norm_nonneg _).trans h
  have hk := zero_le_one.trans r.one
  have hp : 0 ≤ L := by unfold L displacementCost;positivity
  have hl : l ≤ (w.leftArg k e).re := by rw [r.left_real];exact r.lower k
  have hb : (w.leftArg k e).re ≤ H := by rw [r.left_real];exact r.upper k
  have h₁ : ‖w.leftArg k e-(z+η)/2‖ ≤ D := by
    rw [show w.leftArg k e-(z+η)/2=w.v k-z/2 by
      cases e <;> simp [η,leftArg] <;> ring]
    exact h
  have h₂ : ‖w.fullArg k e-(z+2*η)/2‖ ≤ D := by
    rw [show w.fullArg k e-(z+2*η)/2=w.v k-z/2 by
      unfold fullArg η;ring]
    exact h
  have hm := scatter_move r hl hb he hK h₁ (source_away r k e)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at hm
  have hs (u : ℂ) : extensive n u=2*n*scatter u 0 := by simp [scatter,extensive]
  have h₃ : ‖extensive n (2*w.leftArg k e)-extensive n (z+η)‖ ≤ (2*n)*L := by
    rw [hs,hs,←mul_sub,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hu (y : ℂ) (hy : K⁻¹ ≤ ‖Step68.Shift.z w.η (w.v k) e-y‖) :
      ‖scatter (2*w.fullArg k e) y-scatter (z+2*η) y‖ ≤ L := by
    have h' := scatter_move r
      (by rw [r.full_real];exact r.lower k : l ≤ (w.fullArg k e).re)
      (by rw [r.full_real];exact r.upper k) he hK h₂
      ((inv_anti₀ (zero_lt_one.trans_le r.one)
        (le_self_pow₀ r.one (show (2:ℕ)≠0 by decide))).trans hy)
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at h'
  have ho (j : Fin q) (hj : j ∈ others A x.1) :
      K⁻¹ ≤ ‖Step68.Shift.z w.η (w.v k) e-w.root j‖ := by
    have hh : (A.member.symm j).1 ≠ x.1 := (mem_filter.mp hj).2
    have hx : x≠A.member.symm j := fun h => hh (congrArg Sigma.fst h.symm)
    simpa only [Equiv.apply_symm_apply] using
      s.selected x e _ hx (fun h => hh h.1.symm)
  unfold force moveCost
  dsimp only
  rw [position_source,position_other,sub_sub_sub_comm,
    sub_sub_sub_comm (extensive n (2*w.leftArg _ e)),←sum_sub_distrib,←sum_sub_distrib]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add h₃
    (sum_price hp (fun j _ => hu _ (s.omitted k e j)))))
    (sum_price hp (fun j hj => hu _ (ho j hj)))

end XXZ.Step70.Smooth
end

/-! One bound for all strings of bounded length. The loss due
to substitution of the ideal locations is at most one per row.
The remaining terms use only the common strip and the length. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Smooth
open Volume Volume.Window Angles.Phase Angles Step65.Ray
variable {n q b p f : ℕ} {w : Window n q b p f} {l H K D : ℝ}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ} {α a x : ℝ} {t : Contour.Extension α}

theorem force_precision (hn : 2*(n:ℝ) ≤ K) (hk : 10 ≤ K) (hc : n=q+b)
    (hd : 0 ≤ D) (hu : D ≤ (K^34)⁻¹) :
    2*D ≤ 1 ∧ 8*(K^2)^2*D ≤ 1 ∧ moveCost n q b K D ≤ 1 := by
  have h₁ : 1 ≤ K := by linarith only [hk]
  have h₀ : K^34*D ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨(mul_le_mul_of_nonneg_right ?_ hd).trans h₀,
    (mul_le_mul_of_nonneg_right ?_ hd).trans h₀,?_⟩
  · linarith only [hk,le_self_pow₀ h₁ (show (34:ℕ)≠0 by decide)]
  · apply le_trans _ (pow_le_pow_right₀ h₁ (show 5≤34 by decide))
    exact (mul_le_mul_of_nonneg_right (show 8 ≤ K by linarith) (by positivity)).trans_eq (by ring)
  have h₂ : 2*(n:ℝ)+b+q ≤ 2*K := by
    have hh : (n:ℝ)=q+b := by exact_mod_cast hc
    linarith only [hh,hn,Nat.cast_nonneg (α:=ℝ) n]
  have h₃ : displacementCost (K^2) ≤ 12*K^8 := by
    unfold displacementCost
    linarith only [pow_le_pow_right₀ h₁ (show 4 ≤ 8 by decide)]
  have h₄ : 24 ≤ K^2 := by nlinarith only [hk]
  rw [show moveCost n q b K D=(2*(n:ℝ)+b+q)*displacementCost (K^2)*D by
    unfold moveCost;ring]
  refine (mul_le_mul_of_nonneg_right ?_ hd).trans h₀
  apply (mul_le_mul h₂ h₃ (by unfold displacementCost;positivity) (by positivity)).trans
  apply le_trans _ (pow_le_pow_right₀ h₁ (show 11≤34 by decide))
  linarith only [mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ K^9)]

def slopeCost (l H : ℝ) (m : ℕ) := m*(2*(selfCost l H + m*selfCost l H+1))

theorem slope_bound (A : w.Arrangement d) (r : w.Strip l H K) (s : A.Shifted K)
    (hK : 10 ≤ K) (hn : 2*(n:ℝ) ≤ K) (hf : w.η=atAngle a) (i : ι)
    (hlen : d i=t.u) {m : ℕ} (hu : t.u ≤ m)
    (hx : ∀ j : Fin t.u,
      ‖w.v (A.member ⟨i,finCongr hlen.symm j⟩)-pos t a x j.val/2‖ ≤ (K^34)⁻¹) :
    ‖A.slope n i-ideal A i t a x‖ ≤ slopeCost l H m := by
  let D := (K^34)⁻¹
  have h₀ := zero_le_one.trans r.one
  have hc := (selfCost_pos r.low H).le
  have hd : 0 ≤ D := by unfold D;positivity
  obtain ⟨he,hk,hprice⟩ := force_precision hn hK w.count hd le_rfl
  let L := selfCost l H + m*selfCost l H+1
  have hL : 0 ≤ L := by unfold L;positivity
  have hh (j : Fin t.u) (e : Bool) :
      ‖A.slopeRow n ⟨i,finCongr hlen.symm j⟩ e-
        force A i n (pos t a x j.val) (atAngle a) e‖ ≤ L := by
    let y : Mark d := ⟨i,finCongr hlen.symm j⟩
    have hs : ‖selfTerm A y e‖ ≤ selfCost l H+m*selfCost l H := by
      apply (self_bound A r y e).trans
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hlen.le.trans hu)) hc)
    have hm := (force_move r s he hk y e (hx j)).trans hprice
    change ‖A.slopeRow n y e-force A y.1 n (pos t a x j.val) (atAngle a) e‖ ≤ _
    rw [force_exact,←hf,sub_right_comm]
    apply (norm_sub_le _ _).trans
    exact (add_le_add hm hs).trans_eq (add_comm _ _)
  rw [Arrangement.slope,ideal,←Equiv.sum_comp (finCongr hlen.symm),←sum_sub_distrib]
  refine (sum_price (show 0 ≤ 2*L by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity))
  intro j _
  rw [sub_sub_sub_comm,two_mul L]
  exact (norm_sub_le _ _).trans (add_le_add (hh j true) (hh j false))

end XXZ.Step70.Smooth
end

/-! Reuse the same ideal-position bounds as in Arrangement.conditions. -/
noncomputable section
open Complex
namespace XXZ.Step70.Smooth
open Volume Volume.Window Angles Step65.Ray
variable {n q b p f : ℕ} {w : Window n q b p f} {l H K D : ℝ}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ} {α a x : ℝ} {t : Contour.Extension α}
  {v ψ : ι → ℂ} {A : w.Arrangement d}

theorem slope_of_close (r : w.Strip l H K) (s : A.Shifted K) (hK : 10 ≤ K)
    (hn : 2*(n:ℝ) ≤ K) (hf : w.η=atAngle a) (c : A.Close v ψ D)
    (hD : D ≤ (K^34)⁻¹) (i : ι) (hlen : d i=t.u) {m : ℕ} (hu : t.u ≤ m)
    (hv : v i=x) (hψ : ψ i=(Real.pi:ℂ)*t.m*I) :
    ‖A.slope n i-ideal A i t a x‖ ≤ slopeCost l H m := by
  refine slope_bound A r s hK hn hf i hlen hu fun j => ?_
  have hh := (c i (finCongr hlen.symm j)).trans hD
  have hi : Window.ideal w.η (v i) (ψ i) (d i) (finCongr hlen.symm j)=pos t a x j.val/2 := by
    rw [Window.ideal,hf,hv,hψ,pos_expr]
    change ((x:ℂ)+(Real.pi:ℂ)*t.m*I+(2*(j.val:ℂ)+1-d i)*atAngle a)/2 = _
    rw [hlen]
  rwa [hi] at hh

end XXZ.Step70.Smooth
end

