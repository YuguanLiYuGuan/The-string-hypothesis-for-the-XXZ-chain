import XXZ.PhaseThreeJetLimit

/-! Step 61 resolve §5. Subtract the Baxter equations before taking the
first derivative. The factor multiplying the difference of eigenvalues
is regular and need not be invertible. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Chart.FirstOrder
open Step37 FcWronskian Step60.Fusion Orbit
variable {n m d : ℕ} {α : ℂ} {P Q : ℂ → ℂ[X]} {T U : ℂ → ℂ → ℂ}

theorem determinant {P Q : ℂ[X]} {T U : ℂ → ℂ}
    (hp : solves n α T P) (hq : solves n α U Q) (u : ℂ) :
    4*sinh u*sinh (u+α)*sinh α * ((s u)^(2*n)*(W α P Q).eval (s (u+α))
      - (s (u+α))^(2*n)*(W α P Q).eval (s u)) =
        (T u-U u)*normDen n α u*P.eval (s (u+α/2))*Q.eval (s (u+α/2)) := by
  have eq : numeratorD (n:=n) 0 α u*detShift α P Q (u+α) -
        numeratorA (n:=n) 0 α u*detShift α P Q u =
        (T u-U u)*normDen n α u*P.eval (s (u+α/2))*Q.eval (s (u+α/2)) := by
    rw [detShift,detShift,show u+α+α/2=u+3*α/2 by ring,show u+α-α/2=u+α/2 by ring]
    linear_combination P.eval (s (u+α/2)) * hq u - Q.eval (s (u+α/2)) * hp u
  have hh (v : ℂ) : sitePower (n:=n) 0 v = s v ^ (2*n) := by simp [sitePower,s]
  rw [numeratorD,numeratorA,hh,hh] at eq
  rw [← eq]
  linear_combination -2*sinh u*(s u)^(2*n)*W_det α P Q (u+α) +
    2*sinh (u+α)*(s (u+α))^(2*n)*W_det α P Q u

def EqualJet (α : ℂ) (T U : ℂ → ℂ → ℂ) : Prop :=
  T α = U α ∧ ∀ u, deriv (fun z => T z u) α = deriv (fun z => U z u) α

theorem limit_zero (hn : 0 < n) (hs : sinh α ≠ 0)
    (hp : Branch n α P T) (hq : Branch n α Q U) (h : EqualJet α T U)
    {x : ℂ → ℂ} (hx : ContinuousAt x α) :
    Tendsto (fun z => (W z (P z) (Q z)).eval (x z)/(z-α)) (𝓝[≠] α) (𝓝 0) := by
  obtain ⟨F,hdeg,hF⟩ := first_poly hn hs hp hq h.1
  have hw : shiftRelation (2*n) α F := by
    intro u hu hv
    let k (z : ℂ) := 4*sinh u*sinh (u+z)*sinh z
    have hk : k α ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv) hs
    have tk : Tendsto k (𝓝[≠] α) (𝓝 (k α)) :=
      (show ContinuousAt k α by unfold k; fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    have t : Tendsto (fun z : ℂ => s (u+z)) (𝓝[≠] α) (𝓝 (s (u+α))) :=
      (show ContinuousAt (fun z : ℂ => s (u+z)) α by unfold s;fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
    have tl := tk.mul (((hF (fun z => s (u+z)) (by unfold s;fun_prop)).const_mul
      (s u ^ (2*n))).sub ((t.pow (2*n)).mul (hF (fun _ => s u) continuousAt_const)))
    have hd := ((hp.regular u).differentiableAt.hasDerivAt.sub
      (hq.regular u).differentiableAt.hasDerivAt)
    rw [← h.2 u,sub_self] at hd
    have td := slope_zero hd (by simp [h.1])
    have hr := (show ContinuousAt (fun z => normDen n z u) α by unfold normDen;fun_prop)
    have tr := ((td.mul (hr.tendsto.mono_left nhdsWithin_le_nhds)).mul
      ((hp.poly.value (Family.plus analyticAt_id u)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul
        ((hq.poly.value (Family.plus analyticAt_id u)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hk
    rw [mul_zero]
    simp only [zero_mul] at tr
    refine tendsto_nhds_unique_of_eventuallyEq tl tr ?_
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hp.baxter,hq.baxter] with z hpz hqz
    dsimp only [k,id,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.pow_apply]
    simp only [← mul_div_assoc,div_mul_eq_mul_div,← sub_div,determinant hpz hqz]
  have ha := hF x hx
  rwa [shift_zero hs hdeg hw,eval_zero] at ha

theorem det_limit (hn : 0 < n) (hs : sinh α ≠ 0)
    (hp : Branch n α P T) (hq : Branch n α Q U) (h : EqualJet α T U)
    {x : ℂ → ℂ} (hx : ContinuousAt x α) (hr : 0 < (x α).re) :
    Tendsto (fun z => detShift z (P z) (Q z) (x z)/(z-α)) (𝓝[≠] α) (𝓝 0) := by
  have ht : cosh (x α) ≠ 0 := by
    have hn := sinh_right (v:=2*x α) (by simp;linarith)
    rw [sinh_two_mul] at hn
    exact (mul_ne_zero_iff.mp hn).2
  have hk : ContinuousAt (fun z => 2*sinh (x z)*sinh z) α := by fun_prop
  have hc : ContinuousAt (fun z => cosh (x z)) α := by fun_prop
  have hv : ContinuousAt (fun z => s (x z)) α := by unfold s;fun_prop
  have hl := ((hk.tendsto.mono_left nhdsWithin_le_nhds).mul
    (limit_zero hn hs hp hq h hv)).div (hc.tendsto.mono_left nhdsWithin_le_nhds) ht
  simp only [mul_zero,zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [(hc.eventually_ne ht).filter_mono nhdsWithin_le_nhds] with z hz
  dsimp only [Pi.div_apply, Pi.mul_apply]
  rw [← mul_div_assoc,← W_det,div_right_comm,mul_div_cancel_left₀ _ hz]

end XXZ.Step61.Chart.FirstOrder

