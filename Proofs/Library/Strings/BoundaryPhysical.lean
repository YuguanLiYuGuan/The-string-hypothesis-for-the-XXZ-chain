import StringsIX.BoundaryMultiplier
import AnnalsGibbs.FuseVIIEdges

/-! No exceptional physical value has been removed from the simple
resonance assertion, for w off the imaginary axis. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Complex Terminal Finset AnnalsGibbs AnnalsGibbs.Inversion.Reorder.Fusion
open scoped Real ComplexConjugate
set_option maxHeartbeats 1000000
variable {p s : ℕ} {w : ℂ}

theorem angle_I (p s : ℕ) :
    angle p s = I * ((π * (p/s:ℝ) : ℝ) : ℂ) := by
  simp only [angle,ofReal_mul,ofReal_div,ofReal_natCast]
  ring

theorem sh_ne (hs : 1 < s) (hp : p.Coprime s) : sinh (angle p s) ≠ 0 := by
  intro h
  have h' := (primitive (by omega : 0 < s) hp).ne_one hs
  have eq : exp (angle p s) = exp (-angle p s) := by
    unfold sinh at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
  apply h'
  rw [two_mul,exp_add]
  calc
    _ = exp (angle p s)*exp (-angle p s) := congrArg (exp (angle p s)*·) eq
    _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]

theorem plus_ne (p s : ℕ) (g : ℝ) : 1+field (angle p s) g ≠ 0 := by
  rw [angle_I,field,neg_mul]
  let a := π * (p/s:ℝ)
  change 1 + Q.Generic.ABA.Open.ratio a g ≠ 0
  intro hz
  have h' := congrArg (conj : ℂ → ℂ) hz
  rw [map_add,map_one,Q.Generic.ABA.Open.ratio_conj,map_zero] at h'
  have h2 : (2:ℂ) = 0 := by linear_combination hz+h'
  norm_num at h2

theorem exp_distinct (hs : 0 < s) (hw : w.re ≠ 0) :
    exp (s*w) ≠ exp (-(s:ℂ)*w) := by
  intro he
  have hv := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_exp,norm_exp,Real.exp_eq_exp,neg_mul,neg_re] at hv
  have h : ((s:ℂ)*w).re ≠ 0 := by
    simpa only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero] using
      mul_ne_zero (by exact_mod_cast hs.ne' : (s:ℝ) ≠ 0) hw
  apply h
  linarith

def physical (p s : ℕ) (w : ℂ) (h : ℝ) (z : ℂ) :=
  multiplier s (angle p s) w (field (angle p s) h) (-2*z/sinh (angle p s))

theorem physical_eq (p s : ℕ) (w : ℂ) (g h : ℝ) :
    physical p s w h g =
    ∏ i ∈ range s, (Q.ends sinh cosh (angle p s) g h (w/2+i*angle p s) /
      Q.ends sinh cosh (angle p s) g h (-(w/2+i*angle p s))) := by
  rw [prod_div_distrib,(ends_product s (angle p s) w g h).1,(ends_product s (angle p s) w g h).2]
  rfl

theorem physical_deriv (hs : 1 < s) (hp : p.Coprime s)
    (hw : w.re ≠ 0) (g h : ℝ) (hm : physical p s w h g = 1) :
    ∃ z, HasDerivAt (physical p s w h) z g ∧ z ≠ 0 := by
  have h0 : 0 < s := by omega
  let η := angle p s
  have hn : prodB s η w (-field η g)*prodB s η w (-field η h) ≠ 0 := by
    rw [← (ends_product s η w g h).2]
    apply prod_ne_zero_iff.mpr
    intro i _
    dsimp only [η]
    rw [angle_I]
    let e : Ends := ⟨π * (p/s:ℝ),g,h⟩
    exact e.B_ne (v := -(e.u (w/2) i)) (by simp [e.u_re,hw])
  have hc : coeff (field η g) (field η h) ≠ 0 :=
    div_ne_zero (mul_ne_zero (plus_ne p s g) (plus_ne p s h)) (by norm_num)
  obtain ⟨z,hz,hne⟩ := multiplier_ne h0 hp (exp_distinct h0 hw) hc hn hm
  have hd := ((hasDerivAt_id' (g:ℂ)).const_mul (-2)).div_const (sinh η)
  change HasDerivAt (multiplier s η w (field η h)) z (-2*(g:ℂ)/sinh η) at hz
  have hv := hz.comp (g:ℂ) (h := fun x : ℂ => -2*x/sinh η) hd
  exact ⟨_,hv,mul_ne_zero hne (div_ne_zero (by norm_num : (-2:ℂ)*1 ≠ 0) (sh_ne hs hp))⟩

#print axioms physical_eq
#print axioms physical_deriv
end XXZ.StringsIX.Boundary
end
