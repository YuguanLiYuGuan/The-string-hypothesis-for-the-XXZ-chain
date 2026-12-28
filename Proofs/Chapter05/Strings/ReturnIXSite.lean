import StringsIX.AxisCycle

/-! One normalized L operator at height s. The square root is
chosen to equal sinh(w/2) at the origin. False denotes height
zero or spin up, true denotes height s or spin down. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)

abbrev Height := Fin (c.s+1)
def terminal (a : Bool) : c.Height := if a then Fin.last c.s else 0
def phase := (-1:ℂ)^c.p
def spinSign (a x : Bool) := if a = x then c.phase else 1

theorem phase_sq : c.phase*c.phase = 1 := by
  rw [phase,← pow_two,pow_right_comm,neg_one_sq,one_pow]

theorem spinSign_sq (a x : Bool) : c.spinSign a x*c.spinSign a x = 1 := by
  unfold spinSign
  split
  · exact c.phase_sq
  exact one_mul _

theorem terminal_ne (a : Bool) : c.terminal (!a) ≠ c.terminal a := by
  have hs := c.hs
  intro h
  have hv := congrArg Fin.val h
  cases a <;> simp [terminal] at hv <;> omega

theorem orbit : (c.s:ℂ)*c.eta 0 = c.p*(Real.pi:ℂ)*I := by
  simpa only [zero_div,add_zero] using c.shift 0

theorem last_zero : sinh (c.s*c.eta 0) = 0 := by
  rw [c.orbit,← zero_add (c.p*(Real.pi:ℂ)*I),Ends.sinh_period,sinh_zero,mul_zero]

theorem two_le : 2 ≤ c.s := by
  have hh := c.hs
  by_contra! hn
  have h := c.last_zero
  rw [show c.s = 1 by omega,Nat.cast_one,one_mul,c.eta_zero] at h
  exact c.hn h

theorem depth_terminal (a x : Bool) :
    Spin.depth (M:=c.s) (c.terminal a,x) = if a = x then 0 else c.s := by
  cases a <;> cases x <;> simp [Spin.depth,terminal]

theorem block_terminal (v : ℂ) (a x y : Bool) (j : c.Height) :
    block c.s (c.eta 0) v x y (c.terminal a) j =
      (sinh v * c.spinSign a x * (if x = y then 1 else 0)) *
      (1 : EndSpace c.s) (c.terminal a) j := by
  have hd : Spin.p (c.eta 0) (Spin.depth (M:=c.s) (c.terminal a,x)) = 0 := by
    rw [c.depth_terminal,Spin.p]
    split
    · simp
    exact c.last_zero
  have hs : Spin.S (c.eta 0) v (c.s-Spin.depth (M:=c.s) (c.terminal a,x)) =
      sinh v * c.spinSign a x := by
    rw [c.depth_terminal,Spin.S,spinSign]
    split
    · rw [Nat.sub_zero,c.orbit,Ends.sinh_period,mul_comm]; rfl
    simp
  simp only [block,Matrix.of_apply,Spin.L,hd,hs,zero_mul,add_zero,
    Matrix.one_apply,Prod.mk.injEq]
  by_cases h : c.terminal a = j <;> by_cases e : x = y <;> simp [h,e]

def scaleRatio (κ : ℂ) := sinh ((c.w-κ)/2) / sinh (c.w/2)
def scale (κ : ℂ) := sinh (c.w/2) * exp (log (c.scaleRatio κ)/2)
def localBlock (xy : Bool × Bool) (κ : ℂ) : EndSpace c.s :=
  (c.scale κ)⁻¹ • block c.s (c.eta κ) ((c.w-κ)/2) xy.1 xy.2

theorem bulk_ne : sinh (c.w/2) ≠ 0 := by
  have hx := (c.ends c.t).bulk_ne c.x0_off 0
  rwa [Ends.u_zero,c.x0] at hx

theorem scaleRatio_zero : c.scaleRatio 0 = 1 := by
  rw [scaleRatio,sub_zero,div_self c.bulk_ne]

theorem scale_zero : c.scale 0 = sinh (c.w/2) := by simp [scale,scaleRatio_zero]

theorem a_scaleRatio : AnalyticAt ℂ c.scaleRatio 0 := by unfold scaleRatio; fun_prop

theorem a_scale : AnalyticAt ℂ c.scale 0 := by
  unfold scale
  exact analyticAt_const.mul (((c.a_scaleRatio.clog (by
    rw [scaleRatio_zero]; exact one_mem_slitPlane)).div_const (c:=(2:ℂ))).cexp)

theorem scale_sq : ∀ᶠ κ in 𝓝 (0:ℂ), c.scale κ*c.scale κ =
    sinh ((c.w-κ)/2)*sinh (c.w/2) := by
  filter_upwards [c.a_scaleRatio.continuousAt.eventually_ne
    (show c.scaleRatio 0 ≠ 0 by rw [scaleRatio_zero]; exact one_ne_zero)] with κ hk
  rw [scale,mul_mul_mul_comm,← Complex.exp_add,add_halves,Complex.exp_log hk,scaleRatio]
  have hn := c.bulk_ne
  field_simp

theorem a_local (xy : Bool × Bool) (i j : c.Height) :
    AnalyticAt ℂ (fun κ => c.localBlock xy κ i j) 0 := by
  have h : AnalyticAt ℂ (fun κ => block c.s (c.eta κ) ((c.w-κ)/2) xy.1 xy.2 i j) 0 := by
    simp only [block,Spin.L,Matrix.of_apply,Spin.S,Spin.p,eta]
    fun_prop
  exact (c.a_scale.inv (by rw [scale_zero]; exact c.bulk_ne)).mul h

theorem terminal_entry (a : Bool) (xy : Bool × Bool) (j : c.Height) :
    c.localBlock xy 0 (c.terminal a) j =
      (c.spinSign a xy.1 * (if xy.1 = xy.2 then 1 else 0)) *
       (1 : EndSpace c.s) (c.terminal a) j := by
  rw [localBlock,Matrix.smul_apply,smul_eq_mul,scale_zero,sub_zero,c.block_terminal]
  simp only [← mul_assoc,inv_mul_cancel₀ c.bulk_ne,one_mul]

#print axioms XXZ.StringsIX.Resonance.Model.two_le
#print axioms XXZ.StringsIX.Resonance.Model.block_terminal
#print axioms XXZ.StringsIX.Resonance.Model.scale_sq
#print axioms XXZ.StringsIX.Resonance.Model.a_local
#print axioms XXZ.StringsIX.Resonance.Model.terminal_entry
end XXZ.StringsIX.Resonance.Model
end
