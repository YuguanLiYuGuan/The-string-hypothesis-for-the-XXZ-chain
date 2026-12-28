import StringsIX.LowerIXTrace

/-! Identify the analytic lower term. The matrix equality is first
checked along the real physical angles without differentiating any
chosen eigenbasis. Analytic continuation extends the equality to a
neighborhood of zero. The sector sign is independent of displacement. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns

private theorem open_scalar (a t v : ℂ) :
    a / t * v⁻¹ * v⁻¹ = (t * v^2)⁻¹ * a := by
  simp only [div_eq_mul_inv,mul_inv,pow_two]
  ring

private theorem periodic_scalar (a t v : ℂ) :
    (t⁻¹ * a) * v⁻¹ = (v⁻¹ * t⁻¹) * a := by ring

theorem lowerTrace_arc (r : ℝ) :
    c.lowerTrace c.L (c.arc r) =
      (c.capRoot (c.arc r)*c.scale (c.arc r)^c.degree)⁻¹ •
        c.fullFusion r (-c.arc r) 1 (c.s-2) := by
  cases hp : c.per
  · simp only [lowerTrace,fullFusion,hp,Bool.false_eq_true,ite_false,Ends.fused,
      Inversion.Reorder.transfer,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hd : c.degree = c.L*2 := by simp [degree,hp,Nat.mul_comm]
    simp only [lowerMobile,c.lowerWeight_arc,lowerPass,c.lowerArg_arc,c.eta_arc,
      Matrix.smul_mul,Matrix.mul_smul,hd,pow_mul (c.scale (c.arc r)) c.L 2]
    rw [smul_smul,smul_smul,smul_smul,open_scalar]
    rfl
  simp only [lowerTrace,fullFusion,hp,ite_true,Twisted.fused,Twisted.T,
    Product.ScalarQuotient.tauWeight,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : c.degree = c.L := by simp [degree,hp]
  simp only [lowerTwist,lowerPass,c.lowerArg_arc,c.eta_arc,c.periodic_cap hp,one_mul,hd]
  rw [smul_smul,smul_smul,smul_smul,periodic_scalar]
  rfl

theorem cutC_on_arc (r : ℝ) (hv : (c.x (-c.arc r)).re ≠ 0)
    (hl : c.leading (c.arc r) =
      c.omega*c.capRoot (c.arc r)*c.scale (c.arc r)^c.degree) :
    c.cutC (c.arc r) =
      c.omega⁻¹ • c.sectorPart (c.lowerTrace c.L (c.arc r)) := by
  rw [c.cutC_arc r hv,c.lowerTrace_arc,c.sectorPart_smul,smul_smul,hl,mul_assoc,mul_inv]

theorem cutC_lower : ∀ᶠ κ in 𝓝 (0:ℂ),
    c.cutC κ = c.omega⁻¹ • c.sectorPart (c.lowerTrace c.L κ) := by
  have ht : Tendsto (fun r => -c.arc r) (𝓝 c.t) (𝓝 0) := by
    simpa using c.arc_tendsto.neg
  have ha : ∀ᶠ r in 𝓝 c.t,
      c.cutC (c.arc r) = c.omega⁻¹ • c.sectorPart (c.lowerTrace c.L (c.arc r)) := by
    filter_upwards [ht.eventually c.x_ne,c.arc_tendsto.eventually c.leading_factor] with r hv hl
    exact c.cutC_on_arc r hv hl
  have hh (i j : c.Site) : ∀ᶠ κ in 𝓝 (0:ℂ),
      c.cutC κ i j = c.omega⁻¹ * c.lowerTrace c.L κ (c.wordAt i) (c.wordAt j) := by
    apply c.identity (c.a_cutC i j)
      ((analyticAt_const (v:=c.omega⁻¹)).mul (c.a_lowerTrace _ _))
    exact ha.mono fun r hr => congrArg (fun A => A i j) hr
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with κ hk
  exact Matrix.ext hk

theorem cutC_lower_zero :
    c.cutC 0 = c.omega⁻¹ • c.sectorPart (c.lowerTrace c.L 0) :=
  c.cutC_lower.self_of_nhds

theorem cutC_lower_deriv :
    derivM c.cutC = c.omega⁻¹ • c.sectorPart (derivM (c.lowerTrace c.L)) := by
  ext i j
  have he : (fun κ => c.cutC κ i j) =ᶠ[𝓝 (0:ℂ)]
      (fun κ => c.omega⁻¹ * c.lowerTrace c.L κ (c.wordAt i) (c.wordAt j)) :=
    c.cutC_lower.mono fun _ h => congrArg (fun A => A i j) h
  exact he.deriv_eq.trans
    (((c.diff_lowerTrace (c.wordAt i) (c.wordAt j)).hasDerivAt.const_mul c.omega⁻¹).deriv)

theorem omega_inverse : c.omega⁻¹ = c.omega := by
  apply inv_eq_of_mul_eq_one_right
  rw [←pow_two,c.sign]

theorem norm_omega : ‖c.omega‖ = 1 := by
  unfold omega
  split <;> simp

theorem norm_omega_inv : ‖c.omega⁻¹‖ = 1 := by rw [c.omega_inverse,c.norm_omega]

theorem cutC_deriv_open (hp : c.per = false) :
    derivM c.cutC = c.sectorPart (derivM (c.lowerTrace c.L)) := by
  rw [c.cutC_lower_deriv,c.omega_inverse]
  simp [omega,hp]

theorem cutC_deriv_periodic (hp : c.per) :
    derivM c.cutC =
      (-1:ℂ)^(c.p*c.N) • c.sectorPart (derivM (c.lowerTrace c.L)) := by
  rw [c.cutC_lower_deriv,c.omega_inverse,omega,ite_eq_left hp]

/-- Variation of length and magnetization leaves lowerTrace n
unchanged at any fixed n. Only the overall sector sign
and the compression depend on the new particle number. -/
theorem lowerTrace_length (L N n : ℕ) :
    ({c with L := L, N := N} : Model).lowerTrace n = c.lowerTrace n := rfl

theorem cutC_deriv_length (L N : ℕ) :
    let u : Model := {c with L := L, N := N}
    derivM u.cutC = (if c.per then (-1:ℂ)^(c.p*N) else 1) •
      u.sectorPart (derivM (c.lowerTrace L)) := by
  let u : Model := {c with L := L, N := N}
  exact u.cutC_lower_deriv.trans (by rw [u.omega_inverse]; rfl)

#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_arc
#print axioms XXZ.StringsIX.Resonance.Model.cutC_lower
#print axioms XXZ.StringsIX.Resonance.Model.cutC_lower_deriv
#print axioms XXZ.StringsIX.Resonance.Model.cutC_deriv_open
#print axioms XXZ.StringsIX.Resonance.Model.cutC_deriv_periodic
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_length
#print axioms XXZ.StringsIX.Resonance.Model.cutC_deriv_length
end XXZ.StringsIX.Resonance.Model
end
