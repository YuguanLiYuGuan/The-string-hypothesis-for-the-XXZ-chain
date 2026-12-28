import StringsIX.ReturnIXTrace

/-! At each real angle a common orthonormal eigenbasis suffices
to identify the compressed fusion matrices. No choice of eigenbasis
continuous in the angle is needed to continue the matrix identity. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy

theorem physical_frame (r : ℝ) :
    ∃ V f q, Selection.Fixed c.per c.L c.N r c.b c.d V f q := by
  cases c.per
  · obtain ⟨V,f,h⟩ := Open.open_basis_TQ c.N (List.nodup_finRange c.L)
      (fun i => List.mem_finRange i) r c.b c.d
    choose q hq using fun i => (h i).2.2
    exact ⟨V,f,q,fun i => ⟨(h i).1,hq i⟩⟩
  obtain ⟨V,f,h⟩ := periodic_basis_TQ c.N (l:=Q.Generic.ABA.Energy.chain c.L)
    (List.nodup_reverse.mpr (List.nodup_finRange c.L)) (by simp [Q.Generic.ABA.Energy.chain]) r c.b
  choose q hq using fun i => (h i).2.2
  exact ⟨V,f,q,fun i => ⟨(h i).1,hq i⟩⟩

theorem compress_fusion (r : ℝ) {v : ℂ} (hv : (c.x v).re ≠ 0) (i m : ℕ) :
    c.sectorPart (c.fullFusion r v i m) = c.fused (c.atW r v) i (m+1) := by
  obtain ⟨_,_,_,h⟩ := c.physical_frame r
  exact c.physical_fusion h hv i m

theorem cutC_arc (r : ℝ) (hv : (c.x (-c.arc r)).re ≠ 0) :
    c.cutC (c.arc r) = (c.leading (c.arc r))⁻¹ •
      c.sectorPart (c.fullFusion r (-c.arc r) 1 (c.s-2)) := by
  have hs := c.two_le
  rw [cutC,c.compress_fusion r hv,show c.s-2+1 = c.s-1 by omega]
  rfl

private theorem periodic_coeff (u v t a : ℂ) :
    (t⁻¹ * a / u)*v⁻¹ = ((u*1*v)⁻¹ * t⁻¹)*a := by
  simp only [div_eq_mul_inv,mul_inv,mul_one]
  ring

private theorem open_coeff (u v a : ℂ) :
    a / u*v⁻¹*v⁻¹ = (1*u*v^2)⁻¹*a := by
  simp only [div_eq_mul_inv,mul_inv,one_mul,pow_two]
  ring

theorem traceD_arc (r : ℝ) (hl : c.leading (c.arc r) =
    c.omega*c.capRoot (c.arc r)*c.scale (c.arc r)^c.degree) :
    c.traceD (c.arc r) = (c.leading (c.arc r))⁻¹ • c.fullFusion r (-c.arc r) 0 c.s := by
  cases hp : c.per
  · simp only [traceD,fullFusion,hp,Bool.false_eq_true,ite_false,Ends.fused,Ends.u_zero,
      Inversion.Reorder.transfer,Fintype.sum_prod_type,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ho : c.omega = 1 := by simp [omega,hp]
    have hd : c.degree = c.L*2 := by simp [degree,hp,Nat.mul_comm]
    simp only [opTerm,mobile,c.movingWeight_arc,backward,forward,normPass,c.eta_arc,
      Matrix.smul_mul,Matrix.mul_smul,hl,ho,hd,pow_mul (c.scale (c.arc r)) c.L 2,x,sub_eq_add_neg]
    rw [smul_smul,smul_smul,smul_smul,open_coeff]
    rfl
  simp only [traceD,fullFusion,hp,ite_true,Twisted.fused,Twisted.T,zero_add,
    Product.ScalarQuotient.tauWeight,Ends.u_zero,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : c.degree = c.L := by simp [degree,hp]
  simp only [perTerm,twistCoeff,forward,normPass,c.eta_arc,hl,c.periodic_cap hp,hd,
    x,sub_eq_add_neg]
  rw [smul_smul,smul_smul,smul_smul,periodic_coeff]
  rfl

theorem M_trace : ∀ᶠ κ in 𝓝 (0:ℂ), c.M κ = c.sectorPart (c.traceD κ) - c.cutC κ := by
  have ht : Tendsto (fun r => -c.arc r) (𝓝 c.t) (𝓝 0) := by simpa using c.arc_tendsto.neg
  have h : ∀ᶠ r in 𝓝 c.t,
      c.M (c.arc r) = c.sectorPart (c.traceD (c.arc r)) - c.cutC (c.arc r) := by
    filter_upwards [c.arc_tendsto.eventually c.leading_factor,ht.eventually c.x_ne]
      with r hl hv
    rw [c.traceD_arc r hl,sectorPart_smul,c.compress_fusion r hv,M,D,cutC,smul_sub]
    rfl
  have hh (i j : c.Site) : ∀ᶠ κ in 𝓝 (0:ℂ),
      c.M κ i j = c.traceD κ (c.wordAt i) (c.wordAt j) - c.cutC κ i j := by
    apply c.identity (c.a_M i j) ((c.a_traceD _ _).sub (c.a_cutC i j))
    exact h.mono fun r hr => congrArg (fun A => A i j) hr
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with κ hk
  exact Matrix.ext hk

#print axioms XXZ.StringsIX.Resonance.Model.physical_frame
#print axioms XXZ.StringsIX.Resonance.Model.compress_fusion
#print axioms XXZ.StringsIX.Resonance.Model.cutC_arc
#print axioms XXZ.StringsIX.Resonance.Model.traceD_arc
#print axioms XXZ.StringsIX.Resonance.Model.M_trace
end XXZ.StringsIX.Resonance.Model
end
