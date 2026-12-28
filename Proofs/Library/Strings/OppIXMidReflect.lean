import StringsIX.OppIXMidSamples
import StringsIX.GridIXOpen

/-! Conjugating about the centre sends vertex j to D+1-j and edge j
to D-j. A shift by -πi gives a sign in sinh(uⱼ) and no sign in
sinh(2uⱼ). The interchange of the two boundary products is exactly
GridIX.EndReversal, and the twist is handled by GridIX.twisted_edge. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}
open scoped ComplexConjugate
open XXZ.StringsIX.Segment (HalfPeriod)
variable {δ σ : ℂ} {D : ℕ}

theorem mid_grid (hm : conj u = u + D*(I*t) + δ) {j : ℕ} (hj : j ≤ D) :
    conj ((Twisted.grid t).u u j) = (Twisted.grid t).u u (D-j) + δ := by
  simp [Twisted.grid,Ends.u,Ends.η,hm,Nat.cast_sub hj]
  ring

theorem mid_vertex (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (h : HalfPeriod δ σ) (hm : conj u = u + D*(I*t) + δ) {j : ℕ} (hj : j ≤ D+1) :
    conj (vertex per t b g f a i u j) = signAt per N σ * vertex per t b g f a i u (D+1-j) := by
  let e := Twisted.grid t
  have hv : conj (2*e.u u j - e.η) = (2*e.u u (D+1-j) - e.η) + 2*δ := by
    simp [e,Twisted.grid,Ends.u,Ends.η,hm,Nat.cast_sub hj,Q.conjugate_two]
    ring
  rw [vertex,vertex,Ends.sample,Ends.sample,←hf.conjugate,hv,polynomial_translate h]

private theorem edge_times {H W : ℕ → ℂ} (he : GridIX.Edge H D) (hs : ‖σ‖ = 1)
    (hw : ∀ j ≤ D, conj (W j) = σ * W (D-j)) (n : ℕ) :
    GridIX.Edge (fun j => H j * W j ^ n) D := by
  obtain ⟨c,hc,hh⟩ := he
  refine ⟨c*σ^n,by rw [norm_mul,hc,norm_pow,hs,one_pow,one_mul],?_⟩
  intro j hj
  rw [map_mul,hh j hj,map_pow,hw j hj,mul_pow]
  ring

theorem mid_twist (h : HalfPeriod δ σ) (hm : conj u = u + D*(I*t) + δ)
    (b : ℝ) (L : ℕ) : GridIX.Edge (Twisted.edge t b L u) D := by
  have he : GridIX.Edge (fun j => (Q.twist b ^ j)⁻¹) D := by
    simpa only [pow_zero,mul_one] using
      GridIX.twisted_edge (T:=fun _ => 1) (t:=D) b 0 (fun _ _ => map_one _)
  refine edge_times (W:=fun j => sinh ((Twisted.grid t).u u j)) he (sign_norm h) ?_ L
  intro j hj
  rw [←sinh_conj,mid_grid hm hj,h.sh]

theorem boundary_conjugate (e : Ends) (z : ℂ) : conj (e.B z) = e.B (-conj z) := by
  simp only [Ends.B,Q.ends,Q.boundary,Ends.η,map_mul,map_sub,map_div₀,
    ←cosh_conj,←sinh_conj,conj_ofReal,Q.conjugate_two,conj_I,neg_mul,
    sinh_neg,cosh_neg,div_neg,mul_neg,neg_div]

theorem mid_open (hu : u.re ≠ 0) (h : HalfPeriod δ σ)
    (hm : conj u = u + D*(I*t) + δ) (b g : ℝ) (L : ℕ) :
    GridIX.Edge ((Ends.mk t b g).edge L u) D := by
  let e := Ends.mk t b g
  let w := e.u u
  have hw (j : ℕ) (hj : j ≤ D) : conj (w j) = w (D-j) + δ := mid_grid hm hj
  have hr : GridIX.EndReversal (fun j => e.B (w j)) (fun j => e.B (-w j)) D := by
    refine ⟨fun j _ => e.reflected_ne hu j,?_⟩
    intro j hj
    rw [boundary_conjugate,hw j hj,neg_add,h.neg.boundary]
  have hc (j : ℕ) (hj : j ≤ D) : conj (sinh (2*w j)) = 1 * sinh (2*w (D-j)) := by
    rw [←sinh_conj,map_mul,Q.conjugate_two,hw j hj,
      show 2*(w (D-j)+δ) = 2*w (D-j)+δ+δ by ring,h.sh,h.sh,←mul_assoc,←pow_two,h.sq]
  have he : GridIX.Edge (e.coeff u) D := by
    have h₀ := hr.edge (C:=fun j => sinh (2*w j)) (D:=fun _ => 1) (δ:=1) 0 norm_one
      (one_pow _) hc (fun _ _ => by simp)
    simpa only [GridIX.Edge,GridIX.withEnds,GridIX.prefixRatio,Ends.coeff,Ends.r,w,one_pow,mul_one] using h₀
  refine edge_times (W:=fun j => sinh (w j)) he (sign_norm h) ?_ (2*L)
  intro j hj
  rw [←sinh_conj,hw j hj,h.sh]

theorem mid_reflection (hf : Fixed per L N t b g V f a) (i : Sector L N)
    (hu : u.re ≠ 0) (h : HalfPeriod δ σ) (hm : conj u = u + D*(I*t) + δ) :
    GridIX.Reflection (vertex per t b g f a i u) (edgeAt per L t b g u) D := by
  refine ⟨⟨signAt per N σ,signAt_nonzero h per N,fun j hj => mid_vertex hf i h hm hj⟩,?_⟩
  cases per
  · exact mid_open hu h hm b g L
  exact mid_twist h hm b L

#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_grid
#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_vertex
#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_twist
#print axioms XXZ.StringsIX.Resonance.Opp.General.boundary_conjugate
#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_open
#print axioms XXZ.StringsIX.Resonance.Opp.General.mid_reflection
end XXZ.StringsIX.Resonance.Opp.General
end
