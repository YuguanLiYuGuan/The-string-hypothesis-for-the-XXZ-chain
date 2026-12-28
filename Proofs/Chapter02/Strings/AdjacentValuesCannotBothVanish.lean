import StringsIX.SpinZeros
import StringsIX.SelectSamples
import StringsIX.SelectResonance

/-! The exclusion is for every vector of the selected basis, without
requiring that the energy, or the transfer eigenvalue, have multiplicity one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp Finset
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy StringsIX
open scoped Topology ComplexConjugate
variable {per : Bool} {L M p s : ℕ} {t b d : ℝ}
    {V : Frame L M} {τ : Values L M} {q : Coeff L M}
set_option maxHeartbeats 1100000

theorem Nonresonant.ends (h : Nonresonant false L p s t b d)
    (ht : I * (t:ℂ) = Terminal.angle p s) :
    ∃ v, Wronskian.orbit (Wronskian.B (Terminal.angle p s) b d) (Terminal.angle p s) s v ≠
      Wronskian.orbit (fun u => Wronskian.B (Terminal.angle p s) b d (-u)) (Terminal.angle p s) s v := by
  obtain ⟨v,hv,he⟩ := h
  let e := Ends.mk t b d
  refine ⟨v,fun hh => he ?_⟩
  rw [← ht] at hh
  change e.r v s = 1
  rw [Ends.r,prod_div_distrib]
  change ∏ i ∈ range s, e.B (e.u v i) = ∏ i ∈ range s, e.B (-(e.u v i)) at hh
  rw [hh]
  apply div_self
  exact prod_ne_zero_iff.mpr fun i _ => e.B_ne (by simp [e.u_re,hv])

theorem Fixed.adjacent (h : Fixed per L M t b d V τ q)
    (hs : 1 < s) (hp : p.Coprime s) (ht : I * (t:ℂ) = Terminal.angle p s)
    (hn : Nonresonant per L p s t b d) (i : Sector L M) (u : ℂ) (hu : u.re ≠ 0) :
    polynomial per L M t b d τ q i (2*u-I*t) ≠ 0 ∨
    polynomial per L M t b d τ q i (2*u+I*t) ≠ 0 := by
  have hw : (V i).ofLp ≠ 0 := by
    intro he
    exact V.orthonormal.ne_zero i (WithLp.ofLp_injective 2 he)
  cases per
  · exact Wronskian.open_adjacent (List.nodup_finRange L) (fun j => by simp)
      hs hp ht (hn.ends ht) hw ((h i).1) (τ:=τ i) (q:=q i) ((h i).2) u hu
  have hk : Q.twist b ^ s ≠ (-1:ℂ)^(p*L) := by
    intro he
    apply hn
    rw [← he]
    exact div_self (pow_ne_zero _ (exp_ne_zero _))
  exact Wronskian.periodic_adjacent (l:=chain L)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (fun j => by simp [chain])
    hs hp ht hk hw ((h i).1) (τ:=τ i) (q:=q i) ((h i).2) u hu

#print axioms Nonresonant.ends
#print axioms Fixed.adjacent
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
