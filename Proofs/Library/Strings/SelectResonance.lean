import StringsIX.SelectField
import StringsIX.SelectChoice

/-! For a reduced angle t = kπ/s use the multiplier in the manuscript.
The construction below works for each positive s, before imposing
rationality or coprimality. The first real field in the open-chain
coordinates acts on site one. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

variable {L M k s : ℕ} {t b d : ℝ} {per : Bool}
  {V : Frame L M} {f : Values L M} {q : Coeff L M}

def Nonresonant (per : Bool) (L k s : ℕ) (t b d : ℝ) : Prop :=
  if per then (-1:ℂ)^(k*L) / Q.twist b ^ s ≠ 1
  else ∃ v : ℂ, v.re ≠ 0 ∧ (Ends.mk t b d).r v s ≠ 1

theorem near_nonresonant (hn : sinh (I*t) ≠ 0) (hs : 0 < s)
    (per : Bool) (L k : ℕ) (b d : ℝ) :
    ∀ᶠ r in 𝓝[≠] b, Nonresonant per L k s t r d := by
  cases per
  · have hv : (1:ℂ).re ≠ 0 := by simp
    filter_upwards [perturb_field hn hv hs b d] with r hr
    exact ⟨1,hv,hr⟩
  · filter_upwards [perturb_twist hs k L b] with r hr
    have hz : Q.twist r ^ s ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    exact fun he => hr (by simpa using ((div_eq_iff hz).mp he).symm)

def Prescribed (per : Bool) (L M k s : ℕ) (t b d : ℝ) (V : Frame L M)
    (f : Values L M) (q : Coeff L M) : Prop :=
  (Nonresonant per L k s t b d → AtAngle per L M t b d V f q) ∧
  (¬ Nonresonant per L k s t b d →
    BoundaryLimit per L M t b d (fun r => Nonresonant per L k s t r d ∧ r ≠ b) V q ∧
    f = valueAt per t b d V)

theorem Prescribed.fixed (h : Prescribed per L M k s t b d V f q) (hn : sinh (I*t) ≠ 0) :
    Fixed per L M t b d V f q := by
  by_cases h0 : Nonresonant per L k s t b d
  · exact (h.1 h0).fixed
  obtain ⟨hh,rfl⟩ := h.2 h0
  exact hh.fixed hn

theorem prescribe (hr : Rellich (Sector L M)) (hn : sinh (I*t) ≠ 0)
    (hs : 0 < s) (per : Bool) (k : ℕ) (b d : ℝ) :
    ∃ V f q, Prescribed per L M k s t b d V f q := by
  by_cases h0 : Nonresonant per L k s t b d
  · obtain ⟨V,f,q,h⟩ := select_angle hr hn per b d
    exact ⟨V,f,q,fun _ => h,fun h' => (h' h0).elim⟩
  obtain ⟨p,hp,h⟩ := sequence_of_eventually (near_nonresonant hn hs per L k b d)
  obtain ⟨V,q,hV,_⟩ := select_limit hr hn per d (P:=fun r => Nonresonant per L k s t r d ∧ r ≠ b) h hp
  exact ⟨V,_,q,fun h' => (h0 h').elim,fun _ => ⟨hV,rfl⟩⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.near_nonresonant
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Prescribed.fixed
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.prescribe
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
