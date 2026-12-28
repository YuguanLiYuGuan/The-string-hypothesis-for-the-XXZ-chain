import ProofAttainAngle
import ProofSelectedBoundary

/-! Existence of an approximable prescribed basis at every reduced
rational angle, including resonant boundary parameters. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion
open scoped Real
variable {p s : ℕ}

theorem angle_regular (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : I * (t:ℂ) = StringsIX.Terminal.angle p s)
    (hn : sinh (I*t) ≠ 0) (hr : Selection.Nonresonant per L p s t b d) :
    ∃ V : Frame L M, ∃ f q, Selection.AtAngle per L M t b d V f q ∧
      Achieved per t b d V q := by
  have hh : Continuous (fun x : ℝ => sinh (I*x)) := by fun_prop
  obtain ⟨x,hx,hxt⟩ := Selection.sequence_of_eventually
    (P:=fun u => sinh (I*u) ≠ 0) ((hh.continuousAt.eventually_ne hn).filter_mono
      (nhdsWithin_le_nhds (s:={t}ᶜ)))
  have hx' : Tendsto x atTop (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
    ⟨hxt,Eventually.of_forall fun n => (hx n).2⟩
  choose F w c hf ha using fun n => at_one per hM (hx n).1 b d
  have hc (n i) : c n i ≠ 0 := by
    intro h
    apply (hf n i).2.1
    funext u
    simp [Q.Equation.eval,h]
  have ha' (n : ℕ) : Achieved per (x n) b d (F n) (fun i => normalize (c n i)) :=
    PaperAttain.rescale (ha n) (fun i => (‖c n i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc n i))))
  obtain ⟨σ,V,q,hm,hv,hq⟩ :=
    RegularLimit.compact (fun n i => F n i) c (fun n => (F n).orthonormal) hc
  have hg : Achieved per t b d V q :=
    PaperAttain.limit (T:=x ∘ σ) (B:=fun _ => b) (D:=fun _ => d)
      (F:=F ∘ σ) (Q:=fun n i => normalize (c (σ n) i))
      (fun n => ha' (σ n)) (hxt.comp hm.tendsto_atTop) tendsto_const_nhds
      tendsto_const_nhds hv (fun i => (hq i).1)
  exact ⟨V,pass_angle (F:=F ∘ σ) (w:=w ∘ σ) (c:=c ∘ σ)
    hM hs hp ht hn hr (hx'.comp hm.tendsto_atTop) hv hq (fun n => hf (σ n)) hg⟩

theorem rational_regular (per : Bool) (hL : 0 < L) (hM : M ≤ L)
    (hs : 1 < s) (hp : p.Coprime s) (ht : (s:ℝ) * t = p * π)
    (hn : sinh (I*t) ≠ 0) (b d : ℝ) :
    ∃ S : Selection.Selected per L M p s t b d, Achieved per t b d S.B S.q :=
  selected_attain hn hL (by omega : 0 < s) b
    (fun _ hr => angle_regular hM hs hp (angle_from_real hs ht) hn hr)

#print axioms angle_regular
#print axioms rational_regular
end XXZ.Annals55.BetheFrame
end
