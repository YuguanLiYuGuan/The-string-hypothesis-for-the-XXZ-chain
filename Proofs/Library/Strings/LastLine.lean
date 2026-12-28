import StringsIX.SpinSelected
import StringsIX.LastSample
import StringsIX.SelectPaths

/-! Construct the perturbation for the individual polynomial of the
selected physical eigenbasis. No perturbation of the root labels. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Complex Filter Selection
open scoped Topology
variable {M L s p : ℕ} {v : ℂ} {per : Bool} {t b d : ℝ}
    {V : Frame L M} {τ : Values L M} {q : Coeff L M}
set_option maxHeartbeats 1100000

def RegularLine (per : Bool) (L : ℕ) (t d : ℝ) (x : Param M) (f : ℂ → ℂ) : Prop :=
    (∀ z, AnalyticAt ℂ f z) ∧
    (equation per L M t x.1 d f).RealSolution x.2 ∧
    ∀ v : ℂ, v.re ≠ 0 → vertex per t x v 0 = 0 → vertex per t x v 1 ≠ 0

theorem line (h : Fixed per L M t b d V τ q) (hs : 1 < s)
    (hp : p.Coprime s) (ht : I * (t:ℂ) = Terminal.angle p s)
    (hn : Nonresonant per L p s t b d) (i : Sector L M) :
    RegularLine per L t d (M:=M) (b,q i) (τ i) := by
  refine ⟨h.analytic i,(h i).2,fun v hv => ?_⟩
  have ha := h.adjacent hs hp ht hn i v hv
  have hu : 2 * (Twisted.grid t).u v 1 - (Twisted.grid t).η = 2*v+I*t := by
    simp only [Twisted.grid,Ends.u,Ends.η,Nat.cast_one]
    ring
  simp only [vertex,Ends.sample,Ends.u_zero,hu]
  intro h0
  cases per <;> exact ha.resolve_left (fun hh => hh h0)

theorem sequences (h : Prescribed per L M p s t b d V τ q)
    (hs : 1 < s) (hp : p.Coprime s) (ht : I * (t:ℂ) = Terminal.angle p s)
    (i : Sector L M) :
    ∃ w : ℕ → Param M, ∃ f : ℕ → ℂ → ℂ, Tendsto w atTop (𝓝 (b,q i)) ∧
      ∀ n, RegularLine per L t d (w n) (f n) := by
  by_cases hn : Nonresonant per L p s t b d
  · exact ⟨fun _ => (b,q i),fun _ => τ i,tendsto_const_nhds,
      fun _ => line (h.1 hn).fixed hs hp ht hn i⟩
  obtain ⟨⟨a,B,f,c,ha,hp',he,_,hc⟩,_⟩ := h.2 hn
  refine ⟨fun n => (a n,normalize (c n i)),fun n => f n i,ha.prodMk_nhds (hc i),fun n => ?_⟩
  have H : Fixed per L M t (a n) d (B n) (f n) (fun j => normalize (c n j)) :=
    fun j => ⟨((he n).fixed j).1,(normalized_solution ((he n).fixed j).2).1⟩
  exact line H hs hp ht (hp' n).1 i

#print axioms line
#print axioms sequences
end XXZ.StringsIX.LastPair
end
