import AnnalsGibbs.OpBasisRegular
import AnnalsGibbs.OpEqAnalytic
import XXZ.PhaseFourSiteStripFinite

/-! A point in the complex parameter space of the open chain.
Both independent boundary ratios equal 1 at this point only.
All site parameters are positive, including the first site. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ} {l : List (Fin L)}

abbrev Parameters (L : ℕ) := ℂ × (Fin L → ℂ) × ℂ × ℂ

def initial (L : ℕ) : Parameters L := (0, fun i => (i.val : ℂ) + 1, 1, 1)

def family (l : List (Fin L)) : Chain (Parameters L) L :=
  ⟨Prod.fst, fun p => p.2.1, l, true, fun z => b z.1.2.2.2 z.2⟩

theorem shifts (p : Parameters L) (j : Fin L) :
    AnalyticAt ℂ (fun z : Parameters L => z.2.1 j) p :=
  (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin L => ℂ) j).analyticAt _ |>.comp
    (analyticAt_fst.comp analyticAt_snd)

theorem ratio_plus (p : Parameters L) :
    AnalyticAt ℂ (fun z : Parameters L => z.2.2.1) p :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)

theorem ratio_minus (p : Parameters L) :
    AnalyticAt ℂ (fun z : Parameters L => z.2.2.2) p :=
  analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)

theorem site_sum (i j : Fin L) : sinh ((initial L).2.1 i + (initial L).2.1 j) ≠ 0 := by
  apply Step61.Site.Fusion.sinh_off
  simp only [initial,add_re,natCast_re,one_re]
  positivity

theorem boundary_one (w : ℂ) : b 1 w ≠ 0 := by
  simpa only [b,one_mul,cosh_add_sinh] using (show exp w ≠ 0 from exp_ne_zero w)

theorem parameters (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    (family l).Conditions (initial L) := by
  refine ⟨hall,hl,rfl,analyticAt_fst,?_,shifts _,?_,fun _ => site_sum,
    fun i => ⟨?_,boundary_one _⟩,fun i => ⟨?_,boundary_one _⟩⟩
  · have hc : Tendsto (fun z : ℂ => (z,(initial L).2)) (𝓝[≠] 0) (𝓝 (initial L)) :=
      (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
    intro h
    obtain ⟨z,hz,he⟩ := ((avoid 0).and (hc.eventually h)).exists
    exact he (by simpa only [family,zero_add] using hz)
  · intro i j hij
    apply Step61.Site.Fusion.sinh_off
    simp only [family,initial,sub_re,natCast_re,add_sub_add_right_eq_sub]
    exact sub_ne_zero.mpr (by exact_mod_cast (show i.val ≠ j.val from fun e => hij (Fin.ext e.symm)))
  · exact (analytic_boundary_weight ((ratio_minus (initial L)).comp
      (f := fun z : Parameters L × ℂ => z.1)
      (x := (initial L, (initial L).2.1 i)) analyticAt_fst) analyticAt_snd).continuousAt
  · exact (analytic_boundary_weight ((ratio_minus (initial L)).comp
      (f := fun z : Parameters L × ℂ => z.1)
      (x := (initial L, -(initial L).2.1 i)) analyticAt_fst) analyticAt_snd).continuousAt

theorem boundaries (l : List (Fin L)) :
    Chain.Boundary (family l) (initial L)
      (fun z => ends z.1.2.2.1 z.1.2.2.2 z.2)
      (fun z => ends z.1.2.2.1 z.1.2.2.2 (-z.2)) := by
  have ha (i : Fin L) (f : Parameters L × ℂ → ℂ)
      (hf : AnalyticAt ℂ f (initial L, (initial L).2.1 i)) :
      AnalyticAt ℂ (fun z => ends z.1.2.2.1 z.1.2.2.2 (f z)) (initial L, (initial L).2.1 i) :=
    (analytic_boundary_weight ((ratio_plus _).comp analyticAt_fst) hf).mul
      (analytic_boundary_weight ((ratio_minus _).comp analyticAt_fst) hf)
  refine ⟨fun i => ha i _ analyticAt_snd,fun i => ha i _ analyticAt_snd.neg,
    fun _ => mul_ne_zero (boundary_one _) (boundary_one _),
    fun _ => mul_ne_zero (boundary_one _) (boundary_one _),?_⟩
  intro i
  let w := (initial L).2.1 i
  change ends 1 1 w ≠ ends 1 1 (-w)
  rw [← sub_ne_zero]
  have hd : ends 1 1 w - ends 1 1 (-w) = 2 * sinh (w+w) := by
    simp only [ends,b,cosh_neg,sinh_neg,sinh_add]
    ring
  rw [hd]
  exact mul_ne_zero two_ne_zero (site_sum i i)

#print axioms shifts
#print axioms ratio_plus
#print axioms ratio_minus
#print axioms site_sum
#print axioms parameters
#print axioms boundaries
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
