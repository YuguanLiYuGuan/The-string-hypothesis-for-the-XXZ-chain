import StringsIX.SelectFixed

/-! To exclude an identity in a real boundary parameter, it suffices
to exhibit one complex value at which two entire functions differ.
For a twist the exponential increases in modulus at the point I. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

theorem perturb {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ x, AnalyticAt ℂ f x) (hg : ∀ x, AnalyticAt ℂ g x)
    (hz : f z ≠ g z) (b : ℝ) :
    ∀ᶠ r in 𝓝[≠] b, f (r:ℝ) ≠ g r := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] b) (𝓝[≠] (b:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt.tendsto,?_⟩
    exact eventually_nhdsWithin_iff.mpr (.of_forall fun t h => ofReal_injective.ne h)
  by_contra h
  have hc : ∃ᶠ r in 𝓝[≠] b, f (r:ℝ) = g r := h
  have he : f = g := AnalyticOnNhd.eq_of_frequently_eq
    (fun x _ => hf x) (fun x _ => hg x) (ht.frequently hc)
  exact hz (congrFun he z)

theorem sequence_of_eventually {P : ℝ → Prop} {b : ℝ} (h : ∀ᶠ r in 𝓝[≠] b, P r) :
    ∃ p : ℕ → ℝ, (∀ n, P (p n) ∧ p n ≠ b) ∧ Tendsto p atTop (𝓝 b) := by
  apply (mem_closure_iff_seq_limit (s:={x | P x ∧ x ≠ b})).mp
  rw [mem_closure_iff_frequently]
  exact (h.and self_mem_nhdsWithin).frequently.filter_mono nhdsWithin_le_nhds

theorem perturb_twist {s : ℕ} (hs : 0 < s) (k L : ℕ) (b : ℝ) :
    ∀ᶠ r in 𝓝[≠] b, Q.twist r ^ s ≠ (-1:ℂ) ^ (k*L) := by
  refine perturb (f:=fun z => exp (-I*z) ^ s) (g:=fun _ => (-1:ℂ) ^ (k*L)) (z:=I)
    (fun _ => (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).pow _) (fun _ => analyticAt_const) ?_ b
  intro h
  have he := congrArg norm h
  simp only [neg_mul,I_mul_I,neg_neg,norm_pow,norm_neg,norm_one,one_pow,norm_exp,one_re] at he
  exact (one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) hs.ne').ne' he

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.perturb
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sequence_of_eventually
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.perturb_twist
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
