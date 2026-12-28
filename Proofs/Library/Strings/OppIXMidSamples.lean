import StringsIX.OppIXGeneralSplit
import StringsIX.OpSegBaxter
import StringsIX.SelectSamples
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! For an actual selected eigenline, the real Q polynomial is nonzero
as a function. For each finite grid the quotient formula for a fused
eigenvalue therefore holds in a punctured neighbourhood. We use
AnalyticAt.eventually_eq_zero_or_eventually_ne_zero from mathlib4,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache 2.0). -/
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

def vertex (per : Bool) (t b g : ℝ) (f : Values L N) (a : Coeff L N) (i : Sector L N)
    (v : ℂ) (j : ℕ) : ℂ :=
  (Twisted.grid t).sample (Selection.polynomial per L N t b g f a i) v j

def edgeAt (per : Bool) (L : ℕ) (t b g : ℝ) (v : ℂ) (j : ℕ) : ℂ :=
  if per then Twisted.edge t b L v j else (Ends.mk t b g).edge L v j

def signAt (per : Bool) (n : ℕ) (σ : ℂ) : ℂ := if per then σ^n else 1

theorem signAt_nonzero (h : HalfPeriod δ σ) (per : Bool) (n : ℕ) :
    signAt per n σ ≠ 0 := by
  cases per
  · exact one_ne_zero
  exact pow_ne_zero _ h.nonzero

theorem sign_norm (h : HalfPeriod δ σ) : ‖σ‖ = 1 := by
  have hp := congrArg (fun z : ℂ => ‖z‖) h.sq
  rw [norm_pow,norm_one] at hp
  nlinarith only [hp,norm_nonneg σ]

theorem signAt_norm (h : HalfPeriod δ σ) (per : Bool) (n : ℕ) :
    ‖signAt per n σ‖ = 1 := by
  cases per <;> simp [signAt,norm_pow,sign_norm h]

theorem polynomial_translate (h : HalfPeriod δ σ) (per : Bool) (t b g : ℝ)
    (f : Values L N) (a : Coeff L N) (i : Sector L N) (w : ℂ) :
    Selection.polynomial per L N t b g f a i (w+2*δ) =
      signAt per N σ * Selection.polynomial per L N t b g f a i w := by
  have hw : (w+2*δ)/2 = w/2+δ := by ring
  cases per
  · simp only [Selection.polynomial,Selection.equation,Q.Equation.eval,Q.openEnds,
      Bool.false_eq_true,ite_false,signAt,dotProduct,hw,h.sh,mul_pow,h.sq,one_mul]
  simp only [Selection.polynomial,Selection.equation,Q.Equation.eval,Q.periodic,
    ite_true,signAt,dotProduct,hw,h.sh,h.ch,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hs : σ^N = σ^j.val * σ^(N-j.val) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
  rw [hs,mul_pow,mul_pow]
  ring

theorem vertex_translate (h : HalfPeriod δ σ) (per : Bool) (t b g : ℝ)
    (f : Values L N) (a : Coeff L N) (i : Sector L N) (v : ℂ) (j : ℕ) :
    vertex per t b g f a i (v+δ) j = signAt per N σ * vertex per t b g f a i v j := by
  let e := Twisted.grid t
  have hh : 2*e.u (v+δ) j - e.η = (2*e.u v j - e.η) + 2*δ := by unfold Ends.u; ring
  rw [vertex,vertex,Ends.sample,Ends.sample,hh,polynomial_translate h]

theorem polynomial_analytic (per : Bool) (t b g : ℝ) (f : Values L N) (a : Coeff L N)
    (i : Sector L N) (z : ℂ) : AnalyticAt ℂ (Selection.polynomial per L N t b g f a i) z := by
  cases per
  · change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1), (sinh (w/2)^2)^j.val * a i j) z
    exact Finset.analyticAt_fun_sum _ fun j _ => by fun_prop
  change AnalyticAt ℂ (fun w => ∑ j : Fin (N+1), sinh (w/2)^j.val * cosh (w/2)^(N-j.val) * a i j) z
  exact Finset.analyticAt_fun_sum _ fun j _ => by fun_prop

theorem vertex_regular (hf : Fixed per L N t b g V f a) (i : Sector L N) (D : ℕ) (u : ℂ) :
    ∀ᶠ v in 𝓝[≠] u, ∀ j ≤ D, vertex per t b g f a i v j ≠ 0 := by
  let e := Twisted.grid t
  have ha := polynomial_analytic per t b g f a i
  have hd := e.dense_samples D ha (hf i).2.1
  have hh (j : Fin (D+1)) : ∀ᶠ v in 𝓝[≠] u, vertex per t b g f a i v j ≠ 0 := by
    have hj : AnalyticAt ℂ (fun v => vertex per t b g f a i v j) u :=
      (ha _).comp (show AnalyticAt ℂ (fun v => 2*e.u v j-e.η) u by unfold Ends.u; fun_prop)
    apply hj.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    obtain ⟨w,hw,he'⟩ := hd.inter_nhds_nonempty he
    exact hw j (by omega) he'
  exact (eventually_all.mpr hh).mono fun v hv j hj => hv ⟨j,by omega⟩

theorem factor_sum (hf : Fixed per L N t b g V f a) (i : Sector L N) (hu : u.re ≠ 0)
    (hq : ∀ j ≤ D+1, vertex per t b g f a i u j ≠ 0) (M k : ℕ) (hk : k+(M+1) ≤ D+1) :
    factor per M L t b g (f i) k u =
      Inversion.F (vertex per t b g f a i u) (edgeAt per L t b g u) k (k+(M+1)) := by
  cases per
  · exact (Ends.mk t b g).spec_eq (D:=D) hu (hf i).2.2.1 hq k (M+1) hk
  exact Twisted.spec_eq (α:=t) (φ:=b) (K:=D) hu (hf i).2.2.1 hq k (M+1) hk

#print axioms XXZ.StringsIX.Resonance.Opp.General.signAt_nonzero
#print axioms XXZ.StringsIX.Resonance.Opp.General.signAt_norm
#print axioms XXZ.StringsIX.Resonance.Opp.General.polynomial_translate
#print axioms XXZ.StringsIX.Resonance.Opp.General.vertex_translate
#print axioms XXZ.StringsIX.Resonance.Opp.General.polynomial_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.General.vertex_regular
#print axioms XXZ.StringsIX.Resonance.Opp.General.factor_sum
end XXZ.StringsIX.Resonance.Opp.General
end
