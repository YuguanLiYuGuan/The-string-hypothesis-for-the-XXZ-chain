import StringsIX.HighestIXSimple
import StringsIX.HighestIXAnalytic

/-! Existence of the analytic eigenline required at the start of
the auxiliary highest weight variation, including n=0 and s=2. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)

structure Branch (z : ℝ) (n : ℕ) where
  line : Param n → Vec c n
  initial : line 0 = ref c n
  regular : AnalyticAt ℂ line 0
  selected : ∀ᶠ p in 𝓝 0, LocalLine.Simple (joint c z) (distinguished c n) p (line p)

theorem branch_exists (z : ℝ) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) (n : ℕ) :
    Nonempty (Branch c z n) := by
  have he : joint c z 0 (ref c n) =
      joint c z 0 (ref c n) (distinguished c n) • ref c n := by
    rw [eigenvalue,eigenvector]
  have hn : joint c z 0 (ref c n) (distinguished c n) ≠ 0 := by
    rw [eigenvalue]; exact lambda_ne c z
  obtain ⟨w,hi,ha,hs⟩ := Expansion.germ (affine c z n) (analytic c z (ref c n))
    he hn (normalized c n) (simple c z hp hw n)
  exact ⟨⟨w,hi,ha,hs⟩⟩

variable {c} {z : ℝ}
def Branch.value (v : Branch c z n) (p : Param n) :=
  joint c z p (v.line p) (distinguished c n)

theorem Branch.value_zero (v : Branch c z n) :
    v.value 0 = ↑(2*Real.cosh (z/2)) := by
  rw [value,v.initial,eigenvalue,c.extraEntry_top]

theorem Branch.value_analytic (v : Branch c z n) :
    AnalyticAt ℂ v.value 0 := by
  have ha : AnalyticAt ℂ (fun p : Param n × Vec c n => joint c z p.1 p.2)
      (0,v.line 0) := v.initial.symm ▸ analytic c z (ref c n)
  exact (analyticAt_pi_iff.mp (ha.comp (x:=(0:Param n)) (f:=fun p => (p,v.line p))
    (analyticAt_id.prod v.regular))) (distinguished c n)

#print axioms branch_exists
#print axioms Branch.value_zero
#print axioms Branch.value_analytic
end XXZ.StringsIX.Highest
end
