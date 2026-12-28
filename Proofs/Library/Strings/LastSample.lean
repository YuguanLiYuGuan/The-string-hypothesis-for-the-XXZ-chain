import StringsIX.LastStable
import StringsIX.SelectSamples
import StringsIX.WronskianBound

/-! Samples numbered 0,…,s+1, with either boundary condition. The origin
v can be any complex spectral parameter, including a fixed shift. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Set Complex Finset Filter
open scoped Topology
variable {M s : ℕ} {v : ℂ}
set_option maxHeartbeats 1400000

abbrev Param (M : ℕ) := ℝ × (Fin (M+1) → ℂ)

def vertex (per : Bool) (t : ℝ) (x : Param M) (v : ℂ) :=
  (Twisted.grid t).sample (if per then Wronskian.per x.2 else Wronskian.ends x.2) v

def weight (per : Bool) (L : ℕ) (t d b : ℝ) (v : ℂ) :=
  if per then Twisted.edge t b L v else (Ends.mk t b d).edge L v

def scalar (per : Bool) (L : ℕ) (t d : ℝ) (s : ℕ) (x : Param M) (v : ℂ) :=
  F (vertex per t x v) (weight per L t d x.1 v) 0 s

theorem vertex_cont (per : Bool) (t : ℝ) (j : ℕ) :
    Continuous (fun z : Param M × ℂ => vertex per t z.1 z.2 j) := by
  cases per <;> simp only [vertex,Ends.sample,Ends.u,ite_true,Bool.false_eq_true,
    ite_false,Wronskian.per,Wronskian.ends] <;> fun_prop

theorem vertex_holo (per : Bool) (t : ℝ) (x : Param M) (j : ℕ) (v : ℂ) :
    AnalyticAt ℂ (fun z => vertex per t x z j) v := by
  cases per <;> simp only [vertex,Ends.sample,Ends.u,ite_true,Bool.false_eq_true,
    ite_false,Wronskian.per,Wronskian.ends] <;> fun_prop

theorem period (per : Bool) (t : ℝ) (x : Param M) {p : ℕ} (ht : (s:ℝ)*t=p*Real.pi) :
    ∃ ω : ℂ, ∀ v, vertex per t x v s = ω * vertex per t x v 0 := by
  cases per
  · refine ⟨1,fun v => ?_⟩
    rw [one_mul]
    have e := (Twisted.grid t).sample_period (D:=s) (q:=p) ht v 0 0 0 x.2
    simp only [Nat.zero_add] at e
    exact e
  · exact ⟨(-1:ℂ)^(p*M),fun v => by
      have e := Twisted.sample_period ht v 0 x.1 0 0 x.2
      simp only [Nat.zero_add] at e
      exact e⟩

theorem weight_analytic (per : Bool) (L : ℕ) (t d b : ℝ) (hv : v.re ≠ 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => weight per L t d b z j) v := by
  cases per
  · exact (Ends.mk t b d).edge_analytic hv L j
  · exact Twisted.edge_analytic _ _ _ _ _

theorem weight_ne (per : Bool) (L : ℕ) (t d b : ℝ) (hv : v.re ≠ 0) (j : ℕ) :
    weight per L t d b v j ≠ 0 := by
  cases per
  · exact (Ends.mk t b d).edge_ne hv L j
  · exact Twisted.edge_ne _ _ hv L j

#print axioms vertex_cont
#print axioms vertex_holo
#print axioms period
#print axioms weight_ne
end XXZ.StringsIX.LastPair
end
