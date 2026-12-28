import AnnalsGibbs.TerminalRows

/-! Project the intertwining identity onto an endpoint and divide by
[M+2] away from its zeros. As in Paper117B.Periodic.fusion, vary η
along the real axis and take a limit with G fixed. Use mathlib4 v4.36.0
(Apache 2.0), tendsto_nhds_unique_of_eventuallyEq from
Topology/Separation/Hausdorff.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Finset Complex Filter
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic
set_option maxHeartbeats 950000

variable {M : ℕ} {η v : ℂ}

def projected (η v : ℂ) (G : Before (M+1)) (e a b : Bool) (i : Fin (M+1)) :=
  ∑ c : Bool, ∑ k : Fin (M+1), L M η (v+η) (i,a) (k,c) * term η v G e c b k

theorem read_regular (hp : p η (M+2) ≠ 0) (hs : S η v (M+1) ≠ 0)
    (G : Before (M+1)) (e a b : Bool) (i : Fin (M+1)) :
    read e (coupled (M+1) (M+1) η v G a b) i = projected η v G e a b i := by
  apply mul_left_cancel₀ hp
  rw [← projection_edge,projection_coupled M η v G a b hs]
  simp only [coupled,projected,edge_row_projection,Finset.mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_
  exact mul_left_comm _ _ _

variable {α : ℝ → ℂ}

theorem term_continuous (hα : Continuous α) (v : ℂ) (G : Before (M+1))
    (e c b : Bool) (k : Fin (M+1)) :
    Continuous fun t => term (α t) v G e c b k := by
  unfold term
  apply Continuous.add
  · by_cases h : c=b
    · simp only [ite_eq_left h]
      unfold factor S
      split <;> fun_prop
    simp only [ite_eq_right h]
    exact continuous_const
  by_cases h : c=(!e) ∧ b=e
  · simp only [ite_eq_left h,projection,LinearMap.coe_mk,AddHom.coe_mk]
    exact ((p_continuous hα _).mul continuous_const).add ((p_continuous hα _).mul continuous_const)
  simp only [ite_eq_right h]
  exact continuous_const

theorem projected_continuous (hα : Continuous α) (v : ℂ) (G : Before (M+1))
    (e a b : Bool) (i : Fin (M+1)) :
    Continuous fun t => projected (α t) v G e a b i := by
  unfold projected
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun k _ =>
    (L_continuous hα (continuous_const.add hα) (i,a) (k,c)).mul
      (term_continuous hα v G e c b k)

theorem read_continuous (hα : Continuous α) (v : ℂ) (G : Before (M+1))
    (e a b : Bool) (i : Fin (M+1)) :
    Continuous fun t => read e (coupled (M+1) (M+1) (α t) v G a b) i := by
  unfold read coupled
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun k _ =>
    (L_continuous hα (continuous_const.add hα) ((source e i).1,a) (k,c)).mul
      (continuous_finsetSum _ fun l _ =>
        (L_continuous hα continuous_const ((source e i).2,c) (l,b)).mul continuous_const)

/-- The corrected formula has no singular denominators. -/
theorem read_projected (η v : ℂ) (G : Before (M+1)) (e a b : Bool) (i : Fin (M+1)) :
    read e (coupled (M+1) (M+1) η v G a b) i = projected η v G e a b i := by
  let α (t : ℝ) := η+(t:ℂ)
  have hα : Continuous α := by unfold α; fun_prop
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, p (α t) (M+2) ≠ 0 ∧ S (α t) v (M+1) ≠ 0 := by
    filter_upwards [away η.re 1 one_pos,away (v.re+(M+1:ℝ)*η.re) ((M:ℝ)+1) (by positivity)]
      with t ha hb
    constructor
    · apply sinh_off
      simp only [α,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,ofReal_re]
      exact mul_ne_zero (by positivity) (by simpa using ha)
    · apply sinh_off
      simp only [α,add_re,ofReal_re,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,
        Nat.cast_add,Nat.cast_one,one_re,one_im,add_im,add_zero]
      convert hb using 1
      ring
  have ht := tendsto_nhds_unique_of_eventuallyEq
    ((read_continuous hα v G e a b i).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    ((projected_continuous hα v G e a b i).continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (hr.mono fun t ht => read_regular ht.1 ht.2 G e a b i)
  simpa [α] using ht

#print axioms read_regular
#print axioms term_continuous
#print axioms projected_continuous
#print axioms read_continuous
#print axioms read_projected
end XXZ.AnnalsGibbs.Terminal
end
