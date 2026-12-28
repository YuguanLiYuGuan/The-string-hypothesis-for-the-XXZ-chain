import AnnalsGibbs.TerminalPhase

/-! Relate the kernel of the matrix projection to Endpoints.Relations.
At a root of unity a pair of endpoint vectors has a lift in that kernel.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Complex
open scoped Real
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Product.ScalarQuotient
set_option maxHeartbeats 850000

variable {M q : ℕ} {α : ℝ} {G : Before (M+1)}

theorem p_reflect (ha : (M+2:ℝ)*α = q*π) {k : ℕ} (hk : k ≤ M+2) :
    p (anisotropy α) (M+2-k) = -((-1:ℂ)^q) * p (anisotropy α) k := by
  have h : ((M+2:ℕ):ℝ)*α = q*π := by push_cast; exact ha
  rw [p_value,p_value,Nat.cast_sub hk,sub_mul,h,Real.sin_sub,
    Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
  push_cast
  ring

theorem projection_middle (ha : (M+2:ℝ)*α = q*π) (G : Before (M+1))
    (i j : Fin (M+1)) :
    projection (M+1) (anisotropy α) G (i,j.succ.castSucc) =
      p (anisotropy α) (j.val+1) * (G (i.succ,j.castSucc) - (-1:ℂ)^q * G (i.castSucc,j.succ)) := by
  simp only [projection,LinearMap.coe_mk,AddHom.coe_mk,Fin.val_castSucc,Fin.val_succ,
    Nat.add_sub_cancel]
  rw [coeff_of_le _ (by omega) (by omega),coeff_of_le _ (by omega) (by omega),
    p_reflect ha (by omega)]
  change _ * G (i.castSucc,j.succ) + _ * G (i.succ,j.castSucc) = _
  ring

theorem projection_of_relations (ha : (M+2:ℝ)*α = q*π)
    (h : Endpoints.Relations ((-1:ℂ)^q) (fun i j => G (i,j))) :
    projection (M+1) (anisotropy α) G = 0 := by
  funext z
  obtain ⟨i,j⟩ := z
  induction j using Fin.lastCases with
  | last =>
    change projection (M+1) (anisotropy α) G (i,edge (M+2) true) = 0
    rw [projection_edge,p_root ha,zero_mul]
  | cast j =>
    induction j using Fin.cases with
    | zero =>
      change projection (M+1) (anisotropy α) G (i,edge (M+2) false) = 0
      rw [projection_edge,p_root ha,zero_mul]
    | succ j =>
      rw [projection_middle ha,Pi.zero_apply]
      exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (h i j))

theorem relations_of_projection (ha : (M+2:ℝ)*α = q*π)
    (hp : Interior (M+1) (anisotropy α)) (h : projection (M+1) (anisotropy α) G = 0) :
    Endpoints.Relations ((-1:ℂ)^q) (fun i j => G (i,j)) := by
  intro i j
  have he := congrFun h (i,j.succ.castSucc)
  rw [projection_middle ha,Pi.zero_apply] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hp _ (by omega) (by omega)))

theorem kernel_onto (ha : (M+2:ℝ)*α = q*π) (A B : Fin (M+1) → ℂ) :
    ∃ G : Before (M+1), projection (M+1) (anisotropy α) G = 0 ∧
      (read false G,read true G) = (A,B) := by
  obtain ⟨V,hV,hJ⟩ := Endpoints.onto (show (-1:ℂ)^q ≠ 0 by simp) A B
  refine ⟨fun z => V z.1 z.2,projection_of_relations ha hV,hJ⟩

theorem kernel_line (ha : (M+2:ℝ)*α = q*π) (hp : Interior (M+1) (anisotropy α))
    (h : projection (M+1) (anisotropy α) G = 0) :
    (read false G,read true G) = 0 ↔
      ∃ c : ℂ, (fun i j => G (i,j)) = c • Endpoints.middle (M+1) ((-1:ℂ)^q) :=
  Endpoints.lost_line (by simp) (relations_of_projection ha hp h)

#print axioms p_reflect
#print axioms projection_middle
#print axioms projection_of_relations
#print axioms relations_of_projection
#print axioms kernel_onto
#print axioms kernel_line
end XXZ.AnnalsGibbs.Terminal
end
