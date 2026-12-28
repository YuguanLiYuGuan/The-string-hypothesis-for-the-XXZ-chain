import XXZ.PhaseFourPoissonKernel
import XXZ.PhaseFourThermal

/-! Finite disk counts, with the localOrder and jointLaw conventions. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial Metric
open scoped Topology
open scoped Classical
namespace XXZ.Step70.Poisson
open Arithmetic

def incSum (x y : ℝ) (s : Multiset ℂ) (t : ℝ) :=
    (s.map fun z => inc x y (z/2) t).sum

lemma bound_sum (s : Multiset ℂ) (hne : ∀ z ∈ s, z.im ≠ 0)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (incSum x y s) arc ∧
    (log 2/2) * (s.map (fun z => if z/2 ∈ ball (x:ℂ) y then (1:ℝ) else 0)).sum
      ≤ mean (incSum x y s) := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    rw [show incSum x y 0 = (fun _ => 0) by ext; simp [incSum]]
    simpa using And.intro (integrable_const (μ:=arc) (0:ℝ)) (mean_const 0).ge
  | cons z s ih =>
    obtain ⟨hf,hb⟩ := ih (fun z hz => hne z (Multiset.mem_cons_of_mem hz))
    have hz : (z/2).im ≠ 0 := by
      simpa using div_ne_zero (hne z (Multiset.mem_cons_self ..)) (by norm_num : (2:ℝ) ≠ 0)
    have hi := (inc_formula hz x y).1
    rw [show incSum x y (z ::ₘ s) = (fun t => inc x y (z/2) t + incSum x y s t) by
        funext t; simp only [incSum,Multiset.map_cons,Multiset.sum_cons],
        Multiset.map_cons,Multiset.sum_cons,mul_add,mean_add hi hf]
    refine ⟨hi.add hf,add_le_add ?_ hb⟩
    simpa only [mem_ball,dist_eq_norm,norm_sub_rev (z/2),mul_ite,mul_zero,mul_one]
      using inc_disk (x:=x) hz hy

def diff (n : ℕ) (x y t : ℝ) := V n (x+y*shift t)-V n x

theorem bound_finite (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (diff (k+2) x y) arc ∧
      (log 2/2) * (jointLaw k : Measure ℂ).real (ball (x:ℂ) y) ≤ mean (diff (k+2) x y) := by
  classical
  let P := xxzPoly (k+2)
  let m := (P.natDegree:ℝ)
  have hd : 0 < P.natDegree := xxzPoly_pos (by omega)
  have hP : P ≠ 0 := fun e => by simp [e] at hd
  obtain ⟨hf,hb⟩ := bound_sum (polyC P).roots (xxzPoly_noReal _) x hy
  have he : diff (k+2) x y = (fun t => m⁻¹ * incSum x y (polyC P).roots t) := by
    funext t
    change potential P (x+y*shift t) - potential P x = _
    rw [potential_eq hP (xxzPoly_noReal _),potential_eq hP (xxzPoly_noReal _),
      rootAvg,rootAvg,←sub_div,←Multiset.sum_map_sub,div_eq_inv_mul]
    rfl
  rw [Near.jointLaw_real k measurableSet_ball,he,mean_smul,div_eq_inv_mul _ ((xxzPoly (k+2)).natDegree:ℝ),mul_left_comm]
  have hm : 0 < m := by unfold m; exact_mod_cast hd
  exact ⟨hf.const_mul _,mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hm.le)⟩

end XXZ.Step70.Poisson

