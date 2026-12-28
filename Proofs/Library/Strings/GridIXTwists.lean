import StringsIX.GridIXReflect
import StringsIX.ProbIXPhysical

/-! Verify the vertex reflection for the joint Baxter solutions and the
edge reflection for each Hermitian twist at the midline. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Q.Generic
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped ComplexConjugate


def Edge (h : ℕ → ℂ) (t : ℕ) := ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ i ≤ t, conj (h i) = v * h (t-i)

variable {m : ℕ → ℕ} {D : Equations m} {q : ∀ n, Coeff n (m n)}
    {n M j k : ℕ} {x : ℝ} {i : Sector n (m n)}

theorem sample_reflection (h : (D n i).RealSolution (q n i)) (t : ℝ)
    {a : ℕ → ℂ} (ha : Edge a (M+2)) :
    Reflection (values t D q n i M x) a (M+2) := by
  refine ⟨⟨1,one_ne_zero,?_⟩,ha⟩
  intro j hj
  let k := M+2+1-j
  have he : j+k = M+3 := by unfold k; omega
  have hc : (j:ℂ)+k = (M:ℂ)+3 := by exact_mod_cast he
  change conj (values t D q n i M x j) = 1 * values t D q n i M x k
  rw [one_mul,values_eq,values_eq,← h.2.2]
  apply congrArg ((D n i).eval (q n i))
  simp [Q.conjugate_two,show conj (3:ℂ) = 3 by exact map_ofNat _ _]
  linear_combination -2*I*(t:ℂ)*hc

theorem twist_conj (φ : ℝ) : conj (Q.twist φ) = (Q.twist φ)⁻¹ := by
  rw [Q.twist,← Complex.exp_neg,← Complex.exp_conj]
  simp

theorem twisted_edge {T : ℕ → ℂ} {t : ℕ} (φ : ℝ) (L : ℕ)
    (ht : ∀ j ≤ t, conj (T j) = T (t-j)) :
    Edge (fun j => (Q.twist φ ^ j)⁻¹ * T j ^ L) t := by
  refine ⟨Q.twist φ ^ t,by rw [norm_pow,Twisted.norm_twist,one_pow],?_⟩
  intro j hj
  rw [map_mul,map_inv₀,map_pow,twist_conj,inv_pow,inv_inv,map_pow,ht j hj,← mul_assoc]
  have he : Q.twist φ ^ t = Q.twist φ ^ j * Q.twist φ ^ (t-j) := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  rw [he,mul_inv_cancel_right₀ (pow_ne_zero _ (Twisted.twist_ne φ))]

theorem grid_conj (α : ℝ) (x : ℝ) (hj : j ≤ M+2) :
    conj ((Twisted.grid α).u (Twisted.start M α x) j) =
      (Twisted.grid α).u (Twisted.start M α x) (M+2-j) := by
  simp [Twisted.start,Ends.u,Ends.η,Twisted.grid,anisotropy,Nat.cast_sub hj,Q.conjugate_two]
  ring

theorem sine_edge (α φ : ℝ) (L M : ℕ) (x : ℝ) :
    Edge (Twisted.Trig.edge α φ L (Twisted.start M α x)) (M+2) := by
  refine twisted_edge (T:=fun j => sin ((Twisted.grid α).u (Twisted.start M α x) j)) φ L ?_
  intro j hj
  rw [← Complex.sin_conj,grid_conj α x hj]

theorem linear_edge (φ : ℝ) (L M : ℕ) (x : ℝ) :
    Edge (Twisted.Linear.edge φ L (Twisted.Linear.start M x)) (M+2) := by
  apply twisted_edge (T:=(Twisted.grid 1).u (Twisted.Linear.start M x))
  intro j hj
  simpa [Twisted.start,Twisted.Linear.start,anisotropy] using grid_conj 1 x hj

theorem sine_vertices {α φ : ℝ} {τ : Ends.Values m} (h : SineLines α φ τ q)
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (x : ℝ) :
    Reflection (values α (sine α φ τ) q n i M x)
      (Twisted.Trig.edge α φ n (Twisted.start M α x)) (M+2) :=
  sample_reflection (D:=sine α φ τ) (q:=q) (n:=n) (i:=i)
    (h n i).2.2 α (sine_edge α φ n M x)

theorem rational_vertices {φ : ℝ} {τ : Ends.Values m} {μ : Measures m}
    (h : TwistData φ τ q μ) (n : ℕ) (i : Sector n (m n)) (M : ℕ) (x : ℝ) :
    Reflection (values 1 (twistEquation φ τ) q n i M x)
      (Twisted.Linear.edge φ n (Twisted.Linear.start M x)) (M+2) :=
  sample_reflection (D:=twistEquation φ τ) (q:=q) (n:=n) (i:=i)
    (h.1.solution n i) 1 (linear_edge φ n M x)

#print axioms XXZ.StringsIX.GridIX.sample_reflection
#print axioms XXZ.StringsIX.GridIX.twist_conj
#print axioms XXZ.StringsIX.GridIX.twisted_edge
#print axioms XXZ.StringsIX.GridIX.grid_conj
#print axioms XXZ.StringsIX.GridIX.sine_edge
#print axioms XXZ.StringsIX.GridIX.linear_edge
#print axioms XXZ.StringsIX.GridIX.sine_vertices
#print axioms XXZ.StringsIX.GridIX.rational_vertices
end XXZ.StringsIX.GridIX
end
