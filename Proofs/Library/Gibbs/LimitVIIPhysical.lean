import AnnalsGibbs.LimitVIIAdjoint
import AnnalsGibbs.LimitVIIEquations

/-! Physical homogeneous specializations of the normalized family.
In particular the scale i gives the trigonometric convention and
the scale 0 with a=1 the isotropic convention. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

theorem s_conj (z u : ℂ) : conj (s z u) = s (conj z) (conj u) := by
  by_cases hz : z = 0
  · simp [hz,s_zero]
  have hz' : conj z ≠ 0 := by simpa using hz
  rw [s_ne hz,s_ne hz',map_mul,map_inv₀,← sinh_conj,map_mul]

theorem s_deriv (z u : ℂ) : HasDerivAt (s z) (c z u) u := by
  by_cases hz : z = 0
  · rw [hz,s_zero,c_zero]; exact hasDerivAt_id _
  have h := ((hasDerivAt_sinh (z*u)).comp u ((hasDerivAt_id' u).const_mul z)).const_mul z⁻¹
  rw [show s z = fun v => z⁻¹ * sinh (z*v) from funext (s_ne hz)]
  have he : z⁻¹ * (cosh (z*u) * (z * 1)) = c z u := by
    rw [mul_one,mul_left_comm,inv_mul_cancel₀ hz,mul_one,c]
  rw [← he]
  exact h

variable {z : ℂ}

def weights (hz : conj z = z ∨ conj z = -z) (a : ℝ) : Weights where
  s := s z
  c := c z
  η := I*a
  symm := by
    refine ⟨by simp,fun u => ?_,fun u => ?_,fun u => ?_,fun u => ?_⟩
    · rw [s_conj]
      rcases hz with he|he
      · rw [he]
      · rw [he,s_even]
    · have hc : conj (c z u) = c (conj z) (conj u) := by simp [c,← cosh_conj]
      rw [hc]
      rcases hz with he|he
      · rw [he]
      · rw [he,c_even]
    · by_cases he : z = 0
      · simp [he,s_zero]
      simp [s_ne he]
    · simp [c]
  deriv := s_deriv z
  analytic_s := spectral_s z 0
  analytic_c := spectral_c z 0
  zero := by
    by_cases he : z = 0
    · simp [he,s_zero]
    simp [s_ne he]
  one := by simp [c]

def ratio (z : ℂ) (a g : ℝ) := -(2 * (g:ℂ)) / s z (I*a)

theorem ratio_conj (hz : conj z = z ∨ conj z = -z) (a g : ℝ) :
    conj (ratio z a g) = -ratio z a g := by
  have h : Functions (s z) (c z) (I*a) := (weights hz a).symm
  simp only [ratio,map_div₀,map_neg,map_mul,conjugate_two,conj_ofReal,← h.real_s,
    h.imaginary,h.odd_s,div_neg]

theorem b_ratio (z : ℂ) (a g : ℝ) (u : ℂ) :
    b z (ratio z a g) u = Q.boundary (s z) (c z) (I*a) g u := by
  simp only [b,ratio,Q.boundary,div_eq_mul_inv]
  ring

def openTransfer (M : ℕ) (l : List (Fin L)) (z : ℂ) (a g h : ℝ) :=
  op M l z (I*a) (ratio z a g) (ratio z a h)

def periodicTransfer (M : ℕ) (l : List (Fin L)) (z : ℂ) (a φ : ℝ) :=
  per M l z (I*a) (twist φ)

theorem op_equation (L M : ℕ) (z : ℂ) (a g h : ℝ) (τ : ℂ → ℂ) :
    (opEq L M z (I*a) (ratio z a g) (ratio z a h)).withEigenvalue
      (fun u => s z (2*u+I*a) * τ u) = Q.openEnds L M (s z) (c z) τ (I*a) g h := by
  simp only [opEq,Equation.withEigenvalue,Q.openEnds,Q.ends,b_ratio]

/-- These three facts are used at a point and again along analytic branches. -/
structure Solvable {J : Type} [Fintype J] [DecidableEq J] (D : Equation J) : Prop where
  minors : MinorsVanish D.rows
  independent : ∀ v, D.eval v = 0 → v = 0
  physical : Physical D

theorem Solvable.solution {J : Type} [Fintype J] [DecidableEq J] {D : Equation J}
    (h : Solvable D) : ∃ q, D.RealSolution q := by
  obtain ⟨v,hv,hk⟩ := kernel_of_all_minors h.minors
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! hn; exact hv (funext hn)
  exact ⟨_,rows_solution h.independent h.physical hj hk⟩

variable {τ : ℂ → ℂ} {v : Sector L M → ℂ}

theorem per_line (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hz : conj z = z ∨ conj z = -z)
    (a φ : ℝ) (hv : v ≠ 0) (ht : ∀ u, periodicTransfer M l z a φ u *ᵥ v = τ u • v) :
    Solvable (Q.periodic L M (s z) (c z) τ (I*a) (twist φ)) := by
  have hd := (weights hz a).periodic_data L M 0 φ
  exact ⟨(per_vanish M hl hall z (I*a) (twist φ)).restrict hv ht,hd.independent,
    hd.reflect τ (reflection_of_adjoint hv ht (per_adjoint M hl hz a φ))⟩

theorem op_line (hl : l.Nodup) (hall : ∀ i, i ∈ l) (hz : conj z = z ∨ conj z = -z)
    (a g h : ℝ) (hv : v ≠ 0) (ht : ∀ u, openTransfer M l z a g h u *ᵥ v = τ u • v) :
    Solvable (Q.openEnds L M (s z) (c z) τ (I*a) g h) := by
  have he : conj (I*a) = -(I*a) := by simp
  refine ⟨?_,(weights hz a).open_indep L M τ g h,open_physical (weights hz a).symm L M g h ?_⟩
  · rw [← op_equation]
    refine (op_vanish M hl hall z (I*a) (ratio z a g) (ratio z a h)).restrict hv ?_
    intro u
    rw [cleared,smul_mulVec,← openTransfer,ht,smul_smul]
  · have ha (u : ℂ) : (openTransfer M l z a g h (conj u - I*a))ᴴ =
        (1:ℂ) • openTransfer M l z a g h u := by
      rw [one_smul]
      exact op_adjoint M hl hz he (ratio_conj hz _ _) (ratio_conj hz _ _) _
    intro u
    simpa only [one_mul] using! reflection_of_adjoint hv ht ha u

#print axioms s_conj
#print axioms s_deriv
#print axioms ratio_conj
#print axioms b_ratio
#print axioms op_equation
#print axioms Solvable.solution
#print axioms per_line
#print axioms op_line
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
