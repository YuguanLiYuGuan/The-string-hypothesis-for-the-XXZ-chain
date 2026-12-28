import AnnalsGibbs.OpBasisAdjoint
import AnnalsGibbs.OpBasisResult

/-! Specialization to the hyperbolic convention η = i a with real
longitudinal fields. The ratios describe physical fields where sinh η
is nonzero. The identities for Lean's total division do not impose a
rational scaling at its zeros. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L N : ℕ} {l : List (Fin L)}

def ratio (a g : ℝ) := -(2*(g:ℂ)) / sinh (I * (a:ℂ))

theorem ratio_conj (a g : ℝ) : conj (ratio a g) = -ratio a g := by
  simp [ratio,← sinh_conj,conjugate_two,neg_div,div_neg]

theorem boundary_ratio (a g : ℝ) (u : ℂ) :
    b (ratio a g) u = Q.boundary sinh cosh (I * (a:ℂ)) g u := by
  unfold b ratio Q.boundary
  simp only [div_eq_mul_inv]
  ring

theorem bulk_zero (L : ℕ) (u : ℂ) :
    bulk (0 : Fin L → ℂ) u = sinh u ^ (2*L) := by
  simp [bulk,pow_mul,sq]

theorem homogeneous (L N : ℕ) (a g h : ℝ) (τ : ℂ → ℂ) :
    (equation N (I * (a:ℂ)) (0 : Fin L → ℂ) (ratio a g) (ratio a h)).withEigenvalue
      (fun u => t (I * (a:ℂ)) u * τ u) =
      Q.openEnds L N sinh cosh τ (I * (a:ℂ)) g h := by
  simp only [Equation.withEigenvalue,equation,Q.openEnds,Q.ends,ends,boundary_ratio,bulk_zero,
    t,r,two_mul,add_assoc]

theorem scalar_data (L N : ℕ) (a g h : ℝ) :
    ScalarData (equation N (I * (a:ℂ)) (0 : Fin L → ℂ) (ratio a g) (ratio a h)) 1 := by
  have hh : ScalarData (Q.openEnds L N sinh cosh 0 (I * (a:ℂ)) g h) 1 :=
    (hyperbolic a).open_data L N 0 g h
  rw [← homogeneous] at hh
  exact ⟨hh.independent,hh.reflect⟩

theorem cleared_adjoint (hl : l.Nodup) (N : ℕ) (a g h : ℝ) (u : ℂ) :
    (cleared N l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) (conj u - I * (a:ℂ)))ᴴ =
      (1:ℂ) • cleared N l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) u := by
  have he : conj (I * (a:ℂ)) = -(I * (a:ℂ)) := by simp
  have ht : star (t (I * (a:ℂ)) (conj u - I * (a:ℂ))) = t (I * (a:ℂ)) u := by
    rw [← starRingEnd_apply,t,t,← sinh_conj,map_add,map_add,map_sub,he,starRingEnd_self_apply]
    congr 1
    ring
  rw [one_smul,cleared,conjTranspose_smul,adjoint hl he (ratio_conj _ _) (ratio_conj _ _),ht]
  rfl

theorem cleared_action {η p q : ℂ} {θ : Fin L → ℂ} {τ : ℂ → ℂ} {w : Sector L N → ℂ}
    (hv : ∀ u, transfer N l η θ p q u *ᵥ w = τ u • w) (u : ℂ) :
    cleared N l η θ p q u *ᵥ w = (t η u * τ u) • w := by
  rw [cleared,smul_mulVec,hv,smul_smul]

set_option maxHeartbeats 950000 in
theorem physical_open (hl : l.Nodup) (hall : ∀ j, j ∈ l) (a g h : ℝ)
    {τ : ℂ → ℂ} {w : Sector L N → ℂ} (hw : w ≠ 0)
    (hv : ∀ u, transfer N l (I * (a:ℂ)) 0 (ratio a g) (ratio a h) u *ᵥ w = τ u • w) :
    ∃ c, (Q.openEnds L N sinh cosh τ (I * (a:ℂ)) g h).RealSolution c := by
  let y : Parameters L := (I * (a:ℂ),0,ratio a g,ratio a h)
  rw [← homogeneous]
  exact real_TQ_of_creation (actualData N hl hall) (U := Set.univ) (y := y)
    isPreconnected_univ univ_mem (Set.mem_univ _)
    (fun p _ => parameters_analytic N p) (fun p _ => matrix_analytic l p)
    hw (cleared_action hv) (scalar_data L N a g h) (cleared_adjoint hl N a g h)

#print axioms ratio_conj
#print axioms boundary_ratio
#print axioms bulk_zero
#print axioms homogeneous
#print axioms scalar_data
#print axioms cleared_adjoint
#print axioms cleared_action
#print axioms physical_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
