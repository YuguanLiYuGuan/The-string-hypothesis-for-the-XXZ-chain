import XXZ.PhaseThreeChartMaps

/-! Positive evaluation nodes and interpolation after fixing the leading
term. No distinctness assumption on Bethe roots enters this calculation. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m r : ℕ} {η : ℂ}

def sample (n : ℕ) (P : ℂ[X]) : Limit.Point n := fun i => P.eval (s (node i))

theorem nodes : Function.Injective (fun i => s (node i)) := by
  intro i j e
  have he (l : ℕ) : s (node l) = (↑(Real.sinh (l+1 : ℝ)^2) : ℂ) := by simp [s,node]
  dsimp only at e
  rw [he,he] at e
  have hn (l : ℕ) : 0 < Real.sinh (l+1 : ℝ) := Real.sinh_pos_iff.mpr (by positivity)
  have hf := Real.sinh_injective ((sq_eq_sq_iff_eq_or_eq_neg.mp
    (Complex.ofReal_injective e)).resolve_right ((neg_neg_of_pos (hn j)).trans (hn i)).ne')
  exact Nat.cast_injective (R:=ℝ) (add_right_cancel hf)

theorem recover {P Q : ℂ[X]} (hP : P.natDegree ≤ 2*n) (hQ : Q.natDegree ≤ 2*n)
    (ht : P.coeff (2*n) = Q.coeff (2*n)) (h : sample n P = sample n Q) : P = Q := by
  have hi : Function.Injective (fun i : Fin (2*n) => s (node i)) :=
    nodes.comp Fin.val_injective
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq (s:=univ) hi.injOn ?_
    (fun i _ => congrFun h i)
  rw [card_univ,Fintype.card_fin,degree_lt_iff_coeff_zero]
  intro i h
  rw [coeff_sub]
  rcases h.eq_or_lt with h|h
  · rw [←h,ht,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt h),coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h),sub_self]

def target (y : Limit.Point n) := sample n (Limit.monicValue 0 (2*n) y)

theorem sample_iff (hη : 0 < η.re) (hr : r*m ≤ n)
    (x : Values n (r*m)) (y : Limit.Point n) :
    (∀ i, MvPolynomial.eval x (atSite (cosh η) n (r*m) i) =
      Limit.segment n n (r*m) y i) ↔
    sample n (full (prodK (cosh η)) (diffK (cosh η)) x) = target y := by
  rw [Nearby.full_iff (Nearby.outside hη) hr]
  refine ⟨fun h => congrArg _ h,fun h => ?_⟩
  obtain ⟨j,l,h₁,h₂,h₃,h₄⟩ := Nearby.outside hη
  have hf := fun i j' => (prodK_head h₁ h₂ i j').1
  have hg := fun i j' => (diffK_head h₁ h₂ h₃ i j').1
  have hc := diffK_skew h₁ h₂ h₃ h₄
  have hu (i : ℕ) : diag (prodK (cosh η)) i i = 1 := by
    rw [(prodK_head h₁ h₂ i i).2];simp [average]
  have ht : n-r*m+(n+r*m)=2*n := by omega
  refine recover ?_ (Limit.monic_deg 0 _ y).2.le ?_ h
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => full_high _ _ hf hg _ _ (by omega))
  · rw [←ht,full_top _ _ (by omega) hf hg hu hc,ht]
    simp [Limit.monic_coeff,Limit.monicVar]

end XXZ.Step61.Chart

