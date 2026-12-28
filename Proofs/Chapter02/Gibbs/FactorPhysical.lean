import AnnalsGibbs.ActionAdjoint
import AnnalsGibbs.FactorFamily

/-! The homogeneous periodic assertion of Lemma 2.1, including
special twists, coincidences and odd lengths. The coefficient
matrix is continued on the whole connected complex parameter space. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
set_option maxHeartbeats 950000
variable {L M : ℕ}

variable {l : List (Fin L)}

theorem parameters_analytic (M : ℕ) (p : Parameters L) :
    AnalyticFactors (K:=ℂ) (fun q : Parameters L => equation M q.1 q.2.1 q.2.2) p :=
  analytic_equation analyticAt_fst (shifts p) (twist_analytic p) M

theorem matrix_analytic (l : List (Fin L)) (p : Parameters L) (u : ℂ) (i j : Sector L M) :
    AnalyticAt ℂ (fun q : Parameters L => transfer M l q.1 q.2.1 q.2.2 u i j) p :=
  analytic_transfer analyticAt_fst (shifts p) (twist_analytic p) M l u i j

/-- No hypothesis on a Bethe basis, scalar data or matrix adjoint. -/
theorem physical_periodic (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (t φ : ℝ) {τ : ℂ → ℂ} {w : Sector L M → ℂ} (hw : w ≠ 0)
    (hv : ∀ u, transfer M l (I * (t:ℂ)) 0 (twist φ) u *ᵥ w = τ u • w) :
    ∃ q, (Q.periodic L M sinh cosh τ (I * (t:ℂ)) (twist φ)).RealSolution q := by
  let y : Parameters L := (I * (t:ℂ),0,twist φ)
  have ht := real_TQ_of_creation (actualData M hl hall) (U:=Set.univ) (y:=y)
    isPreconnected_univ univ_mem (Set.mem_univ _)
    (fun p _ => parameters_analytic M p) (fun p _ => matrix_analytic l p)
    hw hv (scalar L M t φ) (adjoint hl M t φ)
  simp only [y,homogeneous] at ht
  exact ht

theorem branch_periodic (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    {t φ : ℝ → ℝ} {s : ℝ} {τ : ℝ → ℂ → ℂ}
    (ht : AnalyticAt ℝ t s) (hφ : AnalyticAt ℝ φ s)
    (hloc : ∀ᶠ r in 𝓝 s, ∃ w : Sector L M → ℂ, w ≠ 0 ∧
      ∀ u, transfer M l (I * (t r:ℂ)) 0 (twist (φ r)) u *ᵥ w = τ r u • w)
    (hev : ∀ᶠ r in 𝓝 s, ∀ u, AnalyticAt ℝ (fun z => τ z u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 s,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧
      (Q.periodic L M sinh cosh (τ r) (I * (t r:ℂ)) (twist (φ r))).RealSolution (q r) := by
  let p : ℝ → Parameters L := fun r => (I * (t r:ℂ),0,twist (φ r))
  have hη : AnalyticAt ℝ (fun r => I * (t r:ℂ)) s :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp ht)
  have hz : AnalyticAt ℝ (fun r => twist (φ r)) s :=
    analyticAt_cexp.restrictScalars.comp
      (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp hφ))
  have hp : AnalyticAt ℝ p s := hη.prod (analyticAt_const.prod hz)
  have h := analytic_TQ_of_creation (actualData M hl hall) (U:=Set.univ) (p:=p) (f:=τ)
    isPreconnected_univ univ_mem (fun z _ => parameters_analytic M z) (fun z _ => matrix_analytic l z)
    (hloc.mono fun r hw => ⟨Set.mem_univ _,hw⟩) hp hev
    (Eventually.of_forall fun r => ⟨_,scalar L M (t r) (φ r),adjoint hl M (t r) (φ r)⟩)
  simp only [p,homogeneous] at h
  exact h

#print axioms parameters_analytic
#print axioms matrix_analytic
#print axioms physical_periodic
#print axioms branch_periodic
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
