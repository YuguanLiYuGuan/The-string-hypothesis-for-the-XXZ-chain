import AFVColumn

/-! Parameters, field weights and the common line in the order of §5. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace Ends Join Filter Matrix Complex QtmClose
open scoped Topology
set_option maxHeartbeats 1100000
variable {c : Resonance.Model} {z : ℝ} {n : ℕ}

/-- Taking the j-th member of the progression, with zero-based j. -/
theorem column_arguments (c : Resonance.Model) (p : Param n) (m j : ℕ) (y : ℂ) (i : Sites n) :
    let t := (-y-(m:ℂ)*c.eta 0)/2
    let u := y+((m:ℂ)-1-2*j)*c.eta 0
    along c p.2 t i + j*c.eta 0 =
      (ColumnTrace.shift (weights c) p.2 i - u - c.eta 0)/2 ∧
    t + Exchange.offset c p.1 + j*c.eta 0 = (c.w-u-p.1)/2 := by
  simp only [along,Exchange.offset]
  constructor <;> ring

theorem thermal_arguments (c : Resonance.Model) (b : Variables n) (i : Fin n) :
    let lam := 2*sinh (c.eta 0)*b i
    ColumnTrace.shift (weights c) b (i,false) = c.eta 0 + lam/2 ∧
    ColumnTrace.shift (weights c) b (i,true) = -(c.eta 0 + lam/2) := by
  simp only [ColumnTrace.shift,shift_eta,Bool.false_eq_true,ite_false,ite_true]
  change (c.eta 0 + sinh (c.eta 0) * b i = _) ∧ (-(c.eta 0 + sinh (c.eta 0) * b i) = _)
  constructor <;> ring

theorem pair_normalization (c : Resonance.Model) (n : ℕ) :
    normPair c n = (sinh (-c.eta 0) * sinh (c.eta 0)) ^ n := by
  rw [normPair,shift_eta,sinh_neg,neg_mul,← sq]
  rfl

theorem height_apply (z : ℝ) (w : Vec c n) :
    heightMatrix c z n *ᵥ w = heightScale c z w := by
  funext i
  rw [heightMatrix,Matrix.mulVec_diagonal]
  rfl

theorem change_apply (z : ℝ) (A : Matrix (Space c n) (Space c n) ℂ) (w : Vec c n) :
    changeHeight z A *ᵥ heightScale c z w = heightScale c z (A *ᵥ w) := by
  rw [changeHeight,← mulVec_mulVec,← mulVec_mulVec,height_apply,height_apply]
  have hi := height_inverse c (-z) w
  rw [neg_neg] at hi
  rw [hi]

theorem Branch.paper_eigen (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, c.scale p.1 ≠ 0 ∧ heightScale c z (v.line p) ≠ 0 ∧
      paperColumn c z p *ᵥ heightScale c z (v.line p) =
        (columnRatio c p.1 * v.value p) • heightScale c z (v.line p) := by
  have hn : c.scale 0 ≠ 0 := by rw [c.scale_zero]; exact c.bulk_ne
  have ht : Tendsto (fun p : Param n => p.1) (𝓝 0) (𝓝 0) := continuousAt_fst
  filter_upwards [v.selected,ht.eventually (c.a_scale.continuousAt.eventually_ne hn)] with p he hp
  refine ⟨hp,?_,?_⟩
  · intro h
    have h1 := congrFun h (distinguished c n)
    simp [heightScale,he.normalized,Complex.exp_ne_zero] at h1
  rw [paperColumn,smul_mulVec,change_apply,column_vec,he.eigen]
  funext i
  simp only [heightScale,Pi.smul_apply,smul_eq_mul,value]
  ring

theorem Branch.paper_projection (v : Branch c z n) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    ∀ᶠ p in 𝓝 0,
      let P := changeHeight z (v.projection p)
      let Λ := columnRatio c p.1 * v.value p
      P * P = P ∧ paperColumn c z p * P = Λ • P ∧ P * paperColumn c z p = Λ • P ∧
      P *ᵥ heightScale c z (v.line p) = heightScale c z (v.line p) ∧
      Matrix.trace (projector c n * P) ≠ 0 := by
  filter_upwards [v.projection_laws hp hw,(v.projection_overlap hp hw).2,v.selected] with p h hu hs
  intro P Λ
  have hn : v.value p ≠ 0 := hs.nonzero
  have hi : columnM c z p * v.projection p = v.value p • v.projection p := by
    have hA := h.1
    rw [scaled,smul_mul_assoc,inv_smul_eq_iff₀ hn] at hA
    exact hA
  have he : columnM c z p * v.projection p = v.projection p * columnM c z p := by
    have hc := h.1.trans h.2.1.symm
    simp only [scaled,smul_mul_assoc,mul_smul_comm] at hc
    exact smul_right_injective _ (inv_ne_zero hn) hc
  dsimp only [P,Λ]
  rw [← change_mul,h.2.2.1,paperColumn,smul_mul_assoc,mul_smul_comm,← change_mul,← change_mul,
    ← he,hi,change_apply,h.2.2.2.1,change_trace,trace_mul_comm]
  simp only [changeHeight,mul_smul_comm,smul_mul_assoc,smul_smul,hu,ne_eq,not_false_eq_true,and_self]

#print axioms column_arguments
#print axioms thermal_arguments
#print axioms pair_normalization
#print axioms Branch.paper_eigen
#print axioms Branch.paper_projection
end XXZ.StringsIX.Highest
end
