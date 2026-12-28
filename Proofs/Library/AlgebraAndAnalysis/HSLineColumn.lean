import XXZ.Paper93BHSLineRoot

/-! At a simple diagonal eigenvalue add a single diagonal entry to
λI-A. The inverse applied to the corresponding basis vector normalizes
the eigenvector and determines every other vector in that eigenspace. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.HS.Line
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i : ι}
    {A C : Matrix ι ι ℂ} {μ : ℂ}

def aux (A : Matrix ι ι ℂ) (z : ℂ) (i : ι) :=
  z • (1:Matrix ι ι ℂ) - A + diagonal (Pi.single i 1)

def column (A : Matrix ι ι ℂ) (z : ℂ) (i : ι) :=
  (aux A z i)⁻¹ *ᵥ Pi.single i 1

theorem aux_base {d : ι → ℂ} (hd : ∀ j, d j = d i → j = i) :
    IsUnit (aux (diagonal d) (d i) i).det := by
  have hh : d i • (1:Matrix ι ι ℂ) = diagonal (fun _ => d i) := by
    ext a b
    by_cases h : a=b <;> simp [h]
  rw [aux,hh,diagonal_sub,diagonal_add,det_diagonal,isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  by_cases he : j=i
  · simp [he]
  simpa [he] using sub_ne_zero.mpr (Ne.symm (mt (hd j) he))

theorem normalize (hu : IsUnit (aux A μ i).det) {v : ι → ℂ} (he : A *ᵥ v = μ • v) :
    v = v i • column A μ i := by
  have h : aux A μ i *ᵥ v = v i • Pi.single i (1:ℂ) := by
    rw [aux,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,he,sub_self,zero_add]
    funext j
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    by_cases hij : j=i <;> simp [hij]
  have hh := congrArg ((aux A μ i)⁻¹ *ᵥ ·) h
  rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec,mulVec_smul] at hh
  exact hh

theorem centralizer (hu : IsUnit (aux A μ i).det)
    (hr : (μ • (1:Matrix ι ι ℂ) - A).det = 0) :
    let v := column A μ i
    v i = 1 ∧ ∀ C : Matrix ι ι ℂ, Commute A C → C *ᵥ v = (C *ᵥ v) i • v := by
  let v := column A μ i
  obtain ⟨u,hn,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
  have hv : u = u i • v := normalize hu he.symm
  have hi : u i ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hv
    exact hn hv
  have he' : A *ᵥ v = μ • v := by
    apply smul_right_injective _ hi
    change u i • (A *ᵥ v) = u i • (μ • v)
    rw [←mulVec_smul,←hv,←he,smul_comm (u i),←hv]
  refine ⟨?_,fun C hc => normalize hu ?_⟩
  · have h : u i = u i * v i := congrFun hv i
    exact mul_left_cancel₀ hi (h.symm.trans (mul_one _).symm)
  rw [mulVec_mulVec,hc.eq,←mulVec_mulVec,he',mulVec_smul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analytic_column {A : E → Matrix ι ι ℂ} {f : E → ℂ}
    (hA : AnalyticAt ℂ A 0) (hf : AnalyticAt ℂ f 0)
    (hu : IsUnit (aux (A 0) (f 0) i).det) :
    AnalyticAt ℂ (fun t => column (A t) (f t) i) 0 ∧
      ∀ᶠ t in 𝓝 (0:E), IsUnit (aux (A t) (f t) i).det := by
  let B (t : E) := aux (A t) (f t) i
  have hb : AnalyticAt ℂ B 0 :=
    ((hf.smul analyticAt_const).sub hA).add analyticAt_const
  have hv : AnalyticAt ℂ (fun t => (B t)⁻¹) 0 := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜:=ℂ) ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit).comp_of_eq
      (f:=B) hb rfl
  refine ⟨analyticAt_pi_iff.mpr fun j => ?_,?_⟩
  · simp only [column,mulVec_single_one]
    exact analytic_entry hv j i
  exact ((analytic_det hb).continuousAt.eventually_ne hu.ne_zero).mono
    fun _ h => isUnit_iff_ne_zero.mpr h

omit [DecidableEq ι] in
theorem analytic_action {A : E → Matrix ι ι ℂ} {v : E → ι → ℂ}
    (hA : AnalyticAt ℂ A 0) (hv : AnalyticAt ℂ v 0) (i : ι) :
    AnalyticAt ℂ (fun t => (A t *ᵥ v t) i) 0 := by
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.univ.analyticAt_fun_sum fun j _ =>
    (analytic_entry hA i j).mul (analyticAt_pi_iff.mp hv j)

end XXZ.Paper93B.HS.Line
end
