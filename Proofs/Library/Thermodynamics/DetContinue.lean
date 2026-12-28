import XXZ.PhaseFourDetFull
import XXZ.PhaseFourSiteMatrix

/-! Continue the product in step 65 (4). Each auxiliary operator below
is of size D and its scalar value on a line is itself a determinant
of size L. Thus its determinant is the product over all lines. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

def value (n : ℕ) (z : ℂ) := Series.eval (2*cosh z) (Series.matrix n).det
def bdet (p : Line n) := (B p.w).det
def jdet (p : Line n) := (J (cosh p.η) p.w).det
def factor (n : ℕ) (z : ℂ) := nu (cosh z) ^ ((2*n)*Fintype.card (Word n))

theorem by_columns {M U : FcMat n} {a : Word n → ℂ}
    (hu : U.det ≠ 0)
    (h : ∀ j, M *ᵥ (fun i => U i j) = a j • (fun i => U i j)) :
    M.det = ∏ j, a j := by
  have he : M * U = U * diagonal a := by
    ext i j
    rw [mul_diagonal]
    exact (congrFun (h j) i).trans (mul_comm _ _)
  apply mul_right_cancel₀ hu
  rw [←det_mul,he,det_mul,det_diagonal,mul_comm]

theorem determinant_real {M N : ℂ → FcMat n} (hb : RealAction bdet M)
    (hj : RealAction jdet N) {η : ℝ} (hη : 0 < η) :
    value n η * (M η).det = factor n η * (N η).det := by
  obtain ⟨d,p,hp⟩ := data_lines n hη
  have hB (j) : M η *ᵥ d.basis j = (B (d.x j)).det • d.basis j := by
    simpa only [bdet,(hp j).1,(hp j).2.1,(hp j).2.2] using hb.2 (p j)
  have hJ (j) : N η *ᵥ d.basis j = (J (cosh η) (d.x j)).det • d.basis j := by
    simpa only [jdet,(hp j).1,(hp j).2.1,(hp j).2.2] using hj.2 (p j)
  have mb : (M η).det = d.spinB.det := by
    rw [Data.spinB,(blocks_action _ _).det (W_ne _)]
    apply by_columns (W_ne d.basis)
    simp only [W_apply]
    exact hB
  have mj : (N η).det = d.spinJ.det := by
    rw [Data.spinJ,(blocks_action _ _).det (W_ne _)]
    apply by_columns (W_ne d.basis)
    simp only [W_apply]
    exact hJ
  rw [mb,mj]
  exact d.det hη

theorem eval_analytic (P : Polynomial ℂ) (x : ℂ) :
    AnalyticAt ℂ (fun t => P.eval t) x := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)

theorem value_analytic (n : ℕ) (α : ℂ) : AnalyticAt ℂ (value n) α := by
  have he : value n = fun z => ((Series.matrix n).det.map (algebraMap ℚ ℂ)).eval (2*cosh z) := by
    funext z
    rw [Polynomial.eval_map]
    rfl
  rw [he]
  exact (eval_analytic _ _).comp (f:=fun z => 2*cosh z) (by fun_prop)

theorem factor_analytic (n : ℕ) (α : ℂ) : AnalyticAt ℂ (factor n) α := by
  unfold factor nu
  fun_prop

theorem meromorphic_det {M : ℂ → FcMat n} (hm : Entries M) :
    Meromorphic (fun z => (M z).det) := by
  intro α
  simp only [Matrix.det_apply']
  refine MeromorphicAt.fun_sum fun σ _ => (MeromorphicAt.const _ _).mul ?_
  exact MeromorphicAt.fun_prod (fun i _ => hm (σ i) i α)

theorem continued {M N : ℂ → FcMat n} (hb : RealAction bdet M)
    (hj : RealAction jdet N) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, value n z * (M z).det = factor n z * (N z).det := by
  have h : Meromorphic (fun z => value n z * (M z).det - factor n z * (N z).det) :=
    fun a => ((value_analytic n a).meromorphicAt.mul (meromorphic_det hb.1 a)).sub
      ((factor_analytic n a).meromorphicAt.mul (meromorphic_det hj.1 a))
  exact (Step61.Site.ray h (fun _ hη => sub_eq_zero.mpr (determinant_real hb hj hη)) α).mono
    fun _ hz => sub_eq_zero.mp hz

end XXZ.Step65.Det
