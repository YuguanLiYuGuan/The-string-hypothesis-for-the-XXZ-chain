import XXZ.PhaseThreeAxisProjection
import XXZ.PhaseThreeFreeCompression
import XXZ.PhaseThreeAngleOrders
import XXZ.PhaseThreeDiscLinear

/-! Step 61 §4. Continue the columns of a separating element of
the saturated order. Here and below, analytic functions are germs
of the complex variable X. No simplicity of the Hamiltonian is used. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Classical Topology
namespace XXZ.Step61.RealPoint
open Step33 Step37 Arithmetic.Axis Fixed.Comparison
variable {n : ℕ} {a : ℂ} {M : ℂ → Sq n ℂ}
  {U : Sq n ℂ} {b : Word n → ℂ}

theorem simple (hU : Uᵀ * U = 1) (eq : M a * U = U * diagonal b)
    (sep : Function.Injective b) (i : Word n) :
    (M a).charpoly.rootMultiplicity (b i) = 1 := by
  have hc : (M a).charpoly = (diagonal b).charpoly := by
    conv_lhs => rw [←Matrix.one_mul (M a),←mul_eq_one_comm.mp hU,
      Matrix.mul_assoc,charpoly_mul_comm,Matrix.mul_assoc,eq,←Matrix.mul_assoc,hU,Matrix.one_mul]
  rw [hc,charpoly_diagonal,Step65.Angle.prod_order _ _ (fun _ => monic_X_sub_C _)]
  simp only [rootMultiplicity_X_sub_C,sep.eq_iff]
  simp

theorem roots (h : Entry M a) (hU : Uᵀ * U = 1) (eq : M a * U = U * diagonal b)
    (sep : Function.Injective b) (i : Word n) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ f a = b i ∧
      ∀ᶠ z in 𝓝 a, (M z).charpoly.IsRoot (f z) := by
  let H (v : ℂ × ℂ) := (M v.1).charpoly.eval v.2
  have hh : AnalyticAt ℂ H (a,b i) := analytic_char h (b i)
  have hd : fderiv ℂ H (a,b i) (0,1) =
      (M a).charpoly.derivative.eval (b i) := by
    have c : HasDerivAt (fun z : ℂ => (a,z)) (0,1) (b i) :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
    exact (hh.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f:=fun z : ℂ => (a,z)) _ c).unique ((M a).charpoly.hasDerivAt _)
  have he := simple_deriv (simple hU eq sep i)
  obtain ⟨f,hf,h0,hr,_⟩ := exists_analytic_implicit_simple_root hh he.1 (hd.trans_ne he.2)
  exact ⟨f,hf,h0,hr⟩

theorem acts {A : Sq n ℂ} {b : ℂ} (h : A.charpoly.IsRoot b) (v : Word n → ℂ) :
    A *ᵥ ((aeval A (quotient A b)) *ᵥ v) = b • ((aeval A (quotient A b)) *ᵥ v) := by
  have he := congrArg (aeval A) (mul_divByMonic_eq_iff_isRoot.mpr h)
  rw [map_mul,map_sub,aeval_X,aeval_C,Matrix.aeval_self_charpoly,
    Algebra.algebraMap_eq_smul_one,sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at he
  unfold quotient
  rw [Matrix.mulVec_mulVec,he,smul_mulVec]

theorem column (h : Entry M a) (hU : Uᵀ * U = 1) (eq : M a * U = U * diagonal b)
    (sep : Function.Injective b) (i : Word n) :
    ∃ (f : ℂ → ℂ) (v : ℂ → Word n → ℂ), AnalyticAt ℂ f a ∧ f a = b i ∧
      (∀ j, AnalyticAt ℂ (fun z => v z j) a) ∧ v a = U.col i ∧
      ∀ᶠ z in 𝓝 a, M z *ᵥ v z = f z • v z := by
  obtain ⟨f,hf,h0,hr⟩ := roots h hU eq sep i
  obtain ⟨he,hd⟩ := simple_deriv (simple hU eq sep i)
  have hu : M a *ᵥ U.col i = b i • U.col i := by
    funext j
    have e := congrArg (fun A => A j i) eq
    rw [Matrix.mul_diagonal] at e
    exact e.trans (mul_comm _ _)
  let c := (M a).charpoly.derivative.eval (b i)
  let v (z : ℂ) := c⁻¹ • ((aeval (M z) (quotient (M z) (f z))) *ᵥ U.col i)
  refine ⟨f,v,hf,h0,?_,?_,?_⟩
  · intro j
    have ha := (quotient_analytic h hf hr).1
    simp only [v,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun k _ =>
      (ha j k).mul analyticAt_const)
  · simp only [v,h0,action_poly hu,quotient_eval,smul_smul,c,inv_mul_cancel₀ hd,one_smul]
  · filter_upwards [hr] with z hz
    unfold v
    rw [mulVec_smul,acts hz,smul_comm]

end XXZ.Step61.RealPoint

