import XXZ.PhaseThreeSaturatedPencil

/-! The first derivative of an analytic joint eigenvalue is the
diagonal entry in the same frame as the compressed derivative. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Classical Topology
namespace XXZ.Step61.RealPoint
open Step33 Step34 Step37 Step60.Direct Step60.Free Arithmetic.Axis Fixed Fixed.Comparison
variable {n : ℕ} {a : ℂ} {W A : ℂ → Sq n ℂ} {U J : Sq n ℂ}

def Slope (M : ℂ → Sq n ℂ) (a : ℂ) (H : Sq n ℂ) :=
  ∀ i j, HasDerivAt (fun z => M z i j) (H i j) a

theorem Slope.const (U : Sq n ℂ) : Slope (fun _ => U) a 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem Slope.mul {H : Sq n ℂ} (ha : Slope A a J) (hw : Slope W a H) :
    Slope (fun z => A z * W z) a (J*W a + A a*H) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha i k).mul (hw k j)

theorem Slope.left (ha : Slope A a J) (U : Sq n ℂ) :
    Slope (fun z => U * A z) a (U*J) := by
  simpa only [zero_mul,zero_add] using (Slope.const U).mul ha

theorem slope_matrix (P : Sq n ℚ[X]) (x : ℝ) :
    Slope (value P) (x:ℂ) (toComplex (Step60.Direct.slope x P)) := by
  have hh := value_real (P.map derivative) x
  change value _ _ = toComplex (Step60.Direct.slope x P) at hh
  rw [←hh]
  intro i j
  change HasDerivAt (fun z => eval₂ (algebraMap ℚ ℂ) z (P i j))
    (eval₂ (algebraMap ℚ ℂ) (x:ℂ) (derivative (P i j))) (x:ℂ)
  simp_rw [←eval_map,←derivative_map]
  exact Polynomial.hasDerivAt _ _

theorem slope_eigen (ha : Slope A a J) (hw : Entry W a)
    (hw0 : W a=U) (hu : Uᵀ*U=1) (hs : (A a)ᵀ=A a)
    {b : Word n → ℂ} (he : A a * U = U * diagonal b) (i : Word n) :
    eigen U W A a i = b i ∧
    HasDerivAt (fun z => eigen U W A z i) ((Uᵀ * J * U) i i) a := by
  let H : Sq n ℂ := Matrix.of fun k l => deriv (fun z => W z k l) a
  have hh : Slope W a H := fun k l => (hw k l).differentiableAt.hasDerivAt
  have h1 := ((ha.left Uᵀ).mul hh) i i
  have h2 := (hh.left Uᵀ) i i
  have he' : Uᵀ * A a = diagonal b * Uᵀ := by
    have ht := congrArg Matrix.transpose he
    rwa [transpose_mul,transpose_mul,hs,diagonal_transpose] at ht
  have h3 : (Uᵀ * W a) i i ≠ 0 := by rw [hw0,hu];simp
  have hd := h1.div h2 h3
  have h4 : Uᵀ*A a*W a = diagonal b := by
    rw [hw0,Matrix.mul_assoc,he,←Matrix.mul_assoc,hu,one_mul]
  constructor
  · rw [eigen,h4,hw0,hu,diagonal_apply_eq,one_apply_eq,div_one]
  · unfold eigen
    convert hd using 1
    dsimp only
    rw [h4,hw0,hu,diagonal_apply_eq,one_apply_eq,Matrix.add_apply,
      he',Matrix.mul_assoc (diagonal b),diagonal_mul]
    ring

end XXZ.Step61.RealPoint

