import XXZ.PhaseFourDetNorm

/-! Multiplication in the saturated algebra, with coordinates obtained
from PhaseThreePrimitiveSplit. These formulas apply at every point,
including where the specialized transfer coefficients lose rank. -/
noncomputable section
open Polynomial Complex Matrix Finset
namespace XXZ.Step65.Det.Projection
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison Arithmetic.Axis
variable {n : ℕ} (p : Projection n) (z : ℂ)

def member := atX p.basis (2*cosh z)
def mult (a : Word n) : FcMat n :=
  fun i j => p.coefficient z (p.member z a * p.member z j) i
def unit := p.coefficient z 1

def InBasis (M : FcMat n) := (∑ i, p.coefficient z M i • p.member z i) = M

theorem coefficients (j : Word n) :
    p.coefficient z (p.member z j) = Pi.single j 1 := by
  funext i
  simp [member,coefficient,coord_basis,p.evaluate,apply_ite,Pi.single_apply,eq_comm]

theorem of_span {M : FcMat n} (f : Word n → ℂ) (he : M = ∑ i, f i • p.member z i) :
    p.InBasis z M := by
  have h : p.coefficient z M = f := by
    funext i
    rw [he,p.coefficient_sum]
    simp [p.coefficients,Pi.single_apply]
  unfold InBasis
  rw [h,←he]

theorem of_order {M : Sq n ℚ[X]} (h : M ∈ order n) :
    p.InBasis z (M.map (Series.eval (2*cosh z))) := by
  let a : order n := ⟨M,h⟩
  let f := eval₂RingHom (algebraMap ℚ ℂ) (2*cosh z)
  apply p.of_span z (fun i => f (p.basis.repr a i))
  have hx : ∑ i, p.basis.repr a i • (p.basis i).val = M := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using
      congrArg (fun y : order n => y.val) (p.basis.sum_repr a)
  apply Matrix.ext
  intro s t
  have he := congrArg (fun U => f (U s t)) hx
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    member,atX,matrices,Matrix.map_apply,f,Series.eval] using he.symm

theorem unit_mem : p.InBasis z 1 := by
  simpa only [Matrix.map_one _ (map_zero _) (map_one _)] using
    p.of_order z (one_mem_orderOf (jointAlgebra n))

theorem mul_mem (i j : Word n) : p.InBasis z (p.member z i * p.member z j) := by
  unfold member atX matrices
  rw [←Matrix.map_mul]
  exact p.of_order z (mul_mem_orderOf (jointAlgebra n)
    (p.basis i).property (p.basis j).property)

theorem member_commute (i j : Word n) : Commute (p.member z i) (p.member z j) := by
  unfold member atX matrices
  show _ * _ = _ * _
  rw [←Matrix.map_mul,←Matrix.map_mul,
    order_commute n (coeffCommute_all n) (p.basis i).property (p.basis j).property]

theorem multiply (i : Word n) {M : FcMat n} (hM : p.InBasis z M) :
    p.mult z i *ᵥ p.coefficient z M = p.coefficient z (p.member z i * M) := by
  have h : p.member z i * M = ∑ j, p.coefficient z M j • (p.member z i * p.member z j) := by
    conv_lhs => rhs;rw [←show (∑ j, p.coefficient z M j • p.member z j) = M from hM]
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun _ _ => Matrix.mul_smul ..
  funext k
  rw [h,p.coefficient_sum]
  rfl

theorem mult_unit (i : Word n) : p.mult z i *ᵥ p.unit z = Pi.single i 1 := by
  rw [unit,p.multiply z i (p.unit_mem z),mul_one,p.coefficients]

theorem commute (i j : Word n) : Commute (p.mult z i) (p.mult z j) := by
  apply Matrix.ext
  intro k l
  change (p.mult z i *ᵥ p.coefficient z (p.member z j * p.member z l)) k =
    (p.mult z j *ᵥ p.coefficient z (p.member z i * p.member z l)) k
  rw [p.multiply z i (p.mul_mem z j l),p.multiply z j (p.mul_mem z i l),
    ←Matrix.mul_assoc,←Matrix.mul_assoc,(p.member_commute z i j).eq]

theorem mult_analytic (i : Word n) (α : ℂ) :
    Entry (fun z => p.mult z i) α := by
  have hx : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) α := by fun_prop
  have hm (k : Word n) : Entry (fun z => p.member z k) α :=
    fun j l => (Step61.RealPoint.analytic (matrices p.basis k) _ j l).comp
      (f:=fun z => 2*cosh z) hx
  exact fun j k => coord_analytic hx (p.forms j) ((hm i).mul (hm k))

end XXZ.Step65.Det.Projection
