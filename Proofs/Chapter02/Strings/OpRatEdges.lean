import StringsIX.RatTransfer
import AnnalsGibbs.OVIIIMatrix

/-! Open rational transfer matrices. Each site in both passes uses the
scaled local matrix.  Keep the scale z in the boundary factors as well
so that the finite matrix identities have a regular limit at z = 0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Matrix Complex Finset Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Exchange
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000

structure RatEnds where
  plus : ℝ
  minus : ℝ

namespace RatEnds
variable (e : RatEnds) {z v : ℂ} {m L : ℕ}

def rowZ (m : ℕ) (z v : ℂ) {L : ℕ} (σ : Equiv.Perm (Fin L)) (i j : Fin (m+1)) :
    Product.Physical L :=
  Matrix.of fun x y => ordered (fun _ => Product.Rational.scaledL m z v)
    (List.ofFn (σ : Fin L → Fin L)).reverse (i,x) (j,y)

def transferZ (L : ℕ) (z v : ℂ) {m : ℕ} (a : Weight m) : Product.Physical L :=
  ∑ i, ∑ j, a i j • (rowZ m z v Fin.revPerm i j * rowZ m z v 1 j i)

theorem rowZ_scale (m : ℕ) (hz : z ≠ 0) (v : ℂ) (σ : Equiv.Perm (Fin L)) (i j : Fin (m+1)) :
    rowZ m z v σ i j =
      z⁻¹ ^ L • Step61.Site.Fusion.Spin.Pass.row m (z*I) (z*v) σ i j := by
  simp only [rowZ,Twisted.Linear.ordered_scale m hz,List.length_reverse,List.length_ofFn,
    Step61.Site.Fusion.Spin.Pass.row]
  rfl

theorem transferZ_scale (L : ℕ) (hz : z ≠ 0) (v : ℂ) (a : Weight m) :
    transferZ L z v a = z⁻¹ ^ (2*L) • Reorder.transfer L (z*I) (z*v) a := by
  simp only [transferZ,rowZ_scale _ hz,Reorder.transfer,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_sum,two_mul,pow_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem rowZ_cont (m : ℕ) (v : ℂ) (σ : Equiv.Perm (Fin L)) (i j : Fin (m+1)) :
    Continuous fun z => rowZ m z v σ i j := by
  apply continuous_matrix
  intro x y
  exact (Twisted.Linear.ordered_cont m v (List.ofFn σ).reverse).matrix_elem (i,x) (j,y)

theorem transferZ_cont (L : ℕ) (v : ℂ) {a : ℂ → Weight m}
    (ha : ∀ i j, ContinuousAt (fun z => a z i j) 0) :
    ContinuousAt (fun z => transferZ L z v (a z)) 0 := by
  unfold transferZ ContinuousAt
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (ha i j).smul (((rowZ_cont m v Fin.revPerm i j).mul (rowZ_cont m v 1 j i)).continuousAt)

def u (_e : RatEnds) (v : ℂ) (j : ℕ) := v + j * I

def bZ (_e : RatEnds) (z : ℂ) (g : ℝ) := Q.boundary (Limit.s z) (Limit.c z) I g
def BZ (z : ℂ) := Q.ends (Limit.s z) (Limit.c z) I e.plus e.minus
def rZ (z v : ℂ) (j : ℕ) := ∏ k ∈ range j, e.BZ z (e.u v k) / e.BZ z (-e.u v k)
def coeffZ (z v : ℂ) (j : ℕ) := e.rZ z v j * Limit.s z (2*e.u v j) / e.BZ z (-e.u v j)
def edgeZ (z : ℂ) (L : ℕ) (v : ℂ) (j : ℕ) := e.coeffZ z v j * Limit.s z (e.u v j) ^ (2*L)
def upperZ (z : ℂ) (L : ℕ) (v : ℂ) (j : ℕ) :=
  Limit.s z (2*e.u v (j+1)) * e.BZ z (e.u v j) * Limit.s z (e.u v (j+1)) ^ (2*L) /
    Limit.s z (2*e.u v j + I)
def lowerZ (z : ℂ) (L : ℕ) (v : ℂ) (j : ℕ) :=
  Limit.s z (2*e.u v j) * e.BZ z (-e.u v (j+1)) * Limit.s z (e.u v j) ^ (2*L) /
    Limit.s z (2*e.u v j + I)

def outerZ (z v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.bZ z e.plus (-e.u v (i+(m-l))) / e.bZ z e.plus (e.u v (i+l+1))
def innerZ (z v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.bZ z e.minus (-e.u v (i+l)) / e.bZ z e.minus (e.u v (i+(m-1-l)))
def prefactorZ (z v : ℂ) (i m : ℕ) :=
  e.rZ z v i * Limit.s z (2*e.u v i + m*I) *
    (∏ l ∈ range m, e.bZ z e.minus (e.u v (i+l)) * e.bZ z e.plus (e.u v (i+l+1))) /
    ∏ l ∈ range (m+1), e.BZ z (-e.u v (i+l))
def weightZ (z v : ℂ) (i m : ℕ) : Weight m :=
  fun a b => e.prefactorZ z v i m * e.outerZ z v i m a.val * e.innerZ z v i m b.val
def basicZ (z : ℂ) (L : ℕ) (v : ℂ) :=
  spinMatrix (Limit.opFull (List.finRange L) z I (Limit.ratio z 1 e.plus) (Limit.ratio z 1 e.minus) v)
def fusedZ (z : ℂ) (L : ℕ) (v : ℂ) (i m : ℕ) :=
  transferZ L z (e.u v i) (e.weightZ z v i m)

def b := e.bZ 0
def B := e.BZ 0
def coeff := e.coeffZ 0
def edge := e.edgeZ 0
def lower := e.lowerZ 0
def upper := e.upperZ 0
def weight := e.weightZ 0
def basic := e.basicZ 0
def fused := e.fusedZ 0
def spec (L : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  Fusion.value (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v)
def P (L D : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  e.spec L τ v 0 D * e.spec L τ v 1 D / (e.edge L v 0 * e.edge L v D)

def normalizedProduct (L M N D : ℕ) (v : ℂ) :=
  ((e.coeff v 0 * e.coeff v D)⁻¹ * ((Product.Rational.scalar (D-1) I v ^ L)⁻¹)^2) •
    (transferZ L 0 (v+I) (e.weight v 1 M) * transferZ L 0 v (e.weight v 0 N))

def pMatrix (L M : ℕ) (v : ℂ) := e.normalizedProduct L (M+1) (M+1) (M+2) v

def Step (L : ℕ) (v : ℂ) (i m : ℕ) : Prop :=
  e.lower L v (i+m+1) • e.fused L v i (m+2) =
    e.basic L (e.u v (i+m+1)) * e.fused L v i (m+1) -
      e.upper L v (i+m+1) • e.fused L v i m

def Initial (L : ℕ) (v : ℂ) (i : ℕ) : Prop :=
  e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) ∧
    e.lower L v i • e.fused L v i 1 = e.edge L v i • e.basic L (e.u v i)

def Eigen (L : ℕ) (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ u, e.basic L u *ᵥ x.ofLp = τ u • x.ofLp

theorem u_zero (v : ℂ) : e.u v 0 = v := by simp [u]
theorem u_succ (v : ℂ) (j : ℕ) : e.u v (j+1) = e.u v j + I := by simp [u,add_mul,add_assoc]
theorem u_re (v : ℂ) (j : ℕ) : (e.u v j).re = v.re := by simp [u]

theorem b_ne (g : ℝ) (hv : v.re ≠ 0) : e.b g v ≠ 0 := by
  simp only [b,bZ,Q.boundary,Limit.s_zero,Limit.c_zero,id_eq]
  intro hz
  have h : (2*(g:ℂ))*v = I := by
    simpa using (div_eq_iff I_ne_zero).mp (sub_eq_zero.mp hz).symm
  have hr := congrArg Complex.re h
  simp [hv] at hr
  apply I_ne_zero
  rw [← h,hr]
  simp

theorem B_ne (hv : v.re ≠ 0) : e.B v ≠ 0 := mul_ne_zero (e.b_ne _ hv) (e.b_ne _ hv)
theorem reflected_ne (hv : v.re ≠ 0) (j : ℕ) : e.B (-e.u v j) ≠ 0 :=
  e.B_ne (by simp [e.u_re,hv])
theorem pivot_ne (hv : v.re ≠ 0) (j : ℕ) : 2*e.u v j + I ≠ 0 := by
  intro he
  apply hv
  simpa [e.u_re] using congrArg Complex.re he
theorem bulk_ne (hv : v.re ≠ 0) (j : ℕ) : e.u v j ≠ 0 := by
  intro he
  exact hv (by simpa [e.u_re] using congrArg Complex.re he)
theorem coeff_ne (hv : v.re ≠ 0) (j : ℕ) : e.coeff v j ≠ 0 := by
  simp only [coeff,coeffZ,Limit.s_zero,id_eq]
  refine div_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr ?_) (mul_ne_zero two_ne_zero
    (e.bulk_ne hv j))) (e.reflected_ne hv j)
  exact fun k _ => div_ne_zero (e.B_ne (by rwa [e.u_re])) (e.reflected_ne hv k)

theorem edge_ne (hv : v.re ≠ 0) (L j : ℕ) : e.edge L v j ≠ 0 := by
  simp only [edge,edgeZ,Limit.s_zero,id_eq]
  exact mul_ne_zero (e.coeff_ne hv j) (pow_ne_zero _ (e.bulk_ne hv j))

theorem lower_ne (hv : v.re ≠ 0) (L j : ℕ) : e.lower L v j ≠ 0 := by
  simp only [lower,lowerZ,Limit.s_zero,id_eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (e.bulk_ne hv j))
    (e.reflected_ne hv (j+1))) (pow_ne_zero _ (e.bulk_ne hv j))) (e.pivot_ne hv j)

theorem balance (hv : v.re ≠ 0) (L j : ℕ) :
    e.lower L v j * e.edge L v (j+1) = e.upper L v j * e.edge L v j := by
  have hn : e.BZ 0 (-e.u v (j+1)) ≠ 0 := e.reflected_ne hv (j+1)
  have hr : e.rZ 0 v (j+1) = e.rZ 0 v j * (e.BZ 0 (e.u v j) / e.BZ 0 (-e.u v j)) :=
    prod_range_succ _ _
  rw [lower,lowerZ,upper,upperZ,edge,edgeZ,edgeZ,coeffZ,coeffZ,hr]
  field_simp

#print axioms rowZ_scale
#print axioms transferZ_scale
#print axioms transferZ_cont
#print axioms b_ne
#print axioms lower_ne
#print axioms balance
end RatEnds
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
