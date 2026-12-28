import XXZ.PhaseThreeSaturatedBranch
import XXZ.PhaseThreeAxisGram

/-! A commuting family need not have simple energy levels.
A simple element of the family is enough to diagonalize all members. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Classical Topology
namespace XXZ.Step61.RealPoint
open Step33 Step37 Arithmetic.Axis Fixed.Comparison
variable {n : ℕ} {a : ℂ} {M : ℂ → Sq n ℂ} {U : Sq n ℂ} {b : Word n → ℂ}

theorem matrix_branch (h : Entry M a) (hU : Uᵀ * U = 1) (eq : M a * U = U * diagonal b)
    (sep : Function.Injective b) :
    ∃ (W : ℂ → Sq n ℂ), Entry W a ∧ W a = U ∧
      ∀ᶠ z in 𝓝 a, IsUnit (W z).det ∧
        ∃ e : Word n → ℂ, Function.Injective e ∧ M z * W z = W z * diagonal e := by
  choose f v ha h0 hc hv he using column h hU eq sep
  let W (z : ℂ) : Sq n ℂ := Matrix.of fun j i => v i z j
  have hw : Entry W a := fun j i => hc i j
  have hu : W a = U := Matrix.ext fun j i => congrFun (hv i) j
  have ne : (W a).det ≠ 0 := by
    rw [hu]
    exact Matrix.det_ne_zero_of_left_inverse hU
  have cv (i j : Word n) : ∀ᶠ z in 𝓝 a, f i z = f j z → i=j := by
    by_cases h : i=j
    · exact Eventually.of_forall fun _ _ => h
    have ne : f i a ≠ f j a := by rw [h0,h0]; exact sep.ne h
    filter_upwards [((ha i).continuousAt.ne_iff_eventually_ne (ha j).continuousAt).mp ne]
      with z hz e
    exact (hz e).elim
  refine ⟨W,hw,hu,?_⟩
  filter_upwards [(Step22.analytic_det hw).continuousAt.eventually_ne ne,
    eventually_all.mpr he,eventually_all.mpr (fun i => eventually_all.mpr (cv i))] with z nz ez sz
  refine ⟨isUnit_iff_ne_zero.mpr nz,fun i => f i z,fun {i j} => sz i j,?_⟩
  apply Matrix.ext
  intro j i
  rw [Matrix.mul_diagonal]
  exact (congrFun (ez i) j).trans (mul_comm _ _)

theorem diagonalizes {A T W : Sq n ℂ} {e : Word n → ℂ}
    (hw : IsUnit W.det) (he : Function.Injective e) (hm : A*W=W*diagonal e)
    (hc : A*T=T*A) :
    T*W=W*diagonal (fun i => (W⁻¹*T*W) i i) := by
  have hwl := Matrix.nonsing_inv_mul W hw
  have hwr := Matrix.mul_nonsing_inv W hw
  have ha : W⁻¹*A=diagonal e*W⁻¹ := by
    have h : W⁻¹*A*W=diagonal e := by rw [Matrix.mul_assoc,hm,←Matrix.mul_assoc,hwl,one_mul]
    rw [←h,Matrix.mul_assoc _ W W⁻¹,hwr,mul_one]
  have hd : diagonal e * (W⁻¹*T*W) = W⁻¹*T*W*diagonal e := by
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←ha,Matrix.mul_assoc W⁻¹ A T,hc,
      ←Matrix.mul_assoc W⁻¹,Matrix.mul_assoc _ A W,hm,←Matrix.mul_assoc]
  have hf : W⁻¹*T*W=diagonal (fun i => (W⁻¹*T*W) i i) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i=j
    · subst j; rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij]
    have h := congrArg (fun B : Sq n ℂ => B i j) hd
    rw [diagonal_mul,mul_diagonal] at h
    exact (mul_eq_zero.mp (show (e i-e j)*(W⁻¹*T*W) i j=0 by
      rw [sub_mul,h,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr (he.ne hij))
  rw [←hf,←Matrix.mul_assoc,←Matrix.mul_assoc,hwr,one_mul]

def eigen (U : Sq n ℂ) (W A : ℂ → Sq n ℂ) (z : ℂ) (i : Word n) :=
  (Uᵀ * A z * W z) i i / (Uᵀ * W z) i i

theorem common {W A : ℂ → Sq n ℂ} (hU : Uᵀ * U = 1)
    (hw : Entry W a) (hu : W a = U) (ha : Entry A a)
    (diag : ∀ᶠ z in 𝓝 a, ∃ e, A z*W z = W z * diagonal e) :
    (∀ i, AnalyticAt ℂ (fun z => eigen U W A z i) a) ∧
    ∀ᶠ z in 𝓝 a, A z*W z = W z*diagonal (eigen U W A z) := by
  have c : Entry (fun _ => Uᵀ) a := fun _ _ => analyticAt_const
  have nz (i : Word n) : (Uᵀ * W a) i i ≠ 0 := by rw [hu,hU]; simp
  refine ⟨fun i => ((c.mul ha).mul hw i i).div (c.mul hw i i) (nz i),?_⟩
  filter_upwards [diag,eventually_all.mpr fun i =>
    (c.mul hw i i).continuousAt.eventually_ne (nz i)] with z hz hne
  obtain ⟨e,he⟩ := hz
  have hh : eigen U W A z = e := by
    funext i
    rw [eigen,Matrix.mul_assoc,he,←Matrix.mul_assoc,mul_diagonal,mul_div_cancel_left₀ _ (hne i)]
  rw [hh,he]

end XXZ.Step61.RealPoint

