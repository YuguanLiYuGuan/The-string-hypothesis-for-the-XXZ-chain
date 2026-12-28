import XXZ.PhaseFourDetIsotropic
import XXZ.PhaseFourDetPositive
import Mathlib.LinearAlgebra.Matrix.Block

/-! Step 60 isotropic §4. In the two input blocks, scales on the
low coefficients of U and P run in descending order. On the output
side, only the first 2m rows carry powers of e. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic
open Finset Matrix
variable {n m : ℕ}

def exponent (m d j : ℕ) := if j < m then d-j else 0

def inputExponent (n m : ℕ) := m*(2*n-m+2)
def outputExponent (n m : ℕ) := m*(4*n-2*m+1)
def actualExponent (n m : ℕ) := m*(2*n-m-1)

theorem exponents (h : m ≤ n) :
    outputExponent n m = actualExponent n m + inputExponent n m := by
  unfold outputExponent actualExponent inputExponent
  by_cases hm : m = 0
  · simp [hm]
  rw [←Nat.mul_add]
  congr 1
  omega

theorem sum_exponent (h : m ≤ n) (d : ℕ) :
    ∑ j : Fin n, exponent m d j.val = ∑ j ∈ range m, (d-j) := by
  rw [Fin.sum_univ_eq_sum_range]
  refine (sum_subset (f:=exponent m d) (range_mono h) ?_).symm.trans ?_
  · intro j _ hj
    exact ite_eq_right (mt mem_range.mpr hj)
  exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)

theorem sum_inputs (h : m ≤ n) :
    (∑ j : Fin n, exponent m m j.val) +
    (∑ j : Fin n, exponent m (2*n-m+1) j.val) = inputExponent n m := by
  rw [sum_exponent h,sum_exponent h,←sum_range_reflect (fun j => m-j) m,
    ←sum_add_distrib]
  refine (sum_congr rfl (g:=fun _ => 2*n-m+2) ?_).trans ?_
  · intro i hi
    have := mem_range.mp hi
    omega
  simp [inputExponent]

theorem sum_outputs (h : m ≤ n) :
    (∑ j : Fin (n+n), exponent (2*m) (2*n) j.val) = outputExponent n m := by
  rw [sum_exponent (by omega : 2*m ≤ n+n),two_mul m,sum_range_add,
    ←sum_range_reflect (fun j => 2*n-j) m,←sum_add_distrib]
  refine (sum_congr rfl (g:=fun _ => 4*n-2*m+1) ?_).trans ?_
  · intro i hi
    have := mem_range.mp hi
    omega
  simp [outputExponent]

def scaling (n m d : ℕ) (e : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun j => e ^ exponent m d j.val)

theorem det_scaling (n m d : ℕ) (e : ℂ) :
    (scaling n m d e).det = e ^ (∑ j : Fin n, exponent m d j.val) := by
  rw [scaling,det_diagonal,Finset.prod_pow_eq_pow_sum]

end XXZ.Step65.Det.Isotropic

end

/-! Step 60 isotropic §§1,2,4. The differential of
(Q,T) = (UV,PV+RU) is block triangular before the input scaling.
Quotient and remainder use the monic divisor U(x₊)U(x₋). -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic
open Step37 Step37.FcWronskian Matrix Finset Polynomial
variable {n m : ℕ} {U V P R : ℂ[X]}

def factorMatrix (h : m ≤ n) (U V : ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  let e := finCongr (Nat.add_sub_of_le h)
  Matrix.reindex e e (sylvester U V m (n-m))

theorem det_factorMatrix (h : m ≤ n) (hu : U.IsMonicOfDegree m)
    (hv : V.IsMonicOfDegree (n-m)) :
    (factorMatrix h U V).det = res U V := by
  rw [factorMatrix,det_reindex_self]
  exact res_dim hu.2 hu.1 hv.1.le

abbrev Square (n : ℕ) := Matrix (Fin (n+n)) (Fin (n+n)) ℂ

def inputBasis (h : m ≤ n) (U V P R : ℂ[X]) (e : ℂ) : Square n :=
  let A := factorMatrix h U V
  let B := factorMatrix h P R
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (A * scaling n m m e) 0 (B * scaling n m m e)
      (A * scaling n m (2*n-m+1) e))

theorem det_inputBasis (h : m ≤ n) (hu : U.IsMonicOfDegree m)
    (hv : V.IsMonicOfDegree (n-m)) (P R : ℂ[X]) (e : ℂ) :
    (inputBasis h U V P R e).det = e ^ inputExponent n m * (res U V)^2 := by
  unfold inputBasis
  dsimp only
  rw [det_reindex_self,det_fromBlocks_zero₁₂,det_mul,det_mul,det_factorMatrix h hu hv,
    det_scaling,det_scaling,←sum_inputs h,pow_add]
  ring

def divisor (m : ℕ) (z : ℂ) (U : ℂ[X]) :=
  site m z (Sum.elim (fun i => U.coeff i.val) (fun _ => 0))

theorem divisor_monic (m : ℕ) (z : ℂ) (U : ℂ[X]) :
    (divisor m z U).IsMonicOfDegree (2*m) := by
  obtain ⟨h,k⟩ := site_leading m z (Sum.elim (fun i => U.coeff i.val) (fun _ => 0))
  exact ⟨k.trans (two_mul m).symm,h⟩

def outputBasis (n m : ℕ) (G : ℂ[X]) (e : ℂ) : Square n :=
  Matrix.of fun i j =>
    if j.val < 2*m then if i = j then e ^ (2*n-j.val) else 0
    else (G * X^(j.val-2*m)).coeff i.val

theorem det_outputBasis (h : m ≤ n) (hG : U.IsMonicOfDegree (2*m)) (e : ℂ) :
    (outputBasis n m U e).det = e ^ outputExponent n m := by
  have hu (j : Fin (n+n)) (hj : ¬j.val < 2*m) :
      (U * X^(j.val-2*m)).IsMonicOfDegree j.val := by
    refine ⟨?_,hG.2.mul (monic_X_pow _)⟩
    rw [natDegree_mul hG.2.ne_zero (pow_ne_zero _ X_ne_zero),hG.1,natDegree_X_pow]
    omega
  have ht : (outputBasis n m U e).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [outputBasis,Matrix.of_apply]
    split
    · rw [ite_eq_right hij.ne']
    · next hj =>
      exact coeff_eq_zero_of_natDegree_lt ((hu j hj).1.trans_lt hij)
  rw [det_of_isUpperTriangular ht,←sum_outputs h,←Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [outputBasis,Matrix.of_apply,exponent]
  split
  · rw [ite_eq_left rfl]
  · next hi =>
    have he := (hu i hi).2.leadingCoeff
    rw [←coeff_natDegree,(hu i hi).1] at he
    rw [he,pow_zero]

end XXZ.Step65.Det.Isotropic

end

/-! Step 60 isotropic §4. A nonsingular Jacobian after the two changes
of coordinates gives the stated order for the unmodified Jacobian.
Both changes are written as actual matrices. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic
open Polynomial Matrix Complex Filter
open scoped Topology
open Step37 Step37.FcWronskian Step61.Chart Step61.Site
variable {n m : ℕ} {u p V R : ℂ → ℂ[X]} {w : ℂ → Index n → ℂ}

def Regular (h : Branch n m w u p V R) : Prop :=
  ∃ D : ℂ → Square n,
    AnalyticAt ℂ (fun z => (D z).det) 0 ∧ (D 0).det ≠ 0 ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ),
      J (cosh z) (w z) *
          inputBasis h.range (small u z) (V z)
            (companion (p z) (2*n-m+1) (z^2)) (R z) (z^2) =
        outputBasis n m (divisor m (cosh z) (small u z)) (z^2) * D z

theorem Branch.resultant_ne (h : Branch n m w u p V R) :
    res (small u 0) (V 0) ≠ 0 := by
  have hn := h.central.unit_ne (mem_of_mem_nhds h.size).1.2
  simp only [small,zero_pow (by decide : (2:ℕ) ≠ 0)]
  intro he
  exact hn (by simp only [unitPart,he,mul_zero,zero_mul])

theorem Branch.jacobian (h : Branch n m w u p V R) (hr : Regular h) :
    meromorphicOrderAt (fun z => (J (cosh z) (w z)).det) 0 =
      (((2*(m*(2*n-m-1)):ℕ):ℤ):WithTop ℤ) := by
  obtain ⟨D,hD,h0,he⟩ := hr
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), (small u z).IsMonicOfDegree m := by
    filter_upwards [h.size] with z hz
    exact ⟨(natDegree_scaleRoots _ _).trans hz.1.1,(monic_scaleRoots_iff _).mpr hz.1.2⟩
  let r (z : ℂ) := res (small u z) (V z)
  have hV := h.size.mono fun _ hz => hz.2.1
  have ha : AnalyticAt ℂ r 0 := analytic_res h.small_family h.hv hs
    (hV.mono fun _ hz => hz.1.le)
  have hn : r 0 ≠ 0 := h.resultant_ne
  let f (z : ℂ) := (D z).det / r z ^ 2
  have hf : AnalyticAt ℂ f 0 := hD.div (ha.pow 2) (pow_ne_zero _ hn)
  have hx : f 0 ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hn)
  apply (PhaseThreeCount.order_local (2*actualExponent n m:ℕ) meromorphicOrderAt_id hf hx
    (J:=fun z => (J (cosh z) (w z)).det) ?_).2
  filter_upwards [he,hs.filter_mono nhdsWithin_le_nhds,hV.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with z hz hU hV' hr' hz'
  have hnz : z ≠ 0 := hz'
  have eq := congrArg Matrix.det hz
  rw [det_mul,det_mul,det_inputBasis h.range hU hV',
    det_outputBasis h.range (divisor_monic _ _ _),exponents h.range,pow_add] at eq
  rw [Pi.mul_apply,Pi.pow_apply,id_eq,zpow_natCast,pow_mul z 2]
  change _ = _ * ((D z).det / r z ^ 2)
  rw [←mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hr')).mpr
  apply mul_left_cancel₀ (pow_ne_zero (inputExponent n m) (pow_ne_zero 2 hnz))
  unfold r
  linear_combination eq

end XXZ.Step65.Det.Isotropic

end

noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site
open Polynomial Filter Finset
open scoped Topology

theorem atPositive_of_regular {n : ℕ}
    (k : Word n → ℕ) (H : ℂ → FcMat n) (w : Word n → ℂ → Index n → ℂ)
    (u p V R : Word n → ℂ → ℂ[X])
    (hh : ∀ᶠ z in 𝓝 (0:ℂ), IsUnit (H z).det)
    (hw : ∀ i, Coordinates 0 (fun z j => H z j i) (w i))
    (hb : ∀ i, Isotropic.Branch n (k i) (w i) (u i) (p i) (V i) (R i))
    (hr : ∀ i, Isotropic.Regular (hb i))
    (hc : ∀ j, j ≤ n → (univ.filter (fun i => k i = j)).card = Angle.dimension n j) :
    AtPositive n := ⟨k,H,w,u,p,V,R,hh,hw,hb,fun i => (hb i).jacobian (hr i),hc⟩

end XXZ.Step65.Det

end
