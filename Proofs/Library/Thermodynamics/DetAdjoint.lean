import XXZ.PhaseFourDetAlgebra

/-! The divided-difference element is annihilated by the differences
of the two copies of the saturated algebra. This is the elementary
annihilator calculation from Stacks Project tag 0BWD, verified by
specialization to the positive-real spectrum and continuation. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site Step61.Fixed.Comparison Arithmetic.Axis
variable {n : ℕ} {α : ℂ}

namespace Projection

theorem scalar (p : Projection n) (z : ℂ) (A : FcMat n) (c : ℂ) (i : Word n) :
    p.coefficient z (c • A) i = p.coefficient z A i * c := by
  simp only [coefficient,coord,Matrix.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem commutes (p : Projection n) (z : ℂ) (i : Word n) {A : FcMat n}
    (h : p.InBasis z A) : Commute (p.member z i) A := by
  have he : (∑ j, p.coefficient z A j • p.member z j) = A := h
  show _ * _ = _ * _
  rw [←he,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun _ _ => by rw [Matrix.mul_smul,Matrix.smul_mul,(p.member_commute z _ _).eq]

theorem diagonalize (p : Projection n) (s : Frame n) (k : Word n)
    {E : Word n → FcMat n} (hm : ∀ i, E i ∈ fcAlgebra n (2*cosh s.η))
    (he : ∀ i j, E i *ᵥ s.basis j = if i = j then s.basis j else 0)
    (D : FcMat n) (hd : ∀ i j, D i j = p.coefficient s.η (E j) i) :
    ∃ d : Word n → ℂ, p.mult s.η k * D = D * diagonal d := by
  let A := p.member s.η k
  let a := fun j => s.basis.repr (A *ᵥ s.basis j) j
  have hs (j) : p.InBasis s.η (E j) := coord_span _ p.evaluate (hm j)
  have he' (j : Word n) (w : Word n → ℂ) :
      E j *ᵥ w = s.basis.repr w j • s.basis j := by
    conv_lhs => rhs; rw [←s.basis.sum_repr w]
    rw [mulVec_sum]
    simp only [mulVec_smul,he,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true]
  have ha (j : Word n) : A *ᵥ s.basis j = a j • s.basis j := by
    have hc : Commute A (E j) := p.commutes s.η k (hs j)
    exact calc
      A *ᵥ s.basis j = A *ᵥ (E j *ᵥ s.basis j) := by rw [he,ite_eq_left rfl]
      _ = E j *ᵥ (A *ᵥ s.basis j) := by rw [mulVec_mulVec,hc.eq,←mulVec_mulVec]
      _ = _ := he' _ _
  have hA (j) : p.member s.η k * E j = a j • E j := by
    apply sub_eq_zero.mp
    apply Step60.Fusion.zero_of_span _ s.basis s.basis.span_eq
    intro l
    rw [sub_mulVec,←mulVec_mulVec,smul_mulVec,he]
    split
    · subst l;rw [ha,sub_self]
    simp
  refine ⟨a,?_⟩
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,hd]
  have hx := congrFun (p.multiply s.η k (hs j)) i
  rw [hA,p.scalar] at hx
  rw [Matrix.mul_apply]
  simp_rw [hd]
  exact hx

end Projection

namespace Expansion
variable (e : Expansion n α) (p : Projection n)
attribute [local instance] Expansion.finite

theorem simultaneous (s : Frame n) (k : Word n) :
    ∃ (D : FcMat n) (a : Word n → ℂ), p.mult s.η k * D = D * diagonal a ∧
      e.entries p s.η = D * diagonal (fun j => jdet (s.line j)) * Dᵀ := by
  obtain ⟨E,hm,he,-⟩ := Projection.real_columns s
  let D : FcMat n := fun i j => p.coefficient s.η (E j) i
  obtain ⟨a,ha⟩ := p.diagonalize s k hm he D (fun _ _ => rfl)
  refine ⟨D,a,ha,?_⟩
  have hd {M : ℂ → FcMat n} {f : Line n → ℂ} (h : RealAction f M) (i) :
      p.coefficient s.η (M s.η) i = ∑ j, D i j * f (s.line j) := by
    rw [Projection.project s he h,p.coefficient_sum]
  have h (i j : Word n) :
      ∑ k, e.a k (s.line i) * e.b k (s.line j) = diagonal (fun j => jdet (s.line j)) i j :=
    (e.pairing _ _).symm.trans (pairDet_frame s i j)
  apply Matrix.ext
  intro i j
  change (∑ k, p.coefficient s.η (e.left k s.η) i * p.coefficient s.η (e.right k s.η) j) = _
  simp_rw [fun k => hd (e.first k).1,fun k => hd (e.second k).1]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [Matrix.mul_apply]
  simp only [mul_sum,sum_mul,←h,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem balanced_real (s : Frame n) (k : Word n) :
    p.mult s.η k * e.entries p s.η = e.entries p s.η * (p.mult s.η k)ᵀ := by
  obtain ⟨D,a,ha,hD⟩ := e.simultaneous p s k
  have hb := congrArg Matrix.transpose ha
  rw [transpose_mul,transpose_mul,diagonal_transpose] at hb
  let b := fun j => jdet (s.line j)
  have hc : diagonal a * diagonal b = diagonal b * diagonal a := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  rw [hD,←Matrix.mul_assoc,←Matrix.mul_assoc,ha,Matrix.mul_assoc D (diagonal a),hc,
    ←Matrix.mul_assoc D (diagonal b),Matrix.mul_assoc (D * _) (diagonal a),←hb,
    ←Matrix.mul_assoc]

theorem balanced (k : Word n) :
    p.mult α k * e.entries p α = e.entries p α * (p.mult α k)ᵀ := by
  let A := fun z => p.mult z k
  let B := e.entries p
  have ha : Entry A α := p.mult_analytic k α
  have hb : Entry B α := e.regular p
  have hc : Entry (fun z => (A z)ᵀ) α := fun i j => ha j i
  apply Matrix.ext
  intro i j
  have h : Meromorphic (fun z => (A z*B z) i j - (B z*(A z)ᵀ) i j) := by
    intro z
    have h1 : Entry A z := p.mult_analytic k z
    have h2 : Entries B := e.meromorphic p
    simp only [Matrix.mul_apply,transpose_apply]
    exact (MeromorphicAt.fun_sum (fun l _ => (h1 i l).meromorphicAt.mul (h2 l j z))).sub
      (MeromorphicAt.fun_sum (fun l _ => (h2 i l z).mul (h1 j l).meromorphicAt))
  have hz (x : ℝ) (hx : 0 < x) : (A x*B x) i j - (B x*(A x)ᵀ) i j = 0 := by
    obtain ⟨s,rfl⟩ := Step61.Fixed.Comparison.frame_exists n hx
    exact sub_eq_zero.mpr (congrArg (fun M : FcMat n => M i j) (e.balanced_real p s k))
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ha.mul hb i j).continuousAt.continuousWithinAt (s:={α}ᶜ))
    ((hb.mul hc i j).continuousAt.continuousWithinAt (s:={α}ᶜ))
    ((Step61.Site.ray h hz α).mono fun _ hx => sub_eq_zero.mp hx)

end Expansion
end XXZ.Step65.Det
