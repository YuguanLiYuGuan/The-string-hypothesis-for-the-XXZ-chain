import XXZ.PhaseThreePrimitiveWronskian
import XXZ.PhaseFourDetArguments

/-! Algebraic substitution for rational functions regular at w = 0.
An identity on a set of infinitely many scalar values of w determines
the series after clearing denominators. No analytic expansion is needed. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Det
open Polynomial (aeval aeval_C aeval_X)
variable {I : Type*} {w : I → ℂ}

def Represents (w : I → ℂ) (f : I → ℂ) (F : S) : Prop :=
  ∃ a b : Polynomial ℂ, aeval (X:S) b ≠ 0 ∧ aeval (X:S) b * F = aeval (X:S) a ∧
    ∀ u, b.eval (w u) * f u = a.eval (w u)

namespace Represents
variable {f g : I → ℂ} {F G : S}

theorem eq (hf : Represents w f F) (hg : Represents w g G)
    (hw : Set.Infinite (Set.range w)) (he : ∀ u, f u = g u) : F = G := by
  obtain ⟨a,b,hb,hF,hf⟩ := hf
  obtain ⟨c,d,hd,hG,hg⟩ := hg
  have h : d*a = b*c := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hw.mono
    rintro _ ⟨u,rfl⟩
    change (d*a).eval (w u) = (b*c).eval (w u)
    rw [Polynomial.eval_mul,Polynomial.eval_mul,← hf,← hg,he,mul_left_comm]
  apply mul_left_cancel₀ (mul_ne_zero hd hb)
  rw [mul_assoc,hF,mul_assoc,mul_left_comm (aeval (X:S) d) (aeval (X:S) b),hG,← map_mul,← map_mul,h]

theorem const (w : I → ℂ) (c : ℂ) : Represents w (fun _ => c) (C c) :=
  ⟨Polynomial.C c,1,by simp,by rw [map_one,one_mul,aeval_C]; rfl,fun _ => by simp⟩

theorem var (w : I → ℂ) : Represents w w X :=
  ⟨Polynomial.X,1,by simp,by simp,fun _ => by simp⟩

theorem congr (hf : Represents w f F) (he : ∀ u, f u = g u) (h : F = G) :
    Represents w g G := funext he ▸ h ▸ hf

theorem add (hf : Represents w f F) (hg : Represents w g G) :
    Represents w (fun u => f u + g u) (F+G) := by
  obtain ⟨a,b,hb,hF,hf⟩ := hf
  obtain ⟨c,d,hd,hG,hg⟩ := hg
  refine ⟨d*a+b*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,fun u => ?_⟩
  · simp only [map_add,map_mul,← hF,← hG]; ring
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,← hf,← hg]; ring

theorem mul (hf : Represents w f F) (hg : Represents w g G) :
    Represents w (fun u => f u * g u) (F*G) := by
  obtain ⟨a,b,hb,hF,hf⟩ := hf
  obtain ⟨c,d,hd,hG,hg⟩ := hg
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,fun u => ?_⟩
  · simp only [map_mul,← hF,← hG]; ring
  · simp only [Polynomial.eval_mul,← hf,← hg]; ring

theorem sub (hf : Represents w f F) (hg : Represents w g G) :
    Represents w (fun u => f u - g u) (F-G) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hf.add ((const w (-1)).mul hg)

theorem one (w : I → ℂ) : Represents w (fun _ => 1) 1 := by
  simpa using const w 1

theorem pow (hf : Represents w f F) (k : ℕ) :
    Represents w (fun u => f u ^ k) (F^k) := by
  induction k with
  | zero => simpa using one w
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem divide (hf : Represents w f F) (hg : Represents w g G)
    {H : S} {h : I → ℂ} (hG : G ≠ 0)
    (hm : G * H = F) (hu : ∀ u, g u * h u = f u) : Represents w h H := by
  obtain ⟨a,b,hb,hF,hf⟩ := hf
  obtain ⟨c,d,hd,hc,hg⟩ := hg
  refine ⟨d*a,b*c,by rw [map_mul,← hc]; exact mul_ne_zero hb (mul_ne_zero hd hG),?_,fun u => ?_⟩
  · rw [map_mul,map_mul,← hc,← hF,← hm]; ring
  · rw [Polynomial.eval_mul,Polynomial.eval_mul,← hg,← hf,← hu]; ring

theorem polynomial (hf : Represents w f F) (p : Polynomial ℂ) :
    Represents w (fun u => p.eval (f u)) (aeval F p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add,map_add]; exact hp.add hq
  | monomial j a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,aeval_X,aeval_C]
    exact (const w a).mul (hf.pow j)

theorem sum {ι : Type*} (s : Finset ι) {a : ι → I → ℂ} {b : ι → S}
    (h : ∀ j ∈ s, Represents w (a j) (b j)) :
    Represents w (fun u => ∑ j ∈ s, a j u) (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const w 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Represents
end XXZ.Step65.Det

/-! Step 65, the positive rapidity ray. The normalization of the two
sweeps is determined by the homogeneous six-vertex weights. -/

open Complex Matrix Finset
namespace XXZ.Step65.Det.Ray
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
variable {n : ℕ} {η : ℝ} {u : FcParameter}

def w (η : ℝ) (u : FcParameter) : ℂ := sinh u.val / (sinh η * cosh u.val)
def t (η : ℂ) (u : ℂ) : ℂ := sinh u / sinh (u+η)
def μ (η u : ℂ) : ℂ := sinh η * sinh u / cosh u
def E (η u : ℂ) : ℂ := cosh (u+η) / cosh u
def N (η u : ℂ) : ℂ := sinh (2*u+η) / (2 * sinh (u+η) * cosh u)
def A (n : ℕ) (e : ℕ → ℂ) (η u : ℂ) :=
  ∑ k ∈ range (2*(2*n)+1), e k * t η u ^ k
def row (n : ℕ) (e : ℕ → ℂ) (η u : ℂ) := N η u * A n e η u

theorem sn {r : ℝ} (hr : 0 < r) : sinh (r:ℂ) ≠ 0 := by
  rw [← ofReal_sinh,ofReal_ne_zero]
  exact (Real.sinh_pos_iff.mpr hr).ne'

theorem cn (r : ℝ) : cosh (r:ℂ) ≠ 0 := by
  rw [← ofReal_cosh,ofReal_ne_zero]
  exact (Real.cosh_pos r).ne'

theorem sn_add (hη : 0 < η) (u : FcParameter) : sinh ((u.val:ℂ)+η) ≠ 0 := by
  rw [←ofReal_add]; exact sn (add_pos u.property hη)

theorem cosh_nu (η : ℂ) : nu (cosh η) = sinh η ^ 2 := by
  unfold nu
  linear_combination cosh_sq_sub_sinh_sq η

theorem infinite (hη : 0 < η) : Set.Infinite (Set.range (w η)) := by
  apply ((Set.Ioi_infinite (0:ℝ)).image
      (show Set.InjOn (fun v : ℝ => sinh v / (sinh η * cosh v)) (Set.Ioi 0) from ?_)).mono
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  · intro a _ b _ he
    have e := (div_eq_div_iff (mul_ne_zero (sn hη) (cn a))
      (mul_ne_zero (sn hη) (cn b))).mp he
    have h : sinh ((a:ℂ)-b) = 0 := by
      rw [sinh_sub]
      apply mul_left_cancel₀ (sn hη)
      linear_combination e
    rw [←ofReal_sub,←ofReal_sinh,ofReal_eq_zero] at h
    exact sub_eq_zero.mp (Real.sinh_injective (h.trans Real.sinh_zero.symm))

theorem first (η u : ℂ) :
    s (u+η/2) - s (u-η/2) = sinh η * (2*sinh u*cosh u) := by
  rw [s_sub,show u+η/2-(u-η/2) = η by ring,show u+η/2+(u-η/2) = 2*u by ring,sinh_two_mul]

def C₀ (η u : ℂ) := alpha (cosh η) + cosh η * s u

theorem shifts (η u : ℂ) (hc : cosh u ≠ 0) :
    s (u+η/2) = C₀ η u + μ η u * (1+s u) ∧
    s (u-η/2) = C₀ η u - μ η u * (1+s u) := by
  have hs := argSum_eval u η
  rw [argSum,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_C] at hs
  have hh : μ η u * (1+s u) = sinh η * sinh u * cosh u := by
    rw [μ,s,show 1+sinh u^2 = cosh u^2 by linear_combination -cosh_sq_sub_sinh_sq u]
    field_simp
  rw [hh]
  unfold C₀ alpha
  constructor
  · linear_combination ((first η u)-hs)/2
  · linear_combination (-(first η u)-hs)/2

theorem scalar_A (hη : 0 < η) {v : Word n → ℂ} (hv : v ≠ 0) {e : ℕ → ℂ}
    (he : ∀ k, (transferCoeff n k).map (Series.eval (2*cosh η)) *ᵥ v = e k • v)
    {τ : FcParameter → ℂ} (ht : ∀ u : FcParameter,
      Step60.Fusion.T n η u.val *ᵥ v = τ u • v) (u : FcParameter) :
    A n e η u.val = (sinh η / sinh ((u.val:ℂ)+η))^(2*(2*n)) * τ u := by
  have hn := sn hη
  have hd := sn_add hη u
  let b := t η u.val
  let a := sinh η / sinh ((u.val:ℂ)+η)
  have hc : a^2 = 1 - 2 * cosh η * b + b^2 := by
    unfold a b t
    field_simp
    rw [sinh_add]
    linear_combination (sinh u.val)^2 * cosh_sq_sub_sinh_sq η -
      (sinh η)^2 * cosh_sq_sub_sinh_sq u.val
  have ha : a * (sinh ((u.val:ℂ)+η) / sinh η) = 1 := by unfold a; field_simp
  have hb : a * (sinh u.val / sinh η) = b := by unfold a b t; field_simp
  have eq : (∑ k ∈ range (2*(2*n)+1), b^k •
      (transferCoeff n k).map (Series.eval (2*cosh η))) =
      (transferPoly n).map (tr_ev (2*cosh η) b) := by
    ext i j
    rw [Matrix.map_apply,tr_ev_apply,
      Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (transfer_degree i j)),Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
    rfl
  have hh : (transferPoly n).map (tr_ev (2*cosh η) b) =
      a^(2*(2*n)) • Step60.Fusion.T n η u.val := by
    rw [tr_transferPoly_ev _ _ _ hc,Step60.Fusion.T,← transfer_eq_inhomogeneous,
      ← transfer_scale,ha,hb,mul_one]
  apply smul_left_injective ℂ hv
  have h := congrArg (fun M : FcMat n => M *ᵥ v) (eq.trans hh)
  simp only [sum_mulVec,smul_mulVec,he,ht,smul_smul] at h
  dsimp only
  rw [A,Finset.sum_smul]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (e k)]

end XXZ.Step65.Det.Ray
