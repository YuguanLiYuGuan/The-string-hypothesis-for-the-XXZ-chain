import XXZ.PhaseFourSiteFusionOne

/-! Scalar normalization in step60_literature §§2–4 and
step65_station §1.1. See Zhou, hep-th/9510095, Theorem 1 and
Appendix B, and Nepomechie, hep-th/0110116, (3.3)–(3.13).
The local gates are in the symmetric tensor basis of sums.
sinh(2u+jη) is denoted by b j. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Zhou
open Bethe Step37 Step60.Fusion

variable {n : ℕ} {η u : ℂ} {θ : FcSite n}

structure Regular (η u : ℂ) (θ : FcSite n) : Prop where
  imag : η.re = 0
  nonzero : sinh η ≠ 0
  circle : ‖exp u‖ = 4
  sites : ∀ i, ‖θ i‖ ≤ 1/8

def b (η u : ℂ) (j : ℕ) := sinh (2*u+j*η)
def zeta (η u : ℂ) (j : ℕ) := -(b η u j*b η u (j+2))
def Z (η u : ℂ) (j : ℕ) := ∏ i ∈ range j, zeta η u (j+i)
def boundary (η u : ℂ) (j : ℕ) := ∏ i ∈ range j, -(b η u (j+i+1))^2
def K (η u : ℂ) (j : ℕ) := -(cshift η u j * cshift η u (j+1))
def g (n : ℕ) (η u : ℂ) (j : ℕ) := K η u j * sinh η^(2*(2*n))
def C (η u : ℂ) (θ : FcSite n) (j : ℕ) := sitePower θ (shift η u j)
def quantum (η u : ℂ) (θ : FcSite n) (j : ℕ) :=
  -(b η u (2*j)*b η u (2*j+4)) * cshift η u (j+1)^4 * C η u θ j * C η u θ (j+2)
def head (η u : ℂ) (j : ℕ) :=
  weight η u * (b η u j * cosh u / (b η u 0 * cshift η u j))

theorem b_even (η u : ℂ) (j : ℕ) :
    b η u (2*j) = 2*sinh (shift η u j)*cshift η u j := by
  rw [b,show 2*u+((2*j:ℕ):ℂ)*η = 2*shift η u j by unfold shift;push_cast;ring,
    sinh_two_mul,cshift]

theorem b_odd (η u : ℂ) (j : ℕ) :
    b η u (2*j+1) = sinh (2*shift η u j+η) := by
  rw [b,shift]
  congr 1
  push_cast;ring

namespace Regular

variable (h : Regular η u θ)
include h

theorem re : 0 < u.re := by linarith [(center_bounds h.circle).1]

theorem c_ne (j : ℕ) : cshift η u j ≠ 0 := cosh_right (shift_pos h.imag.ge h.re j)

theorem b_ne (j : ℕ) : b η u j ≠ 0 :=
  sinh_right (shift_pos h.imag.ge (show 0 < (2*u).re by rw [two_mul,add_re];linarith [h.re]) j)

theorem zeta_ne (j : ℕ) : zeta η u j ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (h.b_ne _) (h.b_ne _))

theorem Z_ne (j : ℕ) : Z η u j ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => h.zeta_ne _

theorem K_ne (j : ℕ) : K η u j ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (h.c_ne _) (h.c_ne _))

theorem g_ne (j : ℕ) : g n η u j ≠ 0 := mul_ne_zero (h.K_ne j) (pow_ne_zero _ h.nonzero)

theorem d_ne (j : ℕ) : d η u θ j ≠ 0 := d_regular h.imag h.nonzero h.circle h.sites j

theorem weight_ne : weight η u ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h.nonzero) (sinh_right h.re)) (cosh_right h.re)

theorem head_ne (j : ℕ) : head η u j ≠ 0 :=
  mul_ne_zero h.weight_ne (div_ne_zero (mul_ne_zero (h.b_ne _) (cosh_right h.re))
    (mul_ne_zero (h.b_ne _) (h.c_ne _)))

theorem row (j k : ℕ) :
    ∏ i ∈ range k, (-(b η u (j+i+1))^2)/zeta η u (j+i) =
      (b η u (j+1) * b η u (j+k))/(b η u j * b η u (j+k+1)) := by
  induction k with
  | zero =>
    have := h.b_ne j
    have := h.b_ne (j+1)
    simp only [prod_range_zero,Nat.add_zero]
    field_simp
  | succ k ih =>
    have h₀ := h.b_ne j
    have h₁ := h.b_ne (j+k)
    have h₂ := h.b_ne (j+k+1)
    have h₃ := h.b_ne (j+k+2)
    rw [prod_range_succ,ih,zeta,←Nat.add_assoc j k 1]
    field_simp

theorem row_ratio (j : ℕ) :
    boundary η u j / Z η u j =
      b η u (j+1) * b η u (2*j) / (b η u j * b η u (2*j+1)) := by
  rw [boundary,Z,←prod_div_distrib,h.row,two_mul]

theorem cancel (j : ℕ) :
    boundary η u j * K η u j * C η u θ j * head η u j =
      Z η u j * g n η u j * d η u θ j * head η u (j+1) := by
  have hb := h.b_ne j
  have hc := h.b_ne 0
  have he := h.b_ne (2*j+1)
  have hf := h.c_ne j
  have hg := h.c_ne (j+1)
  have hn := h.nonzero
  rw [(div_eq_iff (h.Z_ne j)).mp (h.row_ratio j),b_even,g,d,numeratorD,normDen,
    ←b_odd,←shift_succ,←show cshift η u (j+1) = cosh (shift η u (j+1)) from rfl,
    head,head,C]
  field_simp

theorem determinant (j : ℕ) :
    quantum η u θ j / zeta η u (2*j+1) =
      g n η u j * g n η u (j+1) * d η u θ j * a η u θ (j+1) := by
  have hn := h.nonzero
  have hb := h.b_ne (2*j+1)
  have hc := h.b_ne (2*j+3)
  rw [quantum,zeta,show 2*j+4 = 2*(j+2) by omega,b_even,b_even,
    g,g,K,K,d,Fusion.a,numeratorD,numeratorA,normDen,normDen,←b_odd,←b_odd,
    show 2*(j+1)+1 = 2*j+3 by omega,←shift_succ,←shift_succ]
  unfold C cshift
  field_simp

end Regular
end XXZ.Step61.Site.Fusion.Zhou

end

/-! Nepomechie (3.10) after substitution of the free-end
parameters and the opposite inhomogeneities. To avoid a special
definition at level zero, raw M denotes C₀° times t^(M/2).
The same C₀° multiplies each of the three terms. -/
noncomputable section
open Complex Finset
namespace XXZ.Step61.Site.Fusion.Zhou
open Bethe Step37

variable {n : ℕ} {η u : ℂ} {θ : FcSite n}

def common (η u : ℂ) (θ : FcSite n) (M : ℕ) :=
  ∏ j ∈ range M, boundary η u j * K η u j * C η u θ j

def raw (η u : ℂ) (θ : FcSite n) (M : ℕ) :=
  common η u θ M • auxTrace M η u θ

def scalar (η u : ℂ) (θ : FcSite n) (M : ℕ) :=
  ∏ j ∈ range M, Z η u j * g n η u j * d η u θ j

/-- Specialized (3.10), with j=(m+1)/2 and k=m−1. The transfer
on the right is the actual inhomogeneous physical spin-1/2 row. -/
def Recurrence (η : ℂ) (θ : FcSite n) : Prop :=
  ∀ u : ℂ, ‖exp u‖ = 4 → ∀ k : ℕ,
    raw η u θ (k+2) = Z η u (k+1) •
      (raw η u θ (k+1) * (g n η u (k+1) •
         inhomogeneousSectorTransfer (2*n) n η θ (shift η u (k+1))) -
        (quantum η u θ k / zeta η u (2*k+1) * Z η u k) • raw η u θ k)

theorem next (η u : ℂ) (θ : FcSite n) (j : ℕ) :
    scalar η u θ (j+1) = scalar η u θ j * (Z η u j * g n η u j * d η u θ j) :=
  prod_range_succ _ _

namespace Regular
variable (h : Regular η u θ)
include h

theorem scalar_ne (j : ℕ) : scalar η u θ j ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (mul_ne_zero (h.Z_ne i) (h.g_ne i)) (h.d_ne i)

theorem factor (j : ℕ) :
    weight η u * common η u θ j = scalar η u θ j * head η u j := by
  induction j with
  | zero =>
    have hb := h.b_ne 0
    have hc := cosh_right h.re
    simp only [common,scalar,range_zero,prod_empty,mul_one,one_mul,head,cshift,shift_zero,
      div_self (mul_ne_zero hb hc)]
  | succ j ih =>
    have he : common η u θ (j+1) =
        common η u θ j * (boundary η u j * K η u j * C η u θ j) := prod_range_succ _ _
    rw [he,next,←mul_assoc,ih,mul_assoc,mul_comm (head _ _ _),h.cancel];ring

theorem scaled (j : ℕ) :
    weight η u • raw η u θ j = scalar η u θ j • amplitude j η u θ := by
  rw [raw,smul_smul,h.factor,amplitude,smul_smul]
  have he : head η u j =
      weight η u * (sinh (2*u+j*η) * cosh u / (sinh (2*u) * cshift η u j)) := by
    simp [head,b]
  rw [he]

theorem lower (k : ℕ) :
    Z η u (k+1) * ((quantum η u θ k / zeta η u (2*k+1) * Z η u k) * scalar η u θ k) =
      (Z η u (k+1) * (scalar η u θ (k+1) * g n η u (k+1))) * a η u θ (k+1) := by
  rw [h.determinant,next]
  ring

end Regular

theorem Recurrence.hierarchy (hr : Recurrence η θ) (hi : η.re = 0) (hs : sinh η ≠ 0)
    (hθ : ∀ i, ‖θ i‖ ≤ 1/8) : Hierarchy η θ := by
  intro u hu k
  have h : Regular η u θ := ⟨hi,hs,hu,hθ⟩
  have he := congrArg (fun M : FcMat n => weight η u • M) (hr u hu k)

  rw [h.scaled,smul_comm (weight _ _) (Z _ _ _),smul_sub,←Matrix.smul_mul,h.scaled,
    smul_comm (weight _ _) (_ * Z _ _ _),h.scaled,Matrix.smul_mul,Matrix.mul_smul,
    smul_sub] at he
  simp only [smul_smul] at he
  rw [h.lower, next η u θ (k+1),show scalar η u θ (k+1) *
      (Z η u (k+1) * g n η u (k+1) * d η u θ (k+1)) =
      (Z η u (k+1) * (scalar η u θ (k+1) * g n η u (k+1))) * d η u θ (k+1) by ring] at he
  apply smul_right_injective _ (mul_ne_zero (h.Z_ne (k+1))
    (mul_ne_zero (h.scalar_ne (k+1)) (h.g_ne (k+1))))
  dsimp only
  rw [smul_sub,smul_smul,smul_smul]
  exact he

end XXZ.Step61.Site.Fusion.Zhou

end


