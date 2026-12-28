import AnnalsGibbs.OVIIIMatrix
import AnnalsGibbs.DVIIIModel

/-! The trigonometric model in the coordinate u_trig = i u.
The imaginary part of u is unchanged by the real shifts t.  To keep
both boundary ratios and the crossing factors regular at every level
it suffices to exclude sin (2 Im u) = 0.  Adapted from FuseVIIEdges
and FuseVIIMatrix with the new nonvanishing proof below. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Finset Complex Q.Generic Q.Generic.ABA
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

structure SineEnds where
  t : ℝ
  plus : ℝ
  minus : ℝ

namespace SineEnds
variable (e : SineEnds)

def η := (e.t : ℂ)
def ratio (g : ℝ) := -(2*(g:ℂ)) / sinh e.η
def u (v : ℂ) (j : ℕ) := v + j * e.η
def b (g : ℝ) := Q.boundary sinh cosh e.η g
def B := Q.ends sinh cosh e.η e.plus e.minus
def r (v : ℂ) (j : ℕ) := ∏ k ∈ range j, e.B (e.u v k) / e.B (-e.u v k)
def coeff (v : ℂ) (j : ℕ) := e.r v j * sinh (2*e.u v j) / e.B (-e.u v j)
def edge (L : ℕ) (v : ℂ) (j : ℕ) := e.coeff v j * sinh (e.u v j) ^ (2*L)
def upper (L : ℕ) (v : ℂ) (j : ℕ) :=
  sinh (2*e.u v (j+1)) * e.B (e.u v j) * sinh (e.u v (j+1)) ^ (2*L) /
    sinh (2*e.u v j + e.η)
def lower (L : ℕ) (v : ℂ) (j : ℕ) :=
  sinh (2*e.u v j) * e.B (-e.u v (j+1)) * sinh (e.u v j) ^ (2*L) /
    sinh (2*e.u v j + e.η)
def sample (f : ℂ → ℂ) (v : ℂ) (j : ℕ) := f (2*e.u v j - e.η)

theorem u_zero (v : ℂ) : e.u v 0 = v := by simp [u]
theorem u_succ (v : ℂ) (j : ℕ) : e.u v (j+1) = e.u v j + e.η := by
  simp [u,add_mul,add_assoc]

variable {v : ℂ}


theorem boundary_ratio (g : ℝ) (u : ℂ) :
    Open.b (e.ratio g) u = Q.boundary sinh cosh e.η g u := by
  unfold Open.b ratio Q.boundary
  simp only [div_eq_mul_inv]
  ring

theorem ratio_real (g : ℝ) : conj (e.ratio g) = e.ratio g := by
  simp [ratio,η,← sinh_conj,map_ofNat]

theorem sinh_ne_im (hv : Real.sin v.im ≠ 0) : sinh v ≠ 0 := by
  intro hz
  have hs : sin (v*I) = 0 := by rw [sin_mul_I,hz,zero_mul]
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hi := congrArg Complex.re hk
  simp at hi
  apply hv
  refine Real.sin_eq_zero_iff.mpr ⟨-k,?_⟩
  push_cast
  linarith

theorem b_ne (g : ℝ) (hv : Real.sin (2*v.im) ≠ 0) : e.b g v ≠ 0 := by
  rw [b,← e.boundary_ratio]
  intro hz
  have hc : cosh v = -(e.ratio g * sinh v) := eq_neg_of_add_eq_zero_left hz
  have he := congrArg (conj : ℂ → ℂ) hc
  rw [← cosh_conj,map_neg,map_mul,e.ratio_real,← sinh_conj] at he
  apply sinh_ne_im (v:=v-conj v) (by simpa [two_mul,sub_eq_add_neg] using hv)
  rw [sinh_sub,he,hc]
  ring

theorem B_ne (hv : Real.sin (2*v.im) ≠ 0) : e.B v ≠ 0 := mul_ne_zero (e.b_ne _ hv) (e.b_ne _ hv)

theorem u_im (v : ℂ) (j : ℕ) : (e.u v j).im = v.im := by simp [u,η]

theorem c_ne (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : sinh (2*e.u v j) ≠ 0 :=
  sinh_ne_im (by simpa [e.u_im] using hv)

theorem pivot_ne (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : sinh (2*e.u v j + e.η) ≠ 0 :=
  sinh_ne_im (by simpa [e.u_im,η] using hv)

theorem reflected_ne (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : e.B (-e.u v j) ≠ 0 :=
  e.B_ne (by simp [e.u_im,hv])

theorem coeff_ne (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : e.coeff v j ≠ 0 := by
  apply div_ne_zero _ (e.reflected_ne hv j)
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (e.c_ne hv j)
  exact fun k _ => div_ne_zero (e.B_ne (by rwa [e.u_im])) (e.reflected_ne hv k)


theorem bulk_ne (hv : Real.sin (2*v.im) ≠ 0) (j : ℕ) : sinh (e.u v j) ≠ 0 := by
  intro hz
  apply e.c_ne hv j
  rw [two_mul,sinh_add,hz]
  ring

theorem point_ne (M : ℕ) (y : ℝ) {x : ℝ} (hx : Real.sin x ≠ 0) :
    Real.sin (2*(Product.Sine.pt M e.t x y).im) ≠ 0 := by
  have h : 2*(Product.Sine.pt M e.t x y).im = -x := by
    simp [Product.Sine.pt,div_ofNat_im]
    ring
  simp [h,hx]

theorem edge_ne (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) : e.edge L v j ≠ 0 :=
  mul_ne_zero (e.coeff_ne hv j) (pow_ne_zero _ (e.bulk_ne hv j))

theorem lower_ne (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) : e.lower L v j ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (e.c_ne hv j) (e.reflected_ne hv (j+1)))
    (pow_ne_zero _ (e.bulk_ne hv j))) (e.pivot_ne hv j)

theorem balance (hv : Real.sin (2*v.im) ≠ 0) (L j : ℕ) :
    e.lower L v j * e.edge L v (j+1) = e.upper L v j * e.edge L v j := by
  have hn := e.reflected_ne hv (j+1)
  have hr : e.r v (j+1) = e.r v j * (e.B (e.u v j) / e.B (-e.u v j)) :=
    prod_range_succ _ _
  rw [lower,upper,edge,edge,coeff,coeff,hr]
  field_simp

variable {L N K : ℕ} {τ f : ℂ → ℂ}

theorem tq_at (hv : Real.sin (2*v.im) ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f) (j : ℕ) :
    τ (e.u v j) * e.sample f v (j+1) =
      e.upper L v j * e.sample f v j + e.lower L v j * e.sample f v (j+2) := by
  have ht := hf (e.u v j)
  simp only [Q.openEnds] at ht
  rw [upper,lower,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    eq_div_iff (e.pivot_ne hv j),mul_comm _ (sinh _),← mul_assoc]
  simp only [sample,e.u_succ,B,show ∀ z : ℂ, 2*z+2*e.η + -e.η = 2*z+e.η by intros; ring,
    show ∀ z : ℂ, 2*z+2*e.η+2*e.η + -e.η = 2*z+3*e.η by intros; ring,
    show ∀ z : ℂ, 2*(z+e.η) = 2*z+2*e.η by intros; ring, neg_add,sub_eq_add_neg] at ht ⊢
  exact ht

theorem recurrence (hv : Real.sin (2*v.im) ≠ 0)
    (hf : (Q.openEnds L N sinh cosh τ e.η e.plus e.minus).TQ f)
    (hq : ∀ j ≤ K+1, e.sample f v j ≠ 0) :
    Recurrence (e.sample f v) (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v) K :=
  ⟨hq,fun j _ => e.lower_ne hv L j,fun j _ => e.tq_at hv hf j,fun j _ => e.balance hv L j⟩


open Matrix Open
def outer (v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.b e.plus (-e.u v (i+(m-l))) / e.b e.plus (e.u v (i+l+1))

def inner (v : ℂ) (i m k : ℕ) :=
  ∏ l ∈ range k, e.b e.minus (-e.u v (i+l)) / e.b e.minus (e.u v (i+(m-1-l)))

def prefactor (v : ℂ) (i m : ℕ) :=
  e.r v i * sinh (2*e.u v i + m*e.η) *
    (∏ l ∈ range m, e.b e.minus (e.u v (i+l)) * e.b e.plus (e.u v (i+l+1))) /
    ∏ l ∈ range (m+1), e.B (-e.u v (i+l))

def weight (v : ℂ) (i m : ℕ) : Weight m :=
  fun k l => e.prefactor v i m * e.outer v i m k.val * e.inner v i m l.val

def fused (L : ℕ) (v : ℂ) (i m : ℕ) :=
  transfer L e.η (e.u v i) (e.weight v i m)

def basic (L : ℕ) (v : ℂ) :=
  spinMatrix (tau (List.finRange L) e.η 0 (e.ratio e.plus) (e.ratio e.minus) v)

def spec (L : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  value (e.edge L v) (τ ∘ e.u v) (e.upper L v) (e.lower L v)

/-- Ordinary levels and the last level use the same scalar h₀h_D. -/
def data (M N D : ℕ) (v : ℂ) : Data M N :=
  ⟨e.η,v,Step61.Site.Fusion.Spin.scalar (D-1) e.η v,
   (e.coeff v 0 * e.coeff v D)⁻¹,e.weight v 1 M,e.weight v 0 N⟩

theorem product (M N D L : ℕ) (v : ℂ) :
    e.edge L v 0 * e.edge L v (D+1) =
      (e.data M N (D+1) v).c⁻¹ * ((e.data M N (D+1) v).g^L)^2 := by
  simp only [data,edge,e.u_zero,inv_inv,Nat.add_sub_cancel]
  exact edge_product D L e.η v _ _

/-- The matrix recursion after dividing out the scalar normalization.
It makes no reference to eigenvectors, eigenvalues, Q or finite sums. -/
def Step (L : ℕ) (v : ℂ) (i m : ℕ) : Prop :=
  e.lower L v (i+m+1) • e.fused L v i (m+2) =
    e.basic L (e.u v (i+m+1)) * e.fused L v i (m+1) -
      e.upper L v (i+m+1) • e.fused L v i m

def Initial (L : ℕ) (v : ℂ) (i : ℕ) : Prop :=
  e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) ∧
    e.lower L v i • e.fused L v i 1 = e.edge L v i • e.basic L (e.u v i)

def Eigen (L : ℕ) (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ u, e.basic L u *ᵥ x.ofLp = τ u • x.ofLp


def P (L D : ℕ) (τ : ℂ → ℂ) (v : ℂ) :=
  e.spec L τ v 0 D * e.spec L τ v 1 D / (e.edge L v 0 * e.edge L v D)


def pMatrix (L M : ℕ) (v : ℂ) :=
  (e.data (M+1) (M+1) (M+2) v).normalizedProduct L

def Hierarchy (L D : ℕ) (v : ℂ) : Prop :=
  ∀ i ≤ 1, ∀ m, i+m+2 ≤ D → e.Step L v i m


#print axioms b_ne
#print axioms point_ne
#print axioms edge_ne
#print axioms lower_ne
#print axioms recurrence
#print axioms product
end SineEnds
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
