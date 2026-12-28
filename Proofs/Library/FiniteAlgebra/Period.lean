import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Step 60, literature §1. In the project's normalization L = 2n.
Translation by sη multiplies sinh and cosh by the same sign. The
boundary factors of the two products therefore agree, without dividing
by any hyperbolic factor. -/

noncomputable section
open Finset Complex
open scoped Real
namespace XXZ.Step60.Fusion

def a (n : ℕ) (η u : ℂ) :=
  2 * sinh (u+η) * cosh u * sinh (u+η)^(2*(2*n)) /
    (sinh (2*u+η) * sinh η^(2*(2*n)))

def d (n : ℕ) (η u : ℂ) :=
  2 * sinh u * cosh (u+η) * sinh u^(2*(2*n)) /
    (sinh (2*u+η) * sinh η^(2*(2*n)))

theorem d_eq_a (n : ℕ) (η u : ℂ) : d n η u = a n η (-u-η) := by
  rw [d,a,sub_add_cancel,show -u-η = -(u+η) by ring,
    show 2 * (-(u+η)) + η = -(2*u+η) by ring,sinh_neg,cosh_neg,sinh_neg,
    pow_mul (-sinh u),neg_sq,← pow_mul]
  ring

private theorem translate (f : ℂ → ℂ) (hf : ∀ z, f (z + π*I) = -f z) (r : ℕ) (u : ℂ) :
    f (u + (r:ℂ)*π*I) = (-1:ℂ)^r * f u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show u + ((r+1:ℕ):ℂ)*π*I = u + (r:ℂ)*π*I + π*I by push_cast; ring,hf,ih,pow_succ]
    ring

private theorem sign_sq (r : ℕ) : ((-1:ℂ)^r)^2 = 1 := by
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

variable {s : ℕ}

theorem period (η u : ℂ) (hp : ∃ r : ℕ, (s:ℂ)*η = (r:ℂ)*π*I) (i : ℕ) :
    sinh (u+((i+s:ℕ):ℂ)*η+η/2)^2 = sinh (u+i*η+η/2)^2 := by
  obtain ⟨r,hr⟩ := hp
  rw [show u+((i+s:ℕ):ℂ)*η+η/2 = (u+i*η+η/2) + (s:ℂ)*η by push_cast; ring,
    hr,translate sinh sinh_add_pi_mul_I,mul_pow,sign_sq,one_mul]

private theorem product_shift (hs : 2 ≤ s) (η u : ℂ) {r : ℕ}
    (hr : (s:ℂ)*η = (r:ℂ)*π*I)
    (f : ℂ → ℂ) (hf : ∀ z, f (z + π*I) = -f z) :
    (∏ j ∈ range s, f (u+((j+1:ℕ):ℂ)*η+η)) =
      (-1:ℂ)^r * ∏ j ∈ range s, f (u+((j+1:ℕ):ℂ)*η) := by
  let g (j : ℕ) := f (u+((j+1:ℕ):ℂ)*η)
  have h (j : ℕ) : f (u+((j+1:ℕ):ℂ)*η+η) = g (j+1) := by
    unfold g
    congr 1
    push_cast
    ring
  have he : g s = (-1:ℂ)^r * g 0 := by
    unfold g
    rw [show u+((s+1:ℕ):ℂ)*η = (u+((0+1:ℕ):ℂ)*η) + (s:ℂ)*η by push_cast; ring,
      hr,translate f hf]
  simp_rw [h]
  change (∏ j ∈ range s, g (j+1)) = (-1:ℂ)^r * ∏ j ∈ range s, g j
  obtain _|s := s
  · omega
  rw [prod_range_succ (fun j => g (j+1)),prod_range_succ' g,he]
  ring

theorem prod_equal (n : ℕ) (hs : 2 ≤ s) (η u : ℂ)
    (hp : ∃ r : ℕ, (s:ℂ)*η = (r:ℂ)*π*I) :
    (∏ j ∈ range s, a n η (u+((j+1:ℕ):ℂ)*η)) =
      ∏ j ∈ range s, d n η (u+((j+1:ℕ):ℂ)*η) := by
  obtain ⟨r,hr⟩ := hp
  simp only [a,d,prod_div_distrib,prod_mul_distrib,prod_pow]
  rw [product_shift hs η u hr sinh sinh_add_pi_mul_I,
    product_shift hs η u hr cosh cosh_add_pi_mul_I,mul_pow,
    pow_mul ((-1:ℂ)^r),sign_sq,one_pow]
  ring

end XXZ.Step60.Fusion
