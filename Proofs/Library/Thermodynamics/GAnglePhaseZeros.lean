import XXZ.PhaseFourGAnglePhaseLift
import Mathlib.Topology.MetricSpace.Contracting

/-! Step 70, step70_assignment.md §2. On a closed disc a complex
phase with Re p' ≥ c > 0 and |p'| ≤ C is injective. Solve p(z)=y
by applying the contraction mapping theorem to z-λ(p(z)-y).
This also gives the lower Lipschitz estimate. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace XXZ.Step70.Angles.Phase

structure Disc (p : ℂ → ℂ) (x : ℂ) (R c C : ℝ) : Prop where
  radius : 0 < R
  lower : 0 < c
  diff : ∀ z ∈ closedBall x R, DifferentiableAt ℂ p z
  re : ∀ z ∈ closedBall x R, c ≤ (deriv p z).re
  norm : ∀ z ∈ closedBall x R, ‖deriv p z‖ ≤ C

namespace Disc

variable {p : ℂ → ℂ} {x z w : ℂ} {R c C : ℝ}

def step (c C : ℝ) := c/C^2
def factor (c C : ℝ) := 1-step c C*c/2

def iterate (p : ℂ → ℂ) (y : ℂ) (c C : ℝ) (z : ℂ) :=
  z - (step c C:ℂ)*(p z-y)

theorem center (h : Disc p x R c C) : x ∈ closedBall x R := mem_closedBall_self h.radius.le

theorem ordered (h : Disc p x R c C) : c ≤ C :=
  ((h.re x h.center).trans (Complex.re_le_norm _)).trans (h.norm x h.center)

theorem upper (h : Disc p x R c C) : 0 < C := h.lower.trans_le h.ordered

theorem step_pos (h : Disc p x R c C) : 0 < step c C := div_pos h.lower (pow_pos h.upper _)

theorem factor_lt (h : Disc p x R c C) : factor c C < 1 :=
  sub_lt_self _ (half_pos (mul_pos h.step_pos h.lower))

theorem factor_nonneg (h : Disc p x R c C) : 0 ≤ factor c C := by
  have hb : step c C * c ≤ 1 := by
    rw [step,div_mul_eq_mul_div,div_le_one (pow_pos h.upper _),← sq]
    exact pow_le_pow_left₀ h.lower.le h.ordered 2
  unfold factor
  linarith

theorem derivative_bound (h : Disc p x R c C) (hz : z ∈ closedBall x R) :
    ‖1-(step c C:ℂ)*deriv p z‖ ≤ factor c C := by
  have hh (v : ℂ) : ‖1-(step c C:ℂ)*v‖^2 =
      1-2*step c C*v.re+(step c C)^2*‖v‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hu : step c C*C^2 = c := div_mul_cancel₀ _ (pow_ne_zero _ h.upper.ne')
  have h0 := mul_le_mul_of_nonneg_left (h.re z hz) h.step_pos.le
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.norm z hz) 2)
    (sq_nonneg (step c C))
  have h2 : (step c C)^2*C^2 = step c C*c := by rw [sq,mul_assoc,hu]
  rw [h2] at h1
  apply le_of_sq_le_sq _ h.factor_nonneg
  rw [hh,factor]
  nlinarith [sq_nonneg (step c C*c)]

theorem estimate (h : Disc p x R c C) (y : ℂ)
    (hz : z ∈ closedBall x R) (hw : w ∈ closedBall x R) :
    dist (iterate p y c C z) (iterate p y c C w) ≤ factor c C * dist z w := by
  have hd (a : ℂ) (ha : a ∈ closedBall x R) :
      HasDerivAt (iterate p y c C) (1-(step c C:ℂ)*deriv p a) a :=
    (hasDerivAt_id' a).sub (((h.diff a ha).hasDerivAt.sub_const y).const_mul _)
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_closedBall x R).norm_image_sub_le_of_norm_deriv_le
    (𝕜:=ℂ) (fun a ha => (hd a ha).differentiableAt) ?_ hw hz
  intro a ha
  rw [(hd a ha).deriv]
  exact h.derivative_bound ha

theorem upper_dist (h : Disc p x R c C)
    (hz : z ∈ closedBall x R) (hw : w ∈ closedBall x R) :
    dist (p z) (p w) ≤ C*dist z w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_closedBall x R).norm_image_sub_le_of_norm_deriv_le h.diff h.norm hw hz

theorem lower_dist (h : Disc p x R c C)
    (hz : z ∈ closedBall x R) (hw : w ∈ closedBall x R) :
    c/2*dist z w ≤ dist (p z) (p w) := by
  have he := h.estimate 0 hz hw
  have hu : z-w = iterate p 0 c C z - iterate p 0 c C w +
      (step c C:ℂ)*(p z-p w) := by
    unfold iterate
    ring
  have hb := norm_add_le (iterate p 0 c C z - iterate p 0 c C w) ((step c C:ℂ)*(p z-p w))
  rw [← hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.step_pos] at hb
  rw [dist_eq_norm,dist_eq_norm,factor] at he
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_mul_le_mul_left _ h.step_pos
  linarith

theorem injective (h : Disc p x R c C) : InjOn p (closedBall x R) := by
  intro z hz w hw he
  have hd := h.lower_dist hz hw
  rw [he,dist_self] at hd
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hd (half_pos h.lower))
    dist_nonneg)

theorem exists_eq (h : Disc p x R c C) {y : ℂ}
    (hy : dist (p x) y ≤ c/2*R) : ∃! z, z ∈ closedBall x R ∧ p z = y := by
  let F := iterate p y c C
  let S := closedBall x R
  have h1 : dist (F x) x ≤ step c C * (c/2*R) := by
    rw [dist_comm,dist_eq_norm,show x-F x = (step c C:ℂ)*(p x-y) by unfold F iterate; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.step_pos,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hy h.step_pos.le
  have h2 : MapsTo F S S := by
    intro z hz
    have hb := (h.estimate y hz h.center).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) h.factor_nonneg)
    refine mem_closedBall.mpr ((dist_triangle _ (F x) _).trans ((add_le_add hb h1).trans_eq ?_))
    unfold factor
    ring
  let K : ℝ≥0 := ⟨factor c C,h.factor_nonneg⟩
  have h3 : ContractingWith K (h2.restrict F S S) := by
    refine ⟨h.factor_lt,LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    exact h.estimate y z.property w.property
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete h2 h3
    h.center (edist_ne_top _ _)
  have he : p z = y := by
    change z-(step c C:ℂ)*(p z-y) = z at hf
    have h0 := sub_eq_self.mp hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast h.step_pos.ne'))
  exact ⟨z,⟨hz,he⟩,fun w hw => h.injective hw.1 hz (hw.2.trans he.symm)⟩

end Disc
end XXZ.Step70.Angles.Phase
end

/-! Step 70, step70_assignment.md §2. The half-integer condition
and a small imaginary part at the center locate a simple zero of
1+Ψ. A diameter smaller than one period excludes a second zero. -/
noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {σ n c C R : ℝ} {p f : ℂ → ℂ} {z w x : ℂ}

def exponential (σ n : ℝ) (p : ℂ → ℂ) (z : ℂ) :=
  Complex.exp ((σ:ℂ)*n*p z*(2*π*Complex.I))

theorem exponential_half (hs : σ = 1 ∨ σ = -1)
    {y : ℝ} {m : ℤ} (hy : n*y = m+(1:ℝ)/2) :
    Complex.exp ((σ:ℂ)*n*y*(2*π*Complex.I)) = -1 := by
  have h : σ*(σ*n*y*(2*π)) = (m+(1:ℝ)/2)*(2*π) := by
    rw [← hy]
    rcases hs with rfl|rfl <;> ring
  rw [show (σ:ℂ)*n*y*(2*π*Complex.I) = ((σ*n*y*(2*π):ℝ):ℂ)*Complex.I by
    push_cast; ring]
  exact exp_negative hs h

theorem exponential_equal (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (he : exponential σ n p z = exponential σ n p w)
    (hd : n*dist (p z) (p w) < 1) : p z = p w := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hπ : (2:ℂ)*π*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero
  have heq : (σ:ℂ)*n*(p z-p w) = m := by
    apply mul_right_cancel₀ hπ
    linear_combination hm
  have habs := congrArg norm heq
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hn,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul,
    ← dist_eq_norm,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] at habs
  have hm0 : |m| < (1:ℤ) := by
    have hv := habs.symm.trans_lt hd
    exact_mod_cast hv
  rw [abs_lt] at hm0
  have hm' : m = 0 := by omega
  rw [hm',Int.cast_zero] at heq
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (Complex.ofReal_ne_zero.mpr hn.ne')))

theorem Disc.simple (h : Disc p x R c C) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hz : z ∈ closedBall x R) (he : f =ᶠ[𝓝 z] exponential σ n p) :
    deriv (fun w => 1 + f w) z ≠ 0 := by
  have hp : deriv p z ≠ 0 := by
    have hd := h.lower.trans_le (h.re z hz)
    intro h0
    rw [h0,Complex.zero_re] at hd
    exact lt_irrefl _ hd
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hd := ((((h.diff z hz).hasDerivAt.const_mul ((σ:ℂ)*n)).mul_const
    (2*π*Complex.I)).cexp.congr_of_eventuallyEq he).const_add (1:ℂ)
  rw [hd.deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ)
      (Complex.ofReal_ne_zero.mpr hn.ne')) hp)
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero))

theorem Disc.one_zero (h : Disc p x R c C) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hsmall : n*C*(2*R) < 1) (hm : ∃ m : ℤ, n*(p x).re = m+(1:ℝ)/2)
    (he : ∀ z ∈ closedBall x R, f =ᶠ[𝓝 z] exponential σ n p)
    (hi : |(p x).im| ≤ c/2*R) :
    ∃ z ∈ closedBall x R, 1+f z = 0 ∧ deriv (fun w => 1+f w) z ≠ 0 ∧
      ∀ w ∈ closedBall x R, 1+f w = 0 → w = z := by
  obtain ⟨m,hm⟩ := hm
  have hy : dist (p x) ((p x).re:ℂ) ≤ c/2*R := by
    have heq : p x-((p x).re:ℂ) = ((p x).im:ℂ)*Complex.I := by
      rw [sub_eq_iff_eq_add',Complex.re_add_im]
    rw [dist_eq_norm,heq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hi
  obtain ⟨z,⟨hz,hp⟩,_⟩ := h.exists_eq hy
  have hneg : f z = -1 := by
    rw [(he z hz).self_of_nhds,exponential,hp]
    exact exponential_half hs hm
  refine ⟨z,hz,by rw [hneg,add_neg_cancel],h.simple hs hn hz (he z hz),?_⟩
  intro w hw h0
  have heq : exponential σ n p w = exponential σ n p z := by
    rw [← (he w hw).self_of_nhds,← (he z hz).self_of_nhds,hneg]
    exact (eq_neg_of_add_eq_zero_right h0)
  have hd : dist w z ≤ 2*R := by
    have hv := dist_triangle w x z
    rw [dist_comm x z] at hv
    linarith [mem_closedBall.mp hw,mem_closedBall.mp hz]
  apply h.injective hw hz
  apply exponential_equal hs hn heq
  rw [mul_assoc] at hsmall
  exact (mul_le_mul_of_nonneg_left ((h.upper_dist hw hz).trans
    (mul_le_mul_of_nonneg_left hd h.upper.le)) hn.le).trans_lt hsmall

end XXZ.Step70.Angles.Phase
end
