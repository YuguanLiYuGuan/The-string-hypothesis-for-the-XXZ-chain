import XXZ.PhaseFourGAngleSeries

/-! Step 69. The remainder functions along a fixed finite subtraction path. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

/-- Remainders are m − u x and v x − n. Lengths u,v are both positive. -/
structure Pair where
  u : ℕ
  v : ℕ
  m : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  det : v * m = u * n + 1

namespace Pair

def start : Pair := ⟨1,1,1,0,by decide,by decide,by decide⟩

variable (p : Pair)

def a (x : ℝ) : ℝ := p.m - p.u * x
def b (x : ℝ) : ℝ := p.v * x - p.n
def atStep (k : ℕ) (x : ℝ) : ℝ := term k p.u p.v (p.a x) (p.b x)
def Active (x : ℝ) : Prop := p.a x ∈ Ioo (0:ℝ) 1 ∧ p.b x ∈ Ioo (0:ℝ) 1

@[simp] theorem start_step (k : ℕ) : start.atStep k = summand k := by
  ext x
  simp [start, atStep, a, b, summand]

theorem start_active {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : start.Active x := by
  simp [start, Active, a, b, hx.1, hx.2, sub_pos.mpr hx.2]

theorem invariant (x : ℝ) : p.u * p.b x + p.v * p.a x = 1 := by
  have h : (p.v:ℝ)*p.m = (p.u:ℝ)*p.n + 1 := by exact_mod_cast p.det
  unfold a b
  linear_combination h

def left : Pair := ⟨p.u+p.v,p.v,p.m+p.n,p.n,by have := p.hv; omega,p.hv,
  by rw [mul_add, p.det, add_mul]; ring⟩

def right : Pair := ⟨p.u,p.v+p.u,p.m,p.n+p.m,p.hu,by have := p.hu; omega,
  by rw [add_mul, p.det, mul_add]; ring⟩

@[simp] theorem a_left (x : ℝ) : p.left.a x = p.a x - p.b x := by
  simp only [a,b,left,Nat.cast_add]
  ring

@[simp] theorem b_left (x : ℝ) : p.left.b x = p.b x := rfl
@[simp] theorem a_right (x : ℝ) : p.right.a x = p.a x := rfl
@[simp] theorem b_right (x : ℝ) : p.right.b x = p.b x - p.a x := by
  simp only [a,b,right,Nat.cast_add]
  ring

theorem active_left {x : ℝ} (hx : p.Active x) (h : p.b x < p.a x) : p.left.Active x := by
  rw [Active, a_left, b_left]
  exact ⟨⟨sub_pos.mpr h, (sub_le_self _ hx.2.1.le).trans_lt hx.1.2⟩,hx.2⟩

theorem active_right {x : ℝ} (hx : p.Active x) (h : p.a x < p.b x) : p.right.Active x := by
  rw [Active, a_right, b_right]
  exact ⟨hx.1,⟨sub_pos.mpr h, (sub_le_self _ hx.1.1.le).trans_lt hx.2.2⟩⟩

theorem step_left {x : ℝ} (h : p.b x < p.a x) (k : ℕ) :
    p.atStep (k+1) =ᶠ[𝓝 x] p.left.atStep k := by
  have ha : Continuous p.a := by unfold a; fun_prop
  have hb : Continuous p.b := by unfold b; fun_prop
  filter_upwards [hb.continuousAt.eventually_lt ha.continuousAt h] with y hy
  rw [atStep, term, ite_eq_left hy.le, atStep, a_left, b_left]
  rfl

theorem step_right {x : ℝ} (h : p.a x < p.b x) (k : ℕ) :
    p.atStep (k+1) =ᶠ[𝓝 x] p.right.atStep k := by
  have ha : Continuous p.a := by unfold a; fun_prop
  have hb : Continuous p.b := by unfold b; fun_prop
  filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt h] with y hy
  rw [atStep, term, ite_eq_right (not_le.mpr hy), atStep, a_right, b_right,
    term_swap k (p.v+p.u) p.u (sub_nonneg.mpr hy.le)]
  rfl

theorem no_tie {x : ℝ} (hx : Irrational x) : p.a x ≠ p.b x := by
  intro h
  apply hx.ne_rational (p.m+p.n : ℕ) (p.u+p.v : ℕ)
  push_cast
  have hu : 0 < (p.u:ℝ) := by exact_mod_cast p.hu
  apply (eq_div_iff (by positivity)).mpr
  unfold a b at h
  linear_combination -h

private theorem diffD {x : ℝ} {A B : ℝ → ℝ} (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (ha : A x ∈ Ioo (0:ℝ) 1) (hb : B x ∈ Ioo (0:ℝ) 1)
    (hlt : B x < A x) : DifferentiableAt ℝ (fun t => D (A t) (B t)) x := by
  have h1 := (hasDerivAt_H (Ioo_subset_Ico_self ha)).differentiableAt.comp x hA
  have h2 := (hasDerivAt_H (Ioo_subset_Ico_self hb)).differentiableAt.comp x hB
  have h3 := (hasDerivAt_H ⟨sub_nonneg.mpr hlt.le,
    (sub_le_self _ hb.1.le).trans_lt ha.2⟩).differentiableAt.comp x (hA.sub hB)
  exact (h1.sub h2).sub h3

theorem diff_zero {x : ℝ} (hx : p.Active x) (hne : p.a x ≠ p.b x) :
    DifferentiableAt ℝ (p.atStep 0) x := by
  have ha : DifferentiableAt ℝ p.a x := by unfold a; fun_prop
  have hb : DifferentiableAt ℝ p.b x := by unfold b; fun_prop
  rcases lt_or_gt_of_ne hne with h | h
  · apply ((diffD hb ha hx.2 hx.1 h).const_mul (w p.v p.u)).congr_of_eventuallyEq
    filter_upwards [ha.continuousAt.eventually_lt hb.continuousAt h] with y hy
    rw [atStep, term, ite_eq_right (not_le.mpr hy)]
  · apply ((diffD ha hb hx.1 hx.2 h).const_mul (w p.u p.v)).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.eventually_lt ha.continuousAt h] with y hy
    rw [atStep, term, ite_eq_left hy.le]

theorem diff_of_irrational {x : ℝ} (hx : p.Active x) (hi : Irrational x) (k : ℕ) :
    DifferentiableAt ℝ (p.atStep k) x := by
  induction k generalizing p with
  | zero => exact p.diff_zero hx (p.no_tie hi)
  | succ k ih =>
    rcases lt_or_gt_of_ne (p.no_tie hi) with h | h
    · exact (ih _ (p.active_right hx h)).congr_of_eventuallyEq (p.step_right h k)
    · exact (ih _ (p.active_left hx h)).congr_of_eventuallyEq (p.step_left h k)

end Pair

theorem differentiableAt_G_of_irrational {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hi : Irrational x) : DifferentiableAt ℝ G x := by
  have h (k : ℕ) : DifferentiableAt ℝ (summand k) x := by
    rw [← Pair.start_step]
    exact Pair.start.diff_of_irrational (Pair.start_active hx) hi k
  exact (hasDerivAt_G hx (g := fun k => deriv (summand k) x)
    fun k => (h k).hasDerivAt).differentiableAt

end XXZ.Step70.Angles
