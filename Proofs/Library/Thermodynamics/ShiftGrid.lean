import XXZ.PhaseFourLaw
import XXZ.PhaseThreeNearSigma
import Mathlib.Topology.Instances.Irrational

/-! Step 70 determinant §1. Choose an irrational angle avoiding the
finite resonances in X=2Δ, without any Diophantine hypothesis. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step70.Shift
open Arithmetic Arithmetic.Near Step37
variable {n : ℕ} {x y ε : ℝ}


def grid (n : ℕ) := ((Finset.range (n+1)).biUnion nodes)
def Avoids (n : ℕ) (ε x : ℝ) : Prop :=
  -2+ε ≤ x ∧ x ≤ 2-ε ∧ ∀ z ∈ grid n, ε ≤ |x-z|

private theorem in_gap (hx : -2 < x) (hy : y < 2) (hxy : x < y) :
    ∃ a ∈ Ioo (0:ℝ) 1, Irrational a ∧ x < 2*point a ∧ 2*point a < y := by
  have h₁ := angleOf_mem (show y/2 ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have h₂ := angleOf_mem (show x/2 ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have ht : angleOf (y/2) < angleOf (x/2) := by
    unfold angleOf
    exact div_lt_div_of_pos_right (arccos_lt_arccos (by linarith) (by linarith) (by linarith)) pi_pos
  obtain ⟨a,hi,hl,hu⟩ := exists_irrational_btwn ht
  have hm {a b : ℝ} (h : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) : point b < point a :=
    cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ha)
      (mul_le_of_le_one_right pi_pos.le hb) (mul_lt_mul_of_pos_left h pi_pos)
  have ho := hm hl h₁.1.le (hu.le.trans h₂.2.le)
  have he := hm hu (h₁.1.le.trans hl.le) h₂.2.le
  rw [point_angleOf (by constructor <;> linarith)] at ho
  rw [point_angleOf (by constructor <;> linarith)] at he
  exact ⟨a,⟨h₁.1.trans hl,hu.trans h₂.2⟩,hi,by linarith,by linarith⟩

theorem select (hε : 0 < ε) (hgrid : 8*ε < 4*(1/(n:ℝ)^2)^2)
    (hl : -2+4*ε < x) (hr : x < 2-4*ε) :
    ∃ a ∈ Ioo (0:ℝ) 1, Irrational a ∧ |2*point a-x| ≤ 3*ε ∧ Avoids n ε (2*point a) := by
  have he : ∀ z ∈ grid n, ∀ w ∈ grid n, |z-x| < 4*ε → |w-x| < 4*ε → z=w := by
    intro z hz w hw hz' hw'
    by_contra hn
    have hu := separation (D:=Finset.range (n+1)) (R:=(n:ℝ))
      (fun s hs => by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hs)) hz hw hn
    have ha := abs_sub_le z x w
    rw [abs_sub_comm x w] at ha
    linarith
  by_cases hp : ∃ z ∈ grid n, |z-x| < 4*ε ∧ x ≤ z
  · obtain ⟨z,hz,hd,hle⟩ := hp
    obtain ⟨a,ha,hi,h1,h2⟩ := in_gap (x:=x-3*ε) (y:=x-2*ε) (by linarith) (by linarith) (by linarith)
    refine ⟨a,ha,hi,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
    intro w hw
    by_contra! hh
    obtain ⟨ht,ht'⟩ := abs_lt.mp hh
    have := he z hz w hw hd (abs_lt.mpr ⟨by linarith,by linarith⟩)
    linarith
  obtain ⟨a,ha,hi,h1,h2⟩ := in_gap (x:=x+2*ε) (y:=x+3*ε) (by linarith) (by linarith) (by linarith)
  refine ⟨a,ha,hi,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith,?_⟩
  intro w hw
  by_contra! hh
  obtain ⟨ht,ht'⟩ := abs_lt.mp hh
  exact hp ⟨w,hw,abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith⟩

end XXZ.Step70.Shift

