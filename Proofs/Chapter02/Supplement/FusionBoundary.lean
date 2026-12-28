import AFGLocal

/-! The product form of the two diagonal boundary matrices in
Proposition 2.6. The old formula has two ratios. Cancel their
denominators with disjoint subproducts of the common numerator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset
variable {s c v : ℂ → ℂ} {η : ℂ} {b g : ℝ}

def Kminus (f : ℂ → ℂ) (p : ℕ → ℂ) (m k : ℕ) :=
  (∏ r ∈ range k, f (-p r)) * ∏ r ∈ range (m-k), f (p r)

def Kplus (g : ℂ → ℂ) (p : ℕ → ℂ) (m k : ℕ) :=
  (∏ r ∈ range k, g (-p (m-r))) * ∏ r ∈ range (m-k), g (p (k+r+1))

private theorem split_last (f : ℕ → ℂ) {k m : ℕ} (hk : k ≤ m) :
    ∏ r ∈ range m, f r = (∏ r ∈ range (m-k), f r) * ∏ r ∈ range k, f (m-1-r) := by
  have h := prod_range_add f (m-k) k
  rw [Nat.sub_add_cancel hk] at h
  rw [h, ← prod_range_reflect (fun r => f (m-k+r)) k]
  congr 1
  refine prod_congr rfl fun r hr => congrArg f ?_
  have := mem_range.mp hr
  omega

theorem cancel (f g : ℂ → ℂ) (p : ℕ → ℂ) (m : ℕ) (k l : Fin (m+1))
    (hf : ∀ r, f (p r) ≠ 0) (hg : ∀ r, g (p r) ≠ 0) (x y : ℂ) :
    x * (∏ r ∈ range m, f (p r) * g (p (r+1))) / y *
      (∏ r ∈ range k.val, g (-p (m-r)) / g (p (r+1))) *
      (∏ r ∈ range l.val, f (-p r) / f (p (m-1-r))) =
      x / y * Kplus g p m k.val * Kminus f p m l.val := by
  have h₁ := split_last (fun r => f (p r)) (Nat.le_of_lt_succ l.isLt)
  have h₂ := prod_range_add (fun r => g (p (r+1))) k.val (m-k.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at h₂
  have hn : (∏ r ∈ range k.val, g (p (r+1))) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hg _
  have hm : (∏ r ∈ range l.val, f (p (m-1-r))) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hf _
  rw [prod_mul_distrib,prod_div_distrib,prod_div_distrib,h₁,h₂,Kplus,Kminus]
  field_simp

def boundary (s c : ℂ → ℂ) (η : ℂ) (b g : ℝ) (m : ℕ) (v : ℂ)
    (k l : Fin (m+1)) : ℂ :=
  let p (r : ℕ) := v + r*η
  s (2*v + m*η) / (∏ r ∈ range (m+1), BEnd s c η b g (-p r)) *
    Kplus (bEnd s c η b) p m k.val * Kminus (bEnd s c η g) p m l.val

theorem Weight.meromorphic_boundary (h : Weight s c) (hv : Differentiable ℂ v)
    (η : ℂ) (b g : ℝ) (m : ℕ) (k l : Fin (m+1)) :
    Meromorphic (fun w => boundary s c η b g m (v w) k l) := by
  intro z
  have ds := h.ds
  have dc := h.dc
  have ds' : Differentiable ℂ (fun w => s (2*v w+m*η)) := by fun_prop
  have dB : Differentiable ℂ (fun w => ∏ r ∈ range (m+1), BEnd s c η b g (-(v w+r*η))) := by
    unfold BEnd bEnd
    fun_prop
  have dp : Differentiable ℂ (fun w => Kplus (bEnd s c η b) (fun r => v w+r*η) m k.val) := by
    unfold Kplus bEnd
    fun_prop
  have dm : Differentiable ℂ (fun w => Kminus (bEnd s c η g) (fun r => v w+r*η) m l.val) := by
    unfold Kminus bEnd
    fun_prop
  exact (((ds'.analyticAt z).meromorphicAt.div (dB.analyticAt z).meromorphicAt).mul
    (dp.analyticAt z).meromorphicAt).mul (dm.analyticAt z).meromorphicAt

#print axioms cancel
#print axioms Weight.meromorphic_boundary
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
