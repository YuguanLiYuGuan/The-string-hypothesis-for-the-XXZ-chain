import StringsIX.SourceIXWhole

/-! The selected common line for all translated fundamental columns. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


theorem same_line {z : ℝ} {c : Resonance.Model} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ m t,
      dressed c z p m t (a.line p) =
        dressed c z p m t (a.line p) (distinguished c n) • a.line p := by
  have h0' : ∀ᶠ e in 𝓝 0, c.scale e ≠ 0 :=
    c.a_scale.continuousAt.eventually_ne (by rw [c.scale_zero];exact c.bulk_ne)
  have hs : ∀ᶠ p : Param n in 𝓝 0, c.scale p.1 ≠ 0 :=
    (show Tendsto (fun p : Param n => p.1) (𝓝 0) (𝓝 0) from continuousAt_fst).eventually h0'
  filter_upwards [Exchange.fundamental a,hs] with p hp he m t
  have h0 : Highest.weight z false ≠ 0 := by
    simp [Highest.weight]
  have ht := div_ne_zero (mul_ne_zero h0 (inv_ne_zero he)) (normPair_ne c n)
  funext i
  have h := congrFun (hp (-2*(t+m*c.eta 0)-c.eta 0)) i
  rw [Pi.smul_apply,smul_eq_mul,whole,whole,mul_assoc] at h
  exact mul_left_cancel₀ ht h

def fusedVector (z : ℝ) (p : Param n) (m : ℕ) (t : ℂ) (w : Vec c n) : Vec c n :=
  fun r => row c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (pairs n) r.2
    m (exp z) (slices c w) r.1

theorem scale_fused (z : ℝ) (p : Param n) (m : ℕ) (t a : ℂ) (w : Vec c n) :
    fusedVector c z p m t (a • w) = a • fusedVector c z p m t w := by
  funext i
  simp only [fusedVector,row,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h : slices c (a • w) = a • slices c w := rfl
  rw [h]
  have h1 (v : ℂ) (u : Sites n → ℂ) :
      part c p.1 v u (pairs n) i.2 m k (a • slices c w) =
      a • part c p.1 v u (pairs n) i.2 m k (slices c w) := by
    change operation c p.1 v m k (Join.thermal c m k u (pairs n) i.2 (a • slices c w)) = _
    rw [thermal_scalar]
    exact operation_smul c p.1 v m k a _
  rw [h1,Pi.smul_apply,smul_eq_mul,mul_left_comm]

#print axioms same_line
#print axioms scale_fused
end XXZ.StringsIX.Highest.Join
end
