import XXZ.PhaseFourSpecialRank
import XXZ.PhaseThreeAnglePoles
import XXZ.PhaseFourSiteSaturation

/-! Step 61.  A single finite-chain input at each angle suffices
for the rank, Jacobian order, determinant order and their limits. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open Fixed Step65.Det PhaseThreeCount

def Responses (n m d : ℕ) : Prop :=
  ∃ O H A B τ, Homogeneous n m d O H A B τ ∧
    ∀ i, SiteVariation n m d (A i) (B i)

theorem Responses.interior (h : Responses n m d) (hm : 2 ≤ m) (hd : d.Coprime m) :
    AtInterior n m d := by
  obtain ⟨_,_,_,_,_,g,hv⟩ := h
  exact Specialize.interior g hm hd hv

theorem Responses.orders (h : Responses n m d) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ H A B w b j, AtNode n m d H A B w b j ∧
      (∑ i, j i) = orderSum n m ∧
      (∑ i, b i) = -(m:ℤ)*U n m ∧
      ((Step65.Det.poly n).rootMultiplicity (Step65.Angle.node m d:ℂ) : ℤ) = 2*U n m := by
  obtain ⟨O,H,A,B,τ,R,P,V,g,hq,ht,hv,hc⟩ := h.interior hm hd
  obtain ⟨w,b,j,hw⟩ := at_node g hm hd
  refine ⟨H,A,B,w,b,j,hw,?_,?_,?_⟩
  · have hj : (∑ i, j i) = -((m:ℤ)-2)*U n m := by
      rw [←hc,mul_sum]
      exact sum_congr rfl fun i _ => (hw.branch_order g hm hd i (hq i) (ht i) (hv i)).1
    rw [hj]
    linarith [pole_count n m]
  · rw [←hc,mul_sum]
    exact sum_congr rfl fun i _ => by rw [hw.order_B g hm hd i (hq i) (ht i)];ring
  · rw [hw.order_of_variations g hm hd hq ht hv,hc]

theorem Responses.rank (h : Responses n m d) (hn : 0<n) (hm : 2 ≤ m)
    (hd : d.Coprime m) {y : Limit.Point n} (hy : Counts m d y) :
    finrank ℝ (directAt n (Site.center d m)) = ∑ k ∈ range (n/m+1), t m d y k ∧
    finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = ∑ k ∈ range (n/m+1), t m d y k := by
  obtain ⟨_,_,_,_,_,g,hv⟩ := h
  obtain ⟨z,hz,_,_,_,hr,hc⟩ := direct_count g hn hm hd hv
  have he : (∑ k ∈ range (n/m+1), t m d z k) = ∑ k ∈ range (n/m+1), t m d y k :=
    sum_congr rfl fun k hk => hz.unique hy k (Nat.le_of_lt_succ (mem_range.mp hk))
  exact ⟨hr.trans he,hc.trans he⟩

theorem rank_limit (hm : 2 ≤ m) (hd : d.Coprime m) (h : ∀ᶠ n in atTop, Responses n m d) :
    Tendsto (fun n : ℕ => (m : ℝ) * finrank ℂ (fcAlgebra n (2*cosh (angle d m))) /
      (4 * Real.cos (Real.pi / (3 * m)) ^ 2)^n) atTop (𝓝 1) := by
  have hu (n : ℕ) : ∃ y : Limit.Point n, Counts m d y := by
    obtain ⟨y,hy,_⟩ := count_near hm hd (n:=n) (Eventually.of_forall (fun _ => True.intro))
    exact ⟨y,hy⟩
  choose y hy using hu
  apply (UnitCount.total_limit (by omega) y (Eventually.of_forall hy)).congr'
  filter_upwards [h,eventually_gt_atTop 0] with n hv hn
  rw [(hv.rank hn hm hd (hy n)).2,Nat.cast_sum]

end XXZ.Step61.Specialize

