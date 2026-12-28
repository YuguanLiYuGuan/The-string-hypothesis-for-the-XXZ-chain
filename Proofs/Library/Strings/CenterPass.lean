import StringsIX.CenterSum
import StringsIX.ReturnIXNumber

/-! Estimate the whole centered return sum of (m1limit) in both
orientations. There is no term lost at the two ends. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 970000
variable (c : Model) {n i d l : ℕ}

open Bond Filter
open scoped Topology Matrix.Norms.L2Operator

theorem down_orient (π : Equiv.Perm (Fin n)) (x : Bits n) :
    Bethe.numberDown (words π x) = Bethe.numberDown x :=
  Equiv.sum_comp π (fun i => if x i then (1:ℕ) else 0)

theorem local_charge (r a : Bool) (k : ℕ) (x y : Bits (k+1))
    (h : c.localOps r a k x y ≠ 0) : Bethe.numberDown x = Bethe.numberDown y := by
  by_contra he
  apply h
  exact c.O_number a (words (order r _) x) (words (order r _) y) (by rw [down_orient,down_orient]; exact he)

variable {B C γ δ b w Δ J : ℝ} {z : ℕ → ℂ} {r a : Bool}

structure Local (c : Model) (r a : Bool) (b w Δ B C γ δ : ℝ)
    (z : ℕ → ℂ) : Prop where
  bound : ∀ k, ‖c.localOps r a k‖ ≤ B
  decay : ∀ k, freeNorm (Gibbs.root (freeExponent b w Δ)) (c.localOps r a k) ≤ B * Real.exp (-δ*k)
  adjoint : ∀ k, freeNorm (Gibbs.root (freeExponent b w Δ)) (c.localOps r a k)ᴴ ≤ B * Real.exp (-δ*k)
  bulk : OnePoint (freeExponent b w Δ) (c.array r a) z C γ
  covariance : TwoPoint (freeExponent b w Δ c.L) C γ

def centered (r a : Bool) (n : ℕ) (z : ℕ → ℂ) :=
  c.returnOp a (order r n) - ((n:ℂ)*(∑' k, z k)) • 1

theorem local_variance (h : c.Local r a b w Δ B C γ δ z) (hn : 1 ≤ c.L)
    (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ) (hj : 16 * Bond.size b w Δ ≤ J) :
    let S := Gibbs.root (freeExponent b w Δ) c.L
    let Y := c.centered r a c.L z
    let U := passCost B C γ δ J * c.L * (1+Real.log c.L)^4
    weighted S Y ≤ U ∧ weighted S Yᴴ ≤ U := by
  have hO : LocalReturns (freeExponent b w Δ) (c.localOps r a) B δ :=
    ⟨c.local_charge r a,h.bound,h.decay,h.adjoint⟩
  have hx := xxz_at_length hn hb hd hc hg hj hO (c.array_inserted r a) h.bulk h.covariance
    (R:=c.L) (Or.inr rfl)
  dsimp only at hx
  rw [main_returns] at hx
  exact hx

#print axioms local_charge
#print axioms local_variance
end XXZ.StringsIX.Resonance.Model
end
