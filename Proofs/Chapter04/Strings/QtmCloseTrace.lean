import StringsIX.QtmCloseInterior

/-! Separate the endpoint traces. In the interior, height k+1
has one additional factor exp(z), which cancels the decrease
of the twist exponent by one. At the endpoints the opposite
exponents give twice the hyperbolic cosine. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {ι : Type} [DecidableEq ι]
variable {n : ℕ}

def multiplier (p s n : ℕ) (z : ℝ) :=
  2*(-1:ℂ)^(p*n)*cosh ((s:ℂ)*z/2)

theorem split_trace (f : ℕ → ℂ) :
    ∑ k ∈ range (c.s+1), f k =
      (∑ k ∈ range (c.s-2+1), f (k+1)) + (f 0 + f c.s) := by
  have hs := c.two_le
  have he : ∑ k ∈ range c.s, f k = (∑ k ∈ range (c.s-2+1), f (k+1)) + f 0 := by
    have h := Finset.sum_range_succ' f (c.s-2+1)
    rw [show c.s-2+1+1=c.s by omega] at h
    exact h
  rw [Finset.sum_range_succ,he,add_assoc]

theorem action_trace (hp : c.p.Coprime c.s) (q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (x : ι → Bool) (hx : ∀ b, spinCount b a x = n) :
    action sinh c.s (c.eta 0) q v a w x =
      q * action sinh (c.s-2) (c.eta 0) q (fun i => v i+c.eta 0) a w x +
      (1+q^c.s) * ((-1:ℂ)^(c.p*n) * (a.map (fun i => sinh (v i))).prod * w x) := by
  have h₀ := end_slot c v a w false x (hx false)
  have hs := end_slot c v a w true x (hx true)
  rw [show height c false = 0 from rfl] at h₀
  rw [show height c true = c.s from rfl] at hs
  rw [action,split_trace c,h₀,hs,pow_zero,one_mul,action,Finset.mul_sum]
  apply congrArg₂ (fun x y : ℂ => x+y)
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [diagonal c hp v a w k (by omega),pow_succ',mul_assoc]
  rw [add_mul,one_mul]

theorem twist_inner (z : ℝ) : twist z c.s * exp z = twist z (c.s-2) := by
  have h := twist_drop z (c.s-2)
  rw [Nat.sub_add_cancel c.two_le] at h
  exact h

theorem twist_ends (n : ℕ) (z : ℝ) :
    twist z c.s * (1+exp z^c.s) * (-1:ℂ)^(c.p*n) = multiplier c.p c.s n z := by
  rw [twist,← Complex.exp_nat_mul,mul_add,mul_one,← Complex.exp_add,
    show -(z:ℂ)*c.s/2+(c.s:ℂ)*z = (c.s:ℂ)*z/2 by ring,
    show -(z:ℂ)*c.s/2 = -((c.s:ℂ)*z/2) by ring,multiplier,Complex.cosh]
  ring

private theorem combine (a q p w r u t b : ℂ) (h₁ : a*q=t) (h₂ : a*p*w=b) :
    a*(q*r + p*(w*u)) = t*r + b*u := by
  rw [←h₁,←h₂]
  ring

theorem twisted_trace (hp : c.p.Coprime c.s) (z : ℝ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (x : ι → Bool) (hx : ∀ b, spinCount b a x = n) :
    twist z c.s * action sinh c.s (c.eta 0) (exp z) v a w x =
      twist z (c.s-2) * action sinh (c.s-2) (c.eta 0) (exp z) (fun i => v i+c.eta 0) a w x +
      multiplier c.p c.s n z * ((a.map (fun i => sinh (v i))).prod * w x) := by
  rw [action_trace c hp (exp z) v a w x hx,mul_assoc ((-1:ℂ)^(c.p*n))]
  exact combine _ _ _ _ _ _ _ _ (twist_inner c z) (twist_ends c n z)

omit [DecidableEq ι] in
theorem interior_argument (ξ : ι → ℂ) (y : ℂ) :
    (fun i => shifted (weights c) ξ c.s y i + c.eta 0) =
      shifted (weights c) ξ (c.s-2) y := by
  funext i
  rw [shifted,shifted,shift_eta,Nat.cast_sub c.two_le]
  push_cast
  ring

omit [DecidableEq ι] in
theorem shifted_vacuum (ξ : ι → ℂ) (a : List ι) (y : ℂ) :
    (a.map (fun i => sinh (shifted (weights c) ξ c.s y i))).prod =
      vacuum (weights c) ξ a (y+c.s*c.eta 0) := by
  unfold vacuum
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  rw [shifted,shift_eta,phi]
  change sinh _ = sinh _
  congr 1
  ring

theorem column_trace (hp : c.p.Coprime c.s) (z : ℝ) (ξ : ι → ℂ) (a : List ι)
    (y : ℂ) (w : SpinAmplitudes ι) (x : ι → Bool) (hx : ∀ b, spinCount b a x = n) :
    column (weights c) z ξ a c.s y w x =
      column (weights c) z ξ a (c.s-2) y w x +
      multiplier c.p c.s n z * column (weights c) z ξ a 0 (y+c.s*c.eta 0) w x := by
  rw [column_zero,column,column,shift_eta,show (weights c).s = sinh from rfl,
    twisted_trace c hp z _ _ _ _ hx,interior_argument,shifted_vacuum]

#print axioms XXZ.StringsIX.QtmClose.action_trace
#print axioms XXZ.StringsIX.QtmClose.twist_ends
#print axioms XXZ.StringsIX.QtmClose.twisted_trace
#print axioms XXZ.StringsIX.QtmClose.column_trace
end XXZ.StringsIX.QtmClose
end
