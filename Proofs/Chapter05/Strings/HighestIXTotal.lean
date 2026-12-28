import StringsIX.HighestIXSlots

/-! Unnormalised identity with the two twists kept separate. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


def raw (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (z : ℝ) (m : ℕ) :=
  twist z m * ∑ k ∈ range (m+1), (exp (z:ℂ))^k * close c e v u w i m k

theorem raw_sum (hp : c.p.Coprime c.s) (e v : ℂ) (u : Sites n → ℂ)
    {w : Vec c n} (hw : sector c w) (i : Space c n) (z : ℝ) :
    raw c e v u w i z c.s =
    factor c e v * raw c e (v+c.eta 0) (fun l => u l+c.eta 0) w i z (c.s-2) +
      (-1:ℂ)^(c.p*n) * (exp (-((c.s:ℂ)*z/2))*vacuum c e v false +
      exp ((c.s:ℂ)*z/2)*vacuum c e v true) * (freeValue u*w i) := by
  rw [raw,split_trace c,mul_add]
  apply congrArg₂ (fun a b : ℂ => a+b)
  · rw [raw,Finset.mul_sum,← mul_assoc,Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [close_inside c hp e v u w i hk',pow_succ',← twist_inner c z]
    ring
  have hh := close_at c hp e v u hw i false
  have ht := close_at c hp e v u hw i true
  rw [show height c false = 0 from rfl] at hh
  rw [show height c true = c.s from rfl] at ht
  have h₁ : twist z c.s = exp (-((c.s:ℂ)*z/2)) := by
    rw [twist];congr 1;ring
  have h₂ : twist z c.s * (exp (z:ℂ))^c.s = exp ((c.s:ℂ)*z/2) := by
    rw [twist,← exp_nat_mul,← exp_add];congr 1;ring
  rw [pow_zero,one_mul,hh,ht,←h₁,←h₂]
  ring

#print axioms raw_sum
end XXZ.StringsIX.Highest.Ends
end
