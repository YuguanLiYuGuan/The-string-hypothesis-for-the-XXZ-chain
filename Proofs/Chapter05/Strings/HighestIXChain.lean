import StringsIX.HighestIXBoth
import StringsIX.HighestIXOrbit

/-! Attach all thermal sites to the varying highest weight site.
The trace first sends auxiliary height k to j through the thermal
sites, and then j back to k through the extra site. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}

def thermalStep (m k : ℕ) (u : Sites n → ℂ) (w : Vec c n) (l : Fin c.s) :=
  ordered sinh m (c.eta 0) u (pairs n) (Spin.slot k (fun y => w (l,y)))

def close (e v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (i : Space c n)
    (m k : ℕ) :=
  ∑ j ∈ range (m+1), ∑ l : Fin c.s, entry c e v (m-k) k j i.1 l *
    thermalStep c m k u w l j i.2

theorem close_inside (hp : c.p.Coprime c.s) (e v : ℂ) (u : Sites n → ℂ)
    (w : Vec c n) (i : Space c n) {k : ℕ} (hk : k≤c.s-2) :
    close c e v u w i c.s (k+1) = factor c e v *
      close c e (v+c.eta 0) (fun l => u l + c.eta 0) w i (c.s-2) k := by
  have h (l : Fin c.s) := (link_slot c (fun y => w (l,y)) k hk).product u (pairs n)
  have hn := c.two_le
  rw [close,split_trace,close]
  have hz (j : ℕ) (hj : j=0 ∨ j=c.s) :
      (∑ l : Fin c.s,entry c e v (c.s-(k+1)) (k+1) j i.1 l *
       thermalStep c c.s (k+1) u w l j i.2) = 0 := by
    refine sum_eq_zero fun l _ => ?_
    unfold thermalStep
    rcases hj with rfl | rfl
    · rw [(h l).low,mul_zero]
    rw [(h l).high,mul_zero]
  rw [hz 0 (.inl rfl),hz c.s (.inr rfl),add_zero,add_zero,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j≤c.s-2 := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hpj : Spin.p (c.eta 0) (j+1) ≠ 0 := c.midWeight_ne hp ⟨j,by omega⟩
  have hh := congrArg (fun M : Mat c.s => M i.1 l)
    (interior hp e v (a:=c.s-2-k) (b:=k) (by omega) j)
  simp only [Matrix.smul_apply,smul_eq_mul] at hh
  rw [show c.s-(k+1)=c.s-2-k+1 by omega]
  apply mul_left_cancel₀ hpj
  unfold thermalStep
  rw [← mul_assoc,hh]
  have hl := (h l).inside j hj' i.2
  linear_combination
    (factor c e v * entry c e (v+c.eta 0) (c.s-2-k) k j i.1 l) * hl

#print axioms close_inside
end XXZ.StringsIX.Highest.Ends
end
