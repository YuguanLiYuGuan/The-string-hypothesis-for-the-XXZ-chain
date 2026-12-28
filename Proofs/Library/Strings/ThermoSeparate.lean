import StringsIX.ThermoAffinity
import StringsIX.ThermoWords

/-! An event that distinguishes two n-site marginals after allowing
the split cost implies exponential separation on k successive blocks.
No independence hypothesis is made on those blocks. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Real Finset
variable {i n : ℕ} {p q : Law} {C r : ℝ}
set_option maxHeartbeats 1050000
def affinity (p q : Law) (i k : ℕ) :=
  ∑ x : Word i, √(pre p k x * pre q k x)

theorem Control.compare (hp : Control p C) (A : Finset (Word n)) (x : Word i) (k : ℕ) :
    pre p (n+k) x * event (p n) A ≤ C^3 *
        event (fun y : Word n => pre p k (Fin.append x y)) A ∧
    event (fun y : Word n => pre p k (Fin.append x y)) A ≤
        C^3 * (pre p (n+k) x * event (p n) A) := by
  unfold event
  simp only [mul_sum]
  exact ⟨sum_le_sum (fun y _ => (hp.block x y k).1),
    sum_le_sum (fun y _ => (hp.block x y k).2)⟩

theorem step (hp : Control p C) (hq : Control q C)
    {A : Finset (Word n)} (hu : C^3*r ≤ event (p n) A)
    (hv : C^3*event (q n) A ≤ r/4) (i k : ℕ) :
    affinity p q (i+n) k ≤ (1-r/8)*affinity p q i (n+k) := by
  unfold affinity
  rw [split_sum (i:=i) (j:=n),mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := affinity_loss (a:=fun y : Word n => pre p k (Fin.append x y))
    (b:=fun y : Word n => pre q k (Fin.append x y))
    (fun _ => hp.pre_nonneg _ _) (fun _ => hq.pre_nonneg _ _) A (r:=r)
  rw [pre_sum,pre_sum] at h
  apply h
  · apply (mul_le_mul_iff_right₀ (pow_pos hp.pos 3)).mp
    rw [show C^3*(r*pre p (n+k) x) = pre p (n+k) x*(C^3*r) by ring]
    exact (mul_le_mul_of_nonneg_left hu (hp.pre_nonneg _ _)).trans (hp.compare A x k).1
  · refine (hq.compare A x k).2.trans ?_
    rw [mul_left_comm,mul_comm (r/4)]
    exact mul_le_mul_of_nonneg_left hv (hq.pre_nonneg _ _)

theorem first (hp : Control p C) (hq : Control q C) (d : ℕ) :
    affinity p q 0 d = 1 := by
  have a := hp.pre_norm 0 d
  have b := hq.pre_norm 0 d
  rw [Fintype.sum_unique] at a b
  rw [affinity,Fintype.sum_unique,a,b,one_mul,Real.sqrt_one]

theorem decay (hp : Control p C) (hq : Control q C)
    {A : Finset (Word n)} (hu : C^3*r ≤ event (p n) A)
    (hv : C^3*event (q n) A ≤ r/4) (hr : r ≤ 1) (m d : ℕ) :
    affinity p q (m*n) d ≤ (1-r/8)^m := by
  induction m generalizing d with
  | zero => simp [first hp hq]
  | succ m ih =>
    rw [Nat.succ_mul,pow_succ']
    exact (step hp hq hu hv _ _).trans (mul_le_mul_of_nonneg_left (ih _) (by linarith))

theorem total_bound (hp : Control p C) (hq : Control q C)
    {A : Finset (Word n)} (hu : C^3*r ≤ event (p n) A)
    (hv : C^3*event (q n) A ≤ r/4) (hr : r ≤ 1) (m : ℕ) :
    ∑ x, √(p (m*n) x * q (m*n) x) ≤ (1-r/8)^m := by
  have h := decay hp hq hu hv hr m 0
  rw [affinity] at h
  have ha : ∀ (x : Word (m*n)) (y : Word 0), Fin.append x y = x := by
    intro x y; funext i; exact Fin.append_left x y i
  simp only [pre,Fintype.sum_unique,ha] at h
  exact h

#print axioms step
#print axioms total_bound
end XXZ.StringsIX.Thermo
end
