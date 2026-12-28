import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Proposition 3.2, the last auxiliary kernel at s = m+1.
The two endpoint lists are the coordinates of J₀. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Endpoints
open Real
set_option maxHeartbeats 800000

abbrev Table (m : ℕ) := Fin (m+1) → Fin (m+1) → ℂ

def Relations {m : ℕ} (ε : ℂ) (v : Table m) :=
  ∀ i j : Fin m, v i.succ j.castSucc = ε * v i.castSucc j.succ

def J₀ {m : ℕ} (v : Table m) : (Fin m → ℂ) × (Fin m → ℂ) :=
  (fun i => v i.castSucc 0, fun i => v i.succ (Fin.last m))

def wave (m : ℕ) (ε : ℂ) (c : ℕ → ℂ) : Table m :=
  fun i j => ε ^ (i:ℕ) * c (i.val + j.val)

variable {m : ℕ} {ε : ℂ} {v : Table m}

theorem sine_kernel {a : ℝ} {p : ℕ} (ha : (m+1:ℝ)*a = p * π)
    (hn : ∀ j : Fin m, sin ((j.val+1:ℝ)*a) ≠ 0)
    (hv : ∀ i j : Fin m,
      (sin (((m+1:ℝ)-(j.val+1))*a):ℂ) * v i.castSucc j.succ +
        (sin ((j.val+1:ℝ)*a):ℂ) * v i.succ j.castSucc = 0) :
    Relations ((-1:ℂ)^p) v := by
  intro i j
  have h := hv i j
  rw [sub_mul,ha,sin_sub,sin_nat_mul_pi,cos_nat_mul_pi] at h
  push_cast at h
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hn j))
  push_cast
  linear_combination h

theorem wave_relations (m : ℕ) (ε : ℂ) (c : ℕ → ℂ) :
    Relations ε (wave m ε c) := by
  intro i j
  simp only [wave,Fin.val_succ,Fin.val_castSucc,Nat.succ_add,Nat.add_succ,pow_succ]
  ring

theorem description (hn : ε ≠ 0) (hv : Relations ε v) :
    ∃ c, v = wave m ε c := by
  let c (k : ℕ) : ℂ := if h : k ≤ m then v 0 ⟨k,by omega⟩
    else if h' : k ≤ 2*m then v ⟨k-m,by omega⟩ (Fin.last m) / ε^(k-m)
    else 0
  refine ⟨c,?_⟩
  funext i j
  induction i using Fin.induction generalizing j with
  | zero =>
    simp only [wave,Fin.val_zero,zero_add,pow_zero,one_mul,c,dite_eq_left (by omega : j.val ≤ m)]
  | succ i ih =>
    induction j using Fin.lastCases with
    | last =>
      simp only [wave,Fin.val_succ,Fin.val_last,c,dite_eq_right (by omega : ¬ i.val+1+m ≤ m),
        dite_eq_left (by omega : i.val+1+m ≤ 2*m),Nat.add_sub_cancel]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hn)]
      rfl
    | cast j => rw [hv i j,ih j.succ,←wave_relations m ε c i j]

theorem onto (hn : ε ≠ 0) (a b : Fin m → ℂ) :
    ∃ v : Table m, Relations ε v ∧ J₀ v = (a,b) := by
  let c (k : ℕ) : ℂ := if h : k < m then a ⟨k,h⟩ / ε^k
    else if h' : m < k ∧ k ≤ 2*m then b ⟨k-m-1,by omega⟩ / ε^(k-m) else 0
  refine ⟨wave m ε c,wave_relations m ε c,Prod.ext ?_ ?_⟩
  · funext i
    simp only [J₀,wave,c,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,dite_eq_left i.isLt]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hn)
  · funext i
    simp only [J₀,wave,c,Fin.val_succ,Fin.val_last,dite_eq_right (by omega : ¬ i.val+1+m < m),
      dite_eq_left (by omega : m < i.val+1+m ∧ i.val+1+m ≤ 2*m),Nat.add_sub_cancel]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hn)

def middle (m : ℕ) (ε : ℂ) : Table m :=
  wave m ε (fun k => if k = m then 1 else 0)

theorem lost_line (hn : ε ≠ 0) (hv : Relations ε v) :
    J₀ v = 0 ↔ ∃ z : ℂ, v = z • middle m ε := by
  constructor
  · intro hz
    obtain ⟨c,rfl⟩ := description hn hv
    refine ⟨c m,?_⟩
    funext i j
    simp only [Pi.smul_apply,smul_eq_mul,middle,wave]
    split
    next he => rw [he,mul_one,mul_comm]
    next he =>
      rw [mul_zero,mul_zero]
      rcases lt_or_gt_of_ne he with h|h
      · have h₁ := congrFun (congrArg Prod.fst hz) (⟨i.val+j.val,h⟩ : Fin m)
        simp only [J₀,wave,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,Prod.fst_zero,Pi.zero_apply] at h₁
        rw [(mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hn),mul_zero]
      · let t : Fin m := ⟨i.val+j.val-m-1,by omega⟩
        have h₂ := congrFun (congrArg Prod.snd hz) t
        have heq : t.val+1+m=i.val+j.val := by unfold t; dsimp; omega
        simp only [J₀,wave,Fin.val_succ,Fin.val_last,heq,Prod.snd_zero,Pi.zero_apply] at h₂
        rw [(mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hn),mul_zero]
  · rintro ⟨z,rfl⟩
    apply Prod.ext
    · funext i
      simp [J₀,middle,wave,ne_of_lt i.isLt]
    · funext i
      simp [J₀,middle,wave]

theorem middle_nonzero (m : ℕ) (ε : ℂ) : middle m ε ≠ 0 := by
  intro h
  have hz := congrFun (congrFun h 0) (Fin.last m)
  simp [middle,wave] at hz
end XXZ.AnnalsGibbs.Endpoints
end
