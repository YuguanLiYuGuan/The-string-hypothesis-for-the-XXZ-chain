import XXZ.PhaseThreeAuxWeight

/-! Leading equations of the two auxiliary maps. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step61.Auxiliary
open Step37.WeightedMap
variable {p b : ℕ}
local notation "M" => MvPolynomial (Idx p b) ℂ

def leadS (c : ℕ → ℕ → ℂ) (p b : ℕ) := (c b p)⁻¹

def subTerm (a c : ℕ → ℕ → ℂ) (lead : ℂ) (p b i j : ℕ) : MvPolynomial (Idx p b) ℂ :=
  A p b * (C (a i j) * P p b i * P p b j) +
    C (c i j) * S p b lead i * P p b j

def top (a c : ℕ → ℕ → ℂ) (p b l : ℕ) : MvPolynomial (Idx p b) ℂ :=
  ∑ i ∈ range (l+1), subTerm a c (leadS c p b) p b i (l-i)

variable (a c : ℕ → ℕ → ℂ)

theorem term_scale (lead : ℂ) (hpb : p ≤ b) (i j : ℕ) (x : Idx p b → ℂ) (t : ℂ) :
    eval (fun k => t^wt k * x k) (subTerm a c lead p b i j) =
      t^(p+b-(i+j)) * eval x (subTerm a c lead p b i j) := by
  by_cases hj : j ≤ p
  · by_cases hi : i ≤ b
    · simp only [subTerm,map_add,map_mul,A_scale,P_scale,S_scale,eval_C]
      by_cases hk : i ≤ p
      · rw [show p+b-(i+j) = (b-p)+(p-i)+(p-j) by omega,
          show b-i = b-p+(p-i) by omega, pow_add,pow_add]
        ring
      · have hz : P p b i = 0 := by simp [P,show ¬i<p by omega,show i ≠ p by omega]
        rw [hz,map_zero,show p+b-(i+j) = (b-i)+(p-j) by omega,pow_add]
        ring
    · have hz : P p b i = 0 := by simp [P,show ¬i<p by omega,show i ≠ p by omega]
      have hz' : S p b lead i = 0 := by
        simp [S,show i ≠ p by omega,show ¬i<b by omega,show i ≠ b by omega]
      simp [subTerm,hz,hz']
  · have hz : P p b j = 0 := by simp [P,show ¬j<p by omega,show j ≠ p by omega]
    simp [subTerm,hz]

theorem top_sub (hpb : p ≤ b) (x : Idx p b → ℂ) (l : ℕ) :
    substitute wt x (top a c p b l) =
      Polynomial.C (eval x (top a c p b l)) * Polynomial.X^(p+b-l) := by
  apply Polynomial.funext
  intro t
  rw [substitute_eval,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,mul_comm]
  simp only [top,map_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  rw [term_scale _ _ _ hpb,show i+(l-i) = l by omega]

theorem top_component (hpb : p ≤ b) (x : Idx p b → ℂ) (l k : ℕ) :
    eval x (weightedHomogeneousComponent wt k (top a c p b l)) =
      if p+b-l = k then eval x (top a c p b l) else 0 := by
  rw [← sub_coeff,top_sub _ _ hpb,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  split <;> simp_all only [eq_comm, ite_true, ite_false, mul_one, mul_zero]

theorem top_eval (x : Idx p b → ℂ) (l : ℕ) :
    eval x (top a c p b l) =
      eval x (A p b) * mixed a (fun i => eval x (P p b i)) (fun j => eval x (P p b j)) l +
        mixed c (fun i => eval x (S p b (leadS c p b) i)) (fun j => eval x (P p b j)) l := by
  simp only [top,subTerm,mixed,map_sum,map_add,map_mul,eval_C,sum_add_distrib,mul_sum]

theorem top_only (hpb : p ≤ b) (ha : ∀ i,a i i = 1) (hc : Skew c) (x : Idx p b → ℂ)
    (hz : ∀ k < p+b, eval x (top a c p b k) = 0) : x = 0 := by
  simp only [top_eval] at hz
  obtain ⟨hp,hs,hA⟩ := zero_fibre (P := fun i => eval x (P p b i))
    (S := fun i => eval x (S p b (leadS c p b) i)) (A := eval x (A p b))
    hpb ha hc (by simp [P]) (fun j hj => by simp [P,show ¬j<p by omega,hj.ne'])
    (by simp [S]) (fun h => by simp [S,h.ne',leadS,hc.zero,h.ne'])
    (fun e => by simp [A,e]) hz
  funext i
  cases i with
  | inl i => simpa [P,i.isLt] using hp _ i.isLt
  | inr i =>
    by_cases hi : i.val = p
    · have h : p < b := hi ▸ i.isLt
      have he : i = ⟨p,h⟩ := Fin.ext hi
      rw [he]
      simpa [A,h] using hA h
    · simpa [S,i.isLt,hi] using hs _ i.isLt

end XXZ.Step61.Auxiliary

