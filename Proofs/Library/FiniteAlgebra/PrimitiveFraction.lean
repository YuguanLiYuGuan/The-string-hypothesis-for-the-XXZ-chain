import XXZ.PhaseThreePrimitiveFactors

/-! Fixed-size common denominators in Step 26 §3. Carry the scalar
expression along with the formal expansion, to be able to interpolate
at points where the finitely many spectral denominators are nonzero.
The degree bound may depend on size and on the selected row. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n : ℕ}

/-- The scalar inverses in Step 20 equations (4)–(5) are defined here. -/
def GoodPoint (p : Line n) (z : ℂ) : Prop :=
  ∀ a : ℤ, 1 + p.q^a*z ≠ 0 ∧ 1 - p.q^a*z ≠ 0

def Clears (F : Line n → PowerSeries ℂ) (g : Line n → ℂ → ℂ) : Prop :=
  ∃ (D : List Factor) (K : ℂ[X]) (d : ℕ) (P : Line n → ℂ[X]), K.coeff 0 = 1 ∧
    ∀ p, (P p).natDegree ≤ d ∧
      (P p : PowerSeries ℂ) = ((K * clearPoly p D : ℂ[X]) : PowerSeries ℂ) * F p ∧
      ∀ z, GoodPoint p z → (P p).eval z = (K * clearPoly p D).eval z * g p z

namespace Clears

variable {F G : Line n → PowerSeries ℂ} {f g : Line n → ℂ → ℂ}

theorem constant (c : Line n → ℂ) :
    Clears (fun p => PowerSeries.C (c p)) (fun p _ => c p) := by
  exact ⟨[],1,0,fun p => C (c p),by simp,by simp [clearPoly]⟩

theorem X_mem (n : ℕ) :
    Clears (fun _ : Line n => PowerSeries.X) (fun _ z => z) := by
  exact ⟨[],1,1,fun _ => X,by simp,by simp [clearPoly]⟩

theorem zero (n : ℕ) : Clears (fun _ : Line n => 0) (fun _ _ => 0) := by
  simpa using constant (fun _ : Line n => 0)

theorem one (n : ℕ) : Clears (fun _ : Line n => 1) (fun _ _ => 1) := by
  simpa using constant (fun _ : Line n => 1)

theorem mul (hf : Clears F f) (hg : Clears G g) :
    Clears (fun p => F p * G p) (fun p z => f p z * g p z) := by
  obtain ⟨D,K,d,P,hK,hP⟩ := hf
  obtain ⟨E,R,e,Q,hR,hQ⟩ := hg
  refine ⟨D++E,K*R,d+e,fun p => P p * Q p,by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,hK,hR,mul_one],?_⟩
  intro p
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add (hP p).1 (hQ p).1),?_,?_⟩
  · rw [Polynomial.coe_mul,(hP p).2.1,(hQ p).2.1,clearPoly_append]
    simp only [Polynomial.coe_mul]
    ring
  · intro z hz
    rw [eval_mul,(hP p).2.2 z hz,(hQ p).2.2 z hz,clearPoly_append]
    simp only [eval_mul]
    ring

theorem add (hf : Clears F f) (hg : Clears G g) :
    Clears (fun p => F p + G p) (fun p z => f p z + g p z) := by
  obtain ⟨D,K,d,P,hK,hP⟩ := hf
  obtain ⟨E,R,e,Q,hR,hQ⟩ := hg
  let m := max (R.natDegree+E.length+d) (K.natDegree+D.length+e)
  refine ⟨D++E,K*R,m,fun p => R * clearPoly p E * P p + K * clearPoly p D * Q p,by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero,hK,hR,mul_one],?_⟩
  intro p
  refine ⟨(natDegree_add_le ..).trans (max_le_max ?_ ?_),?_,?_⟩
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add le_rfl (clearPoly_degree p E))) (hP p).1)
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add le_rfl (clearPoly_degree p D))) (hQ p).1)
  · simp only [Polynomial.coe_add,Polynomial.coe_mul,(hP p).2.1,(hQ p).2.1,clearPoly_append]
    ring
  · intro z hz
    simp only [eval_add,eval_mul,(hP p).2.2 z hz,(hQ p).2.2 z hz,clearPoly_append]
    ring

theorem sub (hf : Clears F f) (hg : Clears G g) :
    Clears (fun p => F p - G p) (fun p z => f p z - g p z) := by
  simpa [sub_eq_add_neg] using hf.add ((constant (fun _ => (-1:ℂ))).mul hg)

theorem pow (hf : Clears F f) (k : ℕ) :
    Clears (fun p => F p ^ k) (fun p z => f p z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using one n
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) (A : ι → Line n → PowerSeries ℂ)
    (a : ι → Line n → ℂ → ℂ) (h : ∀ i, Clears (A i) (a i)) :
    Clears (fun p => ∑ i ∈ s, A i p) (fun p z => ∑ i ∈ s, a i p z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | @insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih

end Clears
end XXZ.Step61.Fixed.Comparison.Fused
