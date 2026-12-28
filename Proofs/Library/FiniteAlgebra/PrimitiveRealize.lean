import XXZ.PhaseThreePrimitiveLines

/-! A scalar expression on physical eigenlines is realized by an integral
test when a common denominator with trailing coefficient one converts it
to the eigenvalue of the same integral polynomial matrix on every line.
This allows the powers of q and the Baxter denominators in Step 26 §3. -/

noncomputable section
open Polynomial Matrix Complex Finset
namespace XXZ.Step61.Fixed.Comparison

variable {n : ℕ}

def Realized (f : Line n → ℂ) : Prop :=
  ∃ (M : Sq n ℤ[X]) (D : ℤ[X]), M ∈ integralTests n ∧ D.trailingCoeff = 1 ∧
    ∀ p : Line n, specializeC p.q M *ᵥ p.v = (numericC p.q D * f p) • p.v

namespace Realized
variable {f g : Line n → ℂ}

theorem int (z : ℤ) : Realized (fun _ : Line n => (z:ℂ)) := by
  refine ⟨C z • 1,1,Subalgebra.smul_mem _ (one_mem _) _,by rw [← pow_zero (X : ℤ[X]),trailingCoeff_X_pow],?_⟩
  intro p
  rw [specializeC_smul, map_one, map_one, one_mul, smul_mulVec, one_mulVec]
  simp [numericC]

theorem zero : Realized (fun _ : Line n => (0:ℂ)) := by simpa using int (n := n) 0

theorem one : Realized (fun _ : Line n => (1:ℂ)) := by simpa using int (n := n) 1

theorem neg (hf : Realized f) : Realized (fun p => -f p) := by
  obtain ⟨M,D,hm,hd,h⟩ := hf
  refine ⟨-M,D,neg_mem hm,hd,?_⟩
  intro p
  rw [map_neg,neg_mulVec,h,mul_neg,neg_smul]

theorem add (hf : Realized f) (hg : Realized g) : Realized (fun p => f p + g p) := by
  obtain ⟨M,D,hm,hd,h⟩ := hf
  obtain ⟨N,E,hn,he,k⟩ := hg
  refine ⟨E • M + D • N,D*E,add_mem (Subalgebra.smul_mem _ hm _)
    (Subalgebra.smul_mem _ hn _),by rw [trailingCoeff_mul,hd,he,mul_one],?_⟩
  intro p
  rw [map_add, specializeC_smul, specializeC_smul, add_mulVec, smul_mulVec, smul_mulVec,
    h,k,smul_smul,smul_smul,← add_smul,map_mul,mul_add,mul_left_comm (numericC p.q E),
    mul_assoc,mul_assoc]

theorem sub (hf : Realized f) (hg : Realized g) : Realized (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Realized f) (hg : Realized g) : Realized (fun p => f p * g p) := by
  obtain ⟨M,D,hm,hd,h⟩ := hf
  obtain ⟨N,E,hn,he,k⟩ := hg
  refine ⟨M*N,D*E,mul_mem hm hn,by rw [trailingCoeff_mul,hd,he,mul_one],?_⟩
  intro p
  rw [map_mul,← mulVec_mulVec,k,mulVec_smul,h,smul_smul,map_mul]
  congr 1
  ring

theorem pow (hf : Realized f) (k : ℕ) : Realized (fun p => f p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (n := n))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Line n → ℂ}
    (h : ∀ i ∈ s, Realized (F i)) : Realized (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem qpow (k : ℤ) : Realized (fun p : Line n => p.q ^ k) := by
  cases k with
  | ofNat k =>
    refine ⟨(X:ℤ[X])^k • 1,1,Subalgebra.smul_mem _ (one_mem _) _,by rw [← pow_zero (X : ℤ[X]),trailingCoeff_X_pow],?_⟩
    intro p
    dsimp only
    rw [specializeC_smul, map_one, map_pow, numericC_X, smul_mulVec, one_mulVec, map_one,
      one_mul,Int.ofNat_eq_natCast,zpow_natCast]
  | negSucc k =>
    refine ⟨1,X^(k+1),one_mem _,trailingCoeff_X_pow _,?_⟩
    intro p
    dsimp only
    rw [map_one, one_mulVec, map_pow, numericC_X, zpow_negSucc, mul_inv_cancel₀
      (pow_ne_zero _ p.q_ne),one_smul]

theorem q : Realized (fun p : Line n => p.q) := by
  simpa using (qpow (n := n) 1)

theorem charge (k : ℕ) : Realized (fun p : Line n => p.charge k) := by
  refine ⟨numerator n k,X^(5*(2*n)),numerator_test n k,trailingCoeff_X_pow _,?_⟩
  intro p
  rw [normalizedCharge_map n k p.q_ne,smul_mulVec,map_pow,numericC_X,← smul_smul]
  exact congrArg (_ • ·) (p.eigen_charge k)

theorem endpoint_value (j : ℕ) :
    Realized (fun p : Line n => p.baxter (-(p.q^(j+1)))) := by
  refine ⟨endpoint n j,denominator n (2*n),endpoint_test n j,denominator_trailing _ _,?_⟩
  intro p
  rw [endpoint_specialize _ _ p.q_ne p.q_lt,smul_mulVec,p.eigen_A,smul_smul]

theorem global_value : Realized (fun p : Line n => (p.q^n)⁻¹ * p.baxter (-p.q)) := by
  refine ⟨endpoint n 0,globalDen n,endpoint_test n 0,globalDen_trailing n,?_⟩
  intro p
  rw [globalDen_specialize n p.q_ne p.q_lt,smul_mulVec,smul_mulVec,p.eigen_A,
    smul_smul,smul_smul,mul_assoc]

end Realized
end XXZ.Step61.Fixed.Comparison
