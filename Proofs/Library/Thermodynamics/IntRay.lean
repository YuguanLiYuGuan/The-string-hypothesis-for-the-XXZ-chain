import XXZ.PhaseFourRay
/-! Integrality on the positive ray. We allow fractions with a
denominator having lowest nonzero coefficient 1. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}

def frac (f : ℂ → ℂ) : Prop :=
  ∃ A B : ℤ[X], B.trailingCoeff = 1 ∧ ∀ t : ℝ, 0 < t →
    numericC (exp (-(t:ℂ))) B ≠ 0 ∧
    f t = numericC (exp (-(t:ℂ))) A / numericC (exp (-(t:ℂ))) B

namespace frac
variable {f g : ℂ → ℂ}

theorem eval (a : ℤ[X]) : frac (fun z => numericC (exp (-z)) a) :=
  ⟨a,1,by simpa using trailingCoeff_X_pow (R:=ℤ) 0,fun _ _ => by simp⟩

theorem const (a : ℤ) : frac (fun _ => (a:ℂ)) := by
  simpa [numericC] using eval (C a)

theorem zero : frac (fun _ => (0:ℂ)) := by simpa using const 0
theorem one : frac (fun _ => (1:ℂ)) := by simpa using const 1

theorem q : frac (fun z => exp (-z)) := by simpa using eval X
theorem q_inv : frac (fun z => exp z) := by
  refine ⟨1,X,by simpa using trailingCoeff_X_pow (R:=ℤ) 1,fun x _ => ?_⟩
  simp [exp_ne_zero,Complex.exp_neg]

theorem add (h : frac f) (k : frac g) : frac (fun z => f z+g z) := by
  obtain ⟨a,b,ha,h⟩ := h
  obtain ⟨c,d,hd₀,k⟩ := k
  refine ⟨a*d+b*c,b*d,by rw [trailingCoeff_mul,ha,hd₀,one_mul],fun t ht => ?_⟩
  obtain ⟨hb,hf⟩ := h t ht
  obtain ⟨hd,hg⟩ := k t ht
  simp only [map_mul,map_add,hf,hg]
  exact ⟨mul_ne_zero hb hd,by field_simp⟩

theorem mul (h : frac f) (k : frac g) : frac (fun z => f z*g z) := by
  obtain ⟨a,b,ha,h⟩ := h
  obtain ⟨c,d,hd₀,k⟩ := k
  refine ⟨a*c,b*d,by rw [trailingCoeff_mul,ha,hd₀,one_mul],fun t ht => ?_⟩
  obtain ⟨hb,hf⟩ := h t ht
  obtain ⟨hd,hg⟩ := k t ht
  simp only [map_mul,hf,hg]
  exact ⟨mul_ne_zero hb hd,div_mul_div_comm ..⟩

theorem sub (h : frac f) (k : frac g) : frac (fun z => f z-g z) := by
  simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, frac (F i)) : frac (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, frac (F i)) : frac (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (h : ∀ i j, frac (fun z => A z i j)) : frac (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ _ => (const (Equiv.Perm.sign σ)).mul (prod _ fun j _ => h _ _)

end frac
def represented (f : Line n → ℂ) : Prop :=
  ∃ M : ℂ → FcMat n, RealAction f M ∧ ∀ i j, frac (fun z => M z i j)

namespace represented
variable {f g : Line n → ℂ}
theorem scalar {a : ℂ → ℂ} (h : Meromorphic a) (k : frac a) :
    represented (n:=n) (fun p => a p.η) := by
  refine ⟨fun z => a z • 1,⟨fun i j => h.mul (Meromorphic.const _),?_⟩,?_⟩
  · intro p;rw [smul_mulVec,one_mulVec]
  intro i j
  by_cases he : i=j
  · simp [he,k]
  simp [he,frac.zero]


theorem const (a : ℤ) : represented (n:=n) (fun _ => (a:ℂ)) :=
  scalar (Meromorphic.const _) (frac.const _)
theorem zero : represented (n:=n) (fun _ => (0:ℂ)) := by simpa using const (n:=n) 0
theorem one : represented (n:=n) (fun _ => (1:ℂ)) := by simpa using const (n:=n) 1

theorem add (h : represented f) (k : represented g) :
    represented (fun p => f p + g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z+N z,⟨fun i j => (hm.1 i j).add (hn.1 i j),?_⟩,
    fun i j => (ha i j).add (hb i j)⟩
  intro p;rw [add_mulVec,hm.2,hn.2,add_smul]

theorem sub (h : represented f) (k : represented g) :
    represented (fun p => f p - g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z-N z,⟨fun i j => (hm.1 i j).sub (hn.1 i j),?_⟩,
    fun i j => (ha i j).sub (hb i j)⟩
  intro p;rw [sub_mulVec,hm.2,hn.2,sub_smul]

theorem mul (h : represented f) (k : represented g) :
    represented (fun p => f p * g p) := by
  obtain ⟨M,hm,ha⟩ := h
  obtain ⟨N,hn,hb⟩ := k
  refine ⟨fun z => M z*N z,⟨?_,?_⟩,fun i j => ?_⟩
  · intro i j x
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum (fun k _ => ((hm.1 i k).mul (hn.1 k j)) x)
  · intro p;rw [←mulVec_mulVec,hn.2,mulVec_smul,hm.2,smul_smul,mul_comm]
  simp only [Matrix.mul_apply]
  exact frac.sum _ fun k _ => (ha i k).mul (hb k j)

theorem sum {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ}
    (h : ∀ i ∈ s, represented (F i)) : represented (fun p => ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (n:=n)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {ι : Type} (s : Finset ι) {F : ι → Line n → ℂ}
    (h : ∀ i ∈ s, represented (F i)) : represented (fun p => ∏ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (n:=n)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {M : Line n → Matrix ι ι ℂ}
    (h : ∀ i j, represented (fun p => M p i j)) :
    represented (fun p => (M p).det) := by
  simp only [Matrix.det_apply']
  exact sum _ fun σ _ => (const (Equiv.Perm.sign σ)).mul (prod _ fun i _ => h (σ i) i)

theorem pow (h : represented f) (k : ℕ) : represented (fun p => f p ^ k) := by
  induction k with
  | zero => simpa using one (n:=n)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem neg (h : represented f) : represented (fun p => -f p) := by
  simpa using (zero (n:=n)).sub h

end represented

end XXZ.Step65.Integral
end
