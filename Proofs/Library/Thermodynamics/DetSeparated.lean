import XXZ.PhaseFourDetDifference

/-! Expand the divided-difference determinant as a finite sum of
products. Both factors in every product have analytic representatives
on the original spin space. -/
noncomputable section
open Polynomial Complex Matrix Finset
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
variable {n : ℕ} {α : ℂ}

def Factors (α : ℂ) (f : Line n → ℂ) := ∃ M, AtCenter α f M

def Separated (α : ℂ) (K : Line n → Line n → ℂ) :=
  ∃ (κ : Type) (_ : Fintype κ) (A B : κ → Line n → ℂ),
    (∀ k, Factors α (A k)) ∧ (∀ k, Factors α (B k)) ∧
      ∀ p q, K p q = ∑ k, A k p * B k q

theorem Factors.of_eval {f : Line n → ℂ} {a : ℂ} (h : EvalAt α 0 f a) :
    Factors α f := h.imp fun _ hM => hM.1

theorem Factors.const (c : ℂ) : Factors α (fun _ : Line n => c) :=
  Factors.of_eval (EvalAt.const c)

theorem Factors.mul {f g : Line n → ℂ} (h : Factors α f) (k : Factors α g) :
    Factors α (fun p => f p * g p) := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨N,hn⟩ := k
  exact ⟨_,hm.mul hn⟩

theorem Pivots.entry_J (h : Pivots n α) (i j : Index n) :
    Factors α (fun p : Line n => WeightedMap.jacobianAt (coordinate (cosh p.η)) p.w i j) := by
  obtain ⟨A,hA⟩ := h.coordinates
  have hw (k : Index n) : EvalAt α 0 (fun p => p.w k) ((0 : Index n → ℂ) k) :=
    ⟨A k,hA k,by rw [mulVec_zero,smul_zero]⟩
  let a := finSumFinEquiv i
  let b := finSumFinEquiv j
  have hp := EvalAt.site_coeff (b:=fun p => p.w + direction b) (c:=0 + direction b)
    (fun k => (hw k).add (EvalAt.const _)) a.val
  have hm := EvalAt.site_coeff (b:=fun p => p.w - direction b) (c:=0 - direction b)
    (fun k => (hw k).sub (EvalAt.const _)) a.val
  have e (p : Line n) : WeightedMap.jacobianAt (coordinate (cosh p.η)) p.w i j =
      J (cosh p.η) p.w a b := by simp [J,a,b]
  simp_rw [e,centered_J]
  exact Factors.of_eval ((hp.sub hm).mul (EvalAt.const _))

namespace Separated
variable {K L : Line n → Line n → ℂ}

theorem simple {f g : Line n → ℂ} (hf : Factors α f) (hg : Factors α g) :
    Separated α (fun p q => f p * g q) :=
  ⟨Unit,inferInstance,fun _ => f,fun _ => g,fun _ => hf,fun _ => hg,fun p q => by simp⟩

theorem left {f : Line n → ℂ} (h : Factors α f) :
    Separated α (fun p _ => f p) := by simpa using simple h (Factors.const 1)

theorem right {f : Line n → ℂ} (h : Factors α f) :
    Separated α (fun _ q => f q) := by simpa using simple (Factors.const 1) h

theorem const (a : ℂ) : Separated α (fun _ _ : Line n => a) := left (Factors.const a)

theorem add (h : Separated α K) (g : Separated α L) :
    Separated α (fun p q => K p q + L p q) := by
  obtain ⟨ι,hi,A,B,ha,hb,he⟩ := h
  obtain ⟨κ,hk,C,D,hc,hd,hf⟩ := g
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim A C,Sum.elim B D,?_,?_,?_⟩
  · rintro (i|i);exact ha i;exact hc i
  · rintro (i|i);exact hb i;exact hd i
  intro p q
  simp only [he,hf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mul (h : Separated α K) (g : Separated α L) :
    Separated α (fun p q => K p q * L p q) := by
  obtain ⟨ι,hi,A,B,ha,hb,he⟩ := h
  obtain ⟨κ,hk,C,D,hc,hd,hf⟩ := g
  refine ⟨ι × κ,inferInstance,fun i p => A i.1 p * C i.2 p,fun i p => B i.1 p * D i.2 p,
    fun i => (ha _).mul (hc _),fun i => (hb _).mul (hd _),?_⟩
  intro p q
  dsimp only
  rw [he,hf,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sum {ι : Type} (s : Finset ι) {F : ι → Line n → Line n → ℂ}
    (h : ∀ i ∈ s, Separated α (F i)) :
    Separated α (fun p q => ∑ i ∈ s, F i p q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n:=n) (α:=α) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {ι : Type} (s : Finset ι) {F : ι → Line n → Line n → ℂ}
    (h : ∀ i ∈ s, Separated α (F i)) :
    Separated α (fun p q => ∏ i ∈ s, F i p q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n:=n) (α:=α) 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem det {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Line n → Line n → Matrix ι ι ℂ}
    (h : ∀ i j, Separated α (fun p q => F p q i j)) :
    Separated α (fun p q => (F p q).det) := by
  simp only [Matrix.det_apply']
  exact sum _ (fun σ _ => (const _).mul (prod _ (fun i _ => h (σ i) i)))

end Separated

def pairMatrix (p q : Line n) := (1/2:ℂ) •
  (WeightedMap.jacobianAt (coordinate (cosh p.η)) p.w +
    WeightedMap.jacobianAt (coordinate (cosh q.η)) q.w)

def pairDet (p q : Line n) := (pairMatrix p q).det

theorem Pivots.pair (h : Pivots n α) : Separated α (pairDet (n:=n)) := by
  apply Separated.det (F:=pairMatrix)
  intro i j
  exact (Separated.const _).mul ((Separated.left (h.entry_J i j)).add
    (Separated.right (h.entry_J i j)))

theorem pairDet_frame (p : Frame n) (i j : Word n) :
    pairDet (p.line i) (p.line j) = diagonal (fun k => jdet (p.line k)) i j := by
  rw [←delta_frame,pairDet,pairMatrix,delta,difference,p.eta_eq,p.eta_eq]

end XXZ.Step65.Det
