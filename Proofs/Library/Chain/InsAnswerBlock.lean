import InsKernelTail
import InsFront

/-! Evaluate the r unrestricted records, the last spin of the block,
and the two balanced records of the right exterior site. The order
of the spin sum is fixed by Fin.snocEquiv in mathlib4 v4.36.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0). -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 950000
variable {r n : ℕ}

private def siteIntegral (Δ : ℝ) (w : Params) (X : Physical (r+1))
    (f : Triple → ℂ) (s : Triple) (y : Bits (r+1)) (B : Interior (r+1)) :=
  ∫ A, ∑ i : Bool, ∫ C,
    term (physical (r+1)) X w.1 w.2 Δ y ((s,A,C,i),B) * f (A,C,i)
      ∂pathMeasure ∂pathMeasure

private theorem siteIntegral_integrable (Δ : ℝ) (w : Params) (X : Physical (r+1))
    {f : Triple → ℂ} (hf : MemLp f 2 siteLaw) (s : Triple) (y : Bits (r+1)) :
    Integrable (siteIntegral Δ w X f s y) (interiorLaw (r+1)) := by
  have hi := kernel_tail_integrable Δ w X hf s y
  apply hi.integral_prod_right.congr
  filter_upwards [hi.prod_left_ae] with B hB
  exact integral_siteLaw_order _ hB

private theorem sum_siteIntegral (Δ : ℝ) (w : Params) (X : Physical (r+1))
    {f : Triple → ℂ} (hf : MemLp f 2 siteLaw) (s : Triple) (c : ℂ) :
    (∑ y : Bits r, ∫ B, ∑ a : Bool, c * siteIntegral Δ w X f s (Fin.snoc y a) B
        ∂interiorLaw (r+1)) = c * blockRow Δ w X f s := by
  have he : blockRow Δ w X f s =
      ∑ x : Bits (r+1), ∫ B, siteIntegral Δ w X f s x B ∂interiorLaw (r+1) :=
    blockRow_tail Δ w X hf s
  rw [he,← (Fin.snocEquiv (fun _ : Fin (r+1) => Bool)).sum_comp,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun a _ =>
    (siteIntegral_integrable Δ w X hf s (Fin.snoc y a)).const_mul c)]
  simp only [integral_const_mul, Finset.mul_sum, Fin.snocEquiv_apply]

private theorem answer_pair (ν : Law (n+1+1)) [∀ i, IsFiniteMeasure (ν i)]
    (G : Test (n+1+1)) (h₀ : ν 0 = bal) (h₁ : ν (Fin.succ 0) = bal)
    (g : Bool → Record → Bool → Record → ℂ)
    (h : ∀ (a : Bool) (A : Record) (i : Bool) (C : Record),
      Answer (fun j : Fin n => ν j.succ.succ)
        (fun x D => G (Fin.cons a (Fin.cons i x))
          (Fin.cons (UnrestrictedRecord.ofBalanced A)
            (Fin.cons (UnrestrictedRecord.ofBalanced C) D))) (g a A i C)) :
    Answer ν G (∑ a : Bool, ∫ A, ∑ i : Bool, ∫ C, g a A i C ∂pathMeasure ∂pathMeasure) := by
  refine answer_front_sum ν G h₀
    (fun t => ∑ i : Bool, ∫ C, g t.2 t.1 i C ∂pathMeasure) ?_
  intro a A
  exact answer_front_sum (fun j : Fin (n+1) => ν j.succ)
    (fun x D => G (Fin.cons a x) (Fin.cons (UnrestrictedRecord.ofBalanced A) D)) h₁
    (fun t => g a A t.2 t.1) (h a A)

/-- The initial r spins and records are removed at the same cut. The
next spin completes the block by snoc. The next two records are
balanced; their intervening spin is that of the right exterior site. -/
theorem answer_block (μ : Law (r+(n+1+1))) [∀ i, IsFiniteMeasure (μ i)]
    (F : Test (r+(n+1+1)))
    (h₁ : ∀ i : Fin (r+(n+1+1)), i.val < r → μ i = UnrestrictedRecord.law)
    (h₂ : ∀ i : Fin (r+(n+1+1)), r ≤ i.val → i.val < r+2 → μ i = bal)
    (Δ : ℝ) (w : Params) (X : Physical (r+1)) {f : Triple → ℂ} (hf : MemLp f 2 siteLaw)
    (s : Triple) (c : ℂ)
    (h : ∀ (y : Bits r) (B : Fin r → UnrestrictedRecord)
      (a : Bool) (A : Record) (i : Bool) (C : Record),
      Answer (fun j : Fin n => μ (Fin.natAdd r j.succ.succ))
        (fun x D => F (Fin.append y (Fin.cons a (Fin.cons i x)))
          (Fin.append B (Fin.cons (UnrestrictedRecord.ofBalanced A)
            (Fin.cons (UnrestrictedRecord.ofBalanced C) D))))
        (c * term (physical (r+1)) X w.1 w.2 Δ (Fin.snoc y a) ((s,A,C,i),B) * f (A,C,i))) :
    Answer μ F (c * blockRow Δ w X f s) := by
  intro hF
  have hp : (fun i : Fin r => μ (Fin.castAdd (n+1+1) i)) =
      (fun _ : Fin r => UnrestrictedRecord.law) :=
    funext fun i => h₁ _ i.isLt
  let ν := fun j : Fin (n+1+1) => μ (Fin.natAdd r j)
  have h₀ : ν 0 = bal := h₂ _ (by simp) (by simp)
  have h₁' : ν (Fin.succ 0) = bal := h₂ _ (by simp) (by simp)
  have hi := evaluate_integrable (n:=r) (m:=n+1+1) μ F hF
  rw [hp] at hi
  rw [evaluate_split (n:=r) (m:=n+1+1) μ F hF, hp, evaluate, ← sum_siteIntegral Δ w X hf s c]
  refine Finset.sum_congr rfl fun y _ => integral_congr_ae ?_
  filter_upwards [hi] with B hB
  have he := answer_pair ν (fun x D => F (Fin.append y x) (Fin.append B D)) h₀ h₁'
    (fun a A i C => c * term (physical (r+1)) X w.1 w.2 Δ
      (Fin.snoc y a) ((s,A,C,i),B) * f (A,C,i)) (h y B) (hB y)
  refine he.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [siteIntegral,mul_assoc c,integral_const_mul,← Finset.mul_sum]

#print axioms answer_block

end XXZ.AnnalsGibbs.Original.Insertion
end
