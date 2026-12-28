import AFYChain

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad

open scoped Matrix

/-- Factor the specified polynomial without using any choice of a new solution
    of Baxter's equation. The argument also allows losses of degree. -/
theorem factor {L k r : ℕ} {d : Boundary} (hd : d.r = r)
    {F : ℂ → ℂ} {q : Fin (k+1) → ℂ}
    (hq : (tqZ 0 (Complex.I * (1:ℝ)) L k F d).RealSolution q) :
    ∃ (w : Fin (r * k) → ℂ ⊕ Unit) (C : ℂ), C ≠ 0 ∧
      ∀ x, (tqZ 0 (Complex.I * (1:ℝ)) L k F d).eval q x = C * rational.Q w x := by
  have hn : Bax.poly rational.s rational.c q (ends d.per d.fst d.snd) ≠ 0 := by
    rw [← model_rational.s_eq, ← model_rational.c_eq]
    intro hz
    exact hq.1 (funext fun x => (eval_eqZ 0 _ d F q x).trans (congrFun hz x))
  have he : (ends d.per d.fst d.snd).r = r := by rw [← hd]; cases d <;> rfl
  have h := model_rational.list (ends d.per d.fst d.snd) hn
  rw [he] at h
  obtain ⟨w,C,hC,hq'⟩ := h
  exact ⟨w,C,hC,fun x => by rw [eval_eqZ, model_rational.s_eq, model_rational.c_eq, hq']⟩

variable {J f : ℝ} {e : Boundary} (B : ∀ n, JointBasis J f 1 e n)

def boundaryAt (n : ℕ) (i : Spins (n+2)) : Boundary :=
  (e.conv J false fun _ => (B n).M i).at (n+2)

def vectorAt (n : ℕ) (i : Spins (n+2)) : Spins (n+2) → ℂ :=
  turned false (decide (n+2 < 2 * (B n).M i)) ((B n).ψ i)

/-- The same root lists work for all laws after the eigenvectors and their
    projective polynomials have been fixed, including in degenerate spaces. -/
theorem prescribed (hJ : J ≠ 0)
    (F : ∀ n, Spins (n+2) → ℂ → ℂ) (q : ∀ n i, Fin ((B n).minority i + 1) → ℂ)
    (hf : ∀ n i u, tauZ 0 (Complex.I * (1:ℝ)) (n+2) u (boundaryAt B n i) *ᵥ
      vectorAt B n i = F n i u • vectorAt B n i)
    (hq : ∀ n i, (tqZ 0 (Complex.I * (1:ℝ)) (n+2) ((B n).minority i) (F n i)
      (boundaryAt B n i)).RealSolution (q n i)) :
    ∃ w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit,
      (∀ n i, ∃ C : ℂ, C ≠ 0 ∧ ∀ x, (tqZ 0 (Complex.I * (1:ℝ)) (n+2)
        ((B n).minority i) (F n i) (boundaryAt B n i)).eval (q n i) x = C * rational.Q (w n i) x) ∧
      (∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n)) ∧
      ∀ {l T}, Equilibrium l T → ∀ P ∈ Laws B 0 0 (1/2), Result B w P l T (fun L => √(L:ℝ)) := by
  have hd : ∀ n i, (boundaryAt B n i).r = e.r := fun n i => conv_at_r ..
  choose w C hw using fun n i => factor (hd n i) (hq n i)
  have hr : ∀ n, RootsZ 0 rational (neg:=false) (Δ:=1) (B n) (w n) :=
    fun n i => ⟨F n i,q n i,C n i,hf n i,hq n i,hw n i⟩
  exact ⟨w,fun n i => ⟨C n i,hw n i⟩,hr,
    fun {_ _} he _ hp => selected B hJ hr he hp sqrt_scale.1 sqrt_scale.2⟩

#print axioms factor
#print axioms prescribed
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
end
