import StringsIX.SelectSpectrum

/-! Rellich's theorem for one real analytic curve of normal matrices is
an explicit hypothesis. To treat an entire family it is enough to pick,
among analytic matrices diagonal in pointwise common bases, one with
the largest possible number of distinct eigenvalues somewhere on the
interval. That maximum persists on a neighbourhood. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

abbrev ONB (J : Type) [Fintype J] := OrthonormalBasis J ℂ (EuclideanSpace ℂ J)

variable {J : Type} [Fintype J]

def Entries (S : Set ℝ) (A : ℝ → Matrix J J ℂ) : Prop :=
  ∀ x ∈ S, ∀ i j, AnalyticAt ℝ (fun r => A r i j) x

def Diagonalizes (S : Set ℝ) (A : ℝ → Matrix J J ℂ)
    (B : ℝ → ONB J) (f : ℝ → J → ℂ) : Prop :=
  ∀ x ∈ S, ∀ i, A x *ᵥ (B x i).ofLp = f x i • (B x i).ofLp

/-- The one-parameter normal matrix theorem of A. Rainer,
Perturbation theory for normal operators, arXiv:1111.4475.
Normality is expressed by unitary diagonalizability at each point.
There is no prior continuity requirement on these pointwise bases. -/
def Rellich (J : Type) [Fintype J] : Prop :=
  ∀ (S : Set ℝ), IsOpen S → IsPreconnected S → S.Nonempty →
    ∀ A : ℝ → Matrix J J ℂ, Entries S A → (∃ B f, Diagonalizes S A B f) →
      ∃ C a, Diagonalizes S A C a ∧ ∀ x ∈ S, ∀ i,
        AnalyticAt ℝ (fun r => a r i) x ∧ ∀ j, AnalyticAt ℝ (fun r => C r i j) x

variable {S : Set ℝ} {A T : ℝ → Matrix J J ℂ} {B : ℝ → ONB J}
  {f g : ℝ → J → ℂ}

theorem largest (hs : S.Nonempty) (B : ℝ → ONB J) :
    ∃ A f, Entries S A ∧ Diagonalizes S A B f ∧ ∃ x ∈ S,
      ∀ T g, Entries S T → Diagonalizes S T B g → ∀ y ∈ S, distinct (g y) ≤ distinct (f x) := by
  classical
  let P := fun n => ∃ A f, Entries S A ∧ Diagonalizes S A B f ∧ ∃ x ∈ S, distinct (f x) = n
  obtain ⟨x,hx⟩ := hs
  have h0 : P (distinct (fun _ : J => (0:ℂ))) := by
    refine ⟨fun _ => 0,fun _ _ => 0,fun _ _ _ _ => analyticAt_const,?_,x,hx,rfl⟩
    intro y hy i
    simp
  obtain ⟨A,f,hA,hf,r,hr,he⟩ := Nat.findGreatest_spec (P:=P) (distinct_le _) h0
  refine ⟨A,f,hA,hf,r,hr,fun T g hT hg y hy => ?_⟩
  rw [he]
  exact Nat.le_findGreatest (P:=P) (distinct_le _) ⟨T,g,hT,hg,y,hy,rfl⟩

theorem maximizer (hr : Rellich J) (ho : IsOpen S) (hc : IsPreconnected S) (hs : S.Nonempty)
    (B : ℝ → ONB J) :
    ∃ (C : ℝ → ONB J) (x : ℝ), x ∈ S ∧
      (∀ y ∈ S, ∀ i j, AnalyticAt ℝ (fun t => C t i j) y) ∧
      ∀ᶠ y in 𝓝 x, ∀ T g, Entries S T → Diagonalizes S T B g → ∀ i,
        ∃ z : ℂ, T y *ᵥ (C y i).ofLp = z • (C y i).ofLp := by
  obtain ⟨A,f,hA,hf,x,hx,hmax⟩ := largest hs B
  obtain ⟨C,a,ha,hC⟩ := hr S ho hc hs A hA ⟨B,f,hf⟩
  refine ⟨C,x,hx,fun y hy i => (hC y hy i).2,?_⟩
  have hn := distinct_near (g:=a) (x:=x) fun i => (hC x hx i).1.continuousAt
  filter_upwards [ho.mem_nhds hx,hn] with y hy hxy T g hT hg i
  have he : distinct (f x) ≤ distinct (f y) := by
    rw [same_spectrum (hf x hx) (ha x hx),same_spectrum (hf y hy) (ha y hy)]
    exact hxy
  refine shared_line (hf y hy) (hg y hy) (separated ?_) ((C y).orthonormal.ne_zero i) (ha y hy i)
  intro z
  apply le_trans _ he
  refine hmax (fun r => A r + z • T r) (fun r k => f r k + z*g r k) ?_ ?_ y hy
  · intro r hr j k
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact (hA r hr j k).add (analyticAt_const.mul (hT r hr j k))
  · intro r hr j
    rw [add_mulVec,smul_mulVec,hf r hr,hg r hr,smul_smul,add_smul]

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.largest
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.maximizer
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
