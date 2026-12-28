import StringsIX.FlipIXVector

/-! Compose the spin-reversal and alternating transformations, retaining
both the full spin unitary and the isometry between individual sectors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

open WithLp
variable {k l : ℕ} {ι : Type} [Fintype ι]

abbrev Space (n m : ℕ) := EuclideanSpace ℂ (SectorWords n m)

structure Change (n m k : ℕ) where
  op : Physical n ≃ₐ[ℝ] Physical n
  U : Physical n
  unitary : U ∈ unitary (Physical n)
  conjugate : ∀ X, op X = U * X * star U
  project : op (sector n m) = sector n k
  vectors : Space n m ≃ₗᵢ[ℂ] Space n k
  lift : ∀ v, (liftVector (vectors v)).ofLp = U *ᵥ (liftVector v).ofLp

def unchanged (n m : ℕ) : Change n m m where
  op := AlgEquiv.refl
  U := 1
  unitary := (unitary (Physical n)).one_mem
  conjugate X := by simp
  project := rfl
  vectors := LinearIsometryEquiv.refl ℂ _
  lift v := by simp

def reverseChange (hm : m+k=n) : Change n m k where
  op := reversal n
  U := F n
  unitary := F_unitary n
  conjugate X := by rw [reversal_apply,F_self]
  project := reversal_sector hm
  vectors := reverseIsometry hm
  lift := reversal_lift hm

def signChange (n m : ℕ) : Change n m m where
  op := alternating n
  U := V n
  unitary := V_unitary n
  conjugate X := by rw [alternating_apply,V_self]
  project := alternating_sector n m
  vectors := signIsometry n m
  lift := alternating_lift

def Change.thenApply (a : Change n m k) (b : Change n k l) : Change n m l where
  op := a.op.trans b.op
  U := b.U * a.U
  unitary := (_root_.unitary (Physical n)).mul_mem b.unitary a.unitary
  conjugate X := by
    change b.op (a.op X) = _
    rw [b.conjugate,a.conjugate,star_mul]
    simp only [mul_assoc]
  project := by
    change b.op (a.op (sector n m)) = sector n l
    rw [a.project,b.project]
  vectors := a.vectors.trans b.vectors
  lift v := by
    change (liftVector (b.vectors (a.vectors v))).ofLp = _
    rw [b.lift,a.lift,Matrix.mulVec_mulVec]

variable (a : Change n m k)

theorem Change.trace (X : Physical n) : (a.op X).trace = X.trace := by
  have hu := a.unitary.1
  rw [a.conjugate,Matrix.trace_mul_comm,←mul_assoc,hu,Matrix.one_mul]

theorem Change.complex (c : ℂ) (X : Physical n) : a.op (c • X) = c • a.op X := by
  rw [a.conjugate,a.conjugate,mul_smul_comm,smul_mul_assoc]

theorem Change.law {K T : Physical n} (h : a.op K = T) : GibbsLaw a.op m k K T :=
  transport a.op K T a.trace a.complex a.project h

def Change.basis (B : SectorBasis ι n m) : SectorBasis ι n k := B.map a.vectors

theorem Change.eigen {X T : Physical n} (h : a.op X = T) (B : SectorBasis ι n m)
    (i : ι) (e : ℂ) (hx : X *ᵥ (liftVector (B i)).ofLp = e • (liftVector (B i)).ofLp) :
    T *ᵥ (liftVector (a.basis B i)).ofLp = e • (liftVector (a.basis B i)).ofLp := by
  have hu := a.unitary.1
  rw [←h,a.conjugate,Change.basis,OrthonormalBasis.map_apply,a.lift,Matrix.mulVec_mulVec,
    mul_assoc (a.U*X),hu,Matrix.mul_one,←Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul]

def diagonalValue (B : SectorBasis ι n m) (X : Physical n) (i : ι) : ℂ :=
  star (liftVector (B i)).ofLp ⬝ᵥ (X *ᵥ (liftVector (B i)).ofLp)

theorem Change.diagonal (B : SectorBasis ι n m) (X : Physical n) (i : ι) :
    diagonalValue (a.basis B) (a.op X) i = diagonalValue B X i := by
  have hu : a.Uᴴ * a.U = 1 := a.unitary.1
  rw [diagonalValue,diagonalValue,Change.basis,OrthonormalBasis.map_apply,a.lift,
    a.conjugate,Matrix.star_mulVec,← Matrix.dotProduct_mulVec]
  change star (liftVector (B i)).ofLp ⬝ᵥ
    (a.Uᴴ *ᵥ ((a.U * X * a.Uᴴ) *ᵥ (a.U *ᵥ (liftVector (B i)).ofLp))) = _
  rw [Matrix.mulVec_mulVec,←mul_assoc,←mul_assoc,hu,Matrix.one_mul,
    Matrix.mulVec_mulVec,mul_assoc,hu,Matrix.mul_one]

def lineLaw (B : SectorBasis ι n m) (K : Physical n) :=
  boltzmann fun i => (diagonalValue B K i).re

theorem Change.probability {K T : Physical n} (h : a.op K = T) (B : SectorBasis ι n m) :
    lineLaw (a.basis B) T = lineLaw B K := by
  simp only [← h,lineLaw,a.diagonal]

theorem Change.lines {H H' K T : Physical n} (hH : a.op H = H') (hK : a.op K = T)
    (B : SectorBasis ι n m) (E W : ι → ℝ)
    (he : ∀ i, H *ᵥ (liftVector (B i)).ofLp = (E i:ℂ) • (liftVector (B i)).ofLp)
    (hw : ∀ i, K *ᵥ (liftVector (B i)).ofLp = (W i:ℂ) • (liftVector (B i)).ofLp) :
    GibbsLaw a.op m k K T ∧ ∀ i,
      H' *ᵥ (liftVector (a.basis B i)).ofLp = (E i:ℂ) • (liftVector (a.basis B i)).ofLp ∧
      T *ᵥ (liftVector (a.basis B i)).ofLp = (W i:ℂ) • (liftVector (a.basis B i)).ofLp :=
  ⟨a.law hK, fun i => ⟨a.eigen hH B i _ (he i),a.eigen hK B i _ (hw i)⟩⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.trace
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.complex
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.law
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.eigen
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.diagonal
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.probability
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Change.lines
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
