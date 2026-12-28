import XXZ.PhaseThreeOddBaxter
/-! Step 65 (4) on the whole space. A simultaneous eigenbasis is
only used at the point of evaluation. No derivative of that basis
enters the computation. -/
noncomputable section
open Matrix Finset PowerSeries
namespace XXZ.Step65.Odd
variable {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Block (ι : Type*) (L : ℕ) := Matrix (Fin L × ι) (Fin L × ι) ℂ

def Action (W : Matrix ι ι ℂ) (A : Block ι L) (B : ι → Mat L) : Prop :=
  ∀ i j a b, (∑ c, A (i,a) (j,c) * W c b) = W a b * B b i j

theorem Action.det {A : Block ι L} {B : ι → Mat L} {W : Matrix ι ι ℂ}
    (h : Action W A B) (hw : W.det ≠ 0) :
    A.det = ∏ b, (B b).det := by
  let e := Equiv.prodComm ι (Fin L)
  let U := reindex e e (blockDiagonal (fun _ : Fin L => W))
  have hu : U.det ≠ 0 := by
    unfold U
    rw [det_reindex_self,det_blockDiagonal]
    exact prod_ne_zero_iff.mpr fun _ _ => hw
  have he : A * U = U * blockDiagonal B := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type]
    simpa [U,e,reindex_apply,blockDiagonal_apply,mul_ite,ite_mul] using h i j a b
  have hm := congrArg Matrix.det he
  rw [det_mul,det_mul,det_blockDiagonal,mul_comm U.det] at hm
  exact mul_right_cancel₀ hu hm

theorem full_det {α ν : ℂ} {V U : Series} (hn : ν ≠ 0) (hv : constantCoeff V = ν)
    {W : Matrix ι ι ℂ} (hw : W.det ≠ 0)
    {R : ι → Series} {B J : ι → Mat L} {A₀ B₀ J₀ : Block ι L}
    (hA : Action W A₀ (fun b => G L (R b) U))
    (hB : Action W B₀ B) (hJ : Action W J₀ J)
    (h : ∀ b, Variation α ν V (R b) U (B b) (J b)) :
    A₀.det * B₀.det = ν^(L*Fintype.card ι) * J₀.det := by
  rw [hA.det hw,hB.det hw,hJ.det hw,←prod_mul_distrib]
  simp_rw [fun b => (h b).det hn hv]
  rw [prod_mul_distrib,prod_const,card_univ,pow_mul]

end XXZ.Step65.Odd
