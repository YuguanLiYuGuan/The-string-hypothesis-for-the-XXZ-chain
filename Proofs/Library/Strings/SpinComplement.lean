import AnnalsGibbs.OpenSector

/-! §2 spin reversal acts on both the auxiliary index and the entire
quantum word. The computation is valid for arbitrary site parameters. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
open Complex Matrix
variable {L : ℕ}
set_option maxHeartbeats 930000

def word (L : ℕ) : Word L ≃ Word L := ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
def aux : Bool ≃ Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩

def Paired (X Y : Row L) : Prop :=
  ∀ (a b : Bool) (s t : Word L), Y (!a) (!b) sᶜ tᶜ = X a b s t

theorem Paired.mul {X Y A B : Row L} (h : Paired X Y) (k : Paired A B) :
    Paired (X * A) (Y * B) := by
  intro a b s t
  symm
  rw [Matrix.mul_apply (M:=X),Matrix.mul_apply (M:=Y),Matrix.sum_apply,Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  refine Fintype.sum_equiv aux _ _ fun c => ?_
  refine Fintype.sum_equiv (word L) _ _ fun v => ?_
  exact congrArg₂ (·*·) (h a c s v).symm (k c b v t).symm

theorem site (i : Fin L) (η u : ℂ) : Paired (S i η u) (S i η u) := by
  intro a b s t
  have hp (x : Bool) : put i (!x) sᶜ = (put i x s)ᶜ := by
    ext j
    cases x <;> by_cases he : j = i <;> simp [put,he]
  have hb : bit i sᶜ = !(bit i s) := by
    by_cases hi : i ∈ s <;> simp [bit,hi]
  have wr (a b : Bool) (s t : Word L) :
      S i η u a b s t = ∑ y, R η u a (bit i s) b y * (Pi.single t (1:ℂ) : Word L → ℂ) (put i y s) := by
    simpa only [mulVec_single_one] using! site_act i η u a b (Pi.single t 1) s
  rw [wr,wr,hb]
  symm
  apply Fintype.sum_equiv aux
  intro y
  change _ = R η u _ _ _ (!y) * (Pi.single tᶜ (1:ℂ) : Word L → ℂ) (put i (!y) sᶜ)
  rw [hp]
  simp [R,Pi.single_apply]

theorem mirror (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    Paired (T l η θ u) (T l η θ u) := by
  induction l with
  | nil =>
    rw [T_nil]
    intro a b s t
    by_cases hab : a=b <;> simp [Matrix.one_apply,hab]
  | cons i l ih =>
    rw [T_cons]
    exact (site _ _ _).mul ih

#print axioms Paired.mul
#print axioms site
#print axioms mirror
end XXZ.AnnalsGibbs.Q.Generic.ABA.Reversal
end
