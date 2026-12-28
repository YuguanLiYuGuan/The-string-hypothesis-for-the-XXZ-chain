import AnnalsGibbs.OpenContinuous

/-! The equal-parameter mixed Yang--Baxter equation restores the
order of the two monodromies after taking the adjoint. -/
noncomputable section
open Matrix Complex
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ} {l : List (Fin L)}

theorem upper_reflected (η q u : ℂ) :
    sinh η * b q (u+η) + t η u * b q (-u-η) = r η u * b q (-u) := by
  have h := upper_b η (-q) u
  rw [show -u-η = -(u+η) by ring] at h ⊢
  simp only [b,cosh_neg,sinh_neg] at h ⊢
  linear_combination h

set_option maxHeartbeats 1500000 in
private theorem weighted_swap {V : Type} [AddCommGroup V] [Module ℂ V]
    (η p q u : ℂ) (a b₁ c d a' b' c' d' : V)
    (ha : t η u • a + sinh η • b₁ = t η u • a' + sinh η • c')
    (hb : sinh η • a + t η u • b₁ = t η u • b' + sinh η • d')
    (hc : t η u • c + sinh η • d = sinh η • a' + t η u • c')
    (hd : sinh η • c + t η u • d = sinh η • b' + t η u • d') :
    r η u • (b p (u+η) • (b q u • a + b q (-u) • b₁) +
      b p (-u-η) • (b q u • c + b q (-u) • d)) =
    r η u • (b p u • (b q (u+η) • a' + b q (-u-η) • b') +
      b p (-u) • (b q (u+η) • c' + b q (-u-η) • d')) := by
  rw [smul_add,smul_comm (r η u) (b p (u+η)),smul_comm (r η u) (b p (-u-η))]
  rw [smul_add (r η u),smul_add (r η u),smul_add (r η u)]
  simp only [smul_smul (r η u),← upper_b,← upper_reflected]
  linear_combination (norm := module)
    (b p (u+η) * b q (u+η)) • ha + (b p (u+η) * b q (-u-η)) • hb +
    (b p (-u-η) * b q (u+η)) • hc + (b p (-u-η) * b q (-u-η)) • hd

set_option maxHeartbeats 1300000 in
theorem swap_rows (hl : l.Nodup) (η : ℂ) (θ : Fin L → ℂ) (p q u : ℂ) :
    let F := T l η θ u
    let G := back l η θ u
    r η u • tau l η θ p q u =
      r η u • (b p u • (b q (u+η) • (G false false * F false false) +
        b q (-u-η) • (G true false * F false true)) +
      b p (-u) • (b q (u+η) • (G false true * F true false) +
        b q (-u-η) • (G true true * F true true))) := by
  have e (i j : Bool) := congrArg (fun Y : Pair L => Y (i,j) (j,i)) (mixed_rev hl η θ u u)
  simp only [LRL,RLR] at e
  dsimp only [tau,A,D]
  rw [(diagonal η θ q u l).1, (diagonal η θ q u l).2]
  apply weighted_swap
  · simpa [R,t,add_comm] using e false false
  · simpa [R,t,add_comm] using e false true
  · simpa [R,t,add_comm] using e true false
  · simpa [R,t,add_comm] using e true true

#print axioms upper_reflected
#print axioms swap_rows
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
