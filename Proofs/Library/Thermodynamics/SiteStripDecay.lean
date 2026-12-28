import XXZ.PhaseFourSiteStripTrace

/-! Step 69 §§4–5. Keep g in each local action. The factor in
(10) for the two physical indices is then 2 |g|². The diagonal
part of the Hermitian form is all that is needed for (12)–(13). -/
noncomputable section
open Matrix Complex Finset
open scoped Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin
variable {M k : ℕ} {η v : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

def residue (G : EndSpace M) := G - (G.trace / ((M:ℂ)+1)) • (1:EndSpace M)
def factor (M : ℕ) (η v : ℂ) := 2 * ‖scalar M η v‖^2
abbrev Label := Bool × Bool

theorem factor_pos (M : ℕ) (hi : η.re=0) (hv : v.re≠0) : 0 < factor M η v := by
  have h : scalar M η v ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hv])) (sinh_off hv)
  unfold factor
  positivity

structure Conservation (η v : ℂ) (Q : EndSpace M → ℝ) : Prop where
  sum : ∀ G, (∑ i : Label, Q (localAction η v G i.1 i.2)) = factor M η v * Q G
  split : ∀ G, Q (residue G) = Q G - ‖G.trace‖^2/((M:ℝ)+1)

theorem Conservation.le (h : Conservation η v Q) (G : EndSpace M) :
    Q (residue G) ≤ Q G := by rw [h.split];exact sub_le_self _ (by positivity)

theorem Conservation.eq (h : Conservation η v Q) (he : Q (residue G) = Q G) :
    G.trace=0 ∧ residue G=G := by
  have ht : ‖G.trace‖ ^2 / ((M:ℝ)+1) = 0 := by rw [h.split] at he;linarith
  have hn : G.trace = 0 := by
    have hh := (div_eq_zero_iff.mp ht).resolve_right (by positivity)
    simpa using hh
  exact ⟨hn,by simp [residue,hn]⟩

theorem Silent.step (h₁ : G.trace=0)
    (h₂ : ∀ a b, Silent η v k (localAction η v G a b)) : Silent η v (k+1) G := by
  induction k with
  | zero => rw [Silent];exact ⟨h₁,h₂⟩
  | succ k ih =>
    rw [Silent]
    exact ⟨ih (fun a b => (h₂ a b).weaken (Nat.le_succ _)),h₂⟩

theorem Conservation.silent (h : Conservation η v Q) (hq : ∀ X, 0 ≤ Q X) (hg : Q G = 0)
    (k : ℕ) : Silent η v k G := by
  induction k generalizing G with
  | zero =>
    exact (h.eq (le_antisymm (h.le G) (by rw [hg];exact hq _))).1
  | succ k ih =>
    have hs := h.sum G
    rw [hg,mul_zero] at hs
    apply Silent.step (h.eq (le_antisymm (h.le G) (by rw [hg];exact hq _))).1
    intro a b
    exact ih ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq _)).mp hs (a,b) (mem_univ _))

theorem Conservation.positive (h : Conservation η v Q) (hp : Regular M η) (hi : η.re=0)
    (hv : v.re≠0) (hq : ∀ X, 0 ≤ Q X) (hg : G≠0) : 0 < Q G :=
  lt_of_le_of_ne (hq G) (fun he => hg ((h.silent hq he.symm (3*M)).zero hp hi hv))

def paths (η v : ℂ) (Q : EndSpace M → ℝ) : ℕ → EndSpace M → ℝ
  | 0, G => Q G
  | l+1, G => ∑ i : Label, paths η v Q l (residue (localAction η v G i.1 i.2))

theorem Conservation.bound (h : Conservation η v Q) (k : ℕ) (G : EndSpace M) :
    paths η v Q k G ≤ factor M η v ^ k * Q G := by
  induction k generalizing G with
  | zero => simp [paths]
  | succ k ih =>
    have hf : 0 ≤ factor M η v := by unfold factor;positivity
    rw [paths,pow_succ,mul_assoc,← h.sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (ih _).trans (mul_le_mul_of_nonneg_left
      (h.le _) (pow_nonneg hf k))

theorem Conservation.equality (h : Conservation η v Q) (hi : η.re=0) (hv : v.re≠0)
    (he : paths η v Q k G = factor M η v ^ k * Q G) (ht : G.trace=0) :
    Silent η v k G := by
  induction k generalizing G with
  | zero => exact ht
  | succ k ih =>
    have hf := pow_pos (factor_pos M hi hv) k
    rw [paths,pow_succ,mul_assoc,← h.sum,Finset.mul_sum] at he
    have hle (i : Label) (_ : i ∈ (univ : Finset Label)) :
        paths η v Q k (residue (localAction η v G i.1 i.2)) ≤
          factor M η v ^ k * Q (localAction η v G i.1 i.2) :=
      (h.bound _ _).trans (mul_le_mul_of_nonneg_left (h.le _) hf.le)
    apply Silent.step ht
    intro a b
    have hh : paths η v Q k (residue (localAction η v G a b)) =
        factor M η v ^ k * Q (localAction η v G a b) :=
      (Finset.sum_eq_sum_iff_of_le hle).mp he (a,b) (mem_univ _)
    have hh' := h.bound k (residue (localAction η v G a b))
    rw [hh] at hh'
    obtain ⟨ht',hr⟩ := h.eq (le_antisymm (h.le _) (le_of_mul_le_mul_left hh' hf))
    rw [hr] at hh
    exact ih hh ht'

theorem Conservation.strict (h : Conservation η v Q) (hp : Regular M η) (hi : η.re=0)
    (hv : v.re≠0) (hg : G≠0) (ht : G.trace=0) :
    paths η v Q (3*M) G < factor M η v ^ (3*M) * Q G :=
  lt_of_le_of_ne (h.bound _ _) (fun he => hg ((h.equality hi hv he ht).zero hp hi hv))

end XXZ.Step61.Site.Fusion.Spin
end
