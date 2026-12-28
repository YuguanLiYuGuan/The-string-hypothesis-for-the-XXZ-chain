import AnnalsGibbs.OpEqPeriodic
import AnnalsGibbs.OpBasisPhysical

/-! §2 (237–239). Real inhomogeneities. In particular the two open
products are in reverse order after taking the conjugate transpose.
The signs depend on the length of the actual list of sites. -/

noncomputable section
namespace XXZ.Annals55.SiteAdjoint
open Matrix Complex
open AnnalsGibbs.Q AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open scoped ComplexConjugate
set_option maxHeartbeats 900000

variable {L : ℕ} {l : List (Fin L)} {η p q : ℂ} {θ : Fin L → ℂ}

def RealSites (θ : Fin L → ℂ) := ∀ i, conj (θ i) = θ i

theorem of_real (r : Fin L → ℝ) : RealSites (fun i => (r i : ℂ)) :=
  fun i => conj_ofReal (r i)

theorem RealSites.neg (hθ : RealSites θ) : RealSites (-θ) :=
  fun i => by simp [hθ i]

/-- Periodic row. The crossing shift acts on u−θᵢ at each site. -/
theorem row_adjoint (hl : l.Nodup) (he : conj η = -η) (hθ : RealSites θ)
    (u : ℂ) (a b : Bool) :
    (T l η θ (conj u - η) a b)ᴴ = sign a b • T l η θ u (!a) (!b) := by
  induction l generalizing a with
  | nil => cases a <;> cases b <;> simp [T_nil,sign]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hs (c : Bool) :
        (S i η (conj u - η - θ i) a c)ᴴ = sign a c • S i η (u-θ i) (!a) (!c) := by
      rw [show conj u - η - θ i = conj (u-θ i) - η by rw [map_sub,hθ i]; ring]
      exact site_adjoint i he _ _ _
    have term (c : Bool) :
        (S i η (conj u - η - θ i) a c * T l η θ (conj u - η) c b)ᴴ =
          sign a b • (S i η (u-θ i) (!a) (!c) * T l η θ u (!c) (!b)) := by
      rw [conjTranspose_mul,ih hn,hs,smul_mul_assoc,mul_smul_comm,
        smul_smul,sign_mul,(disjoint hi η θ u (u-θ i) (!c) (!b) (!a) (!c)).eq]
    rw [T_cons,T_cons i l η θ u,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Fintype.sum_bool,conjTranspose_add,term,
      Bool.not_true,Bool.not_false,smul_add,add_comm]

theorem periodic (hl : l.Nodup) (hθ : RealSites θ) (M : ℕ) (t φ : ℝ) (u : ℂ) :
    (transfer M l (I * (t:ℂ)) θ (twist φ) (conj u - I * (t:ℂ)))ᴴ =
      (twist φ)⁻¹ • transfer M l (I * (t:ℂ)) θ (twist φ) u := by
  let η := I * (t:ℂ)
  have he : conj η = -η := by simp [η]
  have hz : star (twist φ) = (twist φ)⁻¹ := by
    simp [twist,← starRingEnd_apply,← exp_conj,← exp_neg]
  have hn : twist φ ≠ 0 := exp_ne_zero _
  have ha : ((U l η θ (conj u - η)).A)ᴴ = (U l η θ u).D := by
    simpa only [sign,ite_true,one_smul,Bool.not_false] using! row_adjoint hl he hθ u false false
  have hd : ((U l η θ (conj u - η)).D)ᴴ = (U l η θ u).A := by
    simpa only [sign,ite_true,one_smul,Bool.not_true] using! row_adjoint hl he hθ u true true
  have hs (Y : Op L) : (twist φ)⁻¹ • Y.submatrix (fun i : Sector L M => i.val)
      (fun j : Sector L M => j.val) = ((twist φ)⁻¹ • Y).submatrix Subtype.val Subtype.val := rfl
  unfold transfer
  rw [conjTranspose_submatrix,conjTranspose_add,conjTranspose_smul,hz,ha,hd,
    hs,smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul,add_comm]

theorem periodic_centered (hl : l.Nodup) (hθ : RealSites θ) (M : ℕ) (t φ : ℝ) (v : ℂ) :
    (transfer M l (I * (t:ℂ)) θ (twist φ) (v - I*t/2))ᴴ =
      (twist φ)⁻¹ • transfer M l (I * (t:ℂ)) θ (twist φ) (conj v - I*t/2) := by
  have h := periodic hl hθ M t φ (conj v - I*t/2)
  rwa [show conj (conj v - I*t/2) - I*t = v - I*t/2 by
    rw [map_sub,map_div₀,map_mul,conj_I,conj_ofReal,conjugate_two,starRingEnd_self_apply]; ring] at h

/-- The local open-chain calculation does not use crossing. -/
theorem site_reverse (i : Fin L) (he : conj η = -η) (u : ℂ) (a b : Bool) :
    (S i η u a b)ᴴ = -S i η (-conj u) b a := by
  have h (s t : Word L) : conj (lower i s t) = lower i s t := by
    by_cases hi : i ∈ t <;> by_cases hs : s = insert i t <;>
      simp [lower,Pi.single_apply,hi,hs]
  have hk : sinh (conj u + -η) = -sinh (-conj u+η) := by
    rw [← sinh_neg]
    congr 1
    ring
  ext s t
  cases a <;> cases b <;>
    simp only [S,Block.full,Block.site,of_apply,
      Bool.false_eq_true,ite_true,ite_false,Matrix.smul_apply,
      smul_eq_mul,conjTranspose_apply,transpose_apply,← starRingEnd_apply,diagonal_apply,
      Matrix.neg_apply]
  all_goals
    by_cases hst : s = t
    · subst t
      by_cases hi : i ∈ s <;>
        simp [hi,h,← sinh_conj,he,hk]
    · simp [hst,Ne.symm hst,h,← sinh_conj,he]

theorem forward_reverse (l : List (Fin L)) (he : conj η = -η) (hθ : RealSites θ)
    (u : ℂ) (a b : Bool) :
    (T l η θ u a b)ᴴ = (-1:ℂ)^l.length • Open.back l η θ (-conj u) b a := by
  induction l generalizing a with
  | nil => cases a <;> cases b <;> simp [Open.back,T_nil]
  | cons i l ih =>
    have hs : -conj (u-θ i) = -conj u+θ i := by rw [map_sub,hθ i]; ring
    rw [T_cons,Open.back_cons,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Fintype.sum_bool,conjTranspose_add,conjTranspose_mul,ih,
      site_reverse i he,hs,List.length_cons,pow_succ,smul_mul_assoc,
      mul_neg,mul_one,neg_smul,smul_add]

theorem reverse_forward (l : List (Fin L)) (he : conj η = -η) (hθ : RealSites θ)
    (u : ℂ) (a b : Bool) :
    (Open.back l η θ u a b)ᴴ = (-1:ℂ)^l.length • T l η θ (-conj u) b a := by
  simpa only [Open.back,List.reverse_reverse,List.length_reverse,neg_neg] using
    forward_reverse l.reverse he hθ.neg u a b

theorem two_rows (l : List (Fin L)) (he : conj η = -η) (hθ : RealSites θ)
    (u : ℂ) (a b : Bool) :
    (T l η θ u a b * Open.back l η θ u b a)ᴴ =
      T l η θ (-conj u) a b * Open.back l η θ (-conj u) b a := by
  rw [conjTranspose_mul,reverse_forward l he hθ,forward_reverse l he hθ,
    smul_mul_assoc,mul_smul_comm,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

theorem open_tau (l : List (Fin L)) (he : conj η = -η) (hθ : RealSites θ)
    (hp : conj p = -p) (hq : conj q = -q) (u : ℂ) :
    (Open.tau l η θ p q u)ᴴ = Open.tau l η θ p q (-conj u) := by
  have hf : -conj (u+η) = -conj u + η := by rw [map_add,he]; ring
  have hg : -conj (-u-η) = -(-conj u)-η := by rw [map_sub,map_neg,he]; ring
  dsimp only [Open.tau,Open.A,Open.D]
  rw [(Open.diagonal η θ q u l).1,(Open.diagonal η θ q u l).2,
    (Open.diagonal η θ q (-conj u) l).1,(Open.diagonal η θ q (-conj u) l).2]
  simp only [conjTranspose_add,conjTranspose_smul,two_rows l he hθ,
    Open.b_conj hp,Open.b_conj hq,hf,hg,map_neg]

theorem open_adj (l : List (Fin L)) (he : conj η = -η) (hθ : RealSites θ)
    (hp : conj p = -p) (hq : conj q = -q) (M : ℕ) (u : ℂ) :
    (Open.transfer M l η θ p q u)ᴴ = Open.transfer M l η θ p q (-conj u) := by
  rw [Open.transfer,conjTranspose_submatrix,open_tau l he hθ hp hq]
  rfl

theorem open_imaginary (l : List (Fin L)) (hθ : RealSites θ) (M : ℕ) (t g h x : ℝ) :
    (Open.transfer M l (I*t) θ (Open.ratio t g) (Open.ratio t h) (I*x)).IsHermitian := by
  change _ᴴ = _
  rw [open_adj l (by simp) hθ (Open.ratio_conj t g) (Open.ratio_conj t h)]
  simp

theorem open_rows_imaginary (l : List (Fin L)) (hθ : RealSites θ) (t x : ℝ) (a b : Bool) :
    (T l (I*t) θ (I*x) a b)ᴴ = (-1:ℂ)^l.length • Open.back l (I*t) θ (I*x) b a := by
  simpa using forward_reverse l (η := I * (t:ℂ)) (by simp) hθ (I*x) a b

#print axioms periodic_centered
#print axioms open_rows_imaginary
#print axioms forward_reverse
#print axioms reverse_forward
#print axioms open_tau
#print axioms open_adj
#print axioms open_imaginary

end XXZ.Annals55.SiteAdjoint

