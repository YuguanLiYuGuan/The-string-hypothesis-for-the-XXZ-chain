import StringsIX.FlipIXReduce
import StringsIX.FlipIXTrace
import StringsIX.FlipIXBasis
import StringsIX.FlipIXReversal

/-! Simultaneous transport on the very same labelled basis as for the
Gibbs laws. The physical Hamiltonian, the transfer matrices and the TQ
equations all refer to the homogeneous normalization of §2. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond WithLp
variable {ι : Type} [Fintype ι] {N : ℕ}
variable (B : SectorBasis ι L M)

def vector (i : ι) := (liftVector (B i)).ofLp

theorem sector_vector (i : ι) : sector L M *ᵥ vector B i = vector B i := by
  funext x
  rw [sector,Matrix.mulVec_diagonal]
  by_cases e : Bethe.numberDown x = M <;> simp [e,vector,liftVector]

theorem eigen_on_sector (a : Change L M N)
    {X T : Product.Physical L} {κ e : ℂ} (i : ι)
    (he : X *ᵥ vector B i = e • vector B i)
    (ht : T * sector L N = κ • (a.op X * sector L N)) :
    T *ᵥ vector (a.basis B) i = (κ*e) • vector (a.basis B) i := by
  have h : a.op X *ᵥ vector (a.basis B) i = e • vector (a.basis B) i :=
    a.eigen rfl B i e he
  calc
    _ = T *ᵥ (sector L N *ᵥ vector (a.basis B) i) := by rw [sector_vector]
    _ = _ := by rw [Matrix.mulVec_mulVec,ht,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,
                  sector_vector,h,smul_smul]

def turned : SectorBasis ι L M := (signChange L M).basis B

theorem twist_twice (φ : ℝ) (L : ℕ) :
    twist (φ+Real.pi*L+Real.pi*L) = twist φ := by
  rw [twist_length,twist_length,mul_assoc,
    show (-1:ℂ)^L * (-1)^L = 1 from colour_sq L true,mul_one]

theorem Period.periodic_line (h : Period z Ω) (hΩ : physicalScale Ω)
    {η : ℂ} {φ : ℝ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ} (i : ι)
    (he : ∀ u, spinMatrix (perFull (down L) z η (twist (φ+Real.pi*L)) u) *ᵥ
      vector B i = τ u • vector B i)
    (hq : (Q.periodic L M (s z) (c z) τ η (twist (φ+Real.pi*L))).RealSolution q) :
    (∀ u, spinMatrix (perFull (down L) z (Ω-η) (twist φ) u) *ᵥ vector (turned B) i =
      perEigen M τ u • vector (turned B) i) ∧
    (Q.periodic L M (s z) (c z) (perEigen M τ) (Ω-η) (twist φ)).RealSolution
      (reflectPer z (phaseQ Ω M) q) := by
  refine ⟨?_,h.per_solution hΩ hq⟩
  intro u
  refine eigen_on_sector B (signChange L M) (κ := (-1)^M) i (he (-u)) ?_
  have ht := h.periodic_physical η (-u) (φ+Real.pi*L) L M
  rw [twist_twice,neg_neg,←alternating_apply] at ht
  exact ht

theorem Period.open_line (h : Period z Ω) (hΩ : physicalScale Ω)
    {η : ℂ} {g k : ℝ} {τ : ℂ → ℂ} {q : Fin (M+1) → ℂ} (i : ι)
    (hl : l = down L ∨ l = List.finRange L)
    (he : ∀ u, spinMatrix (opFull l z η (Negative.coefficient z η g) (Negative.coefficient z η k) u) *ᵥ
      vector B i = τ u • vector B i)
    (hq : (Q.openEnds L M (s z) (c z) τ η g k).RealSolution q) :
    (∀ u, spinMatrix (opFull l z (Ω-η) (Negative.coefficient z (Ω-η) (-g))
        (Negative.coefficient z (Ω-η) (-k)) u) *ᵥ vector (turned B) i =
      openEigen τ u • vector (turned B) i) ∧
    (Q.openEnds L M (s z) (c z) (openEigen τ) (Ω-η) (-g) (-k)).RealSolution
      (reflectOpen z q) := by
  refine ⟨?_,h.open_solution hΩ hq⟩
  intro u
  rw [openEigen,←neg_one_mul (τ (-u))]
  refine eigen_on_sector B (signChange L M) (κ := -1) i (he (-u)) ?_
  have ht := h.open_fields η (-u) g k hl
  rw [neg_neg,←alternating_apply] at ht
  simp only [signChange,ht,neg_mul,neg_one_smul]

theorem turned_reduced (Δ g k φ : ℝ) (per : Bool) (L : ℕ) :
    alternating L (reduced Δ g k (φ+Real.pi*L) per L) =
      -reduced (-Δ) (-g) (-k) φ per L := by
  have h := alternating_reduced (-Δ) (-g) (-k) φ per L
  simp only [neg_neg] at h
  rw [←neg_eq_iff_eq_neg,←map_neg,←h,alternating_twice]

theorem turned_law (b z Δ g k φ : ℝ) (per : Bool) :
    let K := exponent b z Δ g k (φ+Real.pi*L) per L
    let T := exponent (-b) z (-Δ) (-g) (-k) φ per L
    GibbsLaw (alternating L) M M K T ∧ lineLaw (turned B) T = lineLaw B K := by
  have h := alternating_exponent (-b) z (-Δ) (-g) (-k) φ per L
  simp only [neg_neg] at h
  have he := (congrArg (alternating L) h.symm).trans (alternating_twice _)
  exact ⟨(signChange L M).law he,(signChange L M).probability he B⟩

theorem turned_energy {Δ g k φ : ℝ} {per : Bool} {E : ℝ} (i : ι)
    (he : reduced Δ g k (φ+Real.pi*L) per L *ᵥ vector B i = (E:ℂ) • vector B i) :
    reduced (-Δ) (-g) (-k) φ per L *ᵥ vector (turned B) i =
      ((-E:ℝ):ℂ) • vector (turned B) i := by
  have h := (signChange L M).eigen (turned_reduced Δ g k φ per L) B i E he
  rw [Matrix.neg_mulVec,neg_eq_iff_eq_neg,←neg_smul,←Complex.ofReal_neg] at h
  exact h

theorem reversed_periodic_line (hm : M+N=L) (η u z : ℂ) (φ : ℝ) (i : ι) {w : ℂ}
    (he : spinMatrix (perFull l z η (twist φ) u) *ᵥ vector B i = w • vector B i) :
    spinMatrix (perFull l z η (twist (-φ)) u) *ᵥ vector (reverseBasis hm B) i =
      (twist (-φ)*w) • vector (reverseBasis hm B) i := by
  rw [reverse_periodic,Matrix.smul_mulVec,←smul_smul]
  exact congrArg (twist (-φ) • ·) (reversal_eigen hm he)

theorem reversed_open_line (hm : M+N=L) (η u z : ℂ) (g k : ℝ) (i : ι) {w : ℂ}
    (he : spinMatrix (opFull l z η (Negative.coefficient z η g) (Negative.coefficient z η k) u) *ᵥ
      vector B i = w • vector B i) :
    spinMatrix (opFull l z η (Negative.coefficient z η (-g)) (Negative.coefficient z η (-k)) u) *ᵥ
      vector (reverseBasis hm B) i = w • vector (reverseBasis hm B) i := by
  rw [reverse_open_fields]
  exact reversal_eigen hm he

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.sector_vector
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.eigen_on_sector
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.twist_twice
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_line
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_line
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.turned_reduced
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.turned_law
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.turned_energy
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reversed_periodic_line
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.reversed_open_line
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
