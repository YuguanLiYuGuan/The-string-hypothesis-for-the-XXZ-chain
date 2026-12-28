import ProofSeparateOrthogonal
import ProofLimitCompact

/-! Shifted physical matrices and equations. The spectral convention,
sector indexing and coefficient space agree with Selection.Fixed. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate
set_option maxHeartbeats 500000

variable {L M : ℕ}

def transfer (per : Bool) (M : ℕ) (l : List (Fin L)) (z : ℂ) (θ : Fin L → ℂ)
    (t b d : ℝ) :=
  if per then SiteAdjoint.Scale.per M l z (I*t) θ (Q.twist b)
  else SiteAdjoint.Scale.op M l z (I*t) θ (Limit.ratio z t b) (Limit.ratio z t d)

def sites (z : ℂ) (θ : Fin L → ℂ) (u : ℂ) := ∏ j, Limit.s z (u - θ j)

def bulk (z : ℂ) (θ : Fin L → ℂ) (u : ℂ) :=
  ∏ j, (Limit.s z (u - θ j) * Limit.s z (u + θ j))

def perEq (M : ℕ) (z : ℂ) (θ : Fin L → ℂ) (η w : ℂ) (τ : ℂ → ℂ) :
    Q.Equation (Fin (M+1)) where
  η := η
  τ := τ
  a u := sites z θ (u+η)
  d u := w * sites z θ u
  P v j := Limit.s z (v/2)^j.val * Limit.c z (v/2)^(M-j.val)

def opEq (M : ℕ) (z : ℂ) (θ : Fin L → ℂ) (η p q : ℂ) (τ : ℂ → ℂ) :
    Q.Equation (Fin (M+1)) where
  η := η
  τ u := Limit.s z (2*u+η) * τ u
  a u := Limit.s z (2*u+2*η) * (Limit.b z p u * Limit.b z q u) * bulk z θ (u+η)
  d u := Limit.s z (2*u) * (Limit.b z p (-u-η) * Limit.b z q (-u-η)) * bulk z θ u
  P v j := (Limit.s z (v/2)^2)^j.val

def equation (per : Bool) (M : ℕ) (z : ℂ) (θ : Fin L → ℂ) (t b d : ℝ) (τ : ℂ → ℂ) :=
  if per then perEq M z θ (I*t) (Q.twist b) τ
  else opEq M z θ (I*t) (Limit.ratio z t b) (Limit.ratio z t d) τ

def Ready (per : Bool) (l : List (Fin L)) (z : ℂ) (θ : Fin L → ℂ) (t b d : ℝ)
    (B : Frame L M) (τ : Values L M) (q : Coeff L M) : Prop :=
  ∀ i, (∀ u, transfer per M l z θ t b d u *ᵥ (B i).ofLp = τ i u • (B i).ofLp) ∧
    q i ≠ 0 ∧ (equation per M z θ t b d (τ i)).TQ
      ((equation per M z θ t b d (τ i)).eval (q i))

theorem transfer_zero (per : Bool) (M : ℕ) (l : List (Fin L)) (z : ℂ) (t b d : ℝ) :
    transfer per M l z 0 t b d =
      if per then Limit.periodicTransfer M l z t b else Limit.openTransfer M l z t b d := by
  funext u
  cases per
  · exact (SiteAdjoint.Scale.zero_shift M l z (I*t) (Q.twist b)
      (Limit.ratio z t b) (Limit.ratio z t d) u).2
  · exact (SiteAdjoint.Scale.zero_shift M l z (I*t) (Q.twist b)
      (Limit.ratio z t b) (Limit.ratio z t d) u).1

theorem equation_zero (per : Bool) (L M : ℕ) (z : ℂ) (t b d : ℝ) (τ : ℂ → ℂ) :
    equation per M z (0 : Fin L → ℂ) t b d τ =
      if per then Q.periodic L M (Limit.s z) (Limit.c z) τ (I*t) (Q.twist b)
      else Q.openEnds L M (Limit.s z) (Limit.c z) τ (I*t) b d := by
  have h (u : ℂ) : bulk z (0 : Fin L → ℂ) u = Limit.s z u ^ (2*L) := by
    simp [bulk,pow_mul,sq]
  cases per
  · simp only [equation,Bool.false_eq_true,ite_false,opEq,h,Q.openEnds,Q.ends,Limit.b_ratio]
  · simp [equation,perEq,Q.periodic,sites]

#print axioms transfer_zero
#print axioms equation_zero
end XXZ.Annals55.BetheFrame
